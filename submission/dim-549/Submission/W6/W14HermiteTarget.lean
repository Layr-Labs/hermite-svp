import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 549` Hermite Multiplier (`gamma = 1315623 / 10000 = 131.562300`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x4 -> 170x3 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `163727969` (`gamma_exact = 131.561407 <= 131.562300`).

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
def W14_GAMMA_NUM : Nat := 1315623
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
[0, 1384186624, 2763321472, 4137404544, 5506435840, 6870415360, 8229343104, 9583219072, 10932043264, 12275815680,
  13614536320, 14948205184, 16276822272, 17600387584, 18918901120, 20232362880, 21540772864, 22844131072, 24142437504, 25435692160,
  26723895040, 28007046144, 29285145472, 30558193024, 31826188800, 33089132800, 34347025024, 35599865472, 36847654144, 38090391040,
  39328076160, 40560709504, 41788291072, 43010820864, 44228298880, 45440725120, 46648099584, 47850422272, 49047693184, 50239912320,
  51427079680, 52609195264, 53786259072, 54958271104, 56125231360, 57287139840, 58443996544, 59595801472, 60742554624, 61884256000,
  63020905600, 64152503424, 65279049472, 66400543744, 67516986240, 68628376960, 69734715904, 70836003072, 71932238464, 73023422080,
  74109553920, 75190633984, 76266662272, 77337638784, 78403563520, 79464436480, 80520257664, 81571027072, 82616744704, 83657410560,
  84693024640, 85723586944, 86749097472, 87769556224, 88784963200, 89795318400, 90800621824, 91800873472, 92796073344, 93786221440,
  94771317760, 95751362304, 96726355072, 97696296064, 98661185280, 99621022720, 100575808384, 101525542272, 102470224384, 103409854720,
  104344433280, 105273960064, 106198435072, 107117858304, 108032229760, 108941549440, 109845817344, 110745033472, 111639197824, 112528310400,
  113412371200, 114291380224, 115165337472, 116034242944, 116898096640, 117756898560, 118610648704, 119459347072, 120302993664, 121141588480,
  121975131520, 122803622784, 123627062272, 124445449984, 125258785920, 126067070080, 126870302464, 127668483072, 128461611904, 129249688960,
  130032714240, 130810687744, 131583609472, 132351479424, 133114297600, 133872064000, 134624778624, 135372441472, 136115052544, 136852611840,
  137585119360, 138312575104, 139034979072, 139752331264, 140464631680, 141171880320, 141874077184, 142571222272, 143263315584, 143950357120,
  144632346880, 145309284864, 145981171072, 146648005504, 147309788160, 147966519040, 148618198144, 149264825472, 149906401024, 150542924800,
  151174396800, 151800817024, 152422185472, 153038502144, 153649767040, 154255980160, 154857141504, 155453251072, 156044308864, 156630314880,
  157211269120, 157787171584, 158358022272, 158923821184, 159484568320, 160040263680, 160590907264, 161136499072, 161677039104, 162212527360,
  162742963840, 163268348544, 163788681472, 164303962624, 164814192000, 165319369600, 165819495424, 166314569472, 166804591744, 167289562240,
  167769480960, 168244347904, 168714163072, 169178926464, 169638638080, 170093297920, 170542905984, 170987462272, 171426966784, 171861419520,
  172290820480, 172715169664, 173134467072, 173548712704, 173957906560, 174362048640, 174761138944, 175155177472, 175544164224, 175928099200,
  176306982400, 176680813824, 177049593472, 177413321344, 177771997440, 178125621760, 178474194304, 178817715072, 179156184064, 179489601280,
  179817966720, 180141280384, 180459542272, 180772752384, 181080910720, 181384017280, 181682072064, 181975075072, 182263026304, 182545925760,
  182823773440, 183096569344, 183364313472, 183627005824, 183884646400, 184137235200, 184384772224, 184627257472, 184864690944, 185097072640,
  185324402560, 185546680704, 185763907072, 185976081664, 186183204480, 186385275520, 186582294784, 186774262272, 186961177984, 187143041920,
  187319854080, 187491614464, 187658323072, 187819979904, 187976584960, 188128138240, 188274639744, 188416089472, 188552487424, 188683833600,
  188810128000, 188931370624, 189047561472, 189158700544, 189264787840, 189365823360, 189461807104, 189552739072, 189638619264, 189719447680,
  189795224320, 189865949184, 189931622272, 189992243584, 190047813120, 190098330880, 190143796864, 190184211072, 190219573504, 190249884160,
  190275143040, 190295350144, 190310505472, 190320609024, 190325660800, 190325660800, 190320609024, 190310505472, 190295350144, 190275143040,
  190249884160, 190219573504, 190184211072, 190143796864, 190098330880, 190047813120, 189992243584, 189931622272, 189865949184, 189795224320,
  189719447680, 189638619264, 189552739072, 189461807104, 189365823360, 189264787840, 189158700544, 189047561472, 188931370624, 188810128000,
  188683833600, 188552487424, 188416089472, 188274639744, 188128138240, 187976584960, 187819979904, 187658323072, 187491614464, 187319854080,
  187143041920, 186961177984, 186774262272, 186582294784, 186385275520, 186183204480, 185976081664, 185763907072, 185546680704, 185324402560,
  185097072640, 184864690944, 184627257472, 184384772224, 184137235200, 183884646400, 183627005824, 183364313472, 183096569344, 182823773440,
  182545925760, 182263026304, 181975075072, 181682072064, 181384017280, 181080910720, 180772752384, 180459542272, 180141280384, 179817966720,
  179489601280, 179156184064, 178817715072, 178474194304, 178125621760, 177771997440, 177413321344, 177049593472, 176680813824, 176306982400,
  175928099200, 175544164224, 175155177472, 174761138944, 174362048640, 173957906560, 173548712704, 173134467072, 172715169664, 172290820480,
  171861419520, 171426966784, 170987462272, 170542905984, 170093297920, 169638638080, 169178926464, 168714163072, 168244347904, 167769480960,
  167289562240, 166804591744, 166314569472, 165819495424, 165319369600, 164814192000, 164303962624, 163788681472, 163268348544, 162742963840,
  162212527360, 161677039104, 161136499072, 160590907264, 160040263680, 159484568320, 158923821184, 158358022272, 157787171584, 157211269120,
  156630314880, 156044308864, 155453251072, 154857141504, 154255980160, 153649767040, 153038502144, 152422185472, 151800817024, 151174396800,
  150542924800, 149906401024, 149264825472, 148618198144, 147966519040, 147309788160, 146648005504, 145981171072, 145309284864, 144632346880,
  143950357120, 143263315584, 142571222272, 141874077184, 141171880320, 140464631680, 139752331264, 139034979072, 138312575104, 137585119360,
  136852611840, 136115052544, 135372441472, 134624778624, 133872064000, 133114297600, 132351479424, 131583609472, 130810687744, 130032714240,
  129249688960, 128461611904, 127668483072, 126870302464, 126067070080, 125258785920, 124445449984, 123627062272, 122803622784, 121975131520,
  121141588480, 120302993664, 119459347072, 118610648704, 117756898560, 116898096640, 116034242944, 115165337472, 114291380224, 113412371200,
  112528310400, 111639197824, 110745033472, 109845817344, 108941549440, 108032229760, 107117858304, 106198435072, 105273960064, 104344433280,
  103409854720, 102470224384, 101525542272, 100575808384, 99621022720, 98661185280, 97696296064, 96726355072, 95751362304, 94771317760,
  93786221440, 92796073344, 91800873472, 90800621824, 89795318400, 88784963200, 87769556224, 86749097472, 85723586944, 84693024640,
  83657410560, 82616744704, 81571027072, 80520257664, 79464436480, 78403563520, 77337638784, 76266662272, 75190633984, 74109553920,
  73023422080, 71932238464, 70836003072, 69734715904, 68628376960, 67516986240, 66400543744, 65279049472, 64152503424, 63020905600,
  61884256000, 60742554624, 59595801472, 58443996544, 57287139840, 56125231360, 54958271104, 53786259072, 52609195264, 51427079680,
  50239912320, 49047693184, 47850422272, 46648099584, 45440725120, 44228298880, 43010820864, 41788291072, 40560709504, 39328076160,
  38090391040, 36847654144, 35599865472, 34347025024, 33089132800, 31826188800, 30558193024, 29285145472, 28007046144, 26723895040,
  25435692160, 24142437504, 22844131072, 21540772864, 20232362880, 18918901120, 17600387584, 16276822272, 14948205184, 13614536320,
  12275815680, 10932043264, 9583219072, 8229343104, 6870415360, 5506435840, 4137404544, 2763321472, 1384186624, 0]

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
[0, 198182226, 395645044, 592388462, 788412489, 983717132, 1178302400, 1372168300, 1565314840, 1757742028,
  1949449871, 2140438376, 2330707550, 2520257400, 2709087932, 2897199151, 3084591063, 3271263673, 3457216986, 3642451005,
  3826965733, 4010761173, 4193837326, 4376194193, 4557831774, 4738750068, 4918949073, 5098428786, 5277189203, 5455230317,
  5632552122, 5809154609, 5985037767, 6160201585, 6334646049, 6508371143, 6681376852, 6853663158, 7025230042, 7196077485,
  7366205466, 7535613965, 7704302960, 7872272429, 8039522350, 8206052701, 8371863459, 8536954602, 8701326107, 8864977953,
  9027910117, 9190122578, 9351615314, 9512388305, 9672441531, 9831774973, 9990388612, 10148282431, 10305456412, 10461910539,
  10617644798, 10772659174, 10926953654, 11080528227, 11233382881, 11385517608, 11536932399, 11687627247, 11837602146, 11986857092,
  12135392081, 12283207113, 12430302186, 12576677302, 12722332464, 12867267675, 13011482941, 13154978269, 13297753668, 13439809148,
  13581144721, 13721760400, 13861656199, 14000832135, 14139288225, 14277024489, 14414040947, 14550337620, 14685914533, 14820771709,
  14954909175, 15088326957, 15221025084, 15353003585, 15484262491, 15614801833, 15744621644, 15873721958, 16002102809, 16129764232,
  16256706264, 16382928941, 16508432301, 16633216381, 16757281221, 16880626859, 17003253335, 17125160689, 17246348960, 17366818188,
  17486568413, 17605599675, 17723912014, 17841505469, 17958380078, 18074535881, 18189972915, 18304691217, 18418690823, 18531971769,
  18644534089, 18756377815, 18867502979, 18977909611, 19087597740, 19196567392, 19304818591, 19412351360, 19519165719, 19625261686,
  19730639276, 19835298501, 19939239370, 20042461889, 20144966061, 20246751885, 20347819356, 20448168465, 20547799198, 20646711538,
  20744905462, 20842380942, 20939137946, 21035176434, 21130496362, 21225097678, 21318980325, 21412144238, 21504589345, 21596315566,
  21687322813, 21777610988, 21867179985, 21956029689, 22044159973, 22131570700, 22218261720, 22304232873, 22389483984, 22474014864,
  22557825309, 22640915099, 22723283996, 22804931779, 22885858246, 22966063213, 23045546512, 23124307989, 23202347509, 23279664955,
  23356260222, 23432133219, 23507283870, 23581712112, 23655417898, 23728401192, 23800661971, 23872200226, 23943015959, 24013109184,
  24082479925, 24151128219, 24219054112, 24286257661, 24352738933, 24418498003, 24483534956, 24547849886, 24611442895, 24674314093,
  24736463598, 24797891534, 24858598033, 24918583233, 24977847279, 25036390321, 25094212516, 25151314024, 25207695011, 25263355647,
  25318296106, 25372516567, 25426017210, 25478798226, 25530859816, 25582202184, 25632825535, 25682730074, 25731916007, 25780383540,
  25828132879, 25875164230, 25921477802, 25967073802, 26011952437, 26056113911, 26099558424, 26142286174, 26184297355, 26225592159,
  26266170773, 26306033381, 26345180160, 26383611284, 26421326921, 26458327232, 26494612375, 26530182499, 26565037750, 26599178267,
  26632604181, 26665315615, 26697312682, 26728595487, 26759164124, 26789018679, 26818159226, 26846585828, 26874298536, 26901297390,
  26927582418, 26953153634, 26978011039, 27002154621, 27025584354, 27048300196, 27070302088, 27091589957, 27112163711, 27132023241,
  27151168420, 27169599102, 27187315122, 27204316293, 27220602408, 27236173238, 27251028531, 27265168012, 27278591381, 27291298312,
  27303288454, 27314561426, 27325116820, 27334954199, 27344073094, 27352473006, 27360153400, 27367113707, 27373353321, 27378871597,
  27383667851, 27387741355, 27391091339, 27393716985, 27395617429, 27396791753, 27397238986, 27396958100, 27395948005, 27394207548,
  27391735506, 27388530584, 27384591407, 27379916515, 27374504358, 27368353284, 27361461532, 27353827221, 27345448333, 27336322700,
  27326447977, 27315821609, 27304445720, 27292322477, 27279453928, 27265841959, 27251488503, 27236395457, 27220565399, 27203999547,
  27186699728, 27168667731, 27149905308, 27130414174, 27110196006, 27089252444, 27067585091, 27045195467, 27022085100, 26998255480,
  26973708059, 26948444252, 26922465436, 26895772902, 26868367950, 26840251844, 26811425807, 26781891025, 26751648595, 26720699625,
  26689045184, 26656686302, 26623623970, 26589859137, 26555392715, 26520225574, 26484358490, 26447792253, 26410527612, 26372565274,
  26333905905, 26294550128, 26254499201, 26213754897, 26172317580, 26130187687, 26087365493, 26043851231, 25999645206, 25954747559,
  25909158385, 25862878464, 25815907792, 25768246317, 25719893940, 25670850511, 25621115833, 25570689659, 25519571822, 25467761970,
  25415259701, 25362064558, 25308176169, 25253593969, 25198317335, 25142345732, 25085678423, 25028315054, 24970254913, 24911497077,
  24852040561, 24791884315, 24731027225, 24669468270, 24607206201, 24544239698, 24480567370, 24416187753, 24351099482, 24285300941,
  24218790434, 24151566186, 24083626601, 24014969872, 23945593704, 23875496130, 23804674994, 23733127873, 23660852561, 23587846405,
  23514107046, 23439631571, 23364417252, 23288461160, 23211760230, 23134311296, 23056111032, 22977155939, 22897442402, 22816966651,
  22735724756, 22653712635, 22570925990, 22487360524, 22403011547, 22317874161, 22231943247, 22145213451, 22057679166, 21969334523,
  21880173362, 21790189221, 21699375309, 21607724568, 21515229442, 21421881957, 21327673684, 21232595695, 21136638509, 21039792039,
  20942045515, 20843387440, 20743805396, 20643285977, 20541814632, 20439375464, 20335950987, 20231521760, 20126065939, 20019558613,
  19911970086, 19803905910, 19695374009, 19586361002, 19476847906, 19366842662, 19256342389, 19145437783, 19033954544, 18921972957,
  18809490011, 18696502652, 18583007786, 18469002274, 18354482935, 18239446542, 18123883920, 18007797657, 17891184385, 17774040686,
  17656363093, 17538148087, 17419385905, 17300079120, 17180224051, 17059816972, 16938854075, 16817325038, 16695232420, 16572572257,
  16449340493, 16325533020, 16201145663, 16076174178, 15950614250, 15824454564, 15697697593, 15570338799, 15442373563, 15313797186,
  15184604885, 15054879567, 14924689611, 14793853677, 14662381378, 14530252435, 14397461348, 14264017904, 14129901015, 13995104887,
  13859718637, 13723641073, 13586866014, 13449387184, 13311198146, 13172292344, 13032663100, 12892320712, 12751241018, 12609416896,
  12466841029, 12323523973, 12179440048, 12034581463, 11888958927, 11742545502, 11595390381, 11447446705, 11298686218, 11149099915,
  10998678519, 10847412532, 10695313065, 10542349207, 10388510677, 10233786933, 10078167096, 9921662476, 9764239060, 9605884992,
  9446588083, 9286370075, 9125201817, 8963017927, 8799858954, 8635698424, 8470499223, 8304287210, 8137002225, 7968679693,
  7799245217, 7628719999, 7457075247, 7284290138, 7110348763, 6935226848, 6758898915, 6581346068, 6402544672, 6222470227,
  6041099009, 5858398708, 5674365286, 5488943413, 5302101260, 5113805269, 4924019706, 4732706376, 4539825499, 4345333521,
  4149185015, 3951330644, 3751728960, 3550308101, 3347006267, 3141756430, 2934485069, 2725111494, 2513547279, 2299693863,
  2083445686, 1864671653, 1643230800, 1418961023, 1191672737, 961143422, 727101417, 489214943, 247063534, 0]

private def eVec130 : List Nat :=
[0, 8232398, 16440575, 24624319, 32783418, 40917662, 49026843, 57110753, 65169187, 73201941,
  81208812, 89189599, 97144102, 105072122, 112973464, 120847930, 128695328, 136515465, 144308151, 152073194,
  159810408, 167519606, 175200603, 182853215, 190477259, 198072556, 205638926, 213176191, 220684175, 228162703,
  235611601, 243030698, 250419824, 257778808, 265107485, 272405687, 279673251, 286910012, 294115810, 301290485,
  308433878, 315545833, 322626193, 329674805, 336691517, 343676177, 350628638, 357548750, 364436369, 371291349,
  378113548, 384902824, 391659039, 398382053, 405071730, 411727935, 418350535, 424939398, 431494395, 438015396,
  444502275, 450954907, 457373167, 463756934, 470106087, 476420508, 482700080, 488944686, 495154212, 501328548,
  507467580, 513571201, 519639303, 525671780, 531668528, 537629443, 543554425, 549443374, 555296192, 561112783,
  566893052, 572636906, 578344253, 584015003, 589649068, 595246361, 600806796, 606330290, 611816760, 617266127,
  622678310, 628053233, 633390818, 638690993, 643953683, 649178818, 654366328, 659516143, 664628198, 669702427,
  674738765, 679737152, 684697525, 689619826, 694503996, 699349979, 704157720, 708927166, 713658264, 718350963,
  723005215, 727620972, 732198187, 736736816, 741236814, 745698140, 750120753, 754504614, 758849684, 763155927,
  767423308, 771651793, 775841350, 779991947, 784103554, 788176142, 792209686, 796204158, 800159535, 804075792,
  807952909, 811790864, 815589637, 819349211, 823069569, 826750695, 830392575, 833995195, 837558544, 841082610,
  844567385, 848012860, 851419027, 854785882, 858113419, 861401634, 864650525, 867860091, 871030332, 874161249,
  877252843, 880305118, 883318079, 886291731, 889226080, 892121134, 894976902, 897793394, 900570620, 903308592,
  906007324, 908666829, 911287122, 913868220, 916410144, 918912912, 921376550, 923801082, 926186535, 928532938,
  930840322, 933108719, 935338165, 937528694, 939680346, 941793160, 943867178, 945902442, 947898997, 949856889,
  951776167, 953656879, 955499078, 957302814, 959068143, 960795119, 962483799, 964134242, 965746507, 967320655,
  968856748, 970354849, 971815025, 973237339, 974621861, 975968658, 977277799, 978549357, 979783402, 980980008,
  982139250, 983261201, 984345939, 985393541, 986404085, 987377651, 988314319, 989214170, 990077286, 990903751,
  991693649, 992447064, 993164082, 993844789, 994489274, 995097625, 995669929, 996206278, 996706761, 997171470,
  997600497, 997993935, 998351876, 998674415, 998961647, 999213667, 999430571, 999612455, 999759416, 999871553,
  999948963, 999991746, 1000000000, 999973826, 999913324, 999818595, 999689740, 999526861, 999330060, 999099441,
  998835105, 998537158, 998205702, 997840843, 997442684, 997011331, 996546889, 996049465, 995519164, 994956093,
  994360358, 993732067, 993071326, 992378244, 991652929, 990895487, 990106029, 989284662, 988431496, 987546638,
  986630199, 985682289, 984703015, 983692490, 982650821, 981578120, 980474497, 979340062, 978174926, 976979199,
  975752992, 974496417, 973209583, 971892603, 970545587, 969168646, 967761892, 966325436, 964859390, 963363865,
  961838972, 960284823, 958701530, 957089204, 955447956, 953777899, 952079143, 950351801, 948595983, 946811802,
  944999369, 943158795, 941290296, 939394088, 937470384, 935519395, 933541331, 931536400, 929504809, 927446763,
  925362466, 923252119, 921115923, 918954077, 916766778, 914554221, 912316602, 910054113, 907766944, 905455287,
  903119329, 900759258, 898375258, 895967515, 893536209, 891081524, 888603638, 886102730, 883578978, 881032556,
  878463640, 875872402, 873259014, 870623646, 867966468, 865287647, 862587350, 859865742, 857122987, 854359247,
  851574684, 848769459, 845943729, 843097654, 840231388, 837345088, 834438908, 831513001, 828567518, 825602610,
  822618426, 819615116, 816592824, 813551699, 810491885, 807413525, 804316762, 801201737, 798068592, 794917466,
  791748496, 788561820, 785357575, 782135895, 778896915, 775640767, 772367585, 769077497, 765770636, 762447130,
  759107106, 755750692, 752378015, 748989198, 745584367, 742163644, 738727152, 735275011, 731807343, 728324267,
  724825902, 721312364, 717783771, 714240238, 710681880, 707108812, 703521147, 699918996, 696302472, 692671685,
  689026744, 685367758, 681694837, 678008085, 674307611, 670593519, 666865915, 663124902, 659370584, 655603062,
  651822439, 648028815, 644222289, 640402963, 636570933, 632726298, 628869154, 624999598, 621117726, 617223631,
  613317408, 609399151, 605468952, 601526902, 597573093, 593607615, 589630559, 585642013, 581642065, 577630804,
  573608315, 569574687, 565530004, 561474351, 557407813, 553330473, 549242415, 545143721, 541034473, 536914752,
  532784639, 528654526, 524524413, 520394300, 516264187, 512134074, 508003961, 503873848, 499743735, 495613622,
  491483509, 487353396, 483223283, 479093170, 474963057, 470832944, 466702831, 462572718, 458442605, 454312492,
  450182379, 446052266, 441922153, 437792040, 433661927, 429531814, 425401701, 421271588, 417141475, 413011362,
  408881249, 404751136, 400621023, 396490910, 392360797, 388230684, 384100571, 379970458, 375840345, 371710232,
  367580119, 363450006, 359319893, 355189780, 351059667, 346929554, 342799441, 338669328, 334539215, 330409102,
  326278989, 322148876, 318018763, 313888650, 309758537, 305628424, 301498311, 297368198, 293238085, 289107972,
  284977859, 280847746, 276717633, 272587520, 268457407, 264327294, 260197181, 256067068, 251936954, 247806840,
  243676726, 239546612, 235416498, 231286384, 227156270, 223026156, 218896042, 214765928, 210635814, 206505700,
  202375586, 198245472, 194115358, 189985244, 185855130, 181725016, 177594902, 173464788, 169334674, 165204560,
  161074446, 156944332, 152814218, 148684104, 144553990, 140423876, 136293762, 132163648, 128033534, 123903420,
  119773306, 115643192, 111513078, 107382964, 103252850, 99122736, 94992622, 90862508, 86732394, 82602280,
  78472166, 74342052, 70211938, 66081824, 61951710, 57821596, 53691482, 49561368, 45431254, 41301140,
  37171026, 33040912, 28910798, 24780684, 20650570, 16520456, 12390342, 8260228, 4130114, 0]

private def u130 : List Nat :=
[0, 198182227, 395645045, 592388464, 788412491, 983717134, 1178302403, 1372168303, 1565314844, 1757742032,
  1949449875, 2140438381, 2330707555, 2520257406, 2709087938, 2897199157, 3084591070, 3271263680, 3457216993, 3642451013,
  3826965741, 4010761182, 4193837335, 4376194202, 4557831784, 4738750078, 4918949083, 5098428797, 5277189214, 5455230328,
  5632552134, 5809154621, 5985037780, 6160201598, 6334646062, 6508371157, 6681376866, 6853663172, 7025230057, 7196077500,
  7366205481, 7535613981, 7704302976, 7872272445, 8039522367, 8206052718, 8371863476, 8536954620, 8701326125, 8864977971,
  9027910136, 9190122597, 9351615333, 9512388325, 9672441551, 9831774993, 9990388633, 10148282452, 10305456433, 10461910561,
  10617644820, 10772659196, 10926953676, 11080528250, 11233382904, 11385517631, 11536932423, 11687627271, 11837602170, 11986857117,
  12135392106, 12283207138, 12430302211, 12576677328, 12722332490, 12867267701, 13011482968, 13154978296, 13297753695, 13439809175,
  13581144749, 13721760428, 13861656227, 14000832164, 14139288254, 14277024518, 14414040976, 14550337650, 14685914563, 14820771739,
  14954909205, 15088326988, 15221025115, 15353003616, 15484262522, 15614801865, 15744621676, 15873721990, 16002102841, 16129764265,
  16256706297, 16382928974, 16508432334, 16633216415, 16757281255, 16880626893, 17003253369, 17125160724, 17246348995, 17366818223,
  17486568448, 17605599710, 17723912050, 17841505505, 17958380114, 18074535917, 18189972952, 18304691254, 18418690860, 18531971806,
  18644534126, 18756377853, 18867503017, 18977909649, 19087597778, 19196567430, 19304818630, 19412351399, 19519165758, 19625261725,
  19730639315, 19835298540, 19939239410, 20042461929, 20144966101, 20246751925, 20347819396, 20448168506, 20547799239, 20646711579,
  20744905503, 20842380983, 20939137987, 21035176476, 21130496404, 21225097720, 21318980367, 21412144280, 21504589387, 21596315608,
  21687322856, 21777611031, 21867180028, 21956029732, 22044160016, 22131570743, 22218261763, 22304232917, 22389484028, 22474014908,
  22557825353, 22640915143, 22723284040, 22804931823, 22885858290, 22966063258, 23045546557, 23124308034, 23202347554, 23279665000,
  23356260267, 23432133264, 23507283915, 23581712158, 23655417944, 23728401238, 23800662017, 23872200272, 23943016005, 24013109230,
  24082479971, 24151128265, 24219054158, 24286257707, 24352738980, 24418498050, 24483535003, 24547849933, 24611442942, 24674314140,
  24736463645, 24797891581, 24858598080, 24918583280, 24977847326, 25036390368, 25094212563, 25151314071, 25207695059, 25263355695,
  25318296154, 25372516615, 25426017258, 25478798274, 25530859864, 25582202232, 25632825583, 25682730122, 25731916055, 25780383588,
  25828132927, 25875164278, 25921477850, 25967073850, 26011952485, 26056113959, 26099558472, 26142286222, 26184297403, 26225592207,
  26266170821, 26306033429, 26345180208, 26383611332, 26421326969, 26458327280, 26494612423, 26530182547, 26565037798, 26599178315,
  26632604229, 26665315663, 26697312730, 26728595535, 26759164172, 26789018727, 26818159274, 26846585876, 26874298584, 26901297438,
  26927582466, 26953153682, 26978011087, 27002154669, 27025584402, 27048300244, 27070302136, 27091590005, 27112163759, 27132023289,
  27151168468, 27169599150, 27187315170, 27204316341, 27220602456, 27236173286, 27251028579, 27265168060, 27278591429, 27291298360,
  27303288502, 27314561474, 27325116868, 27334954247, 27344073142, 27352473054, 27360153448, 27367113755, 27373353368, 27378871644,
  27383667898, 27387741402, 27391091386, 27393717032, 27395617476, 27396791800, 27397239033, 27396958147, 27395948052, 27394207595,
  27391735553, 27388530631, 27384591454, 27379916561, 27374504404, 27368353330, 27361461578, 27353827267, 27345448379, 27336322746,
  27326448023, 27315821655, 27304445766, 27292322523, 27279453973, 27265842004, 27251488548, 27236395502, 27220565444, 27203999592,
  27186699773, 27168667776, 27149905353, 27130414219, 27110196051, 27089252488, 27067585135, 27045195511, 27022085144, 26998255524,
  26973708103, 26948444296, 26922465480, 26895772946, 26868367993, 26840251887, 26811425850, 26781891068, 26751648638, 26720699668,
  26689045227, 26656686345, 26623624012, 26589859179, 26555392757, 26520225616, 26484358532, 26447792295, 26410527654, 26372565316,
  26333905946, 26294550169, 26254499242, 26213754938, 26172317621, 26130187728, 26087365534, 26043851271, 25999645246, 25954747599,
  25909158425, 25862878504, 25815907832, 25768246357, 25719893979, 25670850550, 25621115872, 25570689698, 25519571861, 25467762009,
  25415259740, 25362064596, 25308176207, 25253594007, 25198317373, 25142345770, 25085678461, 25028315091, 24970254950, 24911497114,
  24852040598, 24791884352, 24731027262, 24669468306, 24607206237, 24544239734, 24480567406, 24416187789, 24351099518, 24285300976,
  24218790469, 24151566221, 24083626636, 24014969907, 23945593739, 23875496164, 23804675028, 23733127907, 23660852595, 23587846439,
  23514107080, 23439631604, 23364417285, 23288461193, 23211760263, 23134311329, 23056111065, 22977155971, 22897442434, 22816966683,
  22735724788, 22653712667, 22570926021, 22487360555, 22403011578, 22317874192, 22231943278, 22145213481, 22057679196, 21969334553,
  21880173392, 21790189251, 21699375339, 21607724597, 21515229471, 21421881986, 21327673713, 21232595724, 21136638537, 21039792067,
  20942045543, 20843387468, 20743805424, 20643286004, 20541814659, 20439375491, 20335951014, 20231521787, 20126065965, 20019558639,
  19911970112, 19803905936, 19695374035, 19586361027, 19476847931, 19366842687, 19256342414, 19145437808, 19033954568, 18921972981,
  18809490035, 18696502676, 18583007810, 18469002297, 18354482958, 18239446565, 18123883943, 18007797680, 17891184408, 17774040708,
  17656363115, 17538148109, 17419385927, 17300079142, 17180224072, 17059816993, 16938854096, 16817325059, 16695232441, 16572572277,
  16449340513, 16325533040, 16201145683, 16076174198, 15950614269, 15824454583, 15697697612, 15570338818, 15442373582, 15313797204,
  15184604903, 15054879585, 14924689629, 14793853695, 14662381395, 14530252452, 14397461365, 14264017921, 14129901032, 13995104903,
  13859718653, 13723641089, 13586866030, 13449387200, 13311198161, 13172292359, 13032663115, 12892320727, 12751241033, 12609416910,
  12466841043, 12323523987, 12179440062, 12034581477, 11888958940, 11742545515, 11595390394, 11447446718, 11298686231, 11149099927,
  10998678531, 10847412544, 10695313077, 10542349219, 10388510688, 10233786944, 10078167107, 9921662487, 9764239071, 9605885002,
  9446588093, 9286370085, 9125201827, 8963017937, 8799858963, 8635698433, 8470499232, 8304287219, 8137002234, 7968679701,
  7799245225, 7628720007, 7457075255, 7284290146, 7110348770, 6935226855, 6758898922, 6581346075, 6402544679, 6222470233,
  6041099015, 5858398714, 5674365292, 5488943419, 5302101265, 5113805274, 4924019711, 4732706381, 4539825504, 4345333525,
  4149185019, 3951330648, 3751728964, 3550308105, 3347006270, 3141756433, 2934485072, 2725111497, 2513547282, 2299693865,
  2083445688, 1864671655, 1643230802, 1418961025, 1191672738, 961143423, 727101418, 489214944, 247063535, 0]

private def c169_out : List Nat :=
[0, 172624796, 344625143, 516000904, 686751939, 856878110, 1026379279, 1195255306, 1363506052, 1531131377,
  1698131141, 1864505202, 2030253420, 2195375651, 2359871752, 2523741579, 2686984986, 2849601827, 3011591953, 3172955215,
  3333691461, 3493800539, 3653282294, 3812136569, 3970363206, 4127962043, 4284932917, 4441275662, 4596990109, 4752076086,
  4906533418, 5060361926, 5213561429, 5366131742, 5518072674, 5669384032, 5820065617, 5970117226, 6119538651, 6268329677,
  6416490085, 6564019649, 6710918136, 6857185306, 7002820911, 7147824694, 7292196411, 7435935829, 7579042732, 7721516913,
  7863358176, 8004566336, 8145141217, 8285082654, 8424390492, 8563064585, 8701104797, 8838511002, 8975283081, 9111420927,
  9246924439, 9381793526, 9516028106, 9649628104, 9782593454, 9914924097, 10046619982, 10177681066, 10308107314, 10437898697,
  10567055195, 10695576796, 10823463492, 10950715284, 11077332178, 11203314187, 11328661330, 11453373631, 11577451121, 11700893836,
  11823701818, 11945875114, 12067413776, 12188317861, 12308587431, 12428222553, 12547223299, 12665589746, 12783321973, 12900420065,
  13016884110, 13132714203, 13247910441, 13362472922, 13476401750, 13589697030, 13702358872, 13814387389, 13925782696, 14036544910,
  14146674152, 14256170545, 14365034214, 14473265285, 14580863888, 14687830153, 14794164212, 14899866199, 15004936249, 15109374499,
  15213181085, 15316356146, 15418899820, 15520812246, 15622093564, 15722743913, 15822763434, 15922152267, 16020910552, 16119038428,
  16216536033, 16313403506, 16409640984, 16505248603, 16600226499, 16694574808, 16788293671, 16881383228, 16973843615, 17065674966,
  17156877413, 17247451085, 17337396108, 17426712605, 17515400699, 17603460509, 17690892149, 17777695731, 17863871362, 17949419144,
  18034339175, 18118631549, 18202296355, 18285333676, 18367743591, 18449526173, 18530681489, 18611209601, 18691110566, 18770384432,
  18849031245, 18927051044, 19004443860, 19081209718, 19157348635, 19232860619, 19307745672, 19382003787, 19455634948, 19528639131,
  19601016303, 19672766422, 19743889435, 19814385281, 19884253887, 19953495172, 20022109043, 20090095396, 20157454115, 20224185072,
  20290288128, 20355763130, 20420609912, 20484828296, 20548418088, 20611379081, 20673711053, 20735413767, 20796486970, 20856930393,
  20916743749, 20975926734, 21034479026, 21092400284, 21149690149, 21206348240, 21262374156, 21317767476, 21372527754, 21426654522,
  21480147287, 21533005531, 21585228708, 21636816246, 21687767542, 21738081964, 21787758848, 21836797497, 21885197178, 21932957120,
  21980076514, 22026554509, 22072390208, 22117582669, 22162130899, 22206033850, 22249290416, 22291899427, 22333859644, 22375169752,
  22415828349, 22455833939, 22495184916, 22533879541, 22571919392, 22609306393, 22646042618, 22682129568, 22717568727, 22752361532,
  22786509428, 22820013838, 22852876168, 22885097802, 22916680080, 22947624349, 22977931935, 23007604145, 23036642267, 23065047542,
  23092821165, 23119964365, 23146478405, 23172364421, 23197623500, 23222256821, 23246265515, 23269650721, 23292413700, 23314555494,
  23336077097, 23356979511, 23377263776, 23396930854, 23415981687, 23434417197, 23452238285, 23469445833, 23486040731, 23502023851,
  23517396013, 23532158016, 23546310669, 23559854762, 23572791126, 23585120509, 23596843541, 23607960895, 23618473225, 23628381715,
  23637686513, 23646388240, 23654487496, 23661984859, 23668880885, 23675176109, 23680871043, 23685966178, 23690461946, 23694358794,
  23697657144, 23700357397, 23702459931, 23703965100, 23704873199, 23705184536, 23704899395, 23704018037, 23702540699, 23700467555,
  23697798793, 23694534576, 23690675044, 23686220309, 23681170460, 23675525559, 23669285642, 23662450679, 23655020654, 23646995524,
  23638375219, 23629159642, 23619348668, 23608942663, 23597942396, 23586347558, 23574157899, 23561373049, 23547992610, 23534016243,
  23519443486, 23504273845, 23488507358, 23472143462, 23455181561, 23437621027, 23419461196, 23400701369, 23381340813, 23361378859,
  23340814699, 23319647488, 23297876343, 23275500448, 23252518840, 23228930515, 23204734539, 23179929824, 23154515579, 23128490741,
  23101854086, 23074604343, 23046740194, 23018260273, 22989163287, 22959447768, 22929112196, 22898154998, 22866574545, 22834369284,
  22801537471, 22768077302, 22733986910, 22699264570, 22663908392, 22627916112, 22591285719, 22554015057, 22516101762, 22477543638,
  22438338145, 22398482969, 22357975368, 22316812742, 22274992335, 22232511286, 22189366654, 22145555373, 22101074245, 22055919977,
  22010089156, 21963578245, 21916383586, 21868501352, 21819927714, 21770658538, 21720689526, 21670016206, 21618633921, 21566537815,
  21513722825, 21460183659, 21405914787, 21350910421, 21295164559, 21238670809, 21181422451, 21123412406, 21064633201, 21005076929,
  20944735204, 20883599106, 20821659139, 20758905086, 20695325951, 20630909842, 20565643808, 20499513649, 20432503630, 20364596124,
  20295771078, 20226004347, 20155848074, 20085362099, 20014573668, 19943388360, 19871804372, 19799815615, 19727424514, 19654629210,
  19581427823, 19507818452, 19433794790, 19359359288, 19284509986, 19209244901, 19133562032, 19057454834, 18980916676, 18903954602,
  18826575737, 18748759471, 18670498945, 18591810707, 18512687864, 18433132956, 18353167673, 18272756239, 18191891510, 18110575977,
  18028817069, 17946602580, 17863930080, 17780797100, 17697201163, 17613139750, 17528615414, 17443625607, 17358162575, 17272223662,
  17185811456, 17098923268, 17011567018, 16923729325, 16835391201, 16746560586, 16657234596, 16567503923, 16477194264, 16386385902,
  16295075823, 16203260970, 16110938246, 16018104509, 15924756574, 15830891211, 15736499243, 15641583253, 15546139870, 15450165673,
  15353657192, 15256610903, 15159017041, 15060878174, 14962190617, 14862950641, 14763154434, 14662791669, 14561864902, 14460370164,
  14358303396, 14255660485, 14152437251, 14048629447, 13944232751, 13839235845, 13733641197, 13627444264, 13520640422, 13413224966,
  13305193110, 13196627754, 13087597270, 12977920315, 12867606495, 12756635526, 12645001901, 12532715401, 12419754932, 12306114694,
  12191883797, 12076961041, 11961340240, 11845015109, 11727979205, 11610225963, 11491748699, 11372557702, 11252628802, 11131954869,
  11010528578, 10888360475, 10765424870, 10641713964, 10517238456, 10391971398, 10265961972, 10139163309, 10011547142, 9883104455,
  9753825958, 9623702142, 9492744105, 9360920923, 9228222301, 9094637684, 8960156178, 8824789079, 8688502357, 8551284140,
  8413122223, 8274038330, 8134003292, 7992951708, 7850924106, 7707893992, 7563824231, 7418740658, 7272583090, 7125386926,
  6977077744, 6827676718, 6677155027, 6525491818, 6372671149, 6218668712, 6063458994, 5907023059, 5749337232, 5590376970,
  5430118502, 5268529469, 5105605781, 4941292050, 4775556386, 4608365165, 4439682581, 4269470362, 4097688643, 3924293776,
  3749240233, 3572478562, 3393967191, 3213634117, 3031417382, 2847249779, 2661057582, 2472759865, 2282267927, 2089482882,
  1894298778, 1696584043, 1496197116, 1292975126, 1086727465, 877230179, 664209460, 447329947, 226164012, 0]

private def c170_out : List Nat :=
[0, 166874263, 333145790, 498814549, 663880506, 828343626, 992203873, 1155461208, 1318115592, 1480166985,
  1641615343, 1802460621, 1962702773, 2122341751, 2281377503, 2439809976, 2597639115, 2754864861, 2911487154, 3067505931,
  3222921125, 3377732667, 3531940484, 3685544501, 3838544638, 3990940813, 4142732938, 4293920923, 4444504673, 4594484089,
  4743859066, 4892629496, 5040795265, 5188356254, 5335312337, 5481663384, 5627409257, 5772549813, 5917084900, 6061014360,
  6204338027, 6347055725, 6489167270, 6630672487, 6771571211, 6911863289, 7051548579, 7190626948, 7329098273, 7466962438,
  7604219337, 7740868871, 7876910950, 8012345491, 8147172420, 8281391669, 8415003179, 8548006897, 8680402778, 8812190784,
  8943370884, 9073943052, 9203907271, 9333263528, 9462011818, 9590152140, 9717684501, 9844608913, 9970925395, 10096633971,
  10221734671, 10346227529, 10470112585, 10593389883, 10716059473, 10838121408, 10959575746, 11080422550, 11200661886, 11320293825,
  11439318441, 11557735813, 11675546022, 11792749154, 11909345299, 12025334549, 12140716999, 12255492747, 12369661894, 12483224547,
  12596180811, 12708530796, 12820274613, 12931412374, 13041944196, 13151870195, 13261190491, 13369905204, 13478014457, 13585518372,
  13692417075, 13798710691, 13904399347, 14009483171, 14113962291, 14217836835, 14321106933, 14423772714, 14525834307, 14627291842,
  14728145447, 14828395252, 14928041385, 15027083975, 15125523148, 15223359031, 15320591749, 15417221426, 15513248185, 15608672148,
  15703493434, 15797712161, 15891328445, 15984342404, 16076754158, 16168563825, 16259771520, 16350377355, 16440381438, 16529783874,
  16618584765, 16706784209, 16794382303, 16881379139, 16967774806, 17053569387, 17138762962, 17223355604, 17307347382, 17390738360,
  17473528596, 17555718143, 17637307049, 17718295355, 17798683096, 17878470301, 17957656994, 18036243190, 18114228899, 18191614127,
  18268398869, 18344583115, 18420166846, 18495150034, 18569532644, 18643314632, 18716495945, 18789076521, 18861056289, 18932435167,
  19003213065, 19073389882, 19142965506, 19211939816, 19280312679, 19348083950, 19415253473, 19481821079, 19547786587, 19613149804,
  19677910521, 19742068519, 19805623561, 19868575399, 19930923767, 19992668386, 20053808960, 20114345176, 20174276705, 20233603199,
  20292324293, 20350439602, 20407948722, 20464851230, 20521146680, 20576834607, 20631914522, 20686385912, 20740248240, 20793500943,
  20846143432, 20898175090, 20949595271, 21000403298, 21050598463, 21100180026, 21149147209, 21197499199, 21245235142, 21292354144,
  21338855267, 21384737524, 21429999881, 21474641247, 21518660475, 21562056354, 21604827604, 21646972870, 21688490711, 21729379593,
  21769637872, 21809263772, 21848258733, 21886624174, 21924361859, 21961473702, 21997961049, 22033825229, 22069067527, 22103689234,
  22137691622, 22171075947, 22203843443, 22235995303, 22267532725, 22298456889, 22328768957, 22358470072, 22387561331, 22416043787,
  22443918528, 22471186677, 22497849229, 22523907133, 22549361429, 22574213112, 22598463185, 22622112773, 22645162784, 22667614079,
  22689467527, 22710724037, 22731384441, 22751449551, 22770920160, 22789797041, 22808080950, 22825772651, 22842872889, 22859382361,
  22875301742, 22890631719, 22905372959, 22919526172, 22933091985, 22946070909, 22958463500, 22970270293, 22981492354, 22992129716,
  23002182885, 23011652346, 23020538563, 23028841980, 23036563019, 23043702081, 23050259546, 23056235738, 23061630993, 23066445626,
  23070679930, 23074334176, 23077408612, 23079903428, 23081818828, 23083154992, 23083912079, 23084090222, 23083689495, 23082709984,
  23081151754, 23079014844, 23076299269, 23073005019, 23069132059, 23064680329, 23059649704, 23054040072, 23047851297, 23041083215,
  23033735636, 23025808343, 23017301608, 23008216103, 22998551431, 22988307251, 22977483107, 22966078513, 22954093042, 22941526147,
  22928377250, 22914646299, 22900332649, 22885435621, 22869954504, 22853888552, 22837236986, 22819998992, 22802173821, 22783760586,
  22764758364, 22745166194, 22724983183, 22704208292, 22682840441, 22660878621, 22638321670, 22615168721, 22591418638, 22567070125,
  22542121840, 22516572394, 22490420351, 22463664349, 22436302851, 22408334270, 22379756964, 22350569239, 22320769476, 22290355866,
  22259326540, 22227679569, 22195413162, 22162525369, 22129013865, 22094876577, 22060111290, 22024715582, 21988687197, 21952023540,
  21914722239, 21876780497, 21838195658, 21798964914, 21759085349, 21718553971, 21677367663, 21635523175, 21593017166, 21549846176,
  21506006619, 21461494791, 21416306820, 21370438833, 21323886653, 21276645940, 21228712182, 21180080684, 21130746551, 21080704685,
  21029949760, 20978476213, 20926278223, 20873349760, 20819684405, 20765275412, 20710115679, 20654197714, 20597513591, 20540054909,
  20481812737, 20422777570, 20362939188, 20302286596, 20240807907, 20178490182, 20115319242, 20051279379, 19986353006, 19920520123,
  19853756662, 19786605400, 19719064597, 19651194092, 19583021131, 19514451293, 19445482775, 19376109488, 19306333857, 19236154023,
  19165568106, 19094574205, 19023166013, 18951345981, 18879112148, 18806462533, 18733395134, 18659903405, 18585980717, 18511634112,
  18436870717, 18361669921, 18286024865, 18209952097, 18133444724, 18056505286, 17979155473, 17901359509, 17823110249, 17744410186,
  17665266747, 17585667728, 17505610698, 17425093188, 17344112721, 17262666777, 17180757911, 17098383574, 17015536012, 16932212569,
  16848415833, 16764143115, 16679402335, 16594180112, 16508457458, 16422242313, 16335531792, 16248416589, 16160722400, 16072529508,
  15983834899, 15894635516, 15804928262, 15714709995, 15623977530, 15532727637, 15440951139, 15348650619, 15255822706, 15162463979,
  15068570968, 14974140149, 14879161757, 14783638360, 14687566273, 14590941767, 14493761030, 14396013735, 14297702438, 14198823170,
  14099371872, 13999344431, 13898736667, 13797544332, 13695763106, 13593381670, 13490402492, 13386821029, 13282632657, 13177832671,
  13072416284, 12966466398, 12860051384, 12752989899, 12645291549, 12536936050, 12427917895, 12318246865, 12207901866, 12096877098,
  11985261671, 11872954385, 11759949054, 11646239393, 11531818958, 11416681186, 11300819392, 11184243865, 11066930435, 10948871972,
  10830061151, 10710508518, 10590188383, 10469092947, 10347232909, 10224581321, 10101187365, 9977004172, 9852003475, 9726176258,
  9599513231, 9472004885, 9343662318, 9214454606, 9084371454, 8953402307, 8821536271, 8688784642, 8555113390, 8420510643,
  8284964196, 8148495773, 8011076205, 7872640091, 7733227959, 7592813315, 7451359024, 7308890921, 7165348823, 7020768129,
  6875074417, 6728288861, 6580382640, 6431334901, 6281129702, 6129742735, 5977148486, 5823328021, 5668257664, 5511912872,
  5354269874, 5195296311, 5034988093, 4873289832, 4710169638, 4545593887, 4379526773, 4211930024, 4042763775, 3871984378,
  3699546305, 3525400104, 3349504203, 3171786598, 2992185333, 2810633200, 2627056473, 2441374226, 2253497758, 2063328183,
  1870759549, 1675660284, 1477888827, 1277282307, 1073650116, 866768300, 656363050, 442099007, 223548542, 0]

private def c171_out : List Nat :=
[0, 165386580, 330176351, 494369296, 657965395, 820964628, 983366973, 1145172406, 1306380900, 1466992428,
  1627006959, 1786424460, 1945244897, 2103468232, 2261094426, 2418123436, 2574555217, 2730389720, 2885626895, 3040266687,
  3194309039, 3347753889, 3500601172, 3652850820, 3804502761, 3955556917, 4106013208, 4255871548, 4405131847, 4553794009,
  4701857934, 4849323516, 4996190643, 5142459197, 5288129054, 5433200083, 5577672146, 5721545097, 5864818781, 6007493037,
  6149567692, 6291042583, 6431917556, 6572192469, 6711867191, 6850941599, 6989415580, 7127289027, 7264561842, 7401233935,
  7537305224, 7672775634, 7807645097, 7941913552, 8075580946, 8208647233, 8341112374, 8472976335, 8604239089, 8734900617,
  8864960904, 8994419942, 9123277728, 9251534266, 9379189564, 9506243637, 9632696507, 9758548199, 9883798744, 10008448178,
  10132496541, 10255943878, 10378790239, 10501035677, 10622680250, 10743724020, 10864167053, 10984009418, 11103251188, 11221892440,
  11339933253, 11457373711, 11574213901, 11690453913, 11806093839, 11921133774, 12035573815, 12149414065, 12262654627, 12375295605,
  12487337106, 12598779239, 12709622114, 12819865844, 12929510543, 13038556326, 13147003310, 13254851612, 13362101352, 13468752649,
  13574805623, 13680260396, 13785117089, 13889375824, 13993036724, 14096099910, 14198565505, 14300433631, 14401704410, 14502377963,
  14602454410, 14701933872, 14800816468, 14899102316, 14996791533, 15093884234, 15190380534, 15286280546, 15381584380, 15476292146,
  15570403951, 15663919903, 15756840113, 15849164690, 15940893739, 16032027363, 16122565660, 16212508726, 16301856653, 16390609529,
  16478767440, 16566330470, 16653298696, 16739672192, 16825451027, 16910635265, 16995224964, 17079220178, 17162620955, 17245427337,
  17327639361, 17409257059, 17490280455, 17570709568, 17650544410, 17729784986, 17808431297, 17886483337, 17963941091, 18040804538,
  18117073649, 18192748385, 18267828701, 18342314542, 18416205845, 18489502537, 18562204537, 18634311753, 18705824084, 18776741418,
  18847063634, 18916790599, 18985922172, 19054458197, 19122398507, 19189742924, 19256491257, 19322643302, 19388198842, 19453157646,
  19517519469, 19581284053, 19644451123, 19707020390, 19768991549, 19830364278, 19891138238, 19951313074, 20010888411, 20069863856,
  20128238997, 20186013401, 20243186616, 20299758168, 20355727560, 20411094272, 20465857759, 20520017452, 20573572755, 20626523043,
  20678867665, 20730605938, 20781737148, 20832260548, 20882175356, 20931480754, 20980175884, 21028259848, 21075731704, 21122590462,
  21168835085, 21214464480, 21259477498, 21303872928, 21347649489, 21390805827, 21433340502, 21475251983, 21516538629, 21557198670,
  21597233512, 21636644544, 21675433136, 21713601000, 21751149997, 21788081425, 21824396565, 21860096653, 21895182933, 21929656631,
  21963518954, 21996771092, 22029414191, 22061449404, 22092877865, 22123700692, 22153918983, 22183533792, 22212546128, 22240957035,
  22268767592, 22295978753, 22322591425, 22348606606, 22374025249, 22398848316, 22423076890, 22446711839, 22469753983, 22492204153,
  22514063217, 22535331968, 22556011180, 22576101608, 22595603987, 22614519034, 22632847477, 22650590024, 22667747334, 22684320046,
  22700308812, 22715714263, 22730537072, 22744777832, 22758437020, 22771515156, 22784012742, 22795930807, 22807269353, 22818028853,
  22828209759, 22837812503, 22846837496, 22855285129, 22863155770, 22870449768, 22877167416, 22883309019, 22888874862, 22893865208,
  22898280298, 22902120351, 22905385528, 22908076003, 22910191929, 22911733434, 22912700626, 22913093549, 22912912264, 22912156807,
  22910827190, 22908923402, 22906445407, 22903393145, 22899766529, 22895565409, 22890789649, 22885439087, 22879513535, 22873012780,
  22865936580, 22858285180, 22850059225, 22841258293, 22831882023, 22821929936, 22811401525, 22800296342, 22788613818, 22776353354,
  22763514876, 22750097719, 22736101184, 22721524541, 22706367025, 22690627838, 22674306148, 22657401188, 22639912053, 22621837802,
  22603177458, 22583930110, 22564094702, 22543670139, 22522655396, 22501049294, 22478850951, 22456059215, 22432672775, 22408690275,
  22384110313, 22358931440, 22333152280, 22306771284, 22279786852, 22252197331, 22224001015, 22195196274, 22165781288, 22135754178,
  22105113005, 22073855968, 22041981107, 22009486090, 21976368836, 21942627121, 21908258517, 21873260761, 21837631252, 21801367611,
  21764467037, 21726926870, 21688744297, 21649916399, 21610440181, 21570312523, 21529530175, 21488089795, 21445987921, 21403220969,
  21359785237, 21315676854, 21270891949, 21225426350, 21179275721, 21132435557, 21084901169, 21036667671, 20987729973, 20938082760,
  20887720481, 20836637328, 20784827285, 20732283950, 20679000595, 20624970140, 20570185113, 20514637615, 20458319272, 20401221183,
  20343333878, 20284647173, 20225150116, 20164830867, 20103676540, 20041673014, 19978804651, 19915053942, 19850400981, 19784821815,
  19718856580, 19652503544, 19585760967, 19518688688, 19451313953, 19383542340, 19315372047, 19246796985, 19177819580, 19108437972,
  19038650280, 18968454605, 18897844638, 18826822831, 18755387224, 18683535834, 18611266660, 18538573157, 18465448694, 18391900315,
  18317935146, 18243532575, 18168685745, 18093411202, 18017702055, 17941560842, 17865009254, 17788011515, 17710560481, 17632658644,
  17554313431, 17475512637, 17396253832, 17316534548, 17236352307, 17155704589, 17074593948, 16993017836, 16910968499, 16828443281,
  16745444770, 16661970277, 16578027723, 16493603725, 16408679297, 16323262377, 16237350082, 16151033104, 16064137140, 15976742474,
  15888846090, 15800444932, 15711535903, 15622115861, 15532181621, 15441729954, 15350751681, 15259249386, 15167219698, 15074659197,
  14981564411, 14887931817, 14793751650, 14699026478, 14603752616, 14507926335, 14411543823, 14314594753, 14217081681, 14119000639,
  14020347566, 13921118350, 13821308811, 13720914702, 13619931702, 13518348491, 13416167539, 13313384301, 13209994155, 13105992395,
  13001374234, 12896222573, 12790605785, 12684342525, 12577442401, 12469885127, 12361665197, 12252792392, 12143245618, 12033019075,
  11922201873, 11810692813, 11698485707, 11585574272, 11471952063, 11357612517, 11242548948, 11126771647, 11010256442, 10892996204,
  10774983608, 10656229200, 10536707291, 10416410081, 10295348268, 10173494905, 10050899175, 9927514207, 9803311736, 9678282744,
  9552417942, 9425707822, 9298163481, 9169753994, 9040469067, 8910298146, 8779230335, 8647276931, 8514403904, 8380599382,
  8245851160, 8110180962, 7973559619, 7835921730, 7697307823, 7557691405, 7417035339, 7275365462, 7132621589, 6988839120,
  6843943633, 6697956302, 6550848307, 6402598793, 6253191819, 6102603077, 5950807054, 5797784814, 5643512682, 5487966115,
  5331121343, 5172946005, 5013436012, 4852535976, 4690214007, 4526436481, 4361167592, 4194369068, 4026001044, 3856019872,
  3684380024, 3511032048, 3335934372, 3159014993, 2980211953, 2799458046, 2616679544, 2431795523, 2244717281, 2055345931,
  1863575522, 1669274483, 1472301251, 1272492956, 1069658990, 863575399, 653968375, 440502557, 222750317, 0]

private def c172_m0 : List Nat :=
[0, 163729806, 326868848, 489417120, 651374616, 812741326, 973517238, 1133702339, 1293296612, 1452300039,
  1610712597, 1768534263, 1925765009, 2082404805, 2238453617, 2393911408, 2548778138, 2703053763, 2856738236, 3009831505,
  3162333515, 3314244206, 3465563513, 3616291368, 3766427697, 3915972421, 4064925456, 4213286712, 4361056094, 4508233501,
  4654818824, 4800811948, 4946212752, 5091021105, 5235236870, 5378859900, 5521890039, 5664327140, 5806171065, 5947421684,
  6088078875, 6228142527, 6367612540, 6506488822, 6644771289, 6782459863, 6919554474, 7056055060, 7191961565, 7327273941,
  7461992146, 7596116144, 7729645907, 7862581412, 7994922643, 8126669590, 8257822248, 8388380619, 8518344709, 8647714531,
  8776490102, 8904671446, 9032258589, 9159251565, 9285650413, 9411455177, 9536665904, 9661282646, 9785305459, 9908734404,
  10031569545, 10153810950, 10275458692, 10396512845, 10516973488, 10636840704, 10756114577, 10874795197, 10992882654, 11110377043,
  11227278461, 11343587008, 11459302786, 11574425899, 11688956454, 11802894561, 11916240332, 12028993879, 12141155316, 12252724759,
  12363702325, 12474088133, 12583882303, 12693084956, 12801696213, 12909716198, 13017145034, 13123982845, 13230229755, 13335885890,
  13440951374, 13545426332, 13649310890, 13752605172, 13855309302, 13957423405, 14058947604, 14159882021, 14260226778, 14359981996,
  14459147795, 14557724293, 14655711607, 14753109853, 14849919145, 14946139594, 15041771311, 15136814404, 15231268978, 15325135141,
  15418413001, 15511102665, 15603204236, 15694717814, 15785643495, 15875981372, 15965731534, 16054894065, 16143469049, 16231456565,
  16318856688, 16405669487, 16491895026, 16577533366, 16662584560, 16747048658, 16830925703, 16914215733, 16996918780, 17079034870,
  17160564023, 17241506251, 17321861562, 17401629956, 17480811427, 17559405964, 17637413546, 17714834147, 17791667730, 17867914251,
  17943573659, 18018645893, 18093130883, 18167028551, 18240338808, 18313061556, 18385196688, 18456744085, 18527703619, 18598075152,
  18667858534, 18737053603, 18805660186, 18873678098, 18941107141, 19007947105, 19074197765, 19139858884, 19204930211, 19269411480,
  19333302410, 19396602705, 19459312053, 19521430126, 19582956579, 19643891049, 19704233156, 19763982500, 19823138663, 19881701207,
  19939669672, 19997043579, 20053822425, 20110005684, 20165592806, 20220583217, 20274976314, 20328771469, 20381968025, 20434565295,
  20486562560, 20537959069, 20588754037, 20638946641, 20688536021, 20737521275, 20785901458, 20833675580, 20880842600, 20927401425,
  20973350905, 21018689828, 21063416914, 21107530809, 21151030077, 21193913188, 21236178506, 21277824266, 21318851835, 21359262563,
  21399057782, 21438238805, 21476807287, 21514765030, 21552113278, 21588853256, 21624986147, 21660513142, 21695435414, 21729754117,
  21763470388, 21796585322, 21829100020, 21861015566, 21892333026, 21923053448, 21953177836, 21982707151, 22011642387, 22039984575,
  22067734620, 22094893382, 22121461811, 22147440813, 22172831303, 22197634317, 22221850676, 22245481156, 22268526542, 22290987658,
  22312865252, 22334160054, 22354872775, 22375004107, 22394554725, 22413525313, 22431916538, 22449729016, 22466963346, 22483620137,
  22499699979, 22515203506, 22530131269, 22544483706, 22558261299, 22571464510, 22584094325, 22596150712, 22607634105, 22618544919,
  22628883548, 22638650366, 22647845727, 22656469963, 22664523386, 22672006254, 22678918837, 22685261384, 22691034124, 22696237263,
  22700870986, 22704935419, 22708430704, 22711356960, 22713714284, 22715502749, 22716722369, 22717373172, 22717455163, 22716968323,
  22715912609, 22714287955, 22712094271, 22709331440, 22705999282, 22702097632, 22697626299, 22692585067, 22686973694, 22680791910,
  22674039930, 22666718365, 22658826767, 22650364749, 22641331805, 22631727403, 22621551069, 22610802211, 22599480204, 22587584947,
  22575115750, 22562071892, 22548452618, 22534257142, 22519484643, 22504134267, 22488205224, 22471696587, 22454607396, 22436936651,
  22418683420, 22399846628, 22380425160, 22360417970, 22339823861, 22318641930, 22296871005, 22274509758, 22251556816, 22228010759,
  22203870121, 22179133509, 22153799358, 22127866052, 22101331924, 22074195252, 22046454391, 22018107506, 21989152706, 21959588038,
  21929411687, 21898621680, 21867215675, 21835191578, 21802547155, 21769279967, 21735387741, 21700867867, 21665717955, 21629935198,
  21593516927, 21556460321, 21518762455, 21480420328, 21441430814, 21401790659, 21361496516, 21320544920, 21278932284, 21236654904,
  21193708909, 21150090427, 21105795285, 21060819151, 21015157521, 20968805711, 20921758839, 20874011822, 20825559351, 20776395885,
  20726515626, 20675912569, 20624580325, 20572512182, 20519701076, 20466139556, 20411819743, 20356733289, 20300871319, 20244224394,
  20186782364, 20128534316, 20069468454, 20009571941, 19948830713, 19887229197, 19824749959, 19761373181, 19697075023, 19632392500,
  19567323908, 19501867515, 19436021581, 19369845945, 19303367853, 19236492883, 19169219233, 19101540815, 19033460053, 18964975088,
  18896084039, 18826785007, 18757071683, 18686946519, 18616407555, 18545452808, 18474080277, 18402283417, 18330055597, 18257403861,
  18184335335, 18110829407, 18036879220, 17962501320, 17887688816, 17812444246, 17736789301, 17660688205, 17584133814, 17507128620,
  17429680050, 17351775899, 17273413737, 17194591096, 17115305498, 17035554423, 16955340425, 16874660956, 16793508262, 16711879687,
  16629777819, 16547199969, 16464154058, 16380626703, 16296598918, 16212078641, 16127062989, 16041642654, 15955643333, 15869145310,
  15782145569, 15694641054, 15606628668, 15518105269, 15429067672, 15339512648, 15249431018, 15158825367, 15067692322, 14976028464,
  14883830321, 14791094370, 14697810846, 14603982317, 14509605098, 14414675460, 14319189591, 14223137164, 14126520735, 14029336336,
  13931579906, 13833247333, 13734334437, 13634836971, 13534750614, 13434064046, 13332779737, 13230893143, 13128399640, 13025294523,
  12921573005, 12817317987, 12712597842, 12607231225, 12501227744, 12394567113, 12287243826, 12179267664, 12070617533, 11961287633,
  11851367074, 11740754657, 11629444194, 11517429402, 11404703836, 11291260933, 11177094007, 11062213349, 10946594787, 10830231192,
  10713115239, 10595257474, 10476632208, 10357231641, 10237066471, 10116109751, 9994410664, 9871922339, 9748616511, 9624484162,
  9499516003, 9373702526, 9247054828, 9119541984, 8991153700, 8861879422, 8731708254, 8600651493, 8468675109, 8335767230,
  8201915651, 8067142096, 7931417396, 7794676150, 7656958886, 7518239111, 7378479688, 7237706454, 7095859224, 6952973398,
  6808974555, 6663883867, 6517672515, 6370319644, 6221809313, 6072117214, 5921217834, 5769092237, 5615716748, 5461066824,
  5305118695, 5147840000, 4989226650, 4829223257, 4667797931, 4504917048, 4340544802, 4174642921, 4007171540, 3838087011,
  3667343806, 3494892473, 3320691441, 3144668705, 2966762308, 2786905044, 2605023185, 2421035807, 2234854208, 2046379501,
  1855505735, 1662101339, 1466024750, 1267113098, 1065175775, 859988827, 651278446, 438709271, 221853674, 0]

private def c172_out : List Nat :=
[0, 163727985, 326865213, 489411679, 651367375, 812732293, 973506421, 1133689745, 1293282248, 1452283912,
  1610694716, 1768514634, 1925743640, 2082381703, 2238428790, 2393884864, 2548749885, 2703023809, 2856706588, 3009798171,
  3162298502, 3314207522, 3465525166, 3616251366, 3766386048, 3915929133, 4064880537, 4213240170, 4361007937, 4508183737,
  4654767461, 4800758995, 4946158216, 5090964995, 5235179194, 5378800667, 5521829257, 5664264817, 5806107209, 5947356303,
  6088011978, 6228074123, 6367542637, 6506417429, 6644698413, 6782385513, 6919478659, 7055977788, 7191882845, 7327193781,
  7461910555, 7596033131, 7729561480, 7862495580, 7994835415, 8126580974, 8257732253, 8388289253, 8518251981, 8647620450,
  8776394677, 8904574685, 9032160501, 9159152159, 9285549698, 9411353161, 9536562596, 9661178054, 9785199593, 9908627272,
  10031461157, 10153701315, 10275347818, 10396400741, 10516860163, 10636726166, 10755998836, 10874678261, 10992764532, 11110257744,
  11227157994, 11343465382, 11459180010, 11574301982, 11688831405, 11802768389, 11916113046, 12028865488, 12141025829, 12252594185,
  12363570673, 12473955412, 12583748521, 12692950122, 12801560337, 12909579288, 13017007099, 13123843894, 13230089798, 13335744935,
  13440809430, 13545283409, 13649166996, 13752460316, 13855163493, 13957276652, 14058799915, 14159733406, 14260077246, 14359831556,
  14458996455, 14557572062, 14655558495, 14752955868, 14849764296, 14945983890, 15041614761, 15136657017, 15231110763, 15324976106,
  15418253156, 15510942019, 15603042798, 15694555592, 15785480498, 15875817609, 15965567013, 16054728796, 16143303040, 16231289825,
  16318689226, 16405501311, 16491726146, 16577363790, 16662414297, 16746877717, 16830754093, 16914043462, 16996745857, 17078861304,
  17160389822, 17241331425, 17321686119, 17401453904, 17480634775, 17559228721, 17637235721, 17714655748, 17791488766, 17867734731,
  17943393591, 18018465286, 18092949745, 18166846890, 18240156633, 18312878876, 18385013511, 18456560420, 18527519474, 18597890535,
  18667673454, 18736868069, 18805474206, 18873491681, 18940920295, 19007759838, 19074010085, 19139670800, 19204741731, 19269222612,
  19333113163, 19396413087, 19459122073, 19521239792, 19582765899, 19643700032, 19704041810, 19763790833, 19822946683, 19881508922,
  19939477091, 19996850709, 20053629275, 20109812262, 20165399120, 20220389275, 20274782124, 20328577039, 20381773363, 20434370409,
  20486367458, 20537763760, 20588558528, 20638750941, 20688340137, 20737325215, 20785705230, 20833479191, 20880646058, 20927204738,
  20973154081, 21018492875, 21063219840, 21107333622, 21150832784, 21193715797, 21235981025, 21277626703, 21318654198, 21359064859,
  21398860019, 21438040991, 21476609429, 21514567135, 21551915353, 21588655309, 21624788186, 21660315174, 21695237445, 21729556155,
  21763272441, 21796387396, 21828902122, 21860817703, 21892135205, 21922855676, 21952980121, 21982509499, 22011444805, 22039787070,
  22067537198, 22094696050, 22121264576, 22147243682, 22172634282, 22197437413, 22221653895, 22245284505, 22268330027, 22290791285,
  22312669028, 22333963985, 22354676867, 22374808367, 22394359159, 22413329927, 22431721338, 22449534008, 22466768536, 22483425531,
  22499505584, 22515009327, 22529937312, 22544289977, 22558067804, 22571271255, 22583901316, 22595957955, 22607441606, 22618352683,
  22628691581, 22638458673, 22647654313, 22656278834, 22664332548, 22671815712, 22678728597, 22685071452, 22690844505, 22696047962,
  22700682008, 22704746770, 22708242390, 22711168986, 22713526654, 22715315469, 22716535444, 22717186607, 22717268963, 22716782493,
  22715727155, 22714102882, 22711909583, 22709147143, 22705815381, 22701914131, 22697443203, 22692402381, 22686791422, 22680610057,
  22673858501, 22666537364, 22658646200, 22650184620, 22641152119, 22631548165, 22621372284, 22610623882, 22599302336, 22587407545,
  22574938818, 22561895434, 22548276639, 22534081647, 22519309636, 22503959752, 22488031205, 22471523069, 22454434383, 22436764147,
  22418511430, 22399675156, 22380254210, 22360247546, 22339653968, 22318472571, 22296702185, 22274341481, 22251389085, 22227843579,
  22203703496, 22178967443, 22153633855, 22127701116, 22101167558, 22074031460, 22046291177, 22017944874, 21988990659, 21959426580,
  21929250823, 21898461413, 21867056009, 21835032517, 21802388702, 21769122126, 21735230516, 21700711261, 21665561972, 21629779841,
  21593362200, 21556306228, 21518608999, 21480267512, 21441278642, 21401639134, 21361345641, 21320394699, 21278782721, 21236506002,
  21193560671, 21149942856, 21105648385, 21060672925, 21015011973, 20968660843, 20921614655, 20873868325, 20825416545, 20776253772,
  20726374210, 20675771853, 20624440312, 20572372875, 20519562478, 20466001670, 20411682572, 20356596836, 20300735587, 20244089386,
  20186648084, 20128400767, 20069335638, 20009439861, 19948699373, 19887098599, 19824620106, 19761244076, 19696946669, 19632264897,
  19567197055, 19501741412, 19435896228, 19369721342, 19303244000, 19236369781, 19169096882, 19101419214, 19033339202, 18964854987,
  18895964689, 18826666407, 18756953834, 18686829421, 18616291207, 18545337211, 18473965431, 18402169321, 18329942252, 18257291266,
  18184223490, 18110718313, 18036768876, 17962391726, 17887579972, 17812336153, 17736681959, 17660581614, 17584027973, 17507023529,
  17429575709, 17351672308, 17273310897, 17194489006, 17115204158, 17035453833, 16955240586, 16874561868, 16793409925, 16711782101,
  16629680983, 16547103884, 16464058723, 16380532119, 16296505084, 16211985558, 16126970656, 16041551072, 15955552502, 15869055229,
  15782056239, 15694552475, 15606540840, 15518018192, 15428981346, 15339427072, 15249346193, 15158741292, 15067608998, 14975945890,
  14883748498, 14791013298, 14697730525, 14603902747, 14509526279, 14414597392, 14319112273, 14223060597, 14126444919, 14029261270,
  13931505591, 13833173769, 13734261624, 13634764908, 13534679301, 13433993484, 13332709925, 13230824081, 13128331328, 13025226961,
  12921506193, 12817251926, 12712532531, 12607166665, 12501163934, 12394504054, 12287181518, 12179206107, 12070556727, 11961227578,
  11851307770, 11740696103, 11629386391, 11517372349, 11404647533, 11291205380, 11177039205, 11062159297, 10946541486, 10830178642,
  10713063440, 10595206426, 10476581910, 10357182093, 10237017674, 10116061705, 9994363368, 9871875794, 9748570716, 9624439118,
  9499471710, 9373658983, 9247012035, 9119499942, 8991112409, 8861838881, 8731668464, 8600612454, 8468636821, 8335729693,
  8201878865, 8067106061, 7931382112, 7794641617, 7656925104, 7518206079, 7378447407, 7237674923, 7095828444, 6952943369,
  6808945276, 6663855339, 6517644737, 6370292617, 6221783037, 6072091689, 5921193059, 5769068213, 5615693475, 5461044302,
  5305096923, 5147818979, 4989206380, 4829203738, 4667779163, 4504899031, 4340527536, 4174626406, 4007155776, 3838071998,
  3667329544, 3494878962, 3320678680, 3144656694, 2966751048, 2786894534, 2605013426, 2421026798, 2234845949, 2046371993,
  1855498978, 1662095332, 1466019494, 1267108593, 1065172021, 859985824, 651276193, 438707769, 221852923, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 549 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 419 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97391388 98146360 1000000 tailC_130_1024 419 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 275324867547 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    275324867547 * 754972 ^ 80 ≤ 48 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 48 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 549, (runPrimalTours 549 130 1024 80 (gsInitList180 549)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 549) (b := 130) (epsP := 1024) (s_sub_b := 419) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97391388) (bp := 98146360) (p := 754972) (q := 1000000)
    (D := 1000000000) (A := 275324867547) (B := 48) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 549 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 380) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 549 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 379) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 549 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 378) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 549 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 377) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 549 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 377) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 549 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 549 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 549 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 549 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 549 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 549 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 549 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 549 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 163727969 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 549 W14_D_FIN W14_EPS_172 (runCone 549 w14OuterCone c172_out) = 163727969 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 163727969 D24 (1315623 * 1315623) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 549 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 549 549 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 549 549 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 549, (gsSchedUQ24_180 549 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 549 w14OuterStages = (runPrimalTours 549 172 W14_EPS_172 23 (runPrimalTours 549 171 W14_EPS_172 2 (runPrimalTours 549 170 W14_EPS_172 3 (runPrimalTours 549 169 W14_EPS_172 4 (runPrimalTours 549 130 W14_EPS_PRE 80 (gsInitList180 549)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 549 w14OuterStages = (runPrimalTours 549 172 44000 23 (runPrimalTours 549 171 44000 2 (runPrimalTours 549 170 44000 3 (runPrimalTours 549 169 44000 4 (runPrimalTours 549 130 1024 80 (gsInitList180 549)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 549, (runPrimalTours 549 169 44000 4 (runPrimalTours 549 130 1024 80 (gsInitList180 549))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 549, (runPrimalTours 549 170 44000 3 (runPrimalTours 549 169 44000 4 (runPrimalTours 549 130 1024 80 (gsInitList180 549)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 549, (runPrimalTours 549 171 44000 2 (runPrimalTours 549 170 44000 3 (runPrimalTours 549 169 44000 4 (runPrimalTours 549 130 1024 80 (gsInitList180 549))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 549 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 549) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 549) (le_refl 549)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 549) (le_refl 549)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 163727969 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 549 W14_D_FIN W14_EPS_172
            (runCone 549 w14OuterCone (gsSchedUQ24_180 549 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 549 W14_D_FIN W14_EPS_172 (runCone 549 w14OuterCone c172_out) := hmono_n
      _ = 163727969 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((163727969 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1315623 * 1315623 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
