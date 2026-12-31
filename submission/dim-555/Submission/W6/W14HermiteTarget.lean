import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 555` Hermite Multiplier (`gamma = 1386158 / 10000 = 138.615800`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x1 -> 170x6 -> 171x3 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `165480132` (`gamma_exact = 138.613882 <= 138.615800`).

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
def W14_GAMMA_NUM : Nat := 1386158
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1399341952, 2793632128, 4182870528, 5567057152, 6946192000, 8320275072, 9689306368, 11053285888, 12412213632,
  13766089600, 15114913792, 16458686208, 17797406848, 19131075712, 20459692800, 21783258112, 23101771648, 24415233408, 25723643392,
  27027001600, 28325308032, 29618562688, 30906765568, 32189916672, 33468016000, 34741063552, 36009059328, 37272003328, 38529895552,
  39782736000, 41030524672, 42273261568, 43510946688, 44743580032, 45971161600, 47193691392, 48411169408, 49623595648, 50830970112,
  52033292800, 53230563712, 54422782848, 55609950208, 56792065792, 57969129600, 59141141632, 60308101888, 61470010368, 62626867072,
  63778672000, 64925425152, 66067126528, 67203776128, 68335373952, 69461920000, 70583414272, 71699856768, 72811247488, 73917586432,
  75018873600, 76115108992, 77206292608, 78292424448, 79373504512, 80449532800, 81520509312, 82586434048, 83647307008, 84703128192,
  85753897600, 86799615232, 87840281088, 88875895168, 89906457472, 90931968000, 91952426752, 92967833728, 93978188928, 94983492352,
  95983744000, 96978943872, 97969091968, 98954188288, 99934232832, 100909225600, 101879166592, 102844055808, 103803893248, 104758678912,
  105708412800, 106653094912, 107592725248, 108527303808, 109456830592, 110381305600, 111300728832, 112215100288, 113124419968, 114028687872,
  114927904000, 115822068352, 116711180928, 117595241728, 118474250752, 119348208000, 120217113472, 121080967168, 121939769088, 122793519232,
  123642217600, 124485864192, 125324459008, 126158002048, 126986493312, 127809932800, 128628320512, 129441656448, 130249940608, 131053172992,
  131851353600, 132644482432, 133432559488, 134215584768, 134993558272, 135766480000, 136534349952, 137297168128, 138054934528, 138807649152,
  139555312000, 140297923072, 141035482368, 141767989888, 142495445632, 143217849600, 143935201792, 144647502208, 145354750848, 146056947712,
  146754092800, 147446186112, 148133227648, 148815217408, 149492155392, 150164041600, 150830876032, 151492658688, 152149389568, 152801068672,
  153447696000, 154089271552, 154725795328, 155357267328, 155983687552, 156605056000, 157221372672, 157832637568, 158438850688, 159040012032,
  159636121600, 160227179392, 160813185408, 161394139648, 161970042112, 162540892800, 163106691712, 163667438848, 164223134208, 164773777792,
  165319369600, 165859909632, 166395397888, 166925834368, 167451219072, 167971552000, 168486833152, 168997062528, 169502240128, 170002365952,
  170497440000, 170987462272, 171472432768, 171952351488, 172427218432, 172897033600, 173361796992, 173821508608, 174276168448, 174725776512,
  175170332800, 175609837312, 176044290048, 176473691008, 176898040192, 177317337600, 177731583232, 178140777088, 178544919168, 178944009472,
  179338048000, 179727034752, 180110969728, 180489852928, 180863684352, 181232464000, 181596191872, 181954867968, 182308492288, 182657064832,
  183000585600, 183339054592, 183672471808, 184000837248, 184324150912, 184642412800, 184955622912, 185263781248, 185566887808, 185864942592,
  186157945600, 186445896832, 186728796288, 187006643968, 187279439872, 187547184000, 187809876352, 188067516928, 188320105728, 188567642752,
  188810128000, 189047561472, 189279943168, 189507273088, 189729551232, 189946777600, 190158952192, 190366075008, 190568146048, 190765165312,
  190957132800, 191144048512, 191325912448, 191502724608, 191674484992, 191841193600, 192002850432, 192159455488, 192311008768, 192457510272,
  192598960000, 192735357952, 192866704128, 192992998528, 193114241152, 193230432000, 193341571072, 193447658368, 193548693888, 193644677632,
  193735609600, 193821489792, 193902318208, 193978094848, 194048819712, 194114492800, 194175114112, 194230683648, 194281201408, 194326667392,
  194367081600, 194402444032, 194432754688, 194458013568, 194478220672, 194493376000, 194503479552, 194508531328, 194508531328, 194503479552,
  194493376000, 194478220672, 194458013568, 194432754688, 194402444032, 194367081600, 194326667392, 194281201408, 194230683648, 194175114112,
  194114492800, 194048819712, 193978094848, 193902318208, 193821489792, 193735609600, 193644677632, 193548693888, 193447658368, 193341571072,
  193230432000, 193114241152, 192992998528, 192866704128, 192735357952, 192598960000, 192457510272, 192311008768, 192159455488, 192002850432,
  191841193600, 191674484992, 191502724608, 191325912448, 191144048512, 190957132800, 190765165312, 190568146048, 190366075008, 190158952192,
  189946777600, 189729551232, 189507273088, 189279943168, 189047561472, 188810128000, 188567642752, 188320105728, 188067516928, 187809876352,
  187547184000, 187279439872, 187006643968, 186728796288, 186445896832, 186157945600, 185864942592, 185566887808, 185263781248, 184955622912,
  184642412800, 184324150912, 184000837248, 183672471808, 183339054592, 183000585600, 182657064832, 182308492288, 181954867968, 181596191872,
  181232464000, 180863684352, 180489852928, 180110969728, 179727034752, 179338048000, 178944009472, 178544919168, 178140777088, 177731583232,
  177317337600, 176898040192, 176473691008, 176044290048, 175609837312, 175170332800, 174725776512, 174276168448, 173821508608, 173361796992,
  172897033600, 172427218432, 171952351488, 171472432768, 170987462272, 170497440000, 170002365952, 169502240128, 168997062528, 168486833152,
  167971552000, 167451219072, 166925834368, 166395397888, 165859909632, 165319369600, 164773777792, 164223134208, 163667438848, 163106691712,
  162540892800, 161970042112, 161394139648, 160813185408, 160227179392, 159636121600, 159040012032, 158438850688, 157832637568, 157221372672,
  156605056000, 155983687552, 155357267328, 154725795328, 154089271552, 153447696000, 152801068672, 152149389568, 151492658688, 150830876032,
  150164041600, 149492155392, 148815217408, 148133227648, 147446186112, 146754092800, 146056947712, 145354750848, 144647502208, 143935201792,
  143217849600, 142495445632, 141767989888, 141035482368, 140297923072, 139555312000, 138807649152, 138054934528, 137297168128, 136534349952,
  135766480000, 134993558272, 134215584768, 133432559488, 132644482432, 131851353600, 131053172992, 130249940608, 129441656448, 128628320512,
  127809932800, 126986493312, 126158002048, 125324459008, 124485864192, 123642217600, 122793519232, 121939769088, 121080967168, 120217113472,
  119348208000, 118474250752, 117595241728, 116711180928, 115822068352, 114927904000, 114028687872, 113124419968, 112215100288, 111300728832,
  110381305600, 109456830592, 108527303808, 107592725248, 106653094912, 105708412800, 104758678912, 103803893248, 102844055808, 101879166592,
  100909225600, 99934232832, 98954188288, 97969091968, 96978943872, 95983744000, 94983492352, 93978188928, 92967833728, 91952426752,
  90931968000, 89906457472, 88875895168, 87840281088, 86799615232, 85753897600, 84703128192, 83647307008, 82586434048, 81520509312,
  80449532800, 79373504512, 78292424448, 77206292608, 76115108992, 75018873600, 73917586432, 72811247488, 71699856768, 70583414272,
  69461920000, 68335373952, 67203776128, 66067126528, 64925425152, 63778672000, 62626867072, 61470010368, 60308101888, 59141141632,
  57969129600, 56792065792, 55609950208, 54422782848, 53230563712, 52033292800, 50830970112, 49623595648, 48411169408, 47193691392,
  45971161600, 44743580032, 43510946688, 42273261568, 41030524672, 39782736000, 38529895552, 37272003328, 36009059328, 34741063552,
  33468016000, 32189916672, 30906765568, 29618562688, 28325308032, 27027001600, 25723643392, 24415233408, 23101771648, 21783258112,
  20459692800, 19131075712, 17797406848, 16458686208, 15114913792, 13766089600, 12412213632, 11053285888, 9689306368, 8320275072,
  6946192000, 5567057152, 4182870528, 2793632128, 1399341952, 0]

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
[0, 200329108, 399938760, 598828965, 796999730, 994451063, 1191182972, 1387195466, 1582488552, 1777062238,
  1970916533, 2164051444, 2356466980, 2548163148, 2739139956, 2929397412, 3118935523, 3307754296, 3495853738, 3683233856,
  3869894655, 4055836142, 4241058322, 4425561200, 4609344780, 4792409067, 4974754063, 5156379770, 5337286191, 5517473326,
  5696941175, 5875689737, 6053719010, 6231028991, 6407619675, 6583491057, 6758643130, 6933075884, 7106789310, 7279783396,
  7452058127, 7623613489, 7794449466, 7964566039, 8133963191, 8302640901, 8470599150, 8637837917, 8804357180, 8970156917,
  9135237106, 9299597725, 9463238751, 9626160162, 9788361935, 9949844048, 10110606480, 10270649208, 10429972212, 10588575471,
  10746458965, 10903622675, 11060066582, 11215790668, 11370794917, 11525079312, 11678643839, 11831488483, 11983613231, 12135018072,
  12285702994, 12435667989, 12584913047, 12733438162, 12881243329, 13028328543, 13174693800, 13320339099, 13465264440, 13609469824,
  13752955253, 13895720732, 14037766266, 14179091862, 14319697529, 14459583277, 14598749118, 14737195065, 14874921132, 15011927336,
  15148213694, 15283780226, 15418626951, 15552753892, 15686161072, 15818848516, 15950816249, 16082064299, 16212592694, 16342401463,
  16471490637, 16599860247, 16727510326, 16854440908, 16980652027, 17106143718, 17230916017, 17354968962, 17478302589, 17600916937,
  17722812045, 17843987951, 17964444695, 18084182316, 18203200855, 18321500351, 18439080844, 18555942374, 18672084981, 18787508703,
  18902213580, 19016199651, 19129466953, 19242015523, 19353845397, 19464956611, 19575349198, 19685023192, 19793978624, 19902215524,
  20009733921, 20116533841, 20222615308, 20327978345, 20432622972, 20536549207, 20639757065, 20742246558, 20844017695, 20945070482,
  21045404922, 21145021014, 21243918753, 21342098129, 21439559130, 21536301738, 21632325930, 21727631678, 21822218950, 21916087706,
  22009237902, 22101669486, 22193382401, 22284376582, 22374651957, 22464208446, 22553045960, 22641164403, 22728563668, 22815243640,
  22901204192, 22986445186, 23070966474, 23154767895, 23237849274, 23320210422, 23401851135, 23482771193, 23562970358, 23642448409,
  23721205144, 23799240379, 23876553945, 23953145690, 24029015477, 24104163191, 24178588725, 24252291990, 24325272908, 24397531418,
  24469067471, 24539881033, 24609972080, 24679340603, 24747986604, 24815910097, 24883111106, 24949589668, 25015345829, 25080379646,
  25144691185, 25208280523, 25271147744, 25333292942, 25394716219, 25455417685, 25515397457, 25574655661, 25633192428, 25691007896,
  25748102210, 25804475520, 25860127983, 25915059759, 25969271014, 26022761918, 26075532645, 26127583373, 26178914284, 26229525568,
  26279417426, 26328590062, 26377043680, 26424778487, 26471794687, 26518092488, 26563672095, 26608533713, 26652677552, 26696103820,
  26738812723, 26780804464, 26822079245, 26862637263, 26902478712, 26941603784, 26980012666, 27017705542, 27054682589, 27090943981,
  27126489885, 27161320464, 27195435875, 27228836267, 27261521786, 27293492571, 27324748753, 27355290455, 27385117790, 27414230863,
  27442629768, 27470314591, 27497285406, 27523542275, 27549085251, 27573914373, 27598029669, 27621431153, 27644118826, 27666092676,
  27687352677, 27707898787, 27727730947, 27746849084, 27765253106, 27782942904, 27799918351, 27816179301, 27831725588, 27846557027,
  27860673410, 27874074508, 27886760069, 27898729818, 27909983455, 27920520654, 27930341063, 27939444303, 27947829965, 27955497612,
  27962446775, 27968676955, 27974187617, 27978978192, 27983048074, 27986396618, 27989023140, 27990926912, 27992107164, 27992563078,
  27992293789, 27991298381, 27989575882, 27987125263, 27983945436, 27980035247, 27975393473, 27970018818, 27963909908, 27957065284,
  27949483394, 27941162588, 27932101104, 27922297060, 27911748440, 27900453075, 27888408620, 27875612520, 27862066898, 27847773922,
  27832735641, 27816953940, 27800430752, 27783167973, 27765168182, 27746432598, 27726963046, 27706761317, 27685829162, 27664168296,
  27641780396, 27618667102, 27594830017, 27570270661, 27544990562, 27518991210, 27492274057, 27464840518, 27436691970, 27407829704,
  27378255020, 27347969181, 27316973412, 27285268898, 27252856736, 27219738034, 27185913861, 27151385247, 27116153182, 27080218617,
  27043582463, 27006245589, 26968208773, 26929472804, 26890038430, 26849906360, 26809077258, 26767551749, 26725331090, 26682417054,
  26638810005, 26594510380, 26549518454, 26503834460, 26457458703, 26410391324, 26362632418, 26314182765, 26265042361, 26215211154,
  26164689044, 26113475883, 26061571473, 26008975567, 25955687997, 25901708413, 25847036412, 25791671537, 25735613416, 25678861483,
  25621415117, 25563273782, 25504436741, 25444903640, 25384673767, 25323746199, 25262119951, 25199793973, 25136767151, 25073038464,
  25008606663, 24943470427, 24877628366, 24811079017, 24743821014, 24675852741, 24607172502, 24537778521, 24467669204, 24396842743,
  24325296843, 24253029536, 24180038668, 24106321815, 24031876771, 23956700883, 23880791792, 23804146585, 23726762534, 23648636710,
  23569766047, 23490147381, 23409777384, 23328652559, 23246769290, 23164123807, 23080712180, 22996530327, 22911573950, 22825838751,
  22739320042, 22652012924, 22563912278, 22475012750, 22385308733, 22294794358, 22203463465, 22111309592, 22018325948, 21924505475,
  21829840617, 21734323399, 21637945394, 21540697673, 21442570755, 21343554552, 21243638296, 21142810489, 21041058713, 20938369561,
  20834728484, 20730119584, 20624525375, 20517926416, 20410300863, 20301623805, 20191865546, 20081631638, 19970930004, 19859747265,
  19748064437, 19635889461, 19523219456, 19410145118, 19296492146, 19182340827, 19067688148, 18952531057, 18836866459, 18720691215,
  18604002143, 18486796018, 18369063664, 18250807669, 18132024665, 18012711234, 17892863909, 17772479171, 17651547257, 17530070740,
  17408045939, 17285469128, 17162336499, 17038637729, 16914375379, 16789545483, 16664143987, 16538166782, 16411609693, 16284468476,
  16156738816, 16028409398, 15899482695, 15769954169, 15639819201, 15509073091, 15377711058, 15245816008, 15113456319, 14980450653,
  14846808622, 14712509947, 14577549128, 14441935951, 14305649329, 14168683469, 14031127487, 13892880191, 13753935400, 13614286838,
  13473928067, 13332852532, 13191053556, 13048541436, 12905292009, 12761298154, 12616552555, 12471065767, 12324812109, 12177783792,
  12029991524, 11881408367, 11732083514, 11581970106, 11431039887, 11279283852, 11126692723, 10973257004, 10818987805, 10663854215,
  10507845952, 10350952476, 10193162906, 10034488554, 9874895406, 9714371605, 9552904963, 9390517222, 9227179232, 9062825610,
  8897496904, 8731166642, 8563797709, 8395415964, 8225961247, 8055468982, 7883864774, 7711169824, 7537355340, 7362400499,
  7186289391, 7008997743, 6830500078, 6650777499, 6469806371, 6287562194, 6104021244, 5919151210, 5732948056, 5545356451,
  5356344566, 5165878843, 4973923548, 4780440486, 4585389877, 4388728167, 4190409929, 3990385825, 3788614409, 3585023817,
  3379552251, 3172132682, 2962691589, 2751148281, 2537414334, 2321391186, 2102973277, 1882029512, 1658418926, 1431979417,
  1202521399, 969822351, 733610613, 493554407, 249233266, 0]

private def eVec130 : List Nat :=
[0, 8113097, 16202849, 24269049, 32311492, 40329974, 48324293, 56294248, 64239638, 72160267,
  80055937, 87926452, 95771619, 103591245, 111385139, 119153110, 126894971, 134610534, 142299614, 149962027,
  157597588, 165206118, 172787436, 180341363, 187867721, 195366337, 202837033, 210279639, 217693981, 225079890,
  232437196, 239765733, 247065335, 254335835, 261577072, 268788884, 275971109, 283123590, 290246167, 297338686,
  304400991, 311432928, 318434345, 325405093, 332345021, 339253982, 346131830, 352978420, 359793608, 366577253,
  373329214, 380049352, 386737530, 393393612, 400017463, 406608951, 413167944, 419694312, 426187927, 432648661,
  439076390, 445470989, 451832336, 458160310, 464454793, 470715665, 476942812, 483136117, 489295469, 495420755,
  501511865, 507568691, 513591125, 519579063, 525532399, 531451032, 537334860, 543183784, 548997707, 554776531,
  560520162, 566228506, 571901473, 577538970, 583140911, 588707206, 594237771, 599732521, 605191374, 610614247,
  616001062, 621351740, 626666204, 631944378, 637186189, 642391565, 647560435, 652692728, 657788377, 662847316,
  667869479, 672854803, 677803226, 682714686, 687589124, 692426482, 697226705, 701989736, 706715522, 711404011,
  716055152, 720668895, 725245192, 729783997, 734285264, 738748948, 743175008, 747563402, 751914090, 756227034,
  760502195, 764739539, 768939030, 773100636, 777224324, 781310063, 785357824, 789367578, 793339300, 797272963,
  801168543, 805026017, 808845363, 812626560, 816369589, 820074432, 823741072, 827369493, 830959681, 834511622,
  838025304, 841500717, 844937850, 848336694, 851697244, 855019491, 858303431, 861549060, 864756375, 867925374,
  871056056, 874148422, 877202474, 880218214, 883195645, 886134773, 889035602, 891898141, 894722397, 897508379,
  900256097, 902965561, 905636785, 908269780, 910864562, 913421144, 915939543, 918419777, 920861862, 923265819,
  925631670, 927959438, 930249150, 932500832, 934714515, 936890228, 939028006, 941127883, 943189895, 945214081,
  947200479, 949149132, 951060083, 952933375, 954769055, 956567171, 958327771, 960050907, 961736630, 963384993,
  964996052, 966569863, 968106483, 969605970, 971068386, 972493791, 973882249, 975233822, 976548576, 977826578,
  979067894, 980272594, 981440747, 982572424, 983667696, 984726637, 985749320, 986735820, 987686214, 988600578,
  989478990, 990321529, 991128275, 991899307, 992634709, 993334561, 993998948, 994627952, 995221660, 995780156,
  996303528, 996791861, 997245245, 997663767, 998047516, 998396584, 998711060, 998991036, 999236604, 999447856,
  999624886, 999767787, 999876654, 999951581, 999992664, 1000000000, 999973684, 999913815, 999820488, 999693803,
  999533858, 999340752, 999114584, 998855454, 998563463, 998238711, 997881299, 997491329, 997068903, 996614122,
  996127089, 995607908, 995056681, 994473512, 993858505, 993211763, 992533392, 991823496, 991082179, 990309548,
  989505707, 988670762, 987804819, 986907984, 985980364, 985022064, 984033192, 983013855, 981964158, 980884210,
  979774118, 978633990, 977463932, 976264052, 975034460, 973775261, 972486565, 971168479, 969821112, 968444571,
  967038966, 965604405, 964140995, 962648847, 961128067, 959578765, 958001049, 956395028, 954760810, 953098505,
  951408220, 949690065, 947944147, 946170576, 944369459, 942540906, 940685026, 938801925, 936891814, 934954901,
  932991391, 931001490, 928985400, 926943323, 924875458, 922782005, 920663159, 918519116, 916350071, 914156214,
  911937738, 909694832, 907427682, 905136477, 902821401, 900482638, 898120369, 895734776, 893326038, 890894333,
  888439838, 885962728, 883463178, 880941358, 878397442, 875831599, 873243997, 870634804, 868004187, 865352309,
  862679335, 859985426, 857270744, 854535449, 851779698, 849003650, 846207461, 843391285, 840555277, 837699588,
  834824370, 831929774, 829015949, 826083041, 823131199, 820160568, 817171292, 814163515, 811137379, 808093025,
  805030594, 801950224, 798852054, 795736220, 792602859, 789452105, 786284091, 783098952, 779896817, 776677819,
  773442087, 770189749, 766920934, 763635768, 760334377, 757016885, 753683417, 750334095, 746969042, 743588378,
  740192223, 736780697, 733353918, 729912003, 726455069, 722983231, 719496604, 715995301, 712479436, 708949120,
  705404465, 701845581, 698272577, 694685562, 691084644, 687469930, 683841526, 680199536, 676544067, 672875220,
  669193100, 665497809, 661789447, 658068115, 654333913, 650586940, 646827295, 643055074, 639270374, 635473292,
  631663923, 627842361, 624008700, 620163033, 616305452, 612436049, 608554916, 604662141, 600757816, 596842028,
  592914865, 588976416, 585026768, 581066005, 577094214, 573111480, 569117887, 565113518, 561098456, 557072783,
  553036582, 548989933, 544932916, 540865611, 536788098, 532700454, 528602759, 524505064, 520407369, 516309674,
  512211979, 508114284, 504016589, 499918894, 495821199, 491723504, 487625809, 483528114, 479430419, 475332724,
  471235029, 467137334, 463039639, 458941944, 454844249, 450746554, 446648859, 442551164, 438453469, 434355774,
  430258079, 426160384, 422062688, 417964992, 413867296, 409769600, 405671904, 401574208, 397476512, 393378816,
  389281120, 385183424, 381085728, 376988032, 372890336, 368792640, 364694944, 360597248, 356499552, 352401856,
  348304160, 344206464, 340108768, 336011072, 331913376, 327815680, 323717984, 319620288, 315522592, 311424896,
  307327200, 303229504, 299131808, 295034112, 290936416, 286838720, 282741024, 278643328, 274545632, 270447936,
  266350240, 262252544, 258154848, 254057152, 249959456, 245861760, 241764064, 237666368, 233568672, 229470976,
  225373280, 221275584, 217177888, 213080192, 208982496, 204884800, 200787104, 196689408, 192591712, 188494016,
  184396320, 180298624, 176200928, 172103232, 168005536, 163907840, 159810144, 155712448, 151614752, 147517056,
  143419360, 139321664, 135223968, 131126272, 127028576, 122930880, 118833184, 114735488, 110637792, 106540096,
  102442400, 98344704, 94247008, 90149312, 86051616, 81953920, 77856224, 73758528, 69660832, 65563136,
  61465440, 57367744, 53270048, 49172352, 45074656, 40976960, 36879264, 32781568, 28683872, 24586176,
  20488480, 16390784, 12293088, 8195392, 4097696, 0]

private def u130 : List Nat :=
[0, 200329109, 399938761, 598828966, 796999731, 994451064, 1191182973, 1387195467, 1582488553, 1777062239,
  1970916534, 2164051445, 2356466981, 2548163149, 2739139957, 2929397413, 3118935524, 3307754297, 3495853739, 3683233857,
  3869894656, 4055836143, 4241058323, 4425561201, 4609344781, 4792409068, 4974754064, 5156379771, 5337286192, 5517473327,
  5696941176, 5875689738, 6053719011, 6231028992, 6407619676, 6583491058, 6758643131, 6933075885, 7106789311, 7279783397,
  7452058128, 7623613490, 7794449467, 7964566040, 8133963192, 8302640902, 8470599151, 8637837918, 8804357181, 8970156918,
  9135237107, 9299597726, 9463238752, 9626160163, 9788361936, 9949844049, 10110606481, 10270649209, 10429972213, 10588575472,
  10746458966, 10903622676, 11060066583, 11215790669, 11370794918, 11525079313, 11678643840, 11831488484, 11983613232, 12135018073,
  12285702995, 12435667990, 12584913048, 12733438163, 12881243330, 13028328544, 13174693801, 13320339100, 13465264441, 13609469825,
  13752955254, 13895720733, 14037766267, 14179091863, 14319697530, 14459583278, 14598749119, 14737195066, 14874921133, 15011927337,
  15148213695, 15283780227, 15418626952, 15552753893, 15686161073, 15818848517, 15950816250, 16082064300, 16212592695, 16342401464,
  16471490638, 16599860248, 16727510327, 16854440909, 16980652028, 17106143719, 17230916018, 17354968963, 17478302590, 17600916938,
  17722812046, 17843987952, 17964444696, 18084182317, 18203200856, 18321500352, 18439080845, 18555942375, 18672084982, 18787508704,
  18902213581, 19016199652, 19129466954, 19242015524, 19353845398, 19464956612, 19575349199, 19685023193, 19793978625, 19902215525,
  20009733922, 20116533842, 20222615309, 20327978346, 20432622973, 20536549208, 20639757066, 20742246559, 20844017696, 20945070483,
  21045404923, 21145021015, 21243918754, 21342098130, 21439559131, 21536301739, 21632325931, 21727631679, 21822218951, 21916087707,
  22009237903, 22101669487, 22193382402, 22284376583, 22374651958, 22464208447, 22553045961, 22641164404, 22728563669, 22815243641,
  22901204193, 22986445187, 23070966475, 23154767896, 23237849275, 23320210423, 23401851136, 23482771194, 23562970359, 23642448410,
  23721205145, 23799240380, 23876553946, 23953145691, 24029015478, 24104163192, 24178588726, 24252291991, 24325272909, 24397531419,
  24469067472, 24539881034, 24609972081, 24679340604, 24747986605, 24815910098, 24883111107, 24949589669, 25015345830, 25080379647,
  25144691186, 25208280524, 25271147745, 25333292943, 25394716220, 25455417686, 25515397458, 25574655662, 25633192429, 25691007897,
  25748102211, 25804475521, 25860127984, 25915059760, 25969271015, 26022761919, 26075532646, 26127583374, 26178914285, 26229525569,
  26279417427, 26328590063, 26377043681, 26424778488, 26471794688, 26518092489, 26563672096, 26608533714, 26652677553, 26696103821,
  26738812724, 26780804465, 26822079246, 26862637264, 26902478713, 26941603785, 26980012667, 27017705543, 27054682590, 27090943982,
  27126489886, 27161320465, 27195435876, 27228836268, 27261521787, 27293492572, 27324748754, 27355290456, 27385117791, 27414230864,
  27442629769, 27470314592, 27497285407, 27523542276, 27549085252, 27573914374, 27598029670, 27621431154, 27644118827, 27666092677,
  27687352678, 27707898788, 27727730948, 27746849085, 27765253107, 27782942905, 27799918352, 27816179302, 27831725589, 27846557028,
  27860673411, 27874074509, 27886760070, 27898729819, 27909983456, 27920520655, 27930341064, 27939444304, 27947829966, 27955497613,
  27962446776, 27968676956, 27974187618, 27978978193, 27983048075, 27986396619, 27989023141, 27990926913, 27992107165, 27992563079,
  27992293790, 27991298382, 27989575883, 27987125264, 27983945437, 27980035248, 27975393474, 27970018819, 27963909909, 27957065285,
  27949483395, 27941162589, 27932101105, 27922297061, 27911748441, 27900453076, 27888408621, 27875612521, 27862066899, 27847773923,
  27832735642, 27816953941, 27800430753, 27783167974, 27765168183, 27746432599, 27726963047, 27706761318, 27685829163, 27664168297,
  27641780397, 27618667103, 27594830018, 27570270662, 27544990563, 27518991211, 27492274058, 27464840519, 27436691971, 27407829705,
  27378255021, 27347969182, 27316973413, 27285268899, 27252856737, 27219738035, 27185913862, 27151385248, 27116153183, 27080218618,
  27043582464, 27006245590, 26968208774, 26929472805, 26890038431, 26849906361, 26809077259, 26767551750, 26725331091, 26682417055,
  26638810006, 26594510381, 26549518455, 26503834461, 26457458704, 26410391325, 26362632419, 26314182766, 26265042362, 26215211155,
  26164689045, 26113475884, 26061571474, 26008975568, 25955687998, 25901708414, 25847036413, 25791671538, 25735613417, 25678861484,
  25621415118, 25563273783, 25504436742, 25444903641, 25384673768, 25323746200, 25262119952, 25199793974, 25136767152, 25073038465,
  25008606664, 24943470428, 24877628367, 24811079018, 24743821015, 24675852742, 24607172503, 24537778522, 24467669205, 24396842744,
  24325296844, 24253029537, 24180038669, 24106321816, 24031876772, 23956700884, 23880791793, 23804146586, 23726762535, 23648636711,
  23569766048, 23490147382, 23409777385, 23328652560, 23246769291, 23164123808, 23080712181, 22996530328, 22911573951, 22825838752,
  22739320043, 22652012925, 22563912279, 22475012751, 22385308734, 22294794359, 22203463466, 22111309593, 22018325949, 21924505476,
  21829840618, 21734323400, 21637945395, 21540697674, 21442570756, 21343554553, 21243638297, 21142810490, 21041058714, 20938369562,
  20834728485, 20730119585, 20624525376, 20517926417, 20410300864, 20301623806, 20191865547, 20081631639, 19970930005, 19859747266,
  19748064438, 19635889462, 19523219457, 19410145119, 19296492147, 19182340828, 19067688149, 18952531058, 18836866460, 18720691216,
  18604002144, 18486796019, 18369063665, 18250807670, 18132024666, 18012711235, 17892863910, 17772479172, 17651547258, 17530070741,
  17408045940, 17285469129, 17162336500, 17038637730, 16914375380, 16789545484, 16664143988, 16538166783, 16411609694, 16284468477,
  16156738817, 16028409399, 15899482696, 15769954170, 15639819202, 15509073092, 15377711059, 15245816009, 15113456320, 14980450654,
  14846808623, 14712509948, 14577549129, 14441935952, 14305649330, 14168683470, 14031127488, 13892880192, 13753935401, 13614286839,
  13473928068, 13332852533, 13191053557, 13048541437, 12905292010, 12761298155, 12616552556, 12471065768, 12324812110, 12177783793,
  12029991525, 11881408368, 11732083515, 11581970107, 11431039888, 11279283853, 11126692724, 10973257005, 10818987806, 10663854216,
  10507845953, 10350952477, 10193162907, 10034488555, 9874895407, 9714371606, 9552904964, 9390517223, 9227179233, 9062825611,
  8897496905, 8731166643, 8563797710, 8395415965, 8225961248, 8055468983, 7883864775, 7711169825, 7537355341, 7362400500,
  7186289392, 7008997744, 6830500079, 6650777500, 6469806372, 6287562195, 6104021245, 5919151211, 5732948057, 5545356452,
  5356344567, 5165878844, 4973923549, 4780440487, 4585389878, 4388728168, 4190409930, 3990385826, 3788614410, 3585023818,
  3379552252, 3172132683, 2962691590, 2751148282, 2537414335, 2321391187, 2102973278, 1882029513, 1658418927, 1431979418,
  1202521400, 969822352, 733610614, 493554408, 249233267, 0]

private def c169_out : List Nat :=
[0, 190222733, 379785904, 568689146, 756932094, 944514384, 1131435654, 1317695542, 1503293688, 1688229734,
  1872503324, 2056114102, 2239061716, 2421345815, 2602966050, 2783922074, 2964213541, 3143840109, 3322801437, 3501097187,
  3678727022, 3855690608, 4031987614, 4207617711, 4382580572, 4556875873, 4730503292, 4903462510, 5075753211, 5247375080,
  5418327807, 5588611082, 5758224600, 5927168058, 6095441155, 6263043593, 6429975077, 6596235315, 6761824018, 6926740899,
  7090985673, 7254558060, 7417457781, 7579684561, 7741238127, 7902118209, 8062324540, 8221856856, 8380714896, 8538898401,
  8696407115, 8853240785, 9009399160, 9164881993, 9319689039, 9473820055, 9627274801, 9780053040, 9932154538, 10083579061,
  10234326380, 10384396268, 10533788499, 10682502851, 10830539102, 10977897035, 11124576433, 11270577081, 11415898768, 11560541284,
  11704504420, 11847787970, 11990391729, 12132315494, 12273559064, 12414122240, 12554004823, 12693206616, 12831727424, 12969567052,
  13106725308, 13243201999, 13378996935, 13514109925, 13648540780, 13782289311, 13915355330, 14047738650, 14179439083, 14310456442,
  14440790540, 14570441191, 14699408207, 14827691401, 14955290585, 15082205571, 15208436171, 15333982194, 15458843450, 15583019748,
  15706510894, 15829316694, 15951436952, 16072871470, 16193620048, 16313682484, 16433058573, 16551748109, 16669750881, 16787066677,
  16903695280, 17019636471, 17134890026, 17249455717, 17363333312, 17476522575, 17589023263, 17700835130, 17811957922, 17922391380,
  18032135238, 18141189223, 18249553055, 18357226445, 18464209097, 18570500703, 18676100947, 18781009501, 18885226025, 18988750167,
  19091581588, 19193719965, 19295164989, 19395916364, 19495973807, 19595337047, 19694005832, 19791979916, 19889259067, 19985843065,
  20081731701, 20176924778, 20271422110, 20365223521, 20458328846, 20550737930, 20642450629, 20733466807, 20823786338, 20913409105,
  21002335000, 21090563924, 21178095785, 21264930500, 21351067993, 21436508196, 21521251048, 21605296494, 21688644487, 21771294985,
  21853247953, 21934503362, 22015061188, 22094921412, 22174084020, 22252549004, 22330316358, 22407386083, 22483758181, 22559432660,
  22634409535, 22708688831, 22782270574, 22855154794, 22927341523, 22998830792, 23069622634, 23139717085, 23209114178, 23277813953,
  23345816449, 23413121704, 23479729756, 23545640641, 23610854394, 23675371049, 23739190637, 23802313189, 23864738731, 23926467289,
  23987498884, 24047833535, 24107471257, 24166412062, 24224655956, 24282202945, 24339053029, 24395206204, 24450662460, 24505421779,
  24559484139, 24612849510, 24665517857, 24717489135, 24768763293, 24819340270, 24869219999, 24918402403, 24966887394, 25014674877,
  25061764746, 25108156885, 25153851166, 25198847449, 25243145583, 25286745404, 25329646734, 25371849383, 25413353146, 25454157802,
  25494263117, 25533668839, 25572374701, 25610380418, 25647685687, 25684290186, 25720193574, 25755395489, 25789895549, 25823693349,
  25856788462, 25889180437, 25920868798, 25951853044, 25982132646, 26011707046, 26040575656, 26068737858, 26096193000, 26122940397,
  26148979326, 26174309028, 26198928703, 26222837509, 26246034558, 26268518916, 26290289598, 26311345565, 26331685720, 26351308905,
  26370213895, 26388399393, 26405864023, 26422606325, 26438624742, 26453917613, 26468483156, 26482319452, 26495424420, 26507799572,
  26519446459, 26530366543, 26540561166, 26550031709, 26558779527, 26566806504, 26574113481, 26580701770, 26586572657, 26591727402,
  26596167239, 26599893378, 26602907001, 26605209264, 26606801263, 26607684102, 26607858860, 26607326587, 26606088308, 26604145020,
  26601497657, 26598147163, 26594094454, 26589340419, 26583885919, 26577731749, 26570878714, 26563327591, 26555079129, 26546134047,
  26536493036, 26526156757, 26515125843, 26503400855, 26490982366, 26477870918, 26464067023, 26449571162, 26434383785, 26418505830,
  26401938634, 26384682453, 26366737599, 26348104261, 26328782594, 26308772812, 26288075001, 26266689214, 26244616029, 26221855423,
  26198407337, 26174271674, 26149448300, 26123937044, 26097737695, 26070850104, 26043273982, 26015008998, 25986054779, 25956411018,
  25926077258, 25895052998, 25863337803, 25830931081, 25797832536, 25764041595, 25729557523, 25694379534, 25658506792, 25621938411,
  25584673576, 25546711293, 25508050513, 25468690131, 25428628984, 25387865984, 25346399847, 25304229227, 25261352713, 25217769032,
  25173476746, 25128474038, 25082759342, 25036330944, 24989186922, 24941325517, 24892744625, 24843442364, 24793416422, 24742664628,
  24691184653, 24638974057, 24586030322, 24532350801, 24477932711, 24422773174, 24366869190, 24310217631, 24252815247, 24194658616,
  24135744314, 24076068607, 24015627598, 23954417212, 23892433187, 23829671061, 23766126163, 23701793592, 23636668206, 23570744603,
  23504017167, 23436479890, 23368126433, 23298950100, 23228943798, 23158099999, 23086410696, 23013867347, 22940460834, 22866181320,
  22791018190, 22714959934, 22637993987, 22560106542, 22481282267, 22401503957, 22320752021, 22239003154, 22156864746, 22074396636,
  21991626070, 21908458626, 21824892502, 21740921609, 21656548373, 21571770934, 21486587411, 21400995905, 21314990107, 21228572469,
  21141741031, 21054493810, 20966828805, 20878739471, 20790219177, 20701274967, 20611913967, 20522115565, 20431872903, 20341202529,
  20250097551, 20158560507, 20066613088, 19974219518, 19881372653, 19788074985, 19694333941, 19600137316, 19505482680, 19410367565,
  19314789493, 19218745944, 19122239472, 19025267529, 18927822361, 18829901312, 18731506970, 18632636646, 18533298261, 18433478432,
  18333158173, 18232345422, 18131037296, 18029324487, 17927032692, 17824242195, 17720949980, 17617152991, 17512848131, 17408032258,
  17302702187, 17196854689, 17090480585, 16983582459, 16876156940, 16768200608, 16659709991, 16550681566, 16441105568, 16330984565,
  16220314872, 16109092760, 15997314417, 15884969516, 15772060613, 15658583740, 15544534836, 15429909789, 15314704419, 15198914479,
  15082535648, 14965556606, 14847979822, 14729800753, 14611014776, 14491617185, 14371603193, 14251055701, 14130043082, 14008383991,
  13886088036, 13763134931, 13639519170, 13515250534, 13390307929, 13264685555, 13138472522, 13011567631, 12883964694, 12755657428,
  12626639388, 12496904011, 12366444611, 12235271479, 12103360443, 11970704374, 11837295947, 11703145708, 11568227968, 11432534927,
  11296077283, 11158828089, 11020836528, 10882055729, 10742457427, 10602032604, 10460771971, 10318666020, 10175725848, 10031920530,
  9887239772, 9741673020, 9595209378, 9447860143, 9299591285, 9150390932, 9000246879, 8849180850, 8697163676, 8544129956,
  8390120218, 8235107969, 8079056072, 7921990364, 7763850660, 7604672360, 7444381042, 7282997880, 7120494054, 6956848709,
  6792045904, 6626061331, 6458869477, 6290451406, 6120783443, 5949841045, 5777600442, 5604029273, 5429123449, 5252827582,
  5075109782, 4895936425, 4715271705, 4533077350, 4349313495, 4163936492, 3976900813, 3788157006, 3597663499, 3405348289,
  3211149418, 3014999680, 2816825347, 2616545495, 2414071422, 2209304241, 2002138001, 1792441131, 1580072068, 1364867942,
  1146638145, 925158723, 700155868, 471294219, 238146148, 0]

private def c170_out : List Nat :=
[0, 168580976, 336559453, 503935409, 670708821, 836879666, 1002447920, 1167413557, 1331776550, 1495536872,
  1658694493, 1821249384, 1983201512, 2144550845, 2305297347, 2465440982, 2624981712, 2783919497, 2942254294, 3099986059,
  3257114746, 3413640306, 3569562688, 3724881839, 3879597702, 4033710218, 4187219326, 4340124960, 4492427052, 4644125531,
  4795220321, 4945711345, 5095598519, 5244881757, 5393560968, 5541636057, 5689106925, 5835973466, 5982235571, 6127893124,
  6272946005, 6417394087, 6561237236, 6704475313, 6847108170, 6989135654, 7130557601, 7271373841, 7411584193, 7551188485,
  7690186557, 7828578258, 7966363451, 8103542007, 8240113806, 8376078736, 8511436694, 8646187584, 8780331320, 8913867822,
  9046797019, 9179118847, 9310833250, 9441940178, 9572439589, 9702331449, 9831615728, 9960292404, 10088361463, 10215822895,
  10342676697, 10468922872, 10594561429, 10719592382, 10844015754, 10967831571, 11091039865, 11213640672, 11335634036, 11457020003,
  11577798624, 11697969956, 11817534059, 11936490997, 12054840840, 12172583660, 12289719534, 12406248542, 12522170768, 12637486300,
  12752195229, 12866297650, 12979793660, 13092683358, 13204966848, 13316644237, 13427715634, 13538181149, 13648040895, 13757294987,
  13865943542, 13973986678, 14081424517, 14188257180, 14294484792, 14400107477, 14505125361, 14609538571, 14713347236, 14816551484,
  14919151445, 15021147249, 15122539027, 15223326908, 15323511024, 15423091505, 15522068481, 15620442083, 15718212440, 15815379681,
  15911943934, 16007905326, 16103263984, 16198020033, 16292173597, 16385724798, 16478673757, 16571020592, 16662765421, 16753908361,
  16844449534, 16934389058, 17023727049, 17112463620, 17200598880, 17288132934, 17375065885, 17461397832, 17547128872, 17632259098,
  17716788598, 17800717457, 17884045755, 17966773566, 18048900959, 18130427998, 18211354743, 18291681246, 18371407556, 18450533714,
  18529059756, 18606985711, 18684311602, 18761037445, 18837163252, 18912689027, 18987614767, 19061940460, 19135666088, 19208791624,
  19281317033, 19353242271, 19424567285, 19495292014, 19565416385, 19634940318, 19703863723, 19772186498, 19839908532, 19907029702,
  19973549877, 20039468912, 20104786650, 20169502923, 20233617549, 20297130334, 20360041071, 20422349539, 20484055503, 20545158713,
  20605658904, 20665555796, 20724849092, 20783538481, 20841623632, 20899104198, 20955979813, 21012250092, 21067914631, 21122973006,
  21177424772, 21231269462, 21284506587, 21337135635, 21389156067, 21440567321, 21491368807, 21541559908, 21591139977, 21640108338,
  21688464282, 21736207067, 21783335916, 21829850015, 21875748511, 21921030508, 21965695068, 22009741204, 22053167880, 22095974006,
  22138158434, 22179719953, 22220657282, 22260969065, 22300653861, 22339710135, 22378136243, 22415930409, 22453094069, 22489628641,
  22525535885, 22560817713, 22595475469, 22629510479, 22662924025, 22695717396, 22727891862, 22759448676, 22790389071, 22820714235,
  22850425365, 22879523639, 22908010216, 22935886237, 22963152798, 22989810948, 23015861772, 23041306392, 23066145800, 23090380943,
  23114012860, 23137042542, 23159470991, 23181299329, 23202528462, 23223159248, 23243192555, 23262629290, 23281470282, 23299716341,
  23317368258, 23334426805, 23350892734, 23366766808, 23382049770, 23396742314, 23410845113, 23424358853, 23437284199, 23449621858,
  23461372456, 23472536502, 23483114549, 23493107131, 23502515311, 23511339121, 23519579064, 23527235624, 23534309264, 23540800424,
  23546709526, 23552036968, 23556783128, 23560948328, 23564532903, 23567537166, 23569961408, 23571805898, 23573070883, 23573756550,
  23573863102, 23573390717, 23572339552, 23570709739, 23568501349, 23565714468, 23562349158, 23558405457, 23553883377, 23548782908,
  23543104012, 23536846629, 23530010630, 23522595903, 23514602310, 23506029686, 23496877838, 23487146549, 23476836088, 23465947126,
  23454479264, 23442432160, 23429805357, 23416598366, 23402810759, 23388441988, 23373491472, 23357959160, 23341844403, 23325146522,
  23307864803, 23289998500, 23271546833, 23252508985, 23232884206, 23212671608, 23191870266, 23170479218, 23148497569, 23125924279,
  23102758267, 23078998522, 23054643881, 23029693476, 23004146168, 22978000661, 22951255611, 22923909628, 22895961275, 22867409188,
  22838251829, 22808487609, 22778114887, 22747131965, 22715537224, 22683328853, 22650504982, 22617063681, 22583003158, 22548321461,
  22513016264, 22477085494, 22440526933, 22403338158, 22365516913, 22327060601, 22287966848, 22248232857, 22207855971, 22166833380,
  22125162167, 22082839339, 22039861777, 21996226231, 21951929359, 21906967699, 21861337664, 21815035549, 21768057481, 21720399585,
  21672057684, 21623027437, 21573304330, 21522883667, 21471760553, 21419929888, 21367386345, 21314124360, 21260138112, 21205421568,
  21149968309, 21093771588, 21036824302, 20979118957, 20920647627, 20861401910, 20801372873, 20740551012, 20678926104, 20616487154,
  20553222274, 20489118524, 20424161723, 20358336163, 20291624256, 20224006001, 20155457329, 20086520856, 20017194842, 19947539126,
  19877580954, 19807225905, 19736472176, 19665313678, 19593752836, 19521787791, 19449416663, 19376637551, 19303444148, 19229838905,
  19155819861, 19081385035, 19006532425, 18931255485, 18855547586, 18779415770, 18702867164, 18625881157, 18548450890, 18470592910,
  18392300326, 18313575677, 18234440653, 18154859477, 18074825006, 17994339732, 17913411082, 17832026851, 17750184610, 17667881889,
  17585116211, 17501885056, 17418190979, 17334031431, 17249398658, 17164290004, 17078708056, 16992650127, 16906124136, 16819116702,
  16731608837, 16643608481, 16555112749, 16466212335, 16376732935, 16286754832, 16196275012, 16105290418, 16013797952, 15921794474,
  15829276798, 15736241694, 15642679985, 15548594254, 15453981130, 15358837192, 15263158970, 15166942940, 15070179337, 14972870729,
  14875013431, 14776603714, 14677637765, 14578105259, 14478008751, 14377344272, 14276107763, 14174295111, 14071902136, 13968924590,
  13865358153, 13761191506, 13656427117, 13551060443, 13445086860, 13338501663, 13231300065, 13123564968, 13015364743, 12906518047,
  12797034486, 12686893776, 12576090410, 12464634169, 12352503959, 12239693980, 12126293342, 12012200845, 11897410303, 11781915431,
  11665709785, 11548786802, 11431139797, 11312779059, 11193680418, 11073836744, 10953240712, 10831902867, 10709797521, 10586916874,
  10463271625, 10338834826, 10213655659, 10087687255, 9960901347, 9833288919, 9704840681, 9575547124, 9445419346, 9314426423,
  9182558060, 9049803702, 8916152455, 8781615615, 8646159152, 8509771194, 8372439536, 8234185902, 8094981123, 7954759798,
  7813562455, 7671362600, 7528123097, 7383869783, 7238542474, 7092176569, 6944697646, 6796126879, 6646435447, 6495602497,
  6343612087, 6190439909, 6036060449, 5880454773, 5723599205, 5565469202, 5406040993, 5245282219, 5083188790, 4919705318,
  4754799913, 4588438951, 4420586626, 4251204666, 4080253206, 3907688598, 3733465314, 3557533902, 3379852790, 3200349974,
  3018963498, 2835626154, 2650264216, 2462796758, 2273135079, 2081180293, 1886826448, 1689941972, 1490385304, 1287993573,
  1082576171, 873909144, 661718683, 445669429, 225333753, 0]

private def c171_out : List Nat :=
[0, 166781098, 332966592, 498556479, 663550754, 827949411, 991752443, 1154959840, 1317571592, 1479587687,
  1641008111, 1801832848, 1962061881, 2121695191, 2280732755, 2439174550, 2597020550, 2754270727, 2910925049, 3066983483,
  3222445993, 3377312540, 3531583082, 3685257574, 3838335968, 3990818211, 4142704249, 4293994023, 4444687470, 4594784524,
  4744285114, 4893189164, 5041496595, 5189207322, 5336321256, 5482838301, 5628758358, 5774081320, 5918807075, 6062935504,
  6206466481, 6349399874, 6491735543, 6633473339, 6774613105, 6915154675, 7055097891, 7194442604, 7333188675, 7471335975,
  7608884388, 7745833804, 7882184123, 8017935252, 8153087106, 8287639608, 8421592688, 8554946283, 8687700338, 8819854804,
  8951409640, 9082364812, 9212720291, 9342476055, 9471632089, 9600188384, 9728144936, 9855501748, 9982258827, 10108416187,
  10233973847, 10358931832, 10483290172, 10607048903, 10730208065, 10852767703, 10974727866, 11096088609, 11216849989, 11337012069,
  11456574915, 11575538597, 11693903189, 11811668769, 11928835417, 12045403218, 12161372259, 12276742631, 12391514428, 12505687747,
  12619262687, 12732239350, 12844617840, 12956398266, 13067580737, 13178165365, 13288152262, 13397541542, 13506333323, 13614527722,
  13722124859, 13829124855, 13935527832, 14041333913, 14146543222, 14251155884, 14355172024, 14458591768, 14561415242, 14663642573,
  14765273887, 14866309311, 14966748972, 15066592995, 15165841506, 15264494630, 15362552492, 15460015215, 15556882922, 15653155735,
  15748833774, 15843917158, 15938406005, 16032300430, 16125600547, 16218306468, 16310418303, 16401936162, 16492860160, 16583190407,
  16672927011, 16762070077, 16850619706, 16938575996, 17025939040, 17112708928, 17198885749, 17284469587, 17369460523, 17453858631,
  17537663982, 17620876640, 17703496666, 17785524114, 17866959034, 17947801470, 18028051459, 18107709033, 18186774218, 18265247033,
  18343127492, 18420415600, 18497111358, 18573214761, 18648725795, 18723644438, 18797970661, 18871704427, 18944845690, 19017394395,
  19089350480, 19160713871, 19231484487, 19301662236, 19371247016, 19440238716, 19508637214, 19576442377, 19643654062, 19710272113,
  19776296364, 19841726635, 19906562734, 19970804457, 20034451585, 20097503888, 20159961119, 20221823018, 20283089310, 20343759705,
  20403833896, 20463311561, 20522192359, 20580475934, 20638161909, 20695249890, 20751739463, 20807630195, 20862921631, 20917613295,
  20971704690, 21025195293, 21078084558, 21130371914, 21182056762, 21233138477, 21283616405, 21333489861, 21382758129, 21431420461,
  21479476072, 21526924142, 21573763811, 21619994178, 21665614299, 21710623183, 21755019789, 21798803023, 21841971734, 21884524707,
  21926460659, 21967778233, 22008475988, 22048552389, 22088005793, 22126834428, 22165039689, 22202622954, 22239585582, 22275929275,
  22311655883, 22346766694, 22381262978, 22415145961, 22448416878, 22481076943, 22513127355, 22544569292, 22575403890, 22605632293,
  22635255625, 22664274994, 22692691488, 22720506151, 22747719983, 22774334018, 22800349327, 22825766852, 22850587492, 22874812236,
  22898442027, 22921477818, 22943920682, 22965771478, 22987031018, 23007700123, 23027779652, 23047270390, 23066173101, 23084488531,
  23102217407, 23119360437, 23135918340, 23151891816, 23167281515, 23182088068, 23196312118, 23209954287, 23223015241, 23235495564,
  23247395724, 23258716234, 23269457587, 23279620804, 23289205879, 23298213277, 23306643442, 23314496798, 23321773748, 23328474674,
  23334599938, 23340149881, 23345124787, 23349524955, 23353350662, 23356602163, 23359279691, 23361383458, 23362913617, 23363870335,
  23364253757, 23364064005, 23363301178, 23361965314, 23360056466, 23357574664, 23354519913, 23350892194, 23346691464, 23341917655,
  23336570676, 23330650367, 23324156587, 23317089166, 23309447910, 23301232599, 23292442984, 23283079304, 23273142196, 23262631234,
  23251546048, 23239886154, 23227651037, 23214840243, 23201453198, 23187489296, 23172948456, 23157830006, 23142133242, 23125857428,
  23109001792, 23091565531, 23073547806, 23054947843, 23035764732, 23015997527, 22995645243, 22974706964, 22953181629, 22931068136,
  22908365454, 22885072399, 22861188083, 22836711348, 22811640877, 22785975309, 22759713237, 22732853205, 22705393832, 22677333563,
  22648670793, 22619403864, 22589531064, 22559050758, 22527961120, 22496260266, 22463946251, 22431017270, 22397471357, 22363306175,
  22328519638, 22293109516, 22257073377, 22220408952, 22183113636, 22145185044, 22106620370, 22067416949, 22027571963, 21987082489,
  21945945526, 21904157950, 21861716506, 21818617847, 21774858506, 21730434895, 21685343306, 21639579864, 21593140694, 21546021618,
  21498218297, 21449726220, 21400540693, 21350656827, 21300069527, 21248773473, 21196763110, 21144032626, 21090576001, 21036386827,
  20981458373, 20925783554, 20869354894, 20812164489, 20754203962, 20695464406, 20635936348, 20575609600, 20514473206, 20452515321,
  20389723055, 20326082284, 20261577365, 20196190786, 20129902635, 20062688957, 19995089209, 19927101660, 19858724570, 19790017778,
  19721008530, 19651602405, 19581797600, 19511588026, 19440976108, 19369959987, 19298537783, 19226707595, 19154463116, 19081806797,
  19008736677, 18935250775, 18861347089, 18787019073, 18712260098, 18637077206, 18561477524, 18485440441, 18408959098, 18332050042,
  18254706382, 18176930657, 18098744556, 18020112304, 17941026757, 17861490407, 17781510681, 17701075374, 17620182056, 17538828259,
  17457011505, 17374729274, 17291984121, 17208773496, 17125089646, 17040929915, 16956296891, 16871187886, 16785610819, 16699552309,
  16612993368, 16525941936, 16438395128, 16350443638, 16261913162, 16172883983, 16083353086, 15993317416, 15902773874, 15811719319,
  15720150566, 15628064386, 15535451600, 15442314793, 15348650593, 15254455579, 15159726281, 15064459175, 14968644495, 14872284811,
  14775376437, 14677915644, 14579898619, 14481315037, 14382167453, 14282451898, 14182164313, 14081300585, 13979856534, 13877827912,
  13775210399, 13671992676, 13568177211, 13463759461, 13358734802, 13253098529, 13146845855, 13040059681, 12932808380, 12824910608,
  12716375971, 12607184184, 12497329741, 12386822424, 12275641137, 12163780081, 12051328366, 11938184793, 11824343174, 11709797226,
  11594540504, 11478566445, 11361868364, 11244456550, 11126306833, 11007412083, 10887764974, 10767376053, 10646219631, 10524287908,
  10401591583, 10278103708, 10153873465, 10028853985, 9903017001, 9776353496, 9648854182, 9520509549, 9391330695, 9261286696,
  9130367257, 8998561823, 8865859500, 8732271584, 8597764045, 8462325011, 8325942276, 8188637565, 8050381710, 7911109308,
  7770860888, 7629609957, 7487319378, 7344014988, 7199636603, 7054219622, 6907689623, 6760067780, 6611325272, 6461441246,
  6310399759, 6158176505, 6004745969, 5850089216, 5694182571, 5537001492, 5378522207, 5218712356, 5057567850, 4895033302,
  4731076821, 4565664783, 4398761382, 4230328346, 4060325809, 3888710124, 3715435763, 3540453275, 3363721087, 3185167195,
  3004729643, 2822341223, 2637928209, 2451409675, 2262696920, 2071691057, 1878286136, 1682350584, 1483742839, 1282300032,
  1077831553, 870113450, 658871913, 443771582, 224384829, 0]

private def c172_m0 : List Nat :=
[0, 165481849, 330372925, 494673234, 658382779, 821501564, 984029589, 1145966853, 1307313352, 1468069082,
  1628234036, 1787808205, 1946791577, 2105184138, 2262985872, 2420196759, 2576816779, 2732845906, 2888284114, 3043131372,
  3197387647, 3351052902, 3504127096, 3656610186, 3808502124, 3959802859, 4110512335, 4260630492, 4410157266, 4559092588,
  4707436385, 4855188577, 5002349081, 5148917807, 5294894659, 5440279536, 5585072330, 5729272926, 5872881202, 6015897028,
  6158320266, 6300150770, 6441388384, 6582032960, 6722084361, 6861542456, 7000407124, 7138678254, 7276355745, 7413439506,
  7549929452, 7685825505, 7821127596, 7955835663, 8089949650, 8223469508, 8356395195, 8488726676, 8620463923, 8751606912,
  8882155628, 9012110061, 9141470205, 9270236062, 9398407640, 9525984950, 9652968010, 9779356843, 9905151476, 10030351943,
  10154958283, 10278970538, 10402388757, 10525212992, 10647443299, 10769079738, 10890122374, 11010571275, 11130426513, 11249688163,
  11368356304, 11486431018, 11603912390, 11720800509, 11837095466, 11952797356, 12067906275, 12182422324, 12296345605, 12409676222,
  12522414281, 12634559893, 12746113170, 12857074223, 12967443167, 13077220118, 13186405192, 13294998509, 13403000189, 13510410352,
  13617229121, 13723456618, 13829092966, 13934138290, 14038592714, 14142456363, 14245729362, 14348411836, 14450503910, 14552005709,
  14652917357, 14753238979, 14852970697, 14952112634, 15050664912, 15148627651, 15246000972, 15342784993, 15438979831, 15534585601,
  15629602418, 15724030393, 15817869636, 15911120256, 16003782358, 16095856049, 16187341438, 16278238632, 16368547734, 16458268843,
  16547402056, 16635947466, 16723905161, 16811275226, 16898057745, 16984252797, 17069860456, 17154880791, 17239313868, 17323159746,
  17406418479, 17489090116, 17571174701, 17652672272, 17733582861, 17813906493, 17893643189, 17972792961, 18051355817, 18129331756,
  18206720773, 18283522856, 18359737986, 18435366135, 18510407267, 18584861338, 18658728296, 18732008081, 18804700623, 18876805843,
  18948323652, 19019253953, 19089596639, 19159351591, 19228518681, 19297097770, 19365088709, 19432491336, 19499305478, 19565530949,
  19631167552, 19696215076, 19760673297, 19824541978, 19887820867, 19950509699, 20012608193, 20074116052, 20135032965, 20195358604,
  20255092624, 20314234662, 20372784337, 20430741250, 20488104982, 20544875095, 20601051131, 20656632609, 20711619027, 20766009859,
  20819804555, 20873002539, 20925603211, 20977605941, 21029010073, 21079814919, 21130019761, 21179623848, 21228626394, 21277026577,
  21324823537, 21372016371, 21418604135, 21464585838, 21509960440, 21554726848, 21598883911, 21642430418, 21685365089, 21727686570,
  21769393424, 21810484122, 21850957027, 21890810375, 21930045533, 21968663851, 22006666660, 22044055274, 22080831347, 22116996682,
  22152552522, 22187500093, 22221840578, 22255575168, 22288705035, 22321231334, 22353155202, 22384477732, 22415200027, 22445323171,
  22474848229, 22503776250, 22532108238, 22559845153, 22586987990, 22613537779, 22639495426, 22664861790, 22689637822, 22713824428,
  22737422522, 22760433141, 22782857106, 22804695192, 22825948184, 22846616907, 22866702108, 22886204518, 22905124847, 22923463788,
  22941222015, 22958400213, 22974999048, 22991019137, 23006461078, 23021325481, 23035612936, 23049324076, 23062459452, 23075019503,
  23087004710, 23098415536, 23109252967, 23119516970, 23129207980, 23138326411, 23146872658, 23154847094, 23162250073, 23169081928,
  23175342970, 23181033457, 23186153660, 23190703828, 23194684189, 23198094949, 23200936293, 23203208349, 23204911257, 23206045137,
  23206610084, 23206606173, 23206033417, 23204891845, 23203181461, 23200902247, 23198054160, 23194637133, 23190651076, 23186095873,
  23180971343, 23175277321, 23169013617, 23162180014, 23154776270, 23146802116, 23138257766, 23129143831, 23119459864, 23109205477,
  23098380165, 23086983395, 23075014694, 23062473468, 23049359094, 23035671470, 23021409907, 23006573683, 22991162044, 22975174203,
  22958609340, 22941466600, 22923745193, 22905444193, 22886562638, 22867099530, 22847053937, 22826424783, 22805210953, 22783411402,
  22761024932, 22738050640, 22714487355, 22690333748, 22665588446, 22640250030, 22614317033, 22587788063, 22560661554, 22532935890,
  22504609404, 22475680375, 22446147157, 22416007916, 22385260759, 22353903735, 22321935029, 22289352667, 22256154307, 22222337855,
  22187901077, 22152841535, 22117156955, 22080844727, 22043902462, 22006327352, 21968116728, 21929267770, 21889777552, 21849643073,
  21808861208, 21767428701, 21725342207, 21682598260, 21639193274, 21595123544, 21550385199, 21504974367, 21458886876, 21412118393,
  21364664415, 21316520256, 21267681036, 21218141671, 21167896853, 21116941039, 21065268433, 21012873029, 20959748438, 20905887948,
  20851284496, 20795930630, 20739818471, 20682939671, 20625285356, 20566846086, 20507611712, 20447571320, 20386713114, 20325024257,
  20262490686, 20199096826, 20134825245, 20069656124, 20003565623, 19937090758, 19870229823, 19802981087, 19735342810, 19667374831,
  19599104396, 19530437084, 19461371091, 19391900330, 19322027225, 19251749917, 19181066526, 19109975151, 19038469485, 18966551979,
  18894220672, 18821473583, 18748308710, 18674719507, 18600699345, 18526255266, 18451394397, 18376096127, 18300353597, 18224183354,
  18147578507, 18070541595, 17993094307, 17915200868, 17836854134, 17758056597, 17678815684, 17599119190, 17518964685, 17438349701,
  17357271760, 17275728342, 17193722002, 17111250190, 17028305153, 16944884235, 16860990024, 16776619831, 16691781577, 16606461879,
  16520641751, 16434329131, 16347521136, 16260308459, 16172516796, 16084226430, 15995434346, 15906137489, 15816332760, 15726017018,
  15635187078, 15543839711, 15451965738, 15359567744, 15266642357, 15173186156, 15079195671, 14984667378, 14889591511, 14793970640,
  14697801079, 14601079099, 14503800887, 14405956118, 14307547347, 14208570605, 14109021832, 14008896916, 13908191678, 13806901869,
  13705023169, 13602544259, 13499467607, 13395788670, 13291502824, 13186605364, 13081091503, 12975044142, 12868531654, 12761372695,
  12653576871, 12545123897, 12436008267, 12326239763, 12215797289, 12104675046, 11992962144, 11880557384, 11767454578, 11653647443,
  11539129534, 11423894288, 11307935020, 11191262019, 11073851115, 10955695177, 10836786881, 10717136773, 10596719164, 10475526254,
  10353568742, 10230819680, 10107328250, 9983047583, 9857949412, 9732024720, 9605264218, 9477658398, 9349218357, 9219913171,
  9089732545, 8958665924, 8826702414, 8693853311, 8560084585, 8425384364, 8289740442, 8153174544, 8015657501, 7877123912,
  7737614305, 7597102187, 7455550421, 7312984844, 7169345272, 7024667104, 6878875918, 6731992888, 6583989193, 6434843980,
  6284541306, 6133056864, 5980365141, 5826447201, 5671279369, 5514837103, 5357096631, 5198025593, 5037619900, 4875824165,
  4712606497, 4547933272, 4381768684, 4214074461, 4044810737, 3873933865, 3701398317, 3527154642, 3351161267, 3173346188,
  2993647449, 2811997842, 2628323641, 2442543920, 2254569978, 2064302928, 1871636820, 1676440081, 1478571149, 1277867155,
  1074137489, 867158199, 656655475, 442293957, 223646017, 0]

private def c172_out : List Nat :=
[0, 165480159, 330369552, 494668184, 658376059, 821493180, 984019548, 1145955161, 1307300017, 1468054111,
  1628217435, 1787789981, 1946771737, 2105162689, 2262962820, 2420172112, 2576790543, 2732818089, 2888254723, 3043100414,
  3197355129, 3351018831, 3504091479, 3656573030, 3808463436, 3959762646, 4110470605, 4260587252, 4410112523, 4559046350,
  4707388659, 4855139371, 5002298402, 5148865662, 5294841056, 5440224482, 5585015833, 5729214993, 5872821841, 6015836246,
  6158258071, 6300087170, 6441323386, 6581966572, 6722016590, 6861473310, 7000336611, 7138606382, 7276282522, 7413364939,
  7549853549, 7685748275, 7821049046, 7955755801, 8089868483, 8223387045, 8356311444, 8488641645, 8620377619, 8751519344,
  8882066804, 9012019988, 9141378892, 9270143517, 9398313870, 9525889964, 9652871816, 9779259448, 9905052889, 10030252172,
  10154857335, 10278868422, 10402285481, 10525108564, 10647337727, 10768973030, 10890014538, 11010462320, 11130316447, 11249576994,
  11368244040, 11486317667, 11603797961, 11720685010, 11836978905, 11952679740, 12067787613, 12182302624, 12296224875, 12409554470,
  12522291516, 12634436123, 12745988403, 12856948467, 12967316430, 13077092408, 13186276518, 13294868879, 13402869611, 13510278835,
  13617096672, 13723323246, 13828958680, 13934003097, 14038456623, 14142319382, 14245591499, 14348273100, 14450364309, 14551865251,
  14652776050, 14753096830, 14852827715, 14951968827, 15050520288, 15148482219, 15245854740, 15342637969, 15438832023, 15534437017,
  15629453066, 15723880281, 15817718773, 15910968650, 16003630017, 16095702981, 16187187651, 16278084134, 16368392533, 16458112948,
  16547245475, 16635790206, 16723747231, 16811116634, 16897898498, 16984092903, 17069699923, 17154719628, 17239152083, 17322997347,
  17406255474, 17488926513, 17571010508, 17652507497, 17733417511, 17813740577, 17893476714, 17972625936, 18051188249, 18129163654,
  18206552145, 18283353710, 18359568329, 18435195975, 18510236612, 18584690196, 18658556675, 18731835988, 18804528066, 18876632830,
  18948150191, 19019080052, 19089422305, 19159176832, 19228343504, 19296922183, 19364912720, 19432314953, 19499128708, 19565353801,
  19630990033, 19696037194, 19760495059, 19824363392, 19887641941, 19950330440, 20012428608, 20073936150, 20134852753, 20195178089,
  20254911813, 20314053563, 20372602958, 20430559598, 20487923065, 20544692921, 20600868706, 20656449941, 20711436123, 20765826727,
  20819621202, 20872818973, 20925419439, 20977421971, 21028825912, 21079630574, 21129835239, 21179439157, 21228441541, 21276841570,
  21324638382, 21371831076, 21418418707, 21464400284, 21509774767, 21554541063, 21598698022, 21642244431, 21685179011, 21727500408,
  21769207186, 21810297815, 21850770658, 21890623951, 21929859061, 21968477338, 22006480113, 22043868700, 22080644753, 22116810074,
  22152365907, 22187313478, 22221653969, 22255388571, 22288518457, 22321044782, 22352968682, 22384291251, 22415013591, 22445136786,
  22474661902, 22503589988, 22531922047, 22559659039, 22586801959, 22613351838, 22639309580, 22664676046, 22689452186, 22713638906,
  22737237120, 22760247864, 22782671960, 22804510183, 22825763319, 22846432191, 22866517547, 22886020118, 22904940614, 22923279728,
  22941038133, 22958216515, 22974815539, 22990835823, 23006277964, 23021142572, 23035430238, 23049141594, 23062277192, 23074837470,
  23086822910, 23098233974, 23109071648, 23119335899, 23129027163, 23138145853, 23146692364, 23154667069, 23162070322, 23168902456,
  23175163783, 23180854560, 23185975057, 23190525524, 23194506189, 23197917258, 23200758916, 23203031290, 23204734522, 23205868730,
  23206434011, 23206430438, 23205858025, 23204716800, 23203006768, 23200727910, 23197880184, 23194463523, 23190477836, 23185923007,
  23180798856, 23175105218, 23168841902, 23162008692, 23154605345, 23146631592, 23138087647, 23128974122, 23119290569, 23109036600,
  23098211711, 23086815368, 23074847098, 23062306307, 23049192373, 23035505193, 23021244077, 23006408304, 22990997121, 22975009740,
  22958445340, 22941303067, 22923582131, 22905281606, 22886400531, 22866937906, 22846892800, 22826264137, 22805050802, 22783251749,
  22760865781, 22737891995, 22714329219, 22690176125, 22665431340, 22640093444, 22614160972, 22587632529, 22560506551, 22532781422,
  22504455475, 22475526988, 22445994315, 22415855623, 22385109019, 22353752551, 22321784404, 22289202605, 22256004811, 22222188929,
  22187752724, 22152693758, 22117009758, 22080698113, 22043756434, 22006181913, 21967971882, 21929123520, 21889633901, 21849500024,
  21808718764, 21767286866, 21725200983, 21682457651, 21639053283, 21594984174, 21550246453, 21504836248, 21458749387, 21411981537,
  21364528195, 21316384675, 21267546097, 21218007377, 21167763206, 21116808043, 21065136090, 21012741342, 20959617410, 20905757582,
  20851154794, 20795801595, 20739690107, 20682811980, 20625158341, 20566719749, 20507486056, 20447446348, 20386588828, 20324900661,
  20262367782, 20198974617, 20134703733, 20069535312, 20003445514, 19936971351, 19870111118, 19802863084, 19735225509, 19667258232,
  19598988499, 19530321889, 19461256599, 19391786540, 19321914137, 19251637531, 19180954842, 19109864169, 19038359205, 18966442401,
  18894111797, 18821365410, 18748201239, 18674612738, 18600593278, 18526149902, 18451289735, 18375992167, 18300250339, 18224080799,
  18147476654, 18070440444, 17992993859, 17915101123, 17836755092, 17757958257, 17678718047, 17599022256, 17518868454, 17438254172,
  17357176933, 17275634218, 17193628580, 17111157471, 17028213137, 16944792922, 16860899414, 16776529924, 16691692372, 16606373377,
  16520553951, 16434242034, 16347434742, 16260222767, 16172431806, 16084142142, 15995350761, 15906054606, 15816250580, 15725935541,
  15635106304, 15543759639, 15451886369, 15359489077, 15266564392, 15173108893, 15079119110, 14984591519, 14889516355, 14793896186,
  14697727327, 14601006049, 14503728540, 14405884473, 14307476404, 14208500364, 14108952294, 14008828081, 13908123545, 13806834439,
  13704956441, 13602478233, 13499402283, 13395724048, 13291438904, 13186542146, 13081028988, 12974982330, 12868470544, 12761312287,
  12653517165, 12545064894, 12435949967, 12326182165, 12215740394, 12104618854, 11992906655, 11880502597, 11767400494, 11653594061,
  11539076855, 11423842311, 11307883745, 11191211446, 11073801244, 10955646009, 10836738416, 10717089011, 10596672104, 10475479896,
  10353523086, 10230774726, 10107283998, 9983004033, 9857906564, 9731982575, 9605222776, 9477617658, 9349178319, 9219873835,
  9089693911, 8958627992, 8826665184, 8693816783, 8560048759, 8425349240, 8289706021, 8153140826, 8015624486, 7877091600,
  7737582696, 7597071280, 7455520217, 7312955342, 7169316472, 7024639006, 6878848522, 6731966194, 6583963201, 6434818690,
  6284516719, 6133032980, 5980341960, 5826424723, 5671257594, 5514816030, 5357076260, 5198005925, 5037600935, 4875805902,
  4712588936, 4547916413, 4381752527, 4214059006, 4044795985, 3873919816, 3701384971, 3527141998, 3351149325, 3173334949,
  2993636912, 2811988007, 2628314508, 2442535489, 2254562249, 2064295902, 1871630496, 1676434459, 1478566230, 1277862938,
  1074133975, 867155387, 656653366, 442292551, 223645314, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 555 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 425 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97993689 98753330 1000000 tailC_130_1024 425 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 280672037653 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    280672037653 * 759641 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 555, (runPrimalTours 555 130 1024 100 (gsInitList180 555)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 555) (b := 130) (epsP := 1024) (s_sub_b := 425) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97993689) (bp := 98753330) (p := 759641) (q := 1000000)
    (D := 1000000000) (A := 280672037653) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 555 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 386) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 555 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 385) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 555 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 384) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 555 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 383) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 555 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 383) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 555 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 555 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 555 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 555 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 555 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 555 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 555 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 555 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 165480132 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 555 W14_D_FIN W14_EPS_172 (runCone 555 w14OuterCone c172_out) = 165480132 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 165480132 D24 (1386158 * 1386158) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 555 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 555 555 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 555 555 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 555, (gsSchedUQ24_180 555 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 555 w14OuterStages = (runPrimalTours 555 172 W14_EPS_172 22 (runPrimalTours 555 171 W14_EPS_172 3 (runPrimalTours 555 170 W14_EPS_172 6 (runPrimalTours 555 169 W14_EPS_172 1 (runPrimalTours 555 130 W14_EPS_PRE 100 (gsInitList180 555)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 555 w14OuterStages = (runPrimalTours 555 172 44000 22 (runPrimalTours 555 171 44000 3 (runPrimalTours 555 170 44000 6 (runPrimalTours 555 169 44000 1 (runPrimalTours 555 130 1024 100 (gsInitList180 555)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 555, (runPrimalTours 555 169 44000 1 (runPrimalTours 555 130 1024 100 (gsInitList180 555))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 555, (runPrimalTours 555 170 44000 6 (runPrimalTours 555 169 44000 1 (runPrimalTours 555 130 1024 100 (gsInitList180 555)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 555, (runPrimalTours 555 171 44000 3 (runPrimalTours 555 170 44000 6 (runPrimalTours 555 169 44000 1 (runPrimalTours 555 130 1024 100 (gsInitList180 555))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 555 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 555) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 555) (le_refl 555)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 555) (le_refl 555)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 165480132 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 555 W14_D_FIN W14_EPS_172
            (runCone 555 w14OuterCone (gsSchedUQ24_180 555 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 555 W14_D_FIN W14_EPS_172 (runCone 555 w14OuterCone c172_out) := hmono_n
      _ = 165480132 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((165480132 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1386158 * 1386158 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
