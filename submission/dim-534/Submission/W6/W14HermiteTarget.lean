import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 534` Hermite Multiplier (`gamma = 1154618 / 10000 = 115.461800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x4 -> 171x4 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `159347933` (`gamma_exact = 115.461654 <= 115.461800`).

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
def W14_GAMMA_NUM : Nat := 1154618
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 4 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1346298304, 2687544832, 4023739584, 5354882560, 6680973760, 8002013184, 9318000832, 10628936704, 11934820800,
  13235653120, 14531433664, 15822162432, 17107839424, 18388464640, 19664038080, 20934559744, 22200029632, 23460447744, 24715814080,
  25966128640, 27211391424, 28451602432, 29686761664, 30916869120, 32141924800, 33361928704, 34576880832, 35786781184, 36991629760,
  38191426560, 39386171584, 40575864832, 41760506304, 42940096000, 44114633920, 45284120064, 46448554432, 47607937024, 48762267840,
  49911546880, 51055774144, 52194949632, 53329073344, 54458145280, 55582165440, 56701133824, 57815050432, 58923915264, 60027728320,
  61126489600, 62220199104, 63308856832, 64392462784, 65471016960, 66544519360, 67612969984, 68676368832, 69734715904, 70788011200,
  71836254720, 72879446464, 73917586432, 74950674624, 75978711040, 77001695680, 78019628544, 79032509632, 80040338944, 81043116480,
  82040842240, 83033516224, 84021138432, 85003708864, 85981227520, 86953694400, 87921109504, 88883472832, 89840784384, 90793044160,
  91740252160, 92682408384, 93619512832, 94551565504, 95478566400, 96400515520, 97317412864, 98229258432, 99136052224, 100037794240,
  100934484480, 101826122944, 102712709632, 103594244544, 104470727680, 105342159040, 106208538624, 107069866432, 107926142464, 108777366720,
  109623539200, 110464659904, 111300728832, 112131745984, 112957711360, 113778624960, 114594486784, 115405296832, 116211055104, 117011761600,
  117807416320, 118598019264, 119383570432, 120164069824, 120939517440, 121709913280, 122475257344, 123235549632, 123990790144, 124740978880,
  125486115840, 126226201024, 126961234432, 127691216064, 128416145920, 129136024000, 129850850304, 130560624832, 131265347584, 131965018560,
  132659637760, 133349205184, 134033720832, 134713184704, 135387596800, 136056957120, 136721265664, 137380522432, 138034727424, 138683880640,
  139327982080, 139967031744, 140601029632, 141229975744, 141853870080, 142472712640, 143086503424, 143695242432, 144298929664, 144897565120,
  145491148800, 146079680704, 146663160832, 147241589184, 147814965760, 148383290560, 148946563584, 149504784832, 150057954304, 150606072000,
  151149137920, 151687152064, 152220114432, 152748025024, 153270883840, 153788690880, 154301446144, 154809149632, 155311801344, 155809401280,
  156301949440, 156789445824, 157271890432, 157749283264, 158221624320, 158688913600, 159151151104, 159608336832, 160060470784, 160507552960,
  160949583360, 161386561984, 161818488832, 162245363904, 162667187200, 163083958720, 163495678464, 163902346432, 164303962624, 164700527040,
  165092039680, 165478500544, 165859909632, 166236266944, 166607572480, 166973826240, 167335028224, 167691178432, 168042276864, 168388323520,
  168729318400, 169065261504, 169396152832, 169721992384, 170042780160, 170358516160, 170669200384, 170974832832, 171275413504, 171570942400,
  171861419520, 172146844864, 172427218432, 172702540224, 172972810240, 173238028480, 173498194944, 173753309632, 174003372544, 174248383680,
  174488343040, 174723250624, 174953106432, 175177910464, 175397662720, 175612363200, 175822011904, 176026608832, 176226153984, 176420647360,
  176610088960, 176794478784, 176973816832, 177148103104, 177317337600, 177481520320, 177640651264, 177794730432, 177943757824, 178087733440,
  178226657280, 178360529344, 178489349632, 178613118144, 178731834880, 178845499840, 178954113024, 179057674432, 179156184064, 179249641920,
  179338048000, 179421402304, 179499704832, 179572955584, 179641154560, 179704301760, 179762397184, 179815440832, 179863432704, 179906372800,
  179944261120, 179977097664, 180004882432, 180027615424, 180045296640, 180057926080, 180065503744, 180068029632, 180065503744, 180057926080,
  180045296640, 180027615424, 180004882432, 179977097664, 179944261120, 179906372800, 179863432704, 179815440832, 179762397184, 179704301760,
  179641154560, 179572955584, 179499704832, 179421402304, 179338048000, 179249641920, 179156184064, 179057674432, 178954113024, 178845499840,
  178731834880, 178613118144, 178489349632, 178360529344, 178226657280, 178087733440, 177943757824, 177794730432, 177640651264, 177481520320,
  177317337600, 177148103104, 176973816832, 176794478784, 176610088960, 176420647360, 176226153984, 176026608832, 175822011904, 175612363200,
  175397662720, 175177910464, 174953106432, 174723250624, 174488343040, 174248383680, 174003372544, 173753309632, 173498194944, 173238028480,
  172972810240, 172702540224, 172427218432, 172146844864, 171861419520, 171570942400, 171275413504, 170974832832, 170669200384, 170358516160,
  170042780160, 169721992384, 169396152832, 169065261504, 168729318400, 168388323520, 168042276864, 167691178432, 167335028224, 166973826240,
  166607572480, 166236266944, 165859909632, 165478500544, 165092039680, 164700527040, 164303962624, 163902346432, 163495678464, 163083958720,
  162667187200, 162245363904, 161818488832, 161386561984, 160949583360, 160507552960, 160060470784, 159608336832, 159151151104, 158688913600,
  158221624320, 157749283264, 157271890432, 156789445824, 156301949440, 155809401280, 155311801344, 154809149632, 154301446144, 153788690880,
  153270883840, 152748025024, 152220114432, 151687152064, 151149137920, 150606072000, 150057954304, 149504784832, 148946563584, 148383290560,
  147814965760, 147241589184, 146663160832, 146079680704, 145491148800, 144897565120, 144298929664, 143695242432, 143086503424, 142472712640,
  141853870080, 141229975744, 140601029632, 139967031744, 139327982080, 138683880640, 138034727424, 137380522432, 136721265664, 136056957120,
  135387596800, 134713184704, 134033720832, 133349205184, 132659637760, 131965018560, 131265347584, 130560624832, 129850850304, 129136024000,
  128416145920, 127691216064, 126961234432, 126226201024, 125486115840, 124740978880, 123990790144, 123235549632, 122475257344, 121709913280,
  120939517440, 120164069824, 119383570432, 118598019264, 117807416320, 117011761600, 116211055104, 115405296832, 114594486784, 113778624960,
  112957711360, 112131745984, 111300728832, 110464659904, 109623539200, 108777366720, 107926142464, 107069866432, 106208538624, 105342159040,
  104470727680, 103594244544, 102712709632, 101826122944, 100934484480, 100037794240, 99136052224, 98229258432, 97317412864, 96400515520,
  95478566400, 94551565504, 93619512832, 92682408384, 91740252160, 90793044160, 89840784384, 88883472832, 87921109504, 86953694400,
  85981227520, 85003708864, 84021138432, 83033516224, 82040842240, 81043116480, 80040338944, 79032509632, 78019628544, 77001695680,
  75978711040, 74950674624, 73917586432, 72879446464, 71836254720, 70788011200, 69734715904, 68676368832, 67612969984, 66544519360,
  65471016960, 64392462784, 63308856832, 62220199104, 61126489600, 60027728320, 58923915264, 57815050432, 56701133824, 55582165440,
  54458145280, 53329073344, 52194949632, 51055774144, 49911546880, 48762267840, 47607937024, 46448554432, 45284120064, 44114633920,
  42940096000, 41760506304, 40575864832, 39386171584, 38191426560, 36991629760, 35786781184, 34576880832, 33361928704, 32141924800,
  30916869120, 29686761664, 28451602432, 27211391424, 25966128640, 24715814080, 23460447744, 22200029632, 20934559744, 19664038080,
  18388464640, 17107839424, 15822162432, 14531433664, 13235653120, 11934820800, 10628936704, 9318000832, 8002013184, 6680973760,
  5354882560, 4023739584, 2687544832, 1346298304, 0]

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
[0, 192817379, 384915456, 576294235, 766953720, 956893915, 1146114821, 1334616441, 1522398775, 1709461823,
  1895805584, 2081430056, 2266335236, 2450521119, 2633987700, 2816734971, 2998762924, 3180071549, 3360660833, 3540530763,
  3719681324, 3898112499, 4075824271, 4252816621, 4429089530, 4604642978, 4779476943, 4953591404, 5126986340, 5299661728,
  5471617545, 5642853770, 5813370380, 5983167352, 6152244664, 6320602294, 6488240221, 6655158424, 6821356882, 6986835575,
  7151594484, 7315633590, 7478952875, 7641552323, 7803431917, 7964591642, 8125031485, 8284751432, 8443751471, 8602031592,
  8759591785, 8916432042, 9072552356, 9227952721, 9382633133, 9536593589, 9689834087, 9842354627, 9994155210, 10145235838,
  10295596516, 10445237249, 10594158044, 10742358910, 10889839857, 11036600896, 11182642041, 11327963307, 11472564710, 11616446267,
  11759607997, 11902049921, 12043772061, 12184774440, 12325057083, 12464620015, 12603463264, 12741586857, 12878990825, 13015675197,
  13151640006, 13286885284, 13421411064, 13555217381, 13688304271, 13820671769, 13952319912, 14083248738, 14213458285, 14342948591,
  14471719696, 14599771639, 14727104459, 14853718196, 14979612891, 15104788583, 15229245312, 15352983117, 15476002038, 15598302114,
  15719883383, 15840745883, 15960889651, 16080314724, 16199021136, 16317008922, 16434278115, 16550828746, 16666660845, 16781774440,
  16896169558, 17009846224, 17122804460, 17235044286, 17346565720, 17457368777, 17567453469, 17676819805, 17785467791, 17893397430,
  18000608720, 18107101657, 18212876232, 18317932432, 18422270239, 18525889630, 18628790577, 18730973047, 18832437002, 18933182396,
  19033209179, 19132517293, 19231106673, 19328977247, 19426128935, 19522561648, 19618275290, 19713269754, 19807544924, 19901100674,
  19993936867, 20086053354, 20177449974, 20268126551, 20358082898, 20447318810, 20535834067, 20623628430, 20710701680, 20797053614,
  20882684048, 20967592813, 21051779757, 21135244743, 21217987655, 21300008388, 21381306851, 21461882968, 21541736677, 21620867929,
  21699276689, 21776962935, 21853926657, 21930167857, 22005686548, 22080482756, 22154556516, 22227907876, 22300536892, 22372443630,
  22443628166, 22514090586, 22583830983, 22652849459, 22721146124, 22788721095, 22855574497, 22921706462, 22987117129, 23051806642,
  23115775151, 23179022812, 23241549787, 23303356240, 23364442342, 23424808268, 23484454195, 23543380305, 23601586787, 23659073844,
  23715841679, 23771890496, 23827220501, 23881831900, 23935724899, 23988899705, 24041356522, 24093095560, 24144117027, 24194421129,
  24244008069, 24292878048, 24341031264, 24388467912, 24435188183, 24481192264, 24526480338, 24571052583, 24614909173, 24658050276,
  24700476054, 24742186663, 24783182254, 24823462972, 24863028956, 24901880337, 24940017238, 24977439772, 25014148043, 25050142147,
  25085422169, 25119988182, 25153840250, 25186978424, 25219402745, 25251113239, 25282109922, 25312392793, 25341961841, 25370817041,
  25398958349, 25426385708, 25453099044, 25479098264, 25504383261, 25528953906, 25552810055, 25575951541, 25598378178, 25620089760,
  25641086057, 25661366817, 25680931765, 25699780601, 25717912999, 25735328607, 25752027046, 25768007907, 25783270752, 25797815114,
  25811640492, 25824746353, 25837132127, 25848797208, 25859740951, 25869962671, 25879461642, 25888237093, 25896288206, 25903614116,
  25910213906, 25916086606, 25921231186, 25925646558, 25929331568, 25932284993, 25934505537, 25935991826, 25936742401, 25936755710,
  25936030102, 25934563817, 25932354972, 25929401551, 25925701384, 25921252127, 25916051226, 25910100803, 25903403026, 25895959943,
  25887773441, 25878845452, 25869177872, 25858773280, 25847632894, 25835758541, 25823152010, 25809815054, 25795749386, 25780956685,
  25765438590, 25749196704, 25732232547, 25714547646, 25696143492, 25677021538, 25657183198, 25636629849, 25615362781, 25593383296,
  25570692656, 25547292086, 25523182771, 25498365808, 25472842305, 25446613331, 25419679916, 25392043050, 25363703684, 25334662728,
  25304921053, 25274479436, 25243338666, 25211499491, 25178962619, 25145728716, 25111798406, 25077172946, 25041854109, 25005842259,
  24969137832, 24931741105, 24893652310, 24854871752, 24815399572, 24775235865, 24734381411, 24692836206, 24650600198, 24607673287,
  24564055325, 24519746114, 24474745406, 24429053035, 24382668650, 24335591847, 24287822171, 24239359249, 24190202515, 24140351348,
  24089805212, 24038563370, 23986625468, 23933990794, 23880658425, 23826627376, 23771896597, 23716464974, 23660331486, 23603494883,
  23545953846, 23487706984, 23428752834, 23369090030, 23308716955, 23247631915, 23185833133, 23123319015, 23060087753, 22996137051,
  22931464943, 22866069274, 22799947620, 22733097774, 22665517085, 22597203193, 22528153185, 22458364332, 22387833707, 22316558243,
  22244534776, 22171759978, 22098230352, 22023942282, 21948891997, 21873075569, 21796488915, 21719127737, 21640987737, 21562064226,
  21482352306, 21401846859, 21320542530, 21238433712, 21155514536, 21071778842, 20987220168, 20901831723, 20815606449, 20728536789,
  20640614770, 20551831964, 20462179442, 20371647723, 20280226719, 20187905662, 20094673054, 20000516477, 19905422524, 19809376645,
  19712362944, 19614363934, 19515360174, 19415329819, 19314247960, 19212084899, 19109446190, 19006339755, 18902752215, 18798664586,
  18694084809, 18589010003, 18483530864, 18377473091, 18270916971, 18163859491, 18056297599, 17948228199, 17839648154, 17730554281,
  17620943355, 17510806200, 17400145404, 17288957598, 17177239366, 17064987240, 16952197701, 16838860986, 16724979668, 16610550065,
  16495568453, 16380031022, 16263927451, 16147260299, 16030025602, 15912219304, 15793837298, 15674875407, 15555329389, 15435194927,
  15314460707, 15193129203, 15071195876, 14948656107, 14825505196, 14701738362, 14577438511, 14452674021, 14327263554, 14201216722,
  14074513246, 13947147625, 13819129647, 13690438224, 13561067563, 13431106780, 13300454683, 13169105091, 13037051728, 12904288156,
  12770807820, 12636604042, 12501687121, 12366032893, 12229634237, 12092483837, 11954592248, 11815933789, 11676500671, 11536303602,
  11395315644, 11253585990, 11111067780, 10967732760, 10823571924, 10678575994, 10532735474, 10386061474, 10238523083, 10090110019,
  9940811742, 9790617371, 9639538218, 9487540269, 9334611667, 9180740224, 9025947682, 8870204891, 8713446468, 8555712961,
  8396977898, 8237204164, 8076417618, 7914558100, 7751661034, 7587652025, 7422552273, 7256332987, 7088973345, 6920457436,
  6750760987, 6579858521, 6407731140, 6234355210, 6059706232, 5883760481, 5706485646, 5527877691, 5347881285, 5166464599,
  4983594074, 4799233977, 4613346114, 4425890704, 4236824192, 4046101153, 3853672248, 3659496031, 3463500638, 3265624271,
  3065799901, 2863954006, 2660005897, 2453867148, 2245439199, 2034616488, 1821267922, 1605252535, 1386408225, 1164545406,
  939441557, 710825018, 478364010, 241638068, 0]

private def eVec130 : List Nat :=
[0, 8545886, 17065163, 25557599, 34022968, 42461041, 50871594, 59254402, 67609244, 75935900,
  84234151, 92503780, 100744572, 108956312, 117138790, 125291794, 133415116, 141508548, 149571886, 157604926,
  165607465, 173579304, 181520243, 189430086, 197308637, 205155703, 212971092, 220754615, 228506082, 236225307,
  243912106, 251566296, 259187695, 266776125, 274331406, 281853365, 289341826, 296796618, 304217570, 311604514,
  318957283, 326275712, 333559638, 340808899, 348023337, 355202794, 362347114, 369456143, 376529730, 383567723,
  390569975, 397536339, 404466670, 411360826, 418218665, 425040049, 431824840, 438572902, 445284102, 451958309,
  458595391, 465195222, 471757674, 478282623, 484769947, 491219524, 497631236, 504004965, 510340596, 516638015,
  522897111, 529117774, 535299894, 541443367, 547548086, 553613951, 559640858, 565628709, 571577407, 577486855,
  583356960, 589187630, 594978773, 600730301, 606442126, 612114165, 617746332, 623338546, 628890727, 634402796,
  639874677, 645306293, 650697573, 656048444, 661358835, 666628679, 671857908, 677046458, 682194265, 687301266,
  692367402, 697392615, 702376845, 707320040, 712222143, 717083104, 721902871, 726681395, 731418629, 736114526,
  740769042, 745382134, 749953760, 754483880, 758972456, 763419451, 767824829, 772188557, 776510601, 780790931,
  785029516, 789226329, 793381343, 797494533, 801565874, 805595344, 809582922, 813528588, 817432323, 821294112,
  825113937, 828891785, 832627642, 836321498, 839973341, 843583164, 847150957, 850676715, 854160432, 857602105,
  861001731, 864359308, 867674838, 870948320, 874179757, 877369153, 880516513, 883621842, 886685149, 889706445,
  892685743, 895623057, 898518407, 901371812, 904183293, 906952874, 909680583, 912366448, 915010498, 917612766,
  920173287, 922692096, 925169233, 927604737, 929998650, 932351016, 934661880, 936931290, 939159294, 941345944,
  943491292, 945595392, 947658300, 949680072, 951660768, 953600448, 955499174, 957357009, 959174018, 960950266,
  962685823, 964380756, 966035136, 967649034, 969222524, 970755679, 972248576, 973701290, 975113900, 976486484,
  977819123, 979111898, 980364892, 981578188, 982751871, 983886027, 984980741, 986036102, 987052199, 988029121,
  988966958, 989865803, 990725747, 991546885, 992329309, 993073116, 993778400, 994445259, 995073790, 995664091,
  996216262, 996730401, 997206610, 997644989, 998045641, 998408668, 998734172, 999022259, 999273031, 999486595,
  999663056, 999802520, 999905093, 999970884, 1000000000, 999992549, 999948640, 999868383, 999751888, 999599263,
  999410622, 999186073, 998925730, 998629704, 998298108, 997931054, 997528655, 997091025, 996618278, 996110528,
  995567889, 994990477, 994378406, 993731791, 993050749, 992335396, 991585847, 990802219, 989984628, 989133192,
  988248028, 987329253, 986376984, 985391339, 984372435, 983320392, 982235327, 981117358, 979966604, 978783184,
  977567215, 976318817, 975038109, 973725210, 972380238, 971003313, 969594554, 968154080, 966682011, 965178465,
  963643563, 962077424, 960480166, 958851910, 957192775, 955502881, 953782346, 952031406, 950250296, 948439247,
  946598490, 944728254, 942828764, 940900246, 938942924, 936957018, 934942749, 932900335, 930829993, 928731937,
  926606380, 924453534, 922273610, 920066814, 917833354, 915573436, 913287262, 910975034, 908636954, 906273219,
  903884027, 901469574, 899030055, 896565662, 894076586, 891563017, 889025144, 886463154, 883877232, 881267562,
  878634327, 875977709, 873297886, 870595038, 867869342, 865120973, 862350106, 859556914, 856741569, 853904241,
  851045099, 848164310, 845262043, 842338461, 839393728, 836428008, 833441462, 830434250, 827406531, 824358462,
  821290201, 818201903, 815093721, 811965808, 808818317, 805651399, 802465201, 799259874, 796035563, 792792415,
  789530575, 786250187, 782951393, 779634335, 776299154, 772945988, 769574976, 766186256, 762779963, 759356234,
  755915201, 752456998, 748981757, 745489610, 741980686, 738455114, 734913022, 731354538, 727779787, 724188895,
  720581986, 716959183, 713320608, 709666383, 705996627, 702311462, 698611004, 694895372, 691164682, 687419050,
  683658591, 679883420, 676093649, 672289390, 668470756, 664637856, 660790801, 656929699, 653054659, 649165787,
  645263189, 641346973, 637417242, 633474100, 629517650, 625547995, 621565237, 617569476, 613560812, 609539344,
  605505172, 601458392, 597399101, 593327397, 589243374, 585147127, 581038750, 576918337, 572785979, 568641770,
  564485800, 560318159, 556138938, 551948225, 547746108, 543532677, 539319246, 535105815, 530892384, 526678953,
  522465522, 518252091, 514038660, 509825229, 505611798, 501398367, 497184936, 492971505, 488758074, 484544643,
  480331212, 476117781, 471904350, 467690919, 463477488, 459264057, 455050626, 450837195, 446623764, 442410333,
  438196902, 433983471, 429770040, 425556609, 421343178, 417129747, 412916316, 408702885, 404489454, 400276023,
  396062592, 391849161, 387635730, 383422299, 379208868, 374995437, 370782006, 366568575, 362355144, 358141713,
  353928282, 349714851, 345501420, 341287989, 337074558, 332861127, 328647696, 324434264, 320220832, 316007400,
  311793968, 307580536, 303367104, 299153672, 294940240, 290726808, 286513376, 282299944, 278086512, 273873080,
  269659648, 265446216, 261232784, 257019352, 252805920, 248592488, 244379056, 240165624, 235952192, 231738760,
  227525328, 223311896, 219098464, 214885032, 210671600, 206458168, 202244736, 198031304, 193817872, 189604440,
  185391008, 181177576, 176964144, 172750712, 168537280, 164323848, 160110416, 155896984, 151683552, 147470120,
  143256688, 139043256, 134829824, 130616392, 126402960, 122189528, 117976096, 113762664, 109549232, 105335800,
  101122368, 96908936, 92695504, 88482072, 84268640, 80055208, 75841776, 71628344, 67414912, 63201480,
  58988048, 54774616, 50561184, 46347752, 42134320, 37920888, 33707456, 29494024, 25280592, 21067160,
  16853728, 12640296, 8426864, 4213432, 0]

private def u130 : List Nat :=
[0, 192817380, 384915457, 576294236, 766953721, 956893916, 1146114822, 1334616442, 1522398776, 1709461824,
  1895805586, 2081430058, 2266335238, 2450521121, 2633987702, 2816734973, 2998762926, 3180071551, 3360660835, 3540530766,
  3719681327, 3898112502, 4075824274, 4252816624, 4429089533, 4604642981, 4779476946, 4953591407, 5126986343, 5299661732,
  5471617549, 5642853774, 5813370384, 5983167356, 6152244668, 6320602298, 6488240225, 6655158428, 6821356886, 6986835580,
  7151594489, 7315633595, 7478952880, 7641552328, 7803431922, 7964591647, 8125031490, 8284751437, 8443751476, 8602031597,
  8759591791, 8916432048, 9072552362, 9227952727, 9382633139, 9536593595, 9689834093, 9842354633, 9994155216, 10145235844,
  10295596522, 10445237256, 10594158051, 10742358917, 10889839864, 11036600903, 11182642048, 11327963314, 11472564717, 11616446274,
  11759608004, 11902049928, 12043772068, 12184774448, 12325057091, 12464620023, 12603463272, 12741586865, 12878990833, 13015675205,
  13151640014, 13286885292, 13421411072, 13555217389, 13688304279, 13820671777, 13952319921, 14083248747, 14213458294, 14342948600,
  14471719705, 14599771648, 14727104468, 14853718205, 14979612900, 15104788592, 15229245321, 15352983126, 15476002047, 15598302123,
  15719883393, 15840745893, 15960889661, 16080314734, 16199021146, 16317008932, 16434278125, 16550828756, 16666660855, 16781774450,
  16896169568, 17009846234, 17122804470, 17235044296, 17346565730, 17457368787, 17567453479, 17676819816, 17785467802, 17893397441,
  18000608731, 18107101668, 18212876243, 18317932443, 18422270250, 18525889641, 18628790588, 18730973058, 18832437013, 18933182407,
  19033209190, 19132517304, 19231106684, 19328977258, 19426128946, 19522561659, 19618275302, 19713269766, 19807544936, 19901100686,
  19993936879, 20086053366, 20177449986, 20268126563, 20358082910, 20447318822, 20535834079, 20623628442, 20710701692, 20797053626,
  20882684060, 20967592825, 21051779769, 21135244755, 21217987667, 21300008400, 21381306863, 21461882980, 21541736689, 21620867941,
  21699276701, 21776962947, 21853926670, 21930167870, 22005686561, 22080482769, 22154556529, 22227907889, 22300536905, 22372443643,
  22443628179, 22514090599, 22583830996, 22652849472, 22721146137, 22788721108, 22855574510, 22921706475, 22987117142, 23051806655,
  23115775164, 23179022825, 23241549800, 23303356253, 23364442355, 23424808281, 23484454208, 23543380318, 23601586800, 23659073857,
  23715841692, 23771890509, 23827220514, 23881831913, 23935724912, 23988899718, 24041356535, 24093095573, 24144117040, 24194421142,
  24244008082, 24292878061, 24341031277, 24388467925, 24435188196, 24481192277, 24526480351, 24571052596, 24614909186, 24658050289,
  24700476067, 24742186676, 24783182267, 24823462985, 24863028969, 24901880350, 24940017251, 24977439785, 25014148056, 25050142160,
  25085422182, 25119988195, 25153840263, 25186978437, 25219402758, 25251113252, 25282109935, 25312392806, 25341961854, 25370817054,
  25398958362, 25426385721, 25453099057, 25479098277, 25504383274, 25528953919, 25552810068, 25575951554, 25598378191, 25620089773,
  25641086070, 25661366830, 25680931778, 25699780614, 25717913012, 25735328620, 25752027059, 25768007920, 25783270765, 25797815127,
  25811640505, 25824746366, 25837132140, 25848797221, 25859740964, 25869962684, 25879461655, 25888237106, 25896288219, 25903614129,
  25910213919, 25916086619, 25921231199, 25925646571, 25929331581, 25932285006, 25934505550, 25935991839, 25936742414, 25936755723,
  25936030115, 25934563830, 25932354985, 25929401564, 25925701397, 25921252140, 25916051239, 25910100816, 25903403039, 25895959956,
  25887773454, 25878845465, 25869177885, 25858773293, 25847632907, 25835758554, 25823152023, 25809815067, 25795749399, 25780956698,
  25765438603, 25749196717, 25732232559, 25714547658, 25696143504, 25677021550, 25657183210, 25636629861, 25615362793, 25593383308,
  25570692668, 25547292098, 25523182783, 25498365820, 25472842317, 25446613343, 25419679928, 25392043062, 25363703696, 25334662740,
  25304921065, 25274479448, 25243338678, 25211499503, 25178962631, 25145728728, 25111798418, 25077172958, 25041854121, 25005842271,
  24969137844, 24931741117, 24893652321, 24854871763, 24815399583, 24775235876, 24734381422, 24692836217, 24650600209, 24607673298,
  24564055336, 24519746125, 24474745417, 24429053046, 24382668661, 24335591858, 24287822182, 24239359260, 24190202526, 24140351359,
  24089805223, 24038563381, 23986625479, 23933990805, 23880658436, 23826627387, 23771896608, 23716464984, 23660331496, 23603494893,
  23545953856, 23487706994, 23428752844, 23369090040, 23308716965, 23247631925, 23185833143, 23123319025, 23060087763, 22996137061,
  22931464953, 22866069284, 22799947630, 22733097784, 22665517095, 22597203203, 22528153195, 22458364342, 22387833716, 22316558252,
  22244534785, 22171759987, 22098230361, 22023942291, 21948892006, 21873075578, 21796488924, 21719127746, 21640987746, 21562064235,
  21482352315, 21401846868, 21320542539, 21238433721, 21155514545, 21071778851, 20987220177, 20901831732, 20815606457, 20728536797,
  20640614778, 20551831972, 20462179450, 20371647731, 20280226727, 20187905670, 20094673062, 20000516485, 19905422532, 19809376653,
  19712362952, 19614363942, 19515360182, 19415329827, 19314247968, 19212084907, 19109446198, 19006339762, 18902752222, 18798664593,
  18694084816, 18589010010, 18483530871, 18377473098, 18270916978, 18163859498, 18056297606, 17948228206, 17839648161, 17730554288,
  17620943362, 17510806207, 17400145411, 17288957605, 17177239373, 17064987246, 16952197707, 16838860992, 16724979674, 16610550071,
  16495568459, 16380031028, 16263927457, 16147260305, 16030025608, 15912219310, 15793837304, 15674875413, 15555329395, 15435194933,
  15314460713, 15193129209, 15071195882, 14948656112, 14825505201, 14701738367, 14577438516, 14452674026, 14327263559, 14201216727,
  14074513251, 13947147630, 13819129652, 13690438229, 13561067568, 13431106785, 13300454688, 13169105096, 13037051733, 12904288161,
  12770807825, 12636604046, 12501687125, 12366032897, 12229634241, 12092483841, 11954592252, 11815933793, 11676500675, 11536303606,
  11395315648, 11253585994, 11111067784, 10967732764, 10823571928, 10678575998, 10532735478, 10386061478, 10238523087, 10090110023,
  9940811745, 9790617374, 9639538221, 9487540272, 9334611670, 9180740227, 9025947685, 8870204894, 8713446471, 8555712964,
  8396977901, 8237204167, 8076417621, 7914558103, 7751661037, 7587652028, 7422552276, 7256332990, 7088973347, 6920457438,
  6750760989, 6579858523, 6407731142, 6234355212, 6059706234, 5883760483, 5706485648, 5527877693, 5347881287, 5166464601,
  4983594076, 4799233979, 4613346116, 4425890706, 4236824194, 4046101155, 3853672249, 3659496032, 3463500639, 3265624272,
  3065799902, 2863954007, 2660005898, 2453867149, 2245439200, 2034616489, 1821267923, 1605252536, 1386408226, 1164545407,
  939441558, 710825019, 478364011, 241638069, 0]

private def c170_out : List Nat :=
[0, 166750763, 332880758, 498389822, 663277790, 827544495, 991189769, 1154213441, 1316615337, 1478395281,
  1639553095, 1800088597, 1960001602, 2119291922, 2277959366, 2436003738, 2593424840, 2750222468, 2906396414, 3061946466,
  3216872406, 3371174011, 3524851052, 3677903294, 3830330495, 3982132407, 4133308773, 4283859328, 4433783818, 4583082001,
  4731753647, 4879798540, 5027216476, 5174007260, 5320170707, 5465706642, 5610614900, 5754895326, 5898547774, 6041572106,
  6183968195, 6325735922, 6466875177, 6607385859, 6747267874, 6886521136, 7025145569, 7163141103, 7300507677, 7437245236,
  7573353733, 7708833129, 7843683392, 7977904497, 8111496426, 8244459168, 8376792717, 8508497075, 8639572250, 8770018254,
  8899835106, 9029022831, 9157581459, 9285511024, 9412811567, 9539483134, 9665525774, 9790939542, 9915724498, 10039880706,
  10163408235, 10286307158, 10408577550, 10530219492, 10651233070, 10771618371, 10891375487, 11010504512, 11129005543, 11246878680,
  11364124027, 11480741690, 11596731777, 11712094399, 11826829669, 11940937702, 12054418615, 12167272528, 12279499561, 12391099836,
  12502073476, 12612420607, 12722141353, 12831235842, 12939704201, 13047546558, 13154763041, 13261353779, 13367318901, 13472658536,
  13577372814, 13681461863, 13784925811, 13887764785, 13989978912, 14091568319, 14192533130, 14292873469, 14392589461, 14491681236,
  14590148921, 14687992641, 14785212519, 14881808675, 14977781226, 15073130287, 15167855968, 15261958381, 15355437632, 15448293825,
  15540527059, 15632137430, 15723125028, 15813489939, 15903232245, 15992352024, 16080849347, 16168724281, 16255976887, 16342607221,
  16428615333, 16514001268, 16598765064, 16682906754, 16766426366, 16849323919, 16931599427, 17013252895, 17094284320, 17174693693,
  17254480995, 17333646200, 17412189273, 17490110169, 17567408835, 17644085208, 17720139215, 17795570774, 17870379792, 17944566166,
  18018129781, 18091070511, 18163388219, 18235082754, 18306153953, 18376601641, 18446425630, 18515625717, 18584201685, 18652153303,
  18719480324, 18786182486, 18852259511, 18917711103, 18982536951, 19046736723, 19110310071, 19173256626, 19235576001, 19297267787,
  19358331555, 19418766852, 19478573203, 19537750109, 19596297044, 19654213457, 19711498769, 19768152372, 19824173629, 19879561871,
  19934316395, 19988436465, 20041921306, 20094770105, 20146982008, 20198556116, 20249491484, 20299787117, 20349441967, 20398454927,
  20446824828, 20494550431, 20541630422, 20588063404, 20633847883, 20678982259, 20723464798, 20767297054, 20810480561, 20853017195,
  20894908982, 20936157381, 20976763831, 21016729728, 21056056473, 21094745447, 21132798014, 21170215517, 21206999256, 21243150535,
  21278670641, 21313560840, 21347822381, 21381456465, 21414464248, 21446846921, 21478605709, 21509741710, 21540255973, 21570149640,
  21599423804, 21628079568, 21656118156, 21683540574, 21710347780, 21736540742, 21762120464, 21787087874, 21811443879, 21835189367,
  21858325206, 21880852244, 21902771340, 21924083331, 21944789005, 21964889129, 21984384481, 22003275819, 22021563943, 22039249568,
  22056333296, 22072815769, 22088697611, 22103979974, 22118662979, 22132747218, 22146233261, 22159121659, 22171412939, 22183107608,
  22194206150, 22204709029, 22214616651, 22223929434, 22232647776, 22240772051, 22248302610, 22255239783, 22261583838, 22267335059,
  22272493706, 22277060015, 22281034198, 22284416405, 22287206801, 22289405527, 22291012698, 22292028404, 22292452711, 22292285659,
  22291527263, 22290177471, 22288236245, 22285703521, 22282579209, 22278863191, 22274555322, 22269655945, 22264165803, 22258084569,
  22251411973, 22244147629, 22236291119, 22227842086, 22218800051, 22209164504, 22198935462, 22188112345, 22176694543, 22164681410,
  22152072267, 22138866401, 22125063063, 22110661569, 22095661096, 22080060786, 22063859742, 22047057133, 22029651984, 22011643278,
  21993030068, 21973811254, 21953986031, 21933553324, 21912511897, 21890860469, 21868597712, 21845722250, 21822232779, 21798127822,
  21773405850, 21748065281, 21722104478, 21695521880, 21668315735, 21640484231, 21612025496, 21582937796, 21553219236, 21522867547,
  21491880712, 21460256570, 21427992755, 21395087065, 21361536959, 21327340118, 21292493799, 21256995400, 21220842165, 21184031231,
  21146559658, 21108424381, 21069622202, 21030149831, 20990003858, 20949180748, 20907676849, 20865488338, 20822611391, 20779041882,
  20734775519, 20689807840, 20644134198, 20597749747, 20550649437, 20502827989, 20454279888, 20404999361, 20354980424, 20304216704,
  20252701502, 20200427763, 20147388040, 20093574453, 20038978647, 19983591734, 19927404256, 19870406036, 19812586125, 19753932679,
  19694432803, 19634072360, 19572835687, 19510705239, 19447661059, 19383679122, 19319309384, 19254550105, 19189461124, 19124069687,
  19058281373, 18992094379, 18925502616, 18858508509, 18791110199, 18723305806, 18655093429, 18586466761, 18517428253, 18447975944,
  18378107853, 18307821978, 18237111773, 18165970609, 18094405528, 18022423657, 17950004385, 17877140853, 17803849608, 17730123759,
  17655965845, 17581397556, 17506383115, 17430915379, 17354996840, 17278634925, 17201817429, 17124541923, 17046805937, 16968606994,
  16889942574, 16810815232, 16731222418, 16651156380, 16570614461, 16489599248, 16408108054, 16326148798, 16243708099, 16160766969,
  16077333348, 15993404351, 15909070672, 15824158007, 15738746639, 15652833554, 15566415695, 15479489964, 15392053220, 15304102279,
  15215633910, 15126638936, 15037119940, 14947073551, 14856496348, 14765384861, 14673735566, 14581538698, 14488796825, 14395506262,
  14301663280, 14207264066, 14112298295, 14016768522, 13920670778, 13824001004, 13726755087, 13628928847, 13530518036, 13431518334,
  13331918422, 13231720768, 13130920829, 13029513981, 12927495519, 12824860656, 12721692294, 12618058804, 12513778843, 12408862017,
  12303288042, 12197051411, 12090161905, 11982598430, 11874355186, 11765521283, 11655995521, 11545771713, 11434843576, 11323204665,
  11210848417, 11097768147, 10983974144, 10869442238, 10754165299, 10638136002, 10521364892, 10403826281, 10285512369, 10166433855,
  10046563791, 9925951359, 9804549690, 9682330517, 9559284824, 9435403321, 9310676499, 9185115456, 9058689268, 8931387640,
  8803200017, 8674115505, 8544145400, 8413255672, 8281434449, 8148669526, 8014982626, 7880344582, 7744689991, 7608059383,
  7470426263, 7331753495, 7192066916, 7051306342, 6909507172, 6766594984, 6622590952, 6477466255, 6331200040, 6183776365,
  6035170922, 5885358197, 5734319256, 5582030423, 5428467155, 5273605681, 5117413642, 4959886948, 4800970211, 4640631541,
  4478837314, 4315551724, 4150736499, 3984351774, 3816353901, 3646697351, 3475332674, 3302218297, 3127282216, 2950462475,
  2771691866, 2590896663, 2407995940, 2222900996, 2035512945, 1845725835, 1653408094, 1458418161, 1260593165, 1059742498,
  855642206, 648018480, 436535960, 220767018, 0]

private def c171_out : List Nat :=
[0, 160862556, 321128043, 480796407, 639867588, 798341524, 956218148, 1113497392, 1270179181, 1426263438,
  1581750080, 1736639021, 1890930170, 2044623430, 2197718700, 2350215873, 2502114837, 2653415473, 2804117655, 2954221253,
  3103726127, 3252632131, 3400939110, 3548646902, 3695755334, 3842264242, 3988173473, 4133482882, 4278192334, 4422301707,
  4565810887, 4708719769, 4851028254, 4992736252, 5133843682, 5274350468, 5414256544, 5553561849, 5692266331, 5830369944,
  5967872649, 6104774414, 6241075213, 6376775026, 6511873840, 6646371648, 6780268449, 6913564247, 7046259051, 7178352878,
  7309845748, 7440737689, 7571028734, 7700718919, 7829808286, 7958296882, 8086184758, 8213471969, 8340158575, 8466244639,
  8591730229, 8716615416, 8840900275, 8964584885, 9087669328, 9210153689, 9332038056, 9453322522, 9574007181, 9694092131,
  9813577472, 9932463306, 10050749740, 10168436882, 10285524841, 10402013729, 10517903659, 10633194746, 10747887106, 10861980858,
  10975476122, 11088373018, 11200671669, 11312372197, 11423474726, 11533979381, 11643886286, 11753195567, 11861907350, 11970021760,
  12077538924, 12184458967, 12290782015, 12396508193, 12501637626, 12606170438, 12710106752, 12813446691, 12916190376, 13018337927,
  13119889463, 13220845101, 13321204957, 13420969145, 13520137777, 13618710963, 13716688814, 13814071444, 13910858963, 14007051480,
  14102649100, 14197651925, 14292060052, 14385873576, 14479092587, 14571717174, 14663747422, 14755183412, 14846025220, 14936272916,
  15025926566, 15114986231, 15203451967, 15291323824, 15378601846, 15465286072, 15551376535, 15636873262, 15721776273, 15806085582,
  15889801196, 15972923117, 16055451340, 16137385854, 16218726638, 16299473664, 16379626895, 16459186287, 16538151788, 16616523335,
  16694300857, 16771484273, 16848073493, 16924068418, 16999468937, 17074274929, 17148486264, 17222102800, 17295124383, 17367550847,
  17439382015, 17510617697, 17581257690, 17651301777, 17720749730, 17789601304, 17857856240, 17925514266, 17992575093, 18059038416,
  18124903914, 18190171250, 18254840068, 18318909994, 18382380636, 18445251582, 18507522400, 18569192638, 18630261823, 18690729458,
  18750595024, 18809857976, 18868517745, 18926573735, 18984025323, 19040871857, 19097112654, 19152747001, 19207774151, 19262193323,
  19316003698, 19369204419, 19421794587, 19473773261, 19525139451, 19575892119, 19626030174, 19675552466, 19724457783, 19772744846,
  19820412299, 19867458703, 19913882526, 19959682128, 20004855739, 20049404761, 20093330579, 20136634560, 20179318412, 20221383993,
  20262832597, 20303665501, 20343883939, 20383489151, 20422482360, 20460864769, 20498637565, 20535801890, 20572358894, 20608309708,
  20643655446, 20678397204, 20712536031, 20746072934, 20779008954, 20811345167, 20843082523, 20874221925, 20904764370, 20934710807,
  20964062195, 20992819613, 21020983926, 21048555952, 21075536518, 21101926490, 21127726657, 21152937791, 21177560643, 21201595946,
  21225044414, 21247906771, 21270183723, 21291875926, 21312984017, 21333508644, 21353450435, 21372810061, 21391588112, 21409785062,
  21427401429, 21444437712, 21460894936, 21476773101, 21492072678, 21506794116, 21520937844, 21534504271, 21547493784, 21559906750,
  21571743515, 21583004368, 21593689614, 21603799534, 21613334388, 21622294415, 21630679832, 21638490796, 21645727480, 21652390033,
  21658478583, 21663993233, 21668934026, 21673301020, 21677094249, 21680313723, 21682959428, 21685031326, 21686529354, 21687453424,
  21687803382, 21687579090, 21686780385, 21685407076, 21683458947, 21680935755, 21677837743, 21674165552, 21669918759, 21665097001,
  21659699796, 21653726635, 21647177068, 21640050525, 21632346404, 21624064629, 21615204532, 21605765412, 21595746537, 21585147141,
  21573966424, 21562203551, 21549857753, 21536928123, 21523413719, 21509313561, 21494626736, 21479352187, 21463488816, 21447035596,
  21429991347, 21412355184, 21394125953, 21375302342, 21355882993, 21335866502, 21315251418, 21294036363, 21272219787, 21249800087,
  21226775609, 21203144645, 21178905563, 21154056541, 21128595698, 21102521094, 21075830927, 21048523233, 21020595680, 20992046185,
  20962872522, 20933072261, 20902643138, 20871582550, 20839888116, 20807557034, 20774586641, 20740974123, 20706716560, 20671810955,
  20636254186, 20600043002, 20563174059, 20525643894, 20487448920, 20448585434, 20409049564, 20368837438, 20327944881, 20286367556,
  20244100957, 20201140392, 20157480975, 20113117614, 20068044992, 20022257557, 19975749500, 19928514804, 19880547064, 19831839551,
  19782385184, 19732176490, 19681205567, 19629464041, 19576943008, 19523632998, 19469523825, 19414604536, 19358863289, 19302287197,
  19244862138, 19186572473, 19127400691, 19067326884, 19006327099, 18944941244, 18883167588, 18821004391, 18758511492, 18695716137,
  18632523905, 18568932993, 18504937312, 18440539287, 18375737059, 18310528748, 18244912453, 18178881867, 18112439441, 18045583214,
  17978311205, 17910621412, 17842507289, 17773962207, 17704993209, 17635607420, 17565784230, 17495516780, 17424821618, 17353691851,
  17282130019, 17210157812, 17137739454, 17064867800, 16991545343, 16917779510, 16843558097, 16768878673, 16693738769, 16618135908,
  16542067570, 16465536310, 16388539579, 16311069623, 16233123786, 16154704656, 16075809544, 15996446370, 15916601753, 15836256705,
  15755419166, 15674086252, 15592348655, 15510032072, 15427216786, 15343899783, 15260078006, 15175748358, 15090907697, 15005552838,
  14919680551, 14833281659, 14746358745, 14658908438, 14570927317, 14482411912, 14393358699, 14303757913, 14213612122, 14122917641,
  14031670741, 13939867610, 13847497921, 13754564230, 13661062568, 13566988876, 13472339041, 13377108883, 13281294154, 13184890534,
  13087886704, 12990285132, 12892081275, 12793270509, 12693848129, 12593809349, 12493237069, 12392199661, 12290515782, 12188195038,
  12085217145, 11981576596, 11877283172, 11772315779, 11666668617, 11560430796, 11453501116, 11345873391, 11237541336, 11128498507,
  11018738341, 10908254153, 10797056232, 10685120408, 10572439551, 10459006336, 10344831309, 10229888780, 10114170950, 9997688518,
  9880414536, 9762398186, 9643592599, 9523969508, 9403519897, 9282234476, 9160103736, 9037138775, 8913308669, 8788603123,
  8663011582, 8536523152, 8409149129, 8280855483, 8151630342, 8021461501, 7890370684, 7758328722, 7625270214, 7491235688,
  7356198650, 7220121965, 7083031468, 6944866976, 6805663888, 6665347782, 6523939832, 6381411217, 6237741084, 6092913491,
  5946904130, 5799687487, 5651244628, 5501551877, 5350584691, 5198319299, 5044723342, 4889792730, 4733472075, 4575729487,
  4416531342, 4255841834, 4093622691, 3929834048, 3764432257, 3597371790, 3428603195, 3258084900, 3085744902, 2911521243,
  2735346716, 2557147595, 2376842954, 2194344092, 2009552123, 1822361095, 1632639436, 1440245585, 1245016671, 1046762086,
  845257876, 640230232, 431343795, 218170936, 0]

private def c172_m0 : List Nat :=
[0, 159349043, 318106985, 476273777, 633849369, 790833704, 947226723, 1103028362, 1258238552, 1412857219,
  1566884284, 1720319664, 1873163268, 2025415001, 2177074762, 2328142443, 2478617928, 2628501096, 2777791817, 2926489953,
  3074595357, 3222107874, 3369027356, 3515353665, 3661086671, 3806226253, 3950772299, 4094724710, 4238083393, 4380848264,
  4523019245, 4664596267, 4805579267, 4945968190, 5085762987, 5224963616, 5363570042, 5501582236, 5639000175, 5775823844,
  5912053232, 6047688335, 6182729153, 6317175694, 6451027971, 6584286000, 6716949805, 6849019413, 6980494858, 7111376178,
  7241663417, 7371356622, 7500455845, 7628961143, 7756872576, 7884190209, 8010914110, 8137044351, 8262581006, 8387524155,
  8511873880, 8635630266, 8758793402, 8881363378, 9003340289, 9124724233, 9245515309, 9365713620, 9485319270, 9604332365,
  9722753016, 9840581334, 9957817431, 10074461422, 10190513422, 10305973549, 10420841921, 10535118658, 10648803882, 10761897714,
  10874400277, 10986311694, 11097632089, 11208361587, 11318500313, 11428048392, 11537005949, 11645373108, 11753149995, 11860336734,
  11966933448, 12072940262, 12178357297, 12283184676, 12387422519, 12491070946, 12594130076, 12696600026, 12798480911, 12899772845,
  13000475940, 13100590306, 13200116051, 13299053281, 13397402102, 13495162624, 13592334954, 13688919194, 13784915444, 13880323801,
  13975144357, 14069377201, 14163022418, 14256080091, 14348550299, 14440433117, 14531728614, 14622436856, 14712557901, 14802091804,
  14891038614, 14979398374, 15067171123, 15154356892, 15240955707, 15326967588, 15412392548, 15497230594, 15581481726, 15665145939,
  15748223220, 15830713550, 15912616902, 15993933239, 16074662518, 16154804687, 16234359685, 16313327443, 16391707881, 16469500911,
  16546706436, 16623324347, 16699354527, 16774796847, 16849651169, 16923917343, 16997595208, 17070684590, 17143185304, 17215097152,
  17286419924, 17357153395, 17427297329, 17496851473, 17565815562, 17634189315, 17701972437, 17769164615, 17835765521, 17901774810,
  17967192119, 18032017068, 18096249258, 18159888269, 18222933664, 18285384984, 18347241748, 18408503454, 18469169576, 18529239565,
  18588712845, 18647588815, 18705866846, 18763546280, 18820626431, 18877106580, 18932985977, 18988263835, 19042939332, 19097011608,
  19150479761, 19203342846, 19255599872, 19307249799, 19358291534, 19408723927, 19458545766, 19507755771, 19556352588, 19604334781,
  19651700820, 19698449069, 19744577763, 19790088269, 19834981937, 19879260098, 19922924066, 19965975495, 20008416188, 20050247389,
  20091470323, 20132086173, 20172096129, 20211501364, 20250303033, 20288502274, 20326100179, 20363097851, 20399496374, 20435296813,
  20470500217, 20505107590, 20539119892, 20572538118, 20605363298, 20637596337, 20669238096, 20700289525, 20730751529, 20760625024,
  20789911045, 20818610414, 20846723906, 20874252306, 20901196438, 20927557051, 20953334874, 20978530618, 21003144976, 21027178622,
  21050632241, 21073506498, 21095802011, 21117519378, 21138659208, 21159222092, 21179208662, 21198619471, 21217454956, 21235715599,
  21253401862, 21270514732, 21287054176, 21303020628, 21318414503, 21333236195, 21347486078, 21361164506, 21374271811, 21386808306,
  21398774247, 21410169905, 21420995530, 21431251349, 21440937569, 21450054375, 21458601894, 21466580266, 21473989611, 21480830026,
  21487101584, 21492804299, 21497938199, 21502503288, 21506499548, 21509926937, 21512785388, 21515074810, 21516795087, 21517946039,
  21518527501, 21518539282, 21517981165, 21516852908, 21515154242, 21512885382, 21510046939, 21506638465, 21502659572, 21498109756,
  21492988483, 21487295280, 21481029554, 21474190681, 21466778559, 21458792499, 21450231779, 21441095646, 21431383312, 21421093957,
  21410226726, 21398780830, 21386755342, 21374149301, 21360961707, 21347191629, 21332837992, 21317899680, 21302375648, 21286264699,
  21269565929, 21252278167, 21234400084, 21215930307, 21196867417, 21177209948, 21156956506, 21136105526, 21114655393, 21092604439,
  21069950943, 21046693259, 21022829553, 20998357933, 20973276446, 20947583278, 20921276455, 20894353635, 20866812725, 20838651490,
  20809867492, 20780458457, 20750421775, 20719755057, 20688455495, 20656520420, 20623947012, 20590732345, 20556873418, 20522367105,
  20487210152, 20451399212, 20414930821, 20377801392, 20340007220, 20301544434, 20262409162, 20222597232, 20182104310, 20140925894,
  20099057298, 20056493642, 20013229842, 19969260590, 19924580343, 19879183305, 19833063470, 19786214449, 19738629530, 19690301649,
  19641223355, 19591386770, 19540783545, 19489404805, 19437241111, 19384282313, 19330517499, 19275934871, 19220521593, 19164263602,
  19107145323, 19049149324, 18990255786, 18930440869, 18870241587, 18809656235, 18748683082, 18687320388, 18625627992, 18563633140,
  18501241411, 18438451002, 18375255824, 18311658302, 18247656577, 18183248769, 18118432977, 18053202894, 17987560971, 17921505247,
  17855033741, 17788144451, 17720830831, 17653086252, 17584917757, 17516332471, 17447309784, 17377842837, 17307948178, 17237618914,
  17166857585, 17095685881, 17024068026, 16951996875, 16879474921, 16806509591, 16733088681, 16659209760, 16584870359, 16510068001,
  16434800166, 16359069409, 16282873181, 16206203728, 16129058394, 16051439767, 15973345158, 15894782487, 15815738373, 15736193828,
  15656156792, 15575624381, 15494687287, 15413171207, 15331156424, 15248639924, 15165618650, 15082089505, 14998049347, 14913494991,
  14828423207, 14742824818, 14656702407, 14570052603, 14482871985, 14395157083, 14306904373, 14218104090, 14128758802, 14038864824,
  13948418427, 13857415799, 13765846613, 13673713425, 13581012266, 13487739077, 13393889745, 13299460090, 13204445865, 13108842748,
  13012639421, 12915838352, 12818434998, 12720424735, 12621802858, 12522564581, 12422792804, 12322555899, 12221672523, 12120152282,
  12017974892, 11915134846, 11811641925, 11707475035, 11602628376, 11497191058, 11391061881, 11284234659, 11176703107, 11068460782,
  10959501119, 10849817434, 10739420016, 10628284695, 10516404341, 10403771629, 10290397105, 10176255079, 10061337752, 9945655823,
  9829182344, 9711966497, 9593961413, 9475138825, 9355489717, 9235004799, 9113674562, 8991510104, 8868480501, 8744575458,
  8619784420, 8494096493, 8367522973, 8240029830, 8111605192, 7982236854, 7851946540, 7720705081, 7588447076, 7455213053,
  7320976518, 7185700336, 7049410342, 6912046353, 6773643768, 6634128165, 6493520718, 6351792606, 6208922976, 6064895886,
  5919687028, 5773270888, 5625628532, 5476736284, 5326569601, 5175104712, 5022309258, 4868179149, 4712658997, 4555716912,
  4397319270, 4237430265, 4076011625, 3913023485, 3748422197, 3582162233, 3414194141, 3244476349, 3072936854, 2899513698,
  2724139674, 2546741056, 2367236918, 2185538559, 2001547093, 1815156568, 1626235412, 1434642064, 1240213653, 1042759571,
  842055864, 637828723, 429742789, 217370433, 0]

private def c172_out : List Nat :=
[0, 159347941, 318104785, 476270484, 633844987, 790828239, 947220179, 1103020744, 1258229864, 1412847466,
  1566873472, 1720307797, 1873150351, 2025401039, 2177059760, 2328126405, 2478600860, 2628483002, 2777772702, 2926469822,
  3074574216, 3222085727, 3369004209, 3515329523, 3661061539, 3806200135, 3950745201, 4094696637, 4238054350, 4380818256,
  4522988278, 4664564346, 4805546397, 4945934376, 5085728234, 5224927929, 5363533427, 5501544698, 5638961720, 5775784477,
  5912012958, 6047647159, 6182687081, 6317132731, 6450984122, 6584241271, 6716904201, 6848972940, 6980447521, 7111327982,
  7241614368, 7371306725, 7500405106, 7628909567, 7756820169, 7884136976, 8010860057, 8136989483, 8262525329, 8387467674,
  8511816601, 8635572194, 8758734542, 8881303737, 9003279872, 9124663045, 9245453356, 9365650907, 9485255803, 9604268149,
  9722688057, 9840515638, 9957751003, 10074394268, 10190445547, 10305904959, 10420772622, 10535048655, 10648733180, 10761826319,
  10874328195, 10986238931, 11097558651, 11208287479, 11318425541, 11427972961, 11536929864, 11645296375, 11753072620, 11860258722,
  11966854806, 12072860994, 12178277410, 12283104175, 12387341410, 12490989234, 12594047766, 12696517124, 12798397423, 12899688776,
  13000391296, 13100505092, 13200030273, 13298966945, 13397315214, 13495075189, 13592246977, 13688830681, 13784826401, 13880234233,
  13975054270, 14069286600, 14162931309, 14255988479, 14348458190, 14440340517, 14531635528, 14622343289, 14712463859, 14801997292,
  14890943638, 14979302940, 15067075236, 15154260557, 15240858930, 15326870375, 15412294904, 15497132525, 15581383237, 15665047035,
  15748123907, 15830613834, 15912516788, 15993832733, 16074561625, 16154703412, 16234258034, 16313225421, 16391605494, 16469398164,
  16546603334, 16623220896, 16699250732, 16774692714, 16849546703, 16923812549, 16997490091, 17070579156, 17143079558, 17214991100,
  17286313571, 17357046746, 17427190389, 17496744248, 17565708057, 17634081536, 17701864388, 17769056302, 17835656949, 17901665984,
  17967083045, 18031907751, 18096139703, 18159778482, 18222823649, 18285274746, 18347131293, 18408392787, 18469058703, 18529128490,
  18588601573, 18647477351, 18705755195, 18763434448, 18820514423, 18876994401, 18932873632, 18988151329, 19042826671, 19096898796,
  19150366803, 19203229747, 19255486638, 19307136435, 19358178045, 19408610317, 19458432040, 19507641934, 19556238645, 19604220737,
  19651586680, 19698334838, 19744463445, 19789973870, 19834867461, 19879145551, 19922809453, 19965860820, 20008301456, 20050132604,
  20091355490, 20131971297, 20171981215, 20211386417, 20250188057, 20288387273, 20325985158, 20362982814, 20399381325, 20435181757,
  20470385159, 20504992534, 20539004842, 20572423078, 20605248273, 20637481332, 20669123114, 20700174571, 20730636608, 20760510139,
  20789796200, 20818495613, 20846609154, 20874137607, 20901081796, 20927442470, 20953220358, 20978416171, 21003030602, 21027064325,
  21050518025, 21073392367, 21095687969, 21117405428, 21138545354, 21159108338, 21179095013, 21198505930, 21217341527, 21235602286,
  21253288668, 21270401661, 21286941231, 21302907813, 21318301822, 21333123652, 21347373676, 21361052248, 21374159701, 21386696347,
  21398662443, 21410058260, 21420884047, 21431140032, 21440826421, 21449943399, 21458491093, 21466469645, 21473879173, 21480719774,
  21486991521, 21492694428, 21497828523, 21502393811, 21506390273, 21509817867, 21512676526, 21514966159, 21516686651, 21517837821,
  21518419504, 21518431509, 21517873620, 21516745594, 21515047162, 21512778539, 21509940335, 21506532104, 21502553456, 21498003888,
  21492882866, 21487189917, 21480924448, 21474085835, 21466673976, 21458688182, 21450127731, 21440991869, 21431279810, 21420990732,
  21410123781, 21398678167, 21386652964, 21374047211, 21360859908, 21347090124, 21332736783, 21317798770, 21302275039, 21286164394,
  21269465930, 21252178477, 21234300706, 21215831244, 21196768671, 21177111521, 21156858401, 21136007746, 21114557940, 21092507316,
  21069854152, 21046596802, 21022733433, 20998262152, 20973181007, 20947488183, 20921181707, 20894259236, 20866718677, 20838557796,
  20809774154, 20780365477, 20750329156, 20719662801, 20688363604, 20656428897, 20623855858, 20590641563, 20556783010, 20522277074,
  20487120500, 20451309941, 20414841933, 20377712889, 20339919104, 20301456707, 20262321826, 20222510289, 20182017763, 20140839745,
  20098971549, 20056408295, 20013144899, 19969176053, 19924496215, 19879099587, 19832980164, 19786131557, 19738547054, 19690219591,
  19641141717, 19591305554, 19540702753, 19489324439, 19437161172, 19384202804, 19330438421, 19275856227, 19220443385, 19164185831,
  19107067991, 19049072432, 18990179336, 18930364863, 18870166025, 18809581118, 18748608410, 18687246161, 18625554210, 18563559803,
  18501168518, 18438378553, 18375183820, 18311586743, 18247585463, 18183178099, 18118362752, 18053133114, 17987491635, 17921436356,
  17854965294, 17788076448, 17720763273, 17653019139, 17584851088, 17516266247, 17447244005, 17377777503, 17307883288, 17237554469,
  17166793585, 17095622325, 17024004914, 16951934208, 16879412699, 16806447814, 16733027348, 16659148871, 16584809915, 16510008002,
  16434740612, 16359010299, 16282814515, 16206145506, 16129000616, 16051382433, 15973288268, 15894726042, 15815682372, 15736138272,
  15656101680, 15575569713, 15494633063, 15413117427, 15331103089, 15248587033, 15165566204, 15082037503, 14997997789, 14913443877,
  14828372538, 14742774593, 14656652627, 14570003268, 14482823095, 14395108637, 14306856372, 14218056533, 14128711689, 14038818156,
  13948372203, 13857370019, 13765801277, 13673668533, 13580967819, 13487695074, 13393846186, 13299416976, 13204403195, 13108800523,
  13012597641, 12915797017, 12818394108, 12720384290, 12621762858, 12522525025, 12422753692, 12322517232, 12221634300, 12120114504,
  12017937558, 11915097956, 11811605479, 11707439033, 11602592818, 11497155944, 11391027212, 11284200434, 11176669327, 11068427446,
  10959468228, 10849784987, 10739388014, 10628253138, 10516373228, 10403740960, 10290366880, 10176225299, 10061308417, 9945626933,
  9829153898, 9711938496, 9593933857, 9475111714, 9355463050, 9234978576, 9113648784, 8991484771, 8868455613, 8744551015,
  8619760422, 8494072939, 8367499863, 8240007165, 8111582972, 7982215078, 7851925208, 7720684193, 7588426632, 7455193053,
  7320956963, 7185681225, 7049391676, 6912028132, 6773625991, 6634110833, 6493503831, 6351776164, 6208906978, 6064880332,
  5919671918, 5773256223, 5625614311, 5476722507, 5326556269, 5175091825, 5022296815, 4868167150, 4712647442, 4555705802,
  4397308604, 4237420044, 4076001848, 3913014152, 3748413308, 3582153788, 3414186141, 3244468794, 3072929743, 2899507032,
  2724133453, 2546735280, 2367231587, 2185533673, 2001542651, 1815152570, 1626231859, 1434638955, 1240210988, 1042757350,
  842054087, 637827391, 429741901, 217369989, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 534 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 404 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95811654 96554380 1000000 tailC_130_1024 404 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 262175878477 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    262175878477 * 742726 ^ 80 ≤ 13 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 13 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 534, (runPrimalTours 534 130 1024 80 (gsInitList180 534)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 534) (b := 130) (epsP := 1024) (s_sub_b := 404) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95811654) (bp := 96554380) (p := 742726) (q := 1000000)
    (D := 1000000000) (A := 262175878477) (B := 13) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 534 170 44000 4 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 364) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 534 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 363) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 534 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 362) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 534 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 362) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 534 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 534 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 534 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 534 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 534 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 534 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 534 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 534 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 159347933 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 534 W14_D_FIN W14_EPS_172 (runCone 534 w14OuterCone c172_out) = 159347933 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 159347933 D24 (1154618 * 1154618) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 534 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 534 534 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 534 534 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 534, (gsSchedUQ24_180 534 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 534 w14OuterStages = (runPrimalTours 534 172 W14_EPS_172 23 (runPrimalTours 534 171 W14_EPS_172 4 (runPrimalTours 534 170 W14_EPS_172 4 (runPrimalTours 534 130 W14_EPS_PRE 80 (gsInitList180 534))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 534 w14OuterStages = (runPrimalTours 534 172 44000 23 (runPrimalTours 534 171 44000 4 (runPrimalTours 534 170 44000 4 (runPrimalTours 534 130 1024 80 (gsInitList180 534))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 534, (runPrimalTours 534 170 44000 4 (runPrimalTours 534 130 1024 80 (gsInitList180 534))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 534, (runPrimalTours 534 171 44000 4 (runPrimalTours 534 170 44000 4 (runPrimalTours 534 130 1024 80 (gsInitList180 534)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 534 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 534) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 534) (le_refl 534)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 534) (le_refl 534)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 159347933 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 534 W14_D_FIN W14_EPS_172
            (runCone 534 w14OuterCone (gsSchedUQ24_180 534 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 534 W14_D_FIN W14_EPS_172 (runCone 534 w14OuterCone c172_out) := hmono_n
      _ = 159347933 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((159347933 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1154618 * 1154618 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
