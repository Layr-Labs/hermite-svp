import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 429` Hermite Multiplier (`gamma = 462213 / 10000 = 46.221300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `128628833` (`gamma_exact = 46.221171 <= 46.221300`).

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
def W14_GAMMA_NUM : Nat := 462213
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
[0, 1081080064, 2157108352, 3228084864, 4294009600, 5354882560, 6410703744, 7461473152, 8507190784, 9547856640,
  10583470720, 11614033024, 12639543552, 13660002304, 14675409280, 15685764480, 16691067904, 17691319552, 18686519424, 19676667520,
  20661763840, 21641808384, 22616801152, 23586742144, 24551631360, 25511468800, 26466254464, 27415988352, 28360670464, 29300300800,
  30234879360, 31164406144, 32088881152, 33008304384, 33922675840, 34831995520, 35736263424, 36635479552, 37529643904, 38418756480,
  39302817280, 40181826304, 41055783552, 41924689024, 42788542720, 43647344640, 44501094784, 45349793152, 46193439744, 47032034560,
  47865577600, 48694068864, 49517508352, 50335896064, 51149232000, 51957516160, 52760748544, 53558929152, 54352057984, 55140135040,
  55923160320, 56701133824, 57474055552, 58241925504, 59004743680, 59762510080, 60515224704, 61262887552, 62005498624, 62743057920,
  63475565440, 64203021184, 64925425152, 65642777344, 66355077760, 67062326400, 67764523264, 68461668352, 69153761664, 69840803200,
  70522792960, 71199730944, 71871617152, 72538451584, 73200234240, 73856965120, 74508644224, 75155271552, 75796847104, 76433370880,
  77064842880, 77691263104, 78312631552, 78928948224, 79540213120, 80146426240, 80747587584, 81343697152, 81934754944, 82520760960,
  83101715200, 83677617664, 84248468352, 84814267264, 85375014400, 85930709760, 86481353344, 87026945152, 87567485184, 88102973440,
  88633409920, 89158794624, 89679127552, 90194408704, 90704638080, 91209815680, 91709941504, 92205015552, 92695037824, 93180008320,
  93659927040, 94134793984, 94604609152, 95069372544, 95529084160, 95983744000, 96433352064, 96877908352, 97317412864, 97751865600,
  98181266560, 98605615744, 99024913152, 99439158784, 99848352640, 100252494720, 100651585024, 101045623552, 101434610304, 101818545280,
  102197428480, 102571259904, 102940039552, 103303767424, 103662443520, 104016067840, 104364640384, 104708161152, 105046630144, 105380047360,
  105708412800, 106031726464, 106349988352, 106663198464, 106971356800, 107274463360, 107572518144, 107865521152, 108153472384, 108436371840,
  108714219520, 108987015424, 109254759552, 109517451904, 109775092480, 110027681280, 110275218304, 110517703552, 110755137024, 110987518720,
  111214848640, 111437126784, 111654353152, 111866527744, 112073650560, 112275721600, 112472740864, 112664708352, 112851624064, 113033488000,
  113210300160, 113382060544, 113548769152, 113710425984, 113867031040, 114018584320, 114165085824, 114306535552, 114442933504, 114574279680,
  114700574080, 114821816704, 114938007552, 115049146624, 115155233920, 115256269440, 115352253184, 115443185152, 115529065344, 115609893760,
  115685670400, 115756395264, 115822068352, 115882689664, 115938259200, 115988776960, 116034242944, 116074657152, 116110019584, 116140330240,
  116165589120, 116185796224, 116200951552, 116211055104, 116216106880, 116216106880, 116211055104, 116200951552, 116185796224, 116165589120,
  116140330240, 116110019584, 116074657152, 116034242944, 115988776960, 115938259200, 115882689664, 115822068352, 115756395264, 115685670400,
  115609893760, 115529065344, 115443185152, 115352253184, 115256269440, 115155233920, 115049146624, 114938007552, 114821816704, 114700574080,
  114574279680, 114442933504, 114306535552, 114165085824, 114018584320, 113867031040, 113710425984, 113548769152, 113382060544, 113210300160,
  113033488000, 112851624064, 112664708352, 112472740864, 112275721600, 112073650560, 111866527744, 111654353152, 111437126784, 111214848640,
  110987518720, 110755137024, 110517703552, 110275218304, 110027681280, 109775092480, 109517451904, 109254759552, 108987015424, 108714219520,
  108436371840, 108153472384, 107865521152, 107572518144, 107274463360, 106971356800, 106663198464, 106349988352, 106031726464, 105708412800,
  105380047360, 105046630144, 104708161152, 104364640384, 104016067840, 103662443520, 103303767424, 102940039552, 102571259904, 102197428480,
  101818545280, 101434610304, 101045623552, 100651585024, 100252494720, 99848352640, 99439158784, 99024913152, 98605615744, 98181266560,
  97751865600, 97317412864, 96877908352, 96433352064, 95983744000, 95529084160, 95069372544, 94604609152, 94134793984, 93659927040,
  93180008320, 92695037824, 92205015552, 91709941504, 91209815680, 90704638080, 90194408704, 89679127552, 89158794624, 88633409920,
  88102973440, 87567485184, 87026945152, 86481353344, 85930709760, 85375014400, 84814267264, 84248468352, 83677617664, 83101715200,
  82520760960, 81934754944, 81343697152, 80747587584, 80146426240, 79540213120, 78928948224, 78312631552, 77691263104, 77064842880,
  76433370880, 75796847104, 75155271552, 74508644224, 73856965120, 73200234240, 72538451584, 71871617152, 71199730944, 70522792960,
  69840803200, 69153761664, 68461668352, 67764523264, 67062326400, 66355077760, 65642777344, 64925425152, 64203021184, 63475565440,
  62743057920, 62005498624, 61262887552, 60515224704, 59762510080, 59004743680, 58241925504, 57474055552, 56701133824, 55923160320,
  55140135040, 54352057984, 53558929152, 52760748544, 51957516160, 51149232000, 50335896064, 49517508352, 48694068864, 47865577600,
  47032034560, 46193439744, 45349793152, 44501094784, 43647344640, 42788542720, 41924689024, 41055783552, 40181826304, 39302817280,
  38418756480, 37529643904, 36635479552, 35736263424, 34831995520, 33922675840, 33008304384, 32088881152, 31164406144, 30234879360,
  29300300800, 28360670464, 27415988352, 26466254464, 25511468800, 24551631360, 23586742144, 22616801152, 21641808384, 20661763840,
  19676667520, 18686519424, 17691319552, 16691067904, 15685764480, 14675409280, 13660002304, 12639543552, 11614033024, 10583470720,
  9547856640, 8507190784, 7461473152, 6410703744, 5354882560, 4294009600, 3228084864, 2157108352, 1081080064, 0]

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
[0, 155304179, 309889796, 463756881, 616905462, 769335566, 921047218, 1072040440, 1222315252, 1371871672,
  1520709714, 1668829391, 1816230713, 1962913685, 2108878310, 2254124586, 2398652509, 2542462070, 2685553256, 2827926048,
  2969580425, 3110516358, 3250733814, 3390232755, 3529013135, 3667074904, 3804418004, 3941042370, 4076947930, 4212134603,
  4346602302, 4480350930, 4613380380, 4745690536, 4877281272, 5008152451, 5138303924, 5267735529, 5396447092, 5524438425,
  5651709323, 5778259566, 5904088915, 6029197150, 6153584070, 6277249490, 6400193241, 6522415171, 6643915143, 6764693041,
  6884748760, 7004082209, 7122693312, 7240582007, 7357748245, 7474191991, 7589913223, 7704911931, 7819188117, 7932741794,
  8045572988, 8157681734, 8269068080, 8379732082, 8489673806, 8598893328, 8707390734, 8815166117, 8922219579, 9028551230,
  9134161187, 9239049575, 9343216526, 9446662178, 9549386676, 9651390171, 9752672818, 9853234778, 9953076217, 10052197305,
  10150598217, 10248279130, 10345240226, 10441481694, 10537003737, 10631806557, 10725890360, 10819255351, 10911901736, 11003829721,
  11095039513, 11185531316, 11275305340, 11364361793, 11452700881, 11540322807, 11627227772, 11713415974, 11798887608, 11883642865,
  11967681932, 12051004992, 12133612223, 12215503799, 12296679888, 12377140652, 12456886247, 12535916823, 12614232526, 12691833496,
  12768719863, 12844891750, 12920349270, 12995092527, 13069121617, 13142436624, 13215037623, 13286924677, 13358097837, 13428557143,
  13498302623, 13567334291, 13635652148, 13703256182, 13770146368, 13836322662, 13901785007, 13966533328, 14030567534, 14093887517,
  14156493148, 14218384283, 14279560755, 14340022378, 14399768945, 14458800227, 14517115973, 14574715907, 14631599729, 14687767113,
  14743217707, 14797951132, 14851966979, 14905264810, 14957844158, 15009704522, 15060845368, 15111266127, 15160966193, 15209944922,
  15258201628, 15305735585, 15352546022, 15398632121, 15443993017, 15488627793, 15532535478, 15575715044, 15618165402, 15659885397,
  15700873808, 15741129338, 15780650613, 15819436174, 15857484469, 15894793847, 15931362548, 15967188689, 16002270254, 16036605073,
  16070190802, 16103024887, 16135109450, 16166446659, 16197038562, 16226887046, 16255994043, 16284361449, 16311991843, 16338886443,
  16365047076, 16390475531, 16415173560, 16439142878, 16462385163, 16484902054, 16506695154, 16527765983, 16548116068, 16567746900,
  16586659932, 16604856578, 16622338214, 16639106132, 16655161633, 16670505979, 16685140395, 16699066065, 16712284087, 16724795569,
  16736601581, 16747703152, 16758101272, 16767796892, 16776790922, 16785084233, 16792677601, 16799571816, 16805767627, 16811265741,
  16816066824, 16820171500, 16823581026, 16826297174, 16828320310, 16829650869, 16830289128, 16830235318, 16829489745, 16828052550,
  16825923829, 16823104361, 16819594142, 16815393120, 16810501195, 16804918219, 16798643994, 16791678272, 16784020887, 16775671488,
  16766629671, 16756894980, 16746467044, 16735345296, 16723529114, 16711017964, 16697811108, 16683908191, 16669308503, 16654011120,
  16638015056, 16621319262, 16603922624, 16585824122, 16567022505, 16547516454, 16527304578, 16506385413, 16484757595, 16462419506,
  16439369452, 16415605656, 16391126524, 16365930248, 16340014532, 16313377410, 16286016727, 16257930059, 16229115199, 16199569496,
  16169290590, 16138275567, 16106521700, 16074026061, 16040785583, 16006797102, 15972057290, 15936562650, 15900309566, 15863294267,
  15825512824, 15786961156, 15747634963, 15707529949, 15666641424, 15624964490, 15582494028, 15539224685, 15495150853, 15450266662,
  15404565953, 15358042265, 15310688806, 15262498518, 15213463844, 15163576811, 15112828991, 15061211455, 15008714722, 14955328704,
  14901042633, 14845845010, 14789723418, 14732664451, 14674653558, 14615674843, 14555710819, 14494742044, 14432746675, 14369699802,
  14305571727, 14240968004, 14175896555, 14110344001, 14044291357, 13977746566, 13910706746, 13843262593, 13775239806, 13706718671,
  13637696177, 13568169271, 13498134857, 13427589797, 13356530910, 13284954969, 13212852800, 13140226990, 13067074170, 12993390924,
  12919173784, 12844419230, 12769117501, 12693271169, 12616876552, 12539929925, 12462427480, 12384358895, 12305726729, 12226527018,
  12146755706, 12066408685, 11985481780, 11903970748, 11821871272, 11739172038, 11655875520, 11571977179, 11487472396, 11402356471,
  11316624623, 11230359758, 11143630254, 11056254772, 10968242925, 10879574434, 10790243799, 10700260807, 10609604370, 10518268694,
  10426342897, 10333725785, 10240411179, 10146392802, 10051664216, 9956218866, 9860050074, 9763168138, 9665548896, 9567185226,
  9468069812, 9368213208, 9267589735, 9166191603, 9064029520, 8961076547, 8857381878, 8752898654, 8647598620, 8541472770,
  8434511826, 8326706292, 8218067278, 8108563873, 7998185795, 7886922504, 7774763119, 7661718952, 7547755988, 7432862372,
  7317025915, 7200268359, 7082560554, 6963837117, 6844138596, 6723438519, 6601699771, 6478948211, 6355123679, 6230261599,
  6104287575, 5977222809, 5849038509, 5719713853, 5589232930, 5457571467, 5324703987, 5190611592, 5055270648, 4918656656,
  4780745891, 4641506042, 4500933073, 4358971653, 4215589953, 4070754414, 3924429303, 3776576425, 3627156001, 3476124475,
  3323436422, 3169042503, 3012901272, 2854940865, 2695099483, 2533310099, 2369499190, 2203586067, 2035482304, 1865089341,
  1692301616, 1516988035, 1339007634, 1158198309, 974370476, 787301613, 596720060, 402294038, 203603082, 0]

private def eVec130 : List Nat :=
[0, 11585249, 23113927, 34585636, 45999981, 57356574, 68655032, 79894973, 91076026, 102197820,
  113259992, 124262180, 135204031, 146085194, 156905324, 167664079, 178361126, 188996131, 199568768, 210078716,
  220525657, 230909278, 241229271, 251485333, 261677164, 271804471, 281866962, 291864352, 301796361, 311662711,
  321463131, 331197352, 340865110, 350466147, 360000208, 369467042, 378866402, 388198047, 397461739, 406657244,
  415784332, 424842778, 433832361, 442752868, 451604091, 460385831, 469097897, 477740104, 486312273, 494814234,
  503245822, 511606880, 519897256, 528116806, 536265393, 544342883, 552349152, 560284080, 568147553, 575939465,
  583659713, 591308203, 598884843, 606389549, 613822243, 621182852, 628471306, 635687544, 642831508, 649903146,
  656902410, 663829259, 670683654, 677465564, 684174962, 690811823, 697376130, 703867868, 710287030, 716633610,
  722907608, 729109027, 735237876, 741294167, 747277916, 753189144, 759027876, 764794139, 770487966, 776109393,
  781658460, 787135209, 792539689, 797871949, 803132044, 808320031, 813435971, 818479928, 823451970, 828352167,
  833180594, 837937327, 842622447, 847236036, 851778180, 856248969, 860648494, 864976851, 869234135, 873420448,
  877535892, 881580572, 885554596, 889458076, 893291123, 897053854, 900746385, 904368838, 907921334, 911403998,
  914816958, 918160342, 921434281, 924638909, 927774361, 930840775, 933838290, 936767047, 939627190, 942418864,
  945142215, 947797392, 950384546, 952903829, 955355395, 957739399, 960055999, 962305353, 964487621, 966602966,
  968651550, 970633538, 972549097, 974398394, 976181597, 977898877, 979550405, 981136355, 982656900, 984112214,
  985502476, 986827861, 988088550, 989284720, 990416554, 991484233, 992487940, 993427858, 994304172, 995117069,
  995866734, 996553356, 997177122, 997738221, 998236844, 998673182, 999047425, 999359767, 999610400, 999799517,
  999927314, 999993985, 1000000000, 999945826, 999831926, 999658760, 999426783, 999136447, 998788202, 998382493,
  997919762, 997400448, 996824985, 996193807, 995507341, 994766012, 993970244, 993120454, 992217058, 991260468,
  990251094, 989189342, 988075614, 986910310, 985693828, 984426560, 983108898, 981741229, 980323938, 978857406,
  977342012, 975778132, 974166140, 972506404, 970799293, 969045171, 967244399, 965397337, 963504340, 961565762,
  959581953, 957553261, 955480032, 953362608, 951201329, 948996533, 946748553, 944457724, 942124373, 939748828,
  937331414, 934872452, 932372263, 929831163, 927249467, 924627488, 921965535, 919263916, 916522936, 913742897,
  910924101, 908066845, 905171424, 902238134, 899267265, 896259105, 893213943, 890132062, 887013745, 883859272,
  880668922, 877442970, 874181690, 870885355, 867554232, 864188592, 860788698, 857354814, 853887202, 850386121,
  846851828, 843284580, 839684629, 836052228, 832387625, 828691068, 824962804, 821203076, 817412127, 813590195,
  809737521, 805854339, 801940886, 797997393, 794024092, 790021211, 785988980, 781927623, 777837364, 773718426,
  769571030, 765395393, 761191734, 756960269, 752701210, 748414770, 744101160, 739760589, 735393264, 730999392,
  726579175, 722132818, 717660520, 713162482, 708638901, 704089974, 699515897, 694916861, 690293060, 685644685,
  680971922, 676274962, 671553989, 666809189, 662040744, 657248837, 652433648, 647595356, 642734139, 637850173,
  632943634, 628037095, 623130556, 618224017, 613317478, 608410939, 603504400, 598597861, 593691322, 588784783,
  583878244, 578971705, 574065166, 569158627, 564252088, 559345549, 554439010, 549532471, 544625932, 539719393,
  534812854, 529906315, 524999776, 520093237, 515186698, 510280159, 505373620, 500467080, 495560540, 490654000,
  485747460, 480840920, 475934380, 471027840, 466121300, 461214760, 456308220, 451401680, 446495140, 441588600,
  436682060, 431775520, 426868980, 421962440, 417055900, 412149360, 407242820, 402336280, 397429740, 392523200,
  387616660, 382710120, 377803580, 372897040, 367990500, 363083960, 358177420, 353270880, 348364340, 343457800,
  338551260, 333644720, 328738180, 323831640, 318925100, 314018560, 309112020, 304205480, 299298940, 294392400,
  289485860, 284579320, 279672780, 274766240, 269859700, 264953160, 260046620, 255140080, 250233540, 245327000,
  240420460, 235513920, 230607380, 225700840, 220794300, 215887760, 210981220, 206074680, 201168140, 196261600,
  191355060, 186448520, 181541980, 176635440, 171728900, 166822360, 161915820, 157009280, 152102740, 147196200,
  142289660, 137383120, 132476580, 127570040, 122663500, 117756960, 112850420, 107943880, 103037340, 98130800,
  93224260, 88317720, 83411180, 78504640, 73598100, 68691560, 63785020, 58878480, 53971940, 49065400,
  44158860, 39252320, 34345780, 29439240, 24532700, 19626160, 14719620, 9813080, 4906540, 0]

private def u130 : List Nat :=
[0, 155304180, 309889797, 463756882, 616905463, 769335567, 921047219, 1072040441, 1222315253, 1371871673,
  1520709715, 1668829392, 1816230714, 1962913686, 2108878311, 2254124587, 2398652510, 2542462071, 2685553257, 2827926049,
  2969580426, 3110516359, 3250733815, 3390232756, 3529013136, 3667074905, 3804418005, 3941042371, 4076947931, 4212134604,
  4346602303, 4480350931, 4613380381, 4745690537, 4877281273, 5008152452, 5138303925, 5267735530, 5396447093, 5524438426,
  5651709324, 5778259567, 5904088916, 6029197151, 6153584071, 6277249491, 6400193242, 6522415172, 6643915144, 6764693042,
  6884748761, 7004082210, 7122693313, 7240582008, 7357748246, 7474191992, 7589913224, 7704911932, 7819188118, 7932741795,
  8045572989, 8157681735, 8269068081, 8379732083, 8489673807, 8598893329, 8707390735, 8815166118, 8922219580, 9028551231,
  9134161188, 9239049576, 9343216527, 9446662179, 9549386677, 9651390172, 9752672819, 9853234779, 9953076218, 10052197306,
  10150598218, 10248279131, 10345240227, 10441481695, 10537003738, 10631806558, 10725890361, 10819255352, 10911901737, 11003829722,
  11095039514, 11185531317, 11275305341, 11364361794, 11452700882, 11540322808, 11627227773, 11713415975, 11798887609, 11883642866,
  11967681933, 12051004993, 12133612224, 12215503800, 12296679889, 12377140653, 12456886248, 12535916824, 12614232527, 12691833497,
  12768719864, 12844891751, 12920349271, 12995092528, 13069121618, 13142436625, 13215037624, 13286924678, 13358097838, 13428557144,
  13498302624, 13567334292, 13635652149, 13703256183, 13770146369, 13836322663, 13901785008, 13966533329, 14030567535, 14093887518,
  14156493149, 14218384284, 14279560756, 14340022379, 14399768946, 14458800228, 14517115974, 14574715908, 14631599730, 14687767114,
  14743217708, 14797951133, 14851966980, 14905264811, 14957844159, 15009704523, 15060845369, 15111266128, 15160966194, 15209944923,
  15258201629, 15305735586, 15352546023, 15398632122, 15443993018, 15488627794, 15532535479, 15575715045, 15618165403, 15659885398,
  15700873809, 15741129339, 15780650614, 15819436175, 15857484470, 15894793848, 15931362549, 15967188690, 16002270255, 16036605074,
  16070190803, 16103024888, 16135109451, 16166446660, 16197038563, 16226887047, 16255994044, 16284361450, 16311991844, 16338886444,
  16365047077, 16390475532, 16415173561, 16439142879, 16462385164, 16484902055, 16506695155, 16527765984, 16548116069, 16567746901,
  16586659933, 16604856579, 16622338215, 16639106133, 16655161634, 16670505980, 16685140396, 16699066066, 16712284088, 16724795570,
  16736601582, 16747703153, 16758101273, 16767796893, 16776790923, 16785084234, 16792677602, 16799571817, 16805767628, 16811265742,
  16816066825, 16820171501, 16823581027, 16826297175, 16828320311, 16829650870, 16830289129, 16830235319, 16829489746, 16828052551,
  16825923830, 16823104362, 16819594143, 16815393121, 16810501196, 16804918220, 16798643995, 16791678273, 16784020888, 16775671489,
  16766629672, 16756894981, 16746467045, 16735345297, 16723529115, 16711017965, 16697811109, 16683908192, 16669308504, 16654011121,
  16638015057, 16621319263, 16603922625, 16585824123, 16567022506, 16547516455, 16527304579, 16506385414, 16484757596, 16462419507,
  16439369453, 16415605657, 16391126525, 16365930249, 16340014533, 16313377411, 16286016728, 16257930060, 16229115200, 16199569497,
  16169290591, 16138275568, 16106521701, 16074026062, 16040785584, 16006797103, 15972057291, 15936562651, 15900309567, 15863294268,
  15825512825, 15786961157, 15747634964, 15707529950, 15666641425, 15624964491, 15582494029, 15539224686, 15495150854, 15450266663,
  15404565954, 15358042266, 15310688807, 15262498519, 15213463845, 15163576812, 15112828992, 15061211456, 15008714723, 14955328705,
  14901042634, 14845845011, 14789723419, 14732664452, 14674653559, 14615674844, 14555710820, 14494742045, 14432746676, 14369699803,
  14305571728, 14240968005, 14175896556, 14110344002, 14044291358, 13977746567, 13910706747, 13843262594, 13775239807, 13706718672,
  13637696178, 13568169272, 13498134858, 13427589798, 13356530911, 13284954970, 13212852801, 13140226991, 13067074171, 12993390925,
  12919173785, 12844419231, 12769117502, 12693271170, 12616876553, 12539929926, 12462427481, 12384358896, 12305726730, 12226527019,
  12146755707, 12066408686, 11985481781, 11903970749, 11821871273, 11739172039, 11655875521, 11571977180, 11487472397, 11402356472,
  11316624624, 11230359759, 11143630255, 11056254773, 10968242926, 10879574435, 10790243800, 10700260808, 10609604371, 10518268695,
  10426342898, 10333725786, 10240411180, 10146392803, 10051664217, 9956218867, 9860050075, 9763168139, 9665548897, 9567185227,
  9468069813, 9368213209, 9267589736, 9166191604, 9064029521, 8961076548, 8857381879, 8752898655, 8647598621, 8541472771,
  8434511827, 8326706293, 8218067279, 8108563874, 7998185796, 7886922505, 7774763120, 7661718953, 7547755989, 7432862373,
  7317025916, 7200268360, 7082560555, 6963837118, 6844138597, 6723438520, 6601699772, 6478948212, 6355123680, 6230261600,
  6104287576, 5977222810, 5849038510, 5719713854, 5589232931, 5457571468, 5324703988, 5190611593, 5055270649, 4918656657,
  4780745892, 4641506043, 4500933074, 4358971654, 4215589954, 4070754415, 3924429304, 3776576426, 3627156002, 3476124476,
  3323436423, 3169042504, 3012901273, 2854940866, 2695099484, 2533310100, 2369499191, 2203586068, 2035482305, 1865089342,
  1692301617, 1516988036, 1339007635, 1158198310, 974370477, 787301614, 596720061, 402294039, 203603083, 0]

private def c172_m0 : List Nat :=
[0, 128629246, 256670405, 384123577, 510988859, 637266343, 762956118, 888058268, 1012572877, 1136500025,
  1259839785, 1382592227, 1504757416, 1626335412, 1747326268, 1867730034, 1987546753, 2106776463, 2225419196, 2343474978,
  2460943829, 2577825762, 2694120783, 2809828893, 2924950086, 3039484351, 3153431667, 3266792007, 3379565336, 3491751609,
  3603350774, 3714362771, 3824787530, 3934624973, 4043875010, 4152537544, 4260612468, 4368099663, 4474999001, 4581310343,
  4687033540, 4792168430, 4896714840, 5000672584, 5104041465, 5206821272, 5309011781, 5410612755, 5511623942, 5612045076,
  5711875877, 5811116048, 5909765278, 6007823239, 6105289585, 6202163954, 6298445965, 6394135219, 6489231297, 6583733761,
  6677642152, 6770955990, 6863674772, 6955797973, 7047325042, 7138255405, 7228588460, 7318323578, 7407460102, 7495997345,
  7583934589, 7671271082, 7758006039, 7844138638, 7929668017, 8014593276, 8098913469, 8182627605, 8265734644, 8348233494,
  8430123004, 8511401962, 8592069088, 8672123028, 8751562346, 8830385512, 8908590890, 8986176715, 9063144354, 9139495157,
  9215230456, 9290351564, 9364860135, 9438757972, 9512046319, 9584726401, 9656799401, 9728266509, 9799128899, 9869387725,
  9939044124, 10008099189, 10076554023, 10144409709, 10211667314, 10278327886, 10344392429, 10409861902, 10474737301, 10539019656,
  10602709873, 10665808811, 10728317421, 10790236608, 10851567287, 10912310494, 10972467051, 11032037732, 11091023324, 11149424650,
  11207242458, 11264477478, 11321130421, 11377201979, 11432692827, 11487603649, 11541935112, 11595687832, 11648862407, 11701459447,
  11753479543, 11804923327, 11855791351, 11906084053, 11955801915, 12004945398, 12053515489, 12101512156, 12148935833, 12195786935,
  12242065855, 12287772968, 12332908627, 12377473165, 12421466894, 12464890071, 12507742966, 12550025829, 12591738888, 12632882350,
  12673456399, 12713461162, 12752896781, 12791763374, 12830061038, 12867789846, 12904949813, 12941540966, 12977563310, 13013016826,
  13047901472, 13082217181, 13115963863, 13149141402, 13181749617, 13213788343, 13245257389, 13276156539, 13306485550, 13336244154,
  13365432565, 13394051394, 13422100193, 13449578575, 13476486035, 13502822039, 13528586115, 13553777669, 13578396077, 13602441238,
  13625912462, 13648809027, 13671130180, 13692875133, 13714043066, 13734633125, 13754644519, 13774076323, 13792927575, 13811197276,
  13828884494, 13845988153, 13862507139, 13878440406, 13893786757, 13908545288, 13922714828, 13936294048, 13949281576, 13961675992,
  13973475829, 13984679695, 13995286024, 14005293201, 14014699558, 14023503374, 14031703003, 14039296611, 14046282306, 14052658135,
  14058422284, 14063572780, 14068107280, 14072023690, 14075319776, 14077993100, 14080041388, 14081462031, 14082252638, 14082410402,
  14081932654, 14080816574, 14079059236, 14076657639, 14073608658, 14069909037, 14065555430, 14060544373, 14054872279, 14048535443,
  14041529994, 14033852059, 14025497467, 14016461885, 14006740810, 13996329556, 13985223242, 13973416785, 13960904877, 13947681975,
  13933742283, 13919079794, 13903688120, 13887560549, 13870690017, 13853069073, 13834689838, 13815543964, 13795622576, 13774916235,
  13753414792, 13731107333, 13707982061, 13684026140, 13659225506, 13633564585, 13607025945, 13579589767, 13551232210, 13522490289,
  13493362298, 13463846506, 13433941173, 13403706138, 13373168647, 13342234279, 13310901230, 13279163413, 13247023252, 13214478888,
  13181528440, 13148170009, 13114397287, 13080212725, 13045614362, 13010600217, 12975168288, 12939312029, 12903024811, 12866313676,
  12829185751, 12791620425, 12753610839, 12715173540, 12676301637, 12636997669, 12597283325, 12557122830, 12516509040, 12475444447,
  12433936478, 12391972928, 12349551367, 12306669327, 12263324330, 12219513856, 12175240460, 12130501592, 12085289499, 12039601525,
  11993440258, 11946803009, 11899697699, 11852110945, 11804023761, 11755444085, 11706369034, 11656889301, 11606830582, 11556273160,
  11505214020, 11453650107, 11401578322, 11348995524, 11295898528, 11242284105, 11188143076, 11133478026, 11078285583, 11022562326,
  10966304784, 10909509435, 10852166512, 10794278585, 10735841968, 10676852932, 10617307664, 10557195839, 10496520012, 10435276214,
  10373460385, 10311068413, 10248096119, 10184539254, 10120393498, 10055647532, 9990303824, 9924357831, 9857804929, 9790640413,
  9722859496, 9654545079, 9585765535, 9516339519, 9446276639, 9375556609, 9304173923, 9232138362, 9159428832, 9086039533,
  9012059575, 8937387759, 8862017897, 8785943706, 8709158741, 8631656439, 8553430115, 8474490058, 8394812098, 8314389104,
  8233213752, 8151296588, 8068611923, 7985151957, 7900927389, 7815911270, 7730152784, 7643605061, 7556239834, 7468048086,
  7379020528, 7289147652, 7198440555, 7106868313, 7014420631, 6921086954, 6826856388, 6731740228, 6635704446, 6538737169,
  6440826191, 6341993237, 6242209138, 6141408493, 6039631830, 5936852656, 5833033834, 5728201201, 5622294573, 5515349349,
  5407291107, 5298141021, 5187870270, 5076458000, 4963888270, 4850136772, 4735177993, 4618992997, 4501558109, 4382848787,
  4262841259, 4141503165, 4018830416, 3894767625, 3769282901, 3642342619, 3513910975, 3383949695, 3252418915, 3119274987,
  2984472383, 2847961652, 2709701221, 2569619086, 2427653291, 2283736628, 2137795371, 1989748594, 1839507596, 1686973490,
  1532040325, 1374576530, 1214440542, 1051469491, 885472769, 716226423, 543456643, 366828069, 185913073, 0]

private def c172_out : List Nat :=
[0, 128628834, 256669584, 384122350, 510987228, 637264310, 762953686, 888055440, 1012569656, 1136496413,
  1259835785, 1382587842, 1504752649, 1626330265, 1747320745, 1867724137, 1987540485, 2106769827, 2225412195, 2343467614,
  2460936105, 2577817681, 2694112348, 2809820107, 2924940952, 3039474871, 3153421844, 3266781844, 3379554835, 3491740774,
  3603339608, 3714351277, 3824775711, 3934612831, 4043862548, 4152524765, 4260599374, 4368086257, 4474985286, 4581296322,
  4687019216, 4792153806, 4896699918, 5000657368, 5104025957, 5206805475, 5308995698, 5410596389, 5511607296, 5612028153,
  5711858680, 5811098580, 5909747542, 6007805237, 6105271320, 6202145429, 6298427183, 6394116183, 6489212010, 6583714225,
  6677622370, 6770935965, 6863654507, 6955777471, 7047304306, 7138234438, 7228567265, 7318302158, 7407438460, 7495975483,
  7583912510, 7671248789, 7757983535, 7844115925, 7929645099, 8014570155, 8098890148, 8182604087, 8265710933, 8348209592,
  8430098913, 8511377685, 8592044628, 8672098389, 8751537530, 8830360522, 8908565729, 8986151386, 9063118860, 9139469501,
  9215204640, 9290325591, 9364834008, 9438731694, 9512019892, 9584699828, 9656772684, 9728239652, 9799101903, 9869360593,
  9939016859, 10008071794, 10076526500, 10144382061, 10211639543, 10278299995, 10344364420, 10409833778, 10474709064, 10538991309,
  10602681418, 10665780251, 10728288758, 10790207845, 10851538427, 10912281539, 10972438003, 11032008594, 11090994097, 11149395337,
  11207213061, 11264448000, 11321100864, 11377172346, 11432663120, 11487573870, 11541905263, 11595657915, 11648832425, 11701429402,
  11753449437, 11804893163, 11855761131, 11906053779, 11955771589, 12004915022, 12053485066, 12101481687, 12148905321, 12195756381,
  12242035262, 12287742337, 12332877960, 12377442464, 12421436161, 12464859309, 12507712177, 12549995015, 12591708051, 12632851491,
  12673425521, 12713430267, 12752865870, 12791732449, 12830030101, 12867758900, 12904918859, 12941510006, 12977532346, 13012985860,
  13047870506, 13082186217, 13115932902, 13149110446, 13181718668, 13213757403, 13245226460, 13276125623, 13306454649, 13336213269,
  13365401698, 13394020546, 13422069367, 13449547772, 13476455256, 13502791287, 13528555390, 13553746973, 13578365412, 13602410606,
  13625881864, 13648778465, 13671099656, 13692844649, 13714012623, 13734602724, 13754614163, 13774046013, 13792897312, 13811167062,
  13828854330, 13845958041, 13862477081, 13878410403, 13893756810, 13908515399, 13922684999, 13936264281, 13949251871, 13961646351,
  13973446254, 13984650187, 13995256585, 14005263832, 14014670260, 14023474149, 14031673852, 14039267536, 14046253308, 14052629216,
  14058393445, 14063544022, 14068078604, 14071995098, 14075291270, 14077964681, 14080013057, 14081433789, 14082224487, 14082382343,
  14081904689, 14080788703, 14079031461, 14076629961, 14073581078, 14069881557, 14065528051, 14060517096, 14054845105, 14048508373,
  14041503030, 14033825202, 14025470719, 14016435247, 14006714282, 13996303140, 13985196940, 13973390597, 13960878804, 13947656019,
  13933716444, 13919054074, 13903662521, 13887535072, 13870664663, 13853043843, 13834664733, 13815518985, 13795597724, 13774891511,
  13753390197, 13731082868, 13707957727, 13684001938, 13659201438, 13633540652, 13607002147, 13579566105, 13551208686, 13522466902,
  13493339049, 13463823395, 13433918200, 13403683303, 13373145949, 13342211718, 13310878807, 13279141127, 13247001104, 13214456878,
  13181506568, 13148148274, 13114375689, 13080191264, 13045593039, 13010579031, 12975147239, 12939291118, 12903004037, 12866293040,
  12829165253, 12791600064, 12753590615, 12715153454, 12676281688, 12636977857, 12597263651, 12557103294, 12516489642, 12475425186,
  12433917355, 12391953943, 12349532520, 12306650617, 12263305757, 12219495421, 12175222162, 12130483432, 12085271477, 12039583641,
  11993422512, 11946785401, 11899680229, 11852093613, 11804006566, 11755427028, 11706352115, 11656872519, 11606813937, 11556256652,
  11505197650, 11453633874, 11401562227, 11348979567, 11295882709, 11242268423, 11188127532, 11133462619, 11078270313, 11022547193,
  10966289789, 10909494577, 10852151792, 10794264002, 10735827522, 10676838623, 10617293493, 10557181805, 10496506115, 10435262454,
  10373446763, 10311054929, 10248082772, 10184526045, 10120380427, 10055634598, 9990291027, 9924345171, 9857792406, 9790628027,
  9722847248, 9654532969, 9585753563, 9516327685, 9446264942, 9375545050, 9304162502, 9232127079, 9159417687, 9086028526,
  9012048706, 8937377028, 8862007304, 8785933251, 8709148424, 8631646260, 8553420073, 8474480154, 8394802331, 8314379475,
  8233204261, 8151287235, 8068602707, 7985142878, 7900918447, 7815902466, 7730144117, 7643596531, 7556231441, 7468039831,
  7379012411, 7289139673, 7198432714, 7106860609, 7014413064, 6921079525, 6826849096, 6731733074, 6635697429, 6538730289,
  6440819449, 6341986633, 6242202672, 6141402165, 6039625640, 5936846603, 5833027919, 5728195423, 5622288932, 5515343845,
  5407285740, 5298135791, 5187865177, 5076453045, 4963883453, 4850132093, 4735173452, 4618988594, 4501553844, 4382844659,
  4262837269, 4141499313, 4018826702, 3894764048, 3769279461, 3642339317, 3513907810, 3383946668, 3252416026, 3119272236,
  2984469770, 2847959176, 2709698882, 2569616885, 2427651227, 2283734701, 2137793581, 1989746941, 1839506080, 1686972112,
  1532039085, 1374575427, 1214439577, 1051468664, 885472080, 716225871, 543456229, 366827793, 185912935, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 429 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 299 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 80957304 81584880 1000000 tailC_130_1024 299 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 178838240797 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    178838240797 * 627576 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 429, (runPrimalTours 429 130 1024 60 (gsInitList180 429)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 429) (b := 130) (epsP := 1024) (s_sub_b := 299) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 80957304) (bp := 81584880) (p := 627576) (q := 1000000)
    (D := 1000000000) (A := 178838240797) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 429 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 257) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 429 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 257) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 429 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 429 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 429 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 429 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 429 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 429 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 429 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 429 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 128628833 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 429 W14_D_FIN W14_EPS_172 (runCone 429 w14OuterCone c172_out) = 128628833 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 128628833 D24 (462213 * 462213) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 429 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 429 429 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 429 429 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 429, (gsSchedUQ24_180 429 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 429 w14OuterStages = (runPrimalTours 429 172 W14_EPS_172 23 (runPrimalTours 429 130 W14_EPS_PRE 60 (gsInitList180 429))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 429 w14OuterStages = (runPrimalTours 429 172 44000 23 (runPrimalTours 429 130 1024 60 (gsInitList180 429))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 429 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 429) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 429) (le_refl 429)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 429) (le_refl 429)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 128628833 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 429 W14_D_FIN W14_EPS_172
            (runCone 429 w14OuterCone (gsSchedUQ24_180 429 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 429 W14_D_FIN W14_EPS_172 (runCone 429 w14OuterCone c172_out) := hmono_n
      _ = 128628833 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((128628833 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((462213 * 462213 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
