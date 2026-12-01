import TuringCandidate.MicroLemmas

/-!
# Generic lemmas for the start-up code

* the 7-cell stepping loops (`while cond (seqN 7 (mv k L))`),
* block transfers by `cpErase` (`xferR`, `xferL`),
* `writeAll` (`putList`, `writeRes`).
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Writing a list at a position, padded with blanks -/

/-- Cells `a, …, a + n - 1` overwritten by `l`, padded with blanks. -/
def putList (f : ℤ → Symbol) (a : ℤ) (n : ℕ) (l : List Symbol) : ℤ → Symbol :=
  fun p => if a ≤ p ∧ p < a + n then l[(p - a).toNat]?.getD .blank else f p

@[simp] theorem putList_zero (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) : putList f a 0 l = f := by
  funext p; unfold putList; rw [if_neg (by omega)]

theorem putList_succ (f : ℤ → Symbol) (a : ℤ) (n : ℕ) (l : List Symbol) :
    putList (Function.update f a (l.headD .blank)) (a + 1) n l.tail = putList f a (n + 1) l := by
  funext p
  unfold putList
  by_cases hp : p = a
  · subst hp
    rw [if_neg (by omega), if_pos (by push_cast; omega)]
    cases l <;> simp
  · by_cases hr : a + 1 ≤ p ∧ p < a + 1 + n
    · rw [if_pos hr, if_pos (by push_cast; omega)]
      obtain ⟨q, hq⟩ : ∃ q : ℕ, (p - a).toNat = q + 1 := ⟨(p - a).toNat - 1, by omega⟩
      rw [hq, show (p - (a + 1)).toNat = q by omega, List.getElem?_tail]
    · rw [if_neg hr, if_neg (by push_cast; omega), Function.update_of_ne hp]

theorem putList_of_lt {f : ℤ → Symbol} {a : ℤ} {n : ℕ} {l : List Symbol} {p : ℤ} (h : p < a) :
    putList f a n l p = f p := by
  unfold putList; rw [if_neg (by omega)]

theorem putList_of_ge {f : ℤ → Symbol} {a : ℤ} {n : ℕ} {l : List Symbol} {p : ℤ}
    (h : a + n ≤ p) : putList f a n l p = f p := by
  unfold putList; rw [if_neg (by omega)]

/-- Inside the list. -/
theorem putList_get {f : ℤ → Symbol} {a : ℤ} {n : ℕ} {l : List Symbol} {i : ℕ}
    (hi : i < l.length) (hn : i < n) : putList f a n l (a + i) = l[i] := by
  unfold putList
  rw [if_pos (by omega), show (a + (i : ℤ) - a).toNat = i by omega]
  simp [hi]

/-- Past the list: padding, or untouched cells that were blank already. -/
theorem putList_blank {f : ℤ → Symbol} {a : ℤ} {n : ℕ} {l : List Symbol} {p : ℤ}
    (hl : a + l.length ≤ p) (hf : f p = .blank) : putList f a n l p = .blank := by
  unfold putList
  split_ifs with h
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · exact hf

/-! ## Block transfers -/

/-- One `cpErase s d Rt _` step: copy the scanned cell of tape `s` to tape `d`, blank it,
move head `s` right and head `d` by `δ`. -/
def cpStep (s d : Fin 3) (δ : ℤ) (τ : Tapes) : Tapes :=
  (((τ.write d (τ.tapes s (τ.heads s))).write s .blank).moveBy s 1).moveBy d δ

/-- `n` cells moved from tape `s` (blanked) to tape `d`, both heads going right. -/
def xferR (τ : Tapes) (s d : Fin 3) (n : ℕ) : Tapes :=
  (τ.set s (τ.heads s + n)
      (fun p => if τ.heads s ≤ p ∧ p < τ.heads s + n then .blank else τ.tapes s p)).set d
    (τ.heads d + n)
    (fun p => if τ.heads d ≤ p ∧ p < τ.heads d + n then τ.tapes s (τ.heads s + (p - τ.heads d))
      else τ.tapes d p)

/-- `n` cells moved from tape `s` (blanked) to tape `d`, head `s` going right and
head `d` going left (so the copy is reversed). -/
def xferL (τ : Tapes) (s d : Fin 3) (n : ℕ) : Tapes :=
  (τ.set s (τ.heads s + n)
      (fun p => if τ.heads s ≤ p ∧ p < τ.heads s + n then .blank else τ.tapes s p)).set d
    (τ.heads d - n)
    (fun p => if τ.heads d - n < p ∧ p ≤ τ.heads d then τ.tapes s (τ.heads s + (τ.heads d - p))
      else τ.tapes d p)

section xfer

variable (τ : Tapes) {s d : Fin 3} (hsd : s ≠ d) (n : ℕ)

theorem xferR_heads_dst : (xferR τ s d n).heads d = τ.heads d + n := by simp [xferR]
theorem xferR_tapes_dst : (xferR τ s d n).tapes d =
    fun p => if τ.heads d ≤ p ∧ p < τ.heads d + n then τ.tapes s (τ.heads s + (p - τ.heads d))
      else τ.tapes d p := by
  simp [xferR]
theorem xferL_heads_dst : (xferL τ s d n).heads d = τ.heads d - n := by simp [xferL]
theorem xferL_tapes_dst : (xferL τ s d n).tapes d =
    fun p => if τ.heads d - n < p ∧ p ≤ τ.heads d then τ.tapes s (τ.heads s + (τ.heads d - p))
      else τ.tapes d p := by
  simp [xferL]

include hsd

theorem xferR_heads_src : (xferR τ s d n).heads s = τ.heads s + n := by simp [xferR, hsd]
theorem xferR_tapes_src : (xferR τ s d n).tapes s =
    fun p => if τ.heads s ≤ p ∧ p < τ.heads s + n then .blank else τ.tapes s p := by
  simp [xferR, hsd]
theorem xferL_heads_src : (xferL τ s d n).heads s = τ.heads s + n := by simp [xferL, hsd]
theorem xferL_tapes_src : (xferL τ s d n).tapes s =
    fun p => if τ.heads s ≤ p ∧ p < τ.heads s + n then .blank else τ.tapes s p := by
  simp [xferL, hsd]

omit hsd

theorem xferR_heads_other {j : Fin 3} (hs : j ≠ s) (hd : j ≠ d) :
    (xferR τ s d n).heads j = τ.heads j := by simp [xferR, hs, hd]
theorem xferR_tapes_other {j : Fin 3} (hs : j ≠ s) (hd : j ≠ d) :
    (xferR τ s d n).tapes j = τ.tapes j := by simp [xferR, hs, hd]
theorem xferL_heads_other {j : Fin 3} (hs : j ≠ s) (hd : j ≠ d) :
    (xferL τ s d n).heads j = τ.heads j := by simp [xferL, hs, hd]
theorem xferL_tapes_other {j : Fin 3} (hs : j ≠ s) (hd : j ≠ d) :
    (xferL τ s d n).tapes j = τ.tapes j := by simp [xferL, hs, hd]

theorem xferR_zero (s d : Fin 3) : xferR τ s d 0 = τ := by
  have h1 : (fun p => if τ.heads s ≤ p ∧ p < τ.heads s + ((0 : ℕ) : ℤ) then Symbol.blank
      else τ.tapes s p) = τ.tapes s := by
    funext p; rw [if_neg (by omega)]
  have h2 : (fun p => if τ.heads d ≤ p ∧ p < τ.heads d + ((0 : ℕ) : ℤ) then
      τ.tapes s (τ.heads s + (p - τ.heads d)) else τ.tapes d p) = τ.tapes d := by
    funext p; rw [if_neg (by omega)]
  unfold xferR
  rw [h1, h2]
  simp

theorem xferL_zero (s d : Fin 3) : xferL τ s d 0 = τ := by
  have h1 : (fun p => if τ.heads s ≤ p ∧ p < τ.heads s + ((0 : ℕ) : ℤ) then Symbol.blank
      else τ.tapes s p) = τ.tapes s := by
    funext p; rw [if_neg (by omega)]
  have h2 : (fun p => if τ.heads d - ((0 : ℕ) : ℤ) < p ∧ p ≤ τ.heads d then
      τ.tapes s (τ.heads s + (τ.heads d - p)) else τ.tapes d p) = τ.tapes d := by
    funext p; rw [if_neg (by omega)]
  unfold xferL
  rw [h1, h2]
  simp

include hsd

theorem xferR_step : cpStep s d 1 (xferR τ s d n) = xferR τ s d (n + 1) := by
  apply Tapes.ext
  · funext j
    by_cases hjs : j = s
    · subst hjs
      simp only [cpStep, Tapes.moveBy_heads, Tapes.write_heads, Function.update_of_ne hsd,
        Function.update_self, xferR_heads_src τ hsd]
      push_cast; ring
    · by_cases hjd : j = d
      · subst hjd
        simp only [cpStep, Tapes.moveBy_heads, Tapes.write_heads, Function.update_of_ne hjs,
          Function.update_self, xferR_heads_dst τ]
        push_cast; ring
      · simp only [cpStep, Tapes.moveBy_heads, Tapes.write_heads, Function.update_of_ne hjs,
          Function.update_of_ne hjd, xferR_heads_other τ _ hjs hjd]
  · funext j p
    by_cases hjs : j = s
    · subst hjs
      simp only [cpStep, Tapes.moveBy_tapes, Tapes.write_tapes, Tapes.write_heads,
        Function.update_of_ne hsd, Function.update_self, xferR_heads_src τ hsd,
        xferR_tapes_src τ hsd, Function.update_apply]
      push_cast
      split_ifs <;> first | rfl | omega
    · by_cases hjd : j = d
      · subst hjd
        simp only [cpStep, Tapes.moveBy_tapes, Tapes.write_tapes, Tapes.write_heads,
          Function.update_of_ne hjs, Function.update_self, xferR_heads_src τ hsd,
          xferR_heads_dst τ, xferR_tapes_src τ hsd, xferR_tapes_dst τ,
          Function.update_apply]
        push_cast
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      · simp only [cpStep, Tapes.moveBy_tapes, Tapes.write_tapes, Tapes.write_heads,
          Function.update_of_ne hjs, Function.update_of_ne hjd, xferR_tapes_other τ _ hjs hjd]

theorem xferL_step : cpStep s d (-1) (xferL τ s d n) = xferL τ s d (n + 1) := by
  apply Tapes.ext
  · funext j
    by_cases hjs : j = s
    · subst hjs
      simp only [cpStep, Tapes.moveBy_heads, Tapes.write_heads, Function.update_of_ne hsd,
        Function.update_self, xferL_heads_src τ hsd]
      push_cast; ring
    · by_cases hjd : j = d
      · subst hjd
        simp only [cpStep, Tapes.moveBy_heads, Tapes.write_heads, Function.update_of_ne hjs,
          Function.update_self, xferL_heads_dst τ]
        push_cast; ring
      · simp only [cpStep, Tapes.moveBy_heads, Tapes.write_heads, Function.update_of_ne hjs,
          Function.update_of_ne hjd, xferL_heads_other τ _ hjs hjd]
  · funext j p
    by_cases hjs : j = s
    · subst hjs
      simp only [cpStep, Tapes.moveBy_tapes, Tapes.write_tapes, Tapes.write_heads,
        Function.update_of_ne hsd, Function.update_self, xferL_heads_src τ hsd,
        xferL_tapes_src τ hsd, Function.update_apply]
      push_cast
      split_ifs <;> first | rfl | omega
    · by_cases hjd : j = d
      · subst hjd
        simp only [cpStep, Tapes.moveBy_tapes, Tapes.write_tapes, Tapes.write_heads,
          Function.update_of_ne hjs, Function.update_self, xferL_heads_src τ hsd,
          xferL_heads_dst τ, xferL_tapes_src τ hsd, xferL_tapes_dst τ,
          Function.update_apply]
        push_cast
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      · simp only [cpStep, Tapes.moveBy_tapes, Tapes.write_tapes, Tapes.write_heads,
          Function.update_of_ne hjs, Function.update_of_ne hjd, xferL_tapes_other τ _ hjs hjd]

theorem xferR_iter (c : ℕ) : (cpStep s d 1)^[c] (xferR τ s d n) = xferR τ s d (n + c) := by
  induction c generalizing n with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply, xferR_step τ hsd, ih]
    congr 1; omega

end xfer

namespace Mc

/-! ## 7-cell stepping loops -/

/-- Step left seven cells at a time while the scanned symbol is nonblank. -/
theorem exec_step7_isnt (k : Fin 3) :
    ∀ (j : ℕ) (τ : Tapes) (h : ℤ), τ.heads k = h →
      (∀ i : ℕ, i < j → τ.tapes k (h - 7 * i) ≠ .blank) →
      τ.tapes k (h - 7 * j) = .blank →
      MExec (.while (isnt k bl) (seqN 7 (mv k L))) τ (τ.set k (h - 7 * j) (τ.tapes k))
        (8 * j + 1)
  | 0, τ, h, hh, _, hb => by
    subst hh
    exact (exec_while_isnt_done (by simpa using hb)).congr (by simp) rfl
  | j + 1, τ, h, hh, hnb, hb => by
    subst hh
    have h0 : τ.tapes k (τ.heads k) ≠ .blank := by simpa using hnb 0 (by omega)
    have ih := exec_step7_isnt k j (τ.moveBy k (-(7 : ℕ))) (τ.heads k - 7) (by simp; ring)
      (fun i hi => by
        have := hnb (i + 1) (by omega)
        rw [Tapes.moveBy_tapes]
        rwa [show τ.heads k - 7 * ((i + 1 : ℕ) : ℤ) = τ.heads k - 7 - 7 * i by
          push_cast; ring] at this)
      (by
        rw [Tapes.moveBy_tapes]
        rwa [show τ.heads k - 7 * ((j + 1 : ℕ) : ℤ) = τ.heads k - 7 - 7 * j by
          push_cast; ring] at hb)
    refine (exec_while_isnt_step h0 (exec_seqN_mv_left k 7 τ (by norm_num)) ih).congr ?_
      (by omega)
    rw [Tapes.moveBy_eq_set, Tapes.set_set, Tapes.set_tapes_same]
    congr 1; push_cast; ring

/-- Step left seven cells at a time while the scanned symbol is blank. -/
theorem exec_step7_is (k : Fin 3) :
    ∀ (j : ℕ) (τ : Tapes) (h : ℤ), τ.heads k = h →
      (∀ i : ℕ, i < j → τ.tapes k (h - 7 * i) = .blank) →
      τ.tapes k (h - 7 * j) ≠ .blank →
      MExec (.while (is k bl) (seqN 7 (mv k L))) τ (τ.set k (h - 7 * j) (τ.tapes k))
        (8 * j + 1)
  | 0, τ, h, hh, _, hb => by
    subst hh
    exact (exec_while_is_done (by simpa using hb)).congr (by simp) rfl
  | j + 1, τ, h, hh, hnb, hb => by
    subst hh
    have h0 : τ.tapes k (τ.heads k) = .blank := by simpa using hnb 0 (by omega)
    have ih := exec_step7_is k j (τ.moveBy k (-(7 : ℕ))) (τ.heads k - 7) (by simp; ring)
      (fun i hi => by
        have := hnb (i + 1) (by omega)
        rw [Tapes.moveBy_tapes]
        rwa [show τ.heads k - 7 * ((i + 1 : ℕ) : ℤ) = τ.heads k - 7 - 7 * i by
          push_cast; ring] at this)
      (by
        rw [Tapes.moveBy_tapes]
        rwa [show τ.heads k - 7 * ((j + 1 : ℕ) : ℤ) = τ.heads k - 7 - 7 * j by
          push_cast; ring] at hb)
    refine (exec_while_is_step h0 (exec_seqN_mv_left k 7 τ (by norm_num)) ih).congr ?_
      (by omega)
    rw [Tapes.moveBy_eq_set, Tapes.set_set, Tapes.set_tapes_same]
    congr 1; push_cast; ring

/-! ## Transfer loops -/

theorem exec_cpErase_R (τ : Tapes) {s d : Fin 3} (hsd : s ≠ d) :
    MExec (cpErase s d Rt Rt) τ (cpStep s d 1 τ) 1 := exec_cpErase τ hsd Rt Rt

theorem exec_cpErase_L (τ : Tapes) {s d : Fin 3} (hsd : s ≠ d) :
    MExec (cpErase s d Rt L) τ (cpStep s d (-1) τ) 1 := exec_cpErase τ hsd Rt L

/-- The block-move loop of `mergeFrom`: `r` more instruction slots whose first symbols
are nonblank, then a blank. -/
theorem exec_moveBlock {s d : Fin 3} (hsd : s ≠ d) (τ : Tapes) :
    ∀ (r n : ℕ),
      (∀ i : ℕ, i < r → τ.tapes s (τ.heads s + 7 * (n + i : ℕ)) ≠ .blank) →
      τ.tapes s (τ.heads s + 7 * (n + r : ℕ)) = .blank →
      MExec (.while (isnt s bl) (seqN 7 (cpErase s d Rt Rt))) (xferR τ s d (7 * n))
        (xferR τ s d (7 * (n + r))) (8 * r + 1)
  | 0, n, _, hb => by
    refine (exec_while_isnt_done ?_).congr rfl rfl
    rw [xferR_heads_src τ hsd, xferR_tapes_src τ hsd]
    simp only
    rw [if_neg (by omega)]
    simpa using hb
  | r + 1, n, hnb, hb => by
    have h0 : (xferR τ s d (7 * n)).tapes s ((xferR τ s d (7 * n)).heads s) ≠ .blank := by
      rw [xferR_heads_src τ hsd, xferR_tapes_src τ hsd]
      simp only
      rw [if_neg (by omega)]
      have := hnb 0 (by omega)
      simpa using this
    have hbody : MExec (seqN 7 (cpErase s d Rt Rt)) (xferR τ s d (7 * n))
        (xferR τ s d (7 * (n + 1))) 7 :=
      (exec_seqN_iter (fun τ => exec_cpErase_R τ hsd) 6 (xferR τ s d (7 * n))).congr
        (by rw [xferR_iter τ hsd]; congr 1) (by norm_num)
    have ih := exec_moveBlock hsd τ r (n + 1)
      (fun i hi => by
        have := hnb (i + 1) (by omega)
        rwa [show n + (i + 1) = n + 1 + i by omega] at this)
      (by rwa [show n + (r + 1) = n + 1 + r by omega] at hb)
    exact (exec_while_isnt_step h0 hbody ih).congr (by congr 2; omega) (by omega)

/-- The input-moving loop of `initTapes`. -/
theorem exec_moveRev {s d : Fin 3} (hsd : s ≠ d) (τ : Tapes) :
    ∀ (r n : ℕ),
      (∀ i : ℕ, i < r → τ.tapes s (τ.heads s + (n + i : ℕ)) ≠ .blank) →
      τ.tapes s (τ.heads s + (n + r : ℕ)) = .blank →
      MExec (.while (isnt s bl) (cpErase s d Rt L)) (xferL τ s d n)
        (xferL τ s d (n + r)) (2 * r + 1)
  | 0, n, _, hb => by
    refine (exec_while_isnt_done ?_).congr rfl rfl
    rw [xferL_heads_src τ hsd, xferL_tapes_src τ hsd]
    simp only
    rw [if_neg (by omega)]
    simpa using hb
  | r + 1, n, hnb, hb => by
    have h0 : (xferL τ s d n).tapes s ((xferL τ s d n).heads s) ≠ .blank := by
      rw [xferL_heads_src τ hsd, xferL_tapes_src τ hsd]
      simp only
      rw [if_neg (by omega)]
      have := hnb 0 (by omega)
      simpa using this
    have hbody : MExec (cpErase s d Rt L) (xferL τ s d n) (xferL τ s d (n + 1)) 1 :=
      (exec_cpErase_L _ hsd).congr (xferL_step τ hsd n) rfl
    have ih := exec_moveRev hsd τ r (n + 1)
      (fun i hi => by
        have := hnb (i + 1) (by omega)
        rwa [show n + (i + 1) = n + 1 + i by omega] at this)
      (by rwa [show n + (r + 1) = n + 1 + r by omega] at hb)
    exact (exec_while_isnt_step h0 hbody ih).congr (by congr 1; omega) (by omega)

/-! ## `writeAll` -/

/-- The tapes after `writeAll` has run for `n` steps. -/
def writeRes (τ : Tapes) (n : ℕ) (as bs cs : List Symbol) : Tapes :=
  ((τ.set 0 (τ.heads 0 + n) (putList (τ.tapes 0) (τ.heads 0) n as)).set 1 (τ.heads 1 + n)
    (putList (τ.tapes 1) (τ.heads 1) n bs)).set 2 (τ.heads 2 + n)
    (putList (τ.tapes 2) (τ.heads 2) n cs)

theorem writeRes_zero (τ : Tapes) (as bs cs : List Symbol) : writeRes τ 0 as bs cs = τ := by
  simp [writeRes]

theorem writeRes_step (τ : Tapes) (n : ℕ) (as bs cs : List Symbol) :
    writeRes ((((((τ.write 0 (as.headD bl)).write 1 (bs.headD bl)).write 2 (cs.headD bl)).moveBy
      0 1).moveBy 1 1).moveBy 2 1) n as.tail bs.tail cs.tail = writeRes τ (n + 1) as bs cs := by
  apply Tapes.ext
  · funext k; fin_cases k <;> simp [writeRes] <;> ring
  · funext k
    fin_cases k <;> simp [writeRes] <;> rw [← putList_succ] <;> simp

theorem exec_writeAll : ∀ (as bs cs : List Symbol) (τ : Tapes), as ≠ [] →
    MExec (writeAll as bs cs) τ (writeRes τ as.length as bs cs) as.length
  | [], _, _, _, h => absurd rfl h
  | [a], bs, cs, τ, _ =>
    (exec_writer τ a (bs.headD bl) (cs.headD bl)).congr
      (by
        show _ = writeRes τ (0 + 1) [a] bs cs
        rw [← writeRes_step τ 0 [a] bs cs, writeRes_zero]; rfl) rfl
  | a :: a' :: as, bs, cs, τ, _ =>
    (MExec.seq (exec_writer τ a (bs.headD bl) (cs.headD bl))
      (exec_writeAll (a' :: as) bs.tail cs.tail _ (by simp))).congr
      (writeRes_step τ _ (a :: a' :: as) bs cs) (by simp; omega)

end Mc

end HermiteSVP.Candidate
