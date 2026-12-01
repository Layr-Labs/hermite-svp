import TuringCandidate.MicroLemmas

/-!
# Tape-1 routines and the opcodes `half`, `one`, `label`, `outsym`, `halt`

Routine specifications are stated for the tape-1 layouts `AccLay` / `OutLay`
(or for raw cell positions), then lifted to `Rep1` and `RepAt`.
All results on tape 1 are in set-normal form `τ.set 1 h f`.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Two tape transformers -/

/-- Tape content with the cells `(a, b]` blanked. -/
def blankIoc (f : ℤ → Symbol) (a b : ℤ) : ℤ → Symbol :=
  fun p => if a < p ∧ p ≤ b then .blank else f p

theorem blankIoc_of_mem {f : ℤ → Symbol} {a b p : ℤ} (h₁ : a < p) (h₂ : p ≤ b) :
    blankIoc f a b p = .blank := by
  unfold blankIoc; rw [if_pos ⟨h₁, h₂⟩]

theorem blankIoc_of_le {f : ℤ → Symbol} {a b p : ℤ} (h : p ≤ a) : blankIoc f a b p = f p := by
  unfold blankIoc; rw [if_neg (by omega)]

theorem blankIoc_of_gt {f : ℤ → Symbol} {a b p : ℤ} (h : b < p) : blankIoc f a b p = f p := by
  unfold blankIoc; rw [if_neg (by omega)]

@[simp] theorem blankIoc_self (f : ℤ → Symbol) (a : ℤ) : blankIoc f a a = f := by
  funext p; unfold blankIoc; rw [if_neg (by omega)]

/-- Tape content with each cell in `(a, b]` replaced by its left neighbour. -/
def shiftIoc (f : ℤ → Symbol) (a b : ℤ) : ℤ → Symbol :=
  fun p => if a < p ∧ p ≤ b then f (p - 1) else f p

theorem shiftIoc_of_mem {f : ℤ → Symbol} {a b p : ℤ} (h₁ : a < p) (h₂ : p ≤ b) :
    shiftIoc f a b p = f (p - 1) := by
  unfold shiftIoc; rw [if_pos ⟨h₁, h₂⟩]

theorem shiftIoc_of_le {f : ℤ → Symbol} {a b p : ℤ} (h : p ≤ a) : shiftIoc f a b p = f p := by
  unfold shiftIoc; rw [if_neg (by omega)]

theorem shiftIoc_of_gt {f : ℤ → Symbol} {a b p : ℤ} (h : b < p) : shiftIoc f a b p = f p := by
  unfold shiftIoc; rw [if_neg (by omega)]

@[simp] theorem shiftIoc_self (f : ℤ → Symbol) (a : ℤ) : shiftIoc f a a = f := by
  funext p; unfold shiftIoc; rw [if_neg (by omega)]

namespace Mc

/-! ## Positional routine specifications -/

theorem exec_skipArg (τ : Tapes) : MExec skipArg τ (τ.moveBy 0 4) 4 :=
  (exec_seqN_mv_right 0 4 τ (by norm_num)).congr (by simp) rfl

/-- `homeA`: over `j` nonblank cells rightwards to a blank, then one cell back. -/
theorem exec_homeA' {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {j : ℕ} (hh : τ.heads 1 = h)
    (hf : τ.tapes 1 = f) (hnb : ∀ i : ℕ, i < j → f (h + i) ≠ .blank) (hb : f (h + j) = .blank) :
    MExec homeA τ (τ.set 1 (h + j - 1) f) (2 * j + 2) :=
  (MExec.seq (exec_scanTo_right' hh hf hnb hb) (exec_mvL_at τ 1 (h + j) f)).congr rfl (by omega)

theorem exec_homeA_at (τ : Tapes) {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hnb : ∀ i : ℕ, i < j → f (h + i) ≠ .blank) (hb : f (h + j) = .blank) :
    MExec homeA (τ.set 1 h f) (τ.set 1 (h + j - 1) f) (2 * j + 2) :=
  (MExec.seq (exec_scanTo_right_at τ 1 hnb hb) (exec_mvL_at τ 1 (h + j) f)).congr rfl (by omega)

/-- The erasing loop (`trimHome`'s first loop, and all of opcode `halt`): blank `j`
nonblank cells leftwards from the head, stopping on the blank after them. -/
theorem exec_eraseLeft (k : Fin 3) :
    ∀ (j : ℕ) (τ : Tapes) (h : ℤ) (f : ℤ → Symbol), τ.heads k = h → τ.tapes k = f →
      (∀ i : ℕ, i < j → f (h - i) ≠ .blank) → f (h - j) = .blank →
      MExec (.while (isnt k bl) (wrmv k bl L)) τ (τ.set k (h - j) (blankIoc f (h - j) h))
        (2 * j + 1)
  | 0, τ, h, f, hh, hf, _, hb => by
    subst hh; subst hf
    exact (exec_while_isnt_done (by simpa using hb)).congr (by simp) rfl
  | j + 1, τ, h, f, hh, hf, hnb, hb => by
    have h0 : τ.tapes k (τ.heads k) ≠ .blank := by
      rw [hh, hf]; simpa using hnb 0 (by omega)
    have hnb' : ∀ i : ℕ, i < j → Function.update f h Symbol.blank (h - 1 - i) ≠ .blank := by
      intro i hi
      rw [Function.update_of_ne (by omega)]
      have := hnb (i + 1) (by omega)
      rwa [show h - ((i + 1 : ℕ) : ℤ) = h - 1 - i by push_cast; ring] at this
    have hb' : Function.update f h Symbol.blank (h - 1 - j) = .blank := by
      rw [Function.update_of_ne (by omega)]
      rwa [show h - ((j + 1 : ℕ) : ℤ) = h - 1 - j by push_cast; ring] at hb
    have ih := exec_eraseLeft k j (τ.set k (h + Move.offset L) (Function.update f h bl)) (h - 1)
      (Function.update f h Symbol.blank) (by simp [sub_eq_add_neg]) (by simp) hnb' hb'
    refine (exec_while_isnt_step h0 (exec_wrmv' hh hf bl L) ih).congr ?_ (by omega)
    rw [Tapes.set_set]
    congr 1
    · push_cast; ring
    · funext p
      simp only [blankIoc, Function.update_apply]
      push_cast
      split_ifs <;> first | rfl | omega

/-- `trimHome`: blank the `j` nonblank cells leftwards from the head `h`, come back over
them and over `g` further blanks, then go to the right end of the `r`-cell nonblank
block that follows (which must be bounded by a blank on its right). -/
theorem exec_trimHome {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {j g r : ℕ} (hh : τ.heads 1 = h)
    (hf : τ.tapes 1 = f) (hnb : ∀ i : ℕ, i < j → f (h - i) ≠ .blank) (hb : f (h - j) = .blank)
    (hg : ∀ i : ℕ, i < g → f (h + 1 + i) = .blank)
    (hr : ∀ i : ℕ, i < r → f (h + 1 + g + i) ≠ .blank) (hr0 : 0 < r)
    (hrb : f (h + 1 + g + r) = .blank) :
    MExec trimHome τ (τ.set 1 (h + g + r) (blankIoc f (h - j) h)) (4 * j + 2 * g + 2 * r + 5) := by
  have e1 := exec_eraseLeft 1 j τ h f hh hf hnb hb
  have e2 := exec_mvR_at τ 1 (h - j) (blankIoc f (h - j) h)
  have e3 := exec_skipBl_right_at τ 1 (h := h - j + 1) (f := blankIoc f (h - j) h) (j := j + g)
    (fun i hi => by
      by_cases hij : i < j
      · exact blankIoc_of_mem (by omega) (by omega)
      · rw [blankIoc_of_gt (by omega)]
        have := hg (i - j) (by omega)
        rwa [show h + 1 + ((i - j : ℕ) : ℤ) = h - j + 1 + i by omega] at this)
    (by
      rw [blankIoc_of_gt (by push_cast; omega)]
      have := hr 0 hr0
      rwa [show h + 1 + (g : ℤ) + ((0 : ℕ) : ℤ) = h - j + 1 + ((j + g : ℕ) : ℤ) by
        push_cast; ring] at this)
  have e4 := exec_homeA_at τ (h := h - j + 1 + ((j + g : ℕ) : ℤ)) (f := blankIoc f (h - j) h)
    (j := r)
    (fun i hi => by
      rw [blankIoc_of_gt (by push_cast; omega)]
      have := hr i hi
      rwa [show h + 1 + (g : ℤ) + (i : ℤ) = h - j + 1 + ((j + g : ℕ) : ℤ) + i by
        push_cast; ring] at this)
    (by
      rw [blankIoc_of_gt (by push_cast; omega)]
      rwa [show h + 1 + (g : ℤ) + (r : ℤ) = h - j + 1 + ((j + g : ℕ) : ℤ) + r by
        push_cast; ring] at hrb)
  refine (MExec.seq e1 (MExec.seq e2 (MExec.seq e3 e4))).congr ?_ (by omega)
  congr 1; push_cast; ring

/-! ## Accumulator routines on the layout `AccLay` -/

/-- `homeA` from digit `i` of the accumulator back to cell -2. -/
theorem exec_homeA_acc {τ : Tapes} {l : List Symbol} {i : ℕ} (hh : τ.heads 1 = -2 - i)
    (ha : AccLay (τ.tapes 1) l) (hgap : τ.tapes 1 (-1) = .blank) (hi : i < l.length) :
    MExec homeA τ (τ.set 1 (-2) (τ.tapes 1)) (2 * i + 4) := by
  refine (exec_homeA' (j := i + 1) hh rfl (fun n hn => ?_) ?_).congr ?_ (by omega)
  · have := ha.cell_ne_blank (i := i - n) (by omega)
    rwa [show (-2 : ℤ) - ((i - n : ℕ) : ℤ) = -2 - i + n by omega] at this
  · rw [← hgap]; congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- `setAZero`: any accumulator becomes `[zero]`; cells `≥ -1` are untouched. -/
theorem exec_setAZero {τ : Tapes} {l : List Symbol} (hh : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) l) (hl : l ≠ []) (hgap : τ.tapes 1 (-1) = .blank) :
    ∃ f', MExec setAZero τ (τ.set 1 (-2) f') (4 * l.length + 4) ∧ AccLay f' [.zero] ∧
      ∀ p, -1 ≤ p → f' p = τ.tapes 1 p := by
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  have e1 : MExec (wrmv 1 z L) τ
      (τ.set 1 (-3) (Function.update (τ.tapes 1) (-2) Symbol.zero)) 1 :=
    (exec_wrmv' hh rfl z L).congr (by simp) rfl
  have e2 := exec_trimHome (τ := τ.set 1 (-3) (Function.update (τ.tapes 1) (-2) Symbol.zero))
    (h := -3) (f := Function.update (τ.tapes 1) (-2) Symbol.zero) (j := l.length - 1) (g := 0)
    (r := 1) (by simp) (by simp)
    (fun i hi => by
      rw [Function.update_of_ne (by omega)]
      have := ha.cell_ne_blank (i := i + 1) (by omega)
      rwa [show (-2 : ℤ) - ((i + 1 : ℕ) : ℤ) = -3 - i by push_cast; ring] at this)
    (by
      rw [Function.update_of_ne (by omega)]
      have := ha.left_blank
      rwa [show (-2 : ℤ) - (l.length : ℤ) = -3 - ((l.length - 1 : ℕ) : ℤ) by omega] at this)
    (fun i hi => absurd hi (by omega))
    (fun i hi => by
      have : i = 0 := by omega
      subst this
      simp)
    (by norm_num)
    (by simpa using hgap)
  rw [Tapes.set_set] at e2
  refine ⟨_, (MExec.seq e1 e2).congr (by congr 1) (by omega), ?_, ?_⟩
  · refine ⟨fun i hi => ?_, fun p hp => ?_, by simp⟩
    · have : i = 0 := by simpa using hi
      subst this
      rw [blankIoc_of_gt (by simp)]; simp
    · simp only [List.length_cons, List.length_nil] at hp
      by_cases hp' : -3 - ((l.length - 1 : ℕ) : ℤ) < p
      · exact blankIoc_of_mem hp' (by push_cast at hp; omega)
      · rw [blankIoc_of_le (by omega), Function.update_of_ne (by omega)]
        exact ha.accEnd p (by omega)
  · intro p hp
    rw [blankIoc_of_gt (by omega), Function.update_of_ne (by omega)]

/-- `setAOne`: any accumulator becomes `[one, zero]`; cells `≥ -1` are untouched. -/
theorem exec_setAOne {τ : Tapes} {l : List Symbol} (hh : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) l) (hgap : τ.tapes 1 (-1) = .blank) :
    ∃ f', MExec setAOne τ (τ.set 1 (-2) f') (4 * (l.length - 2) + 11) ∧
      AccLay f' [.one, .zero] ∧ ∀ p, -1 ≤ p → f' p = τ.tapes 1 p := by
  have e1 : MExec (wrmv 1 o L) τ
      (τ.set 1 (-3) (Function.update (τ.tapes 1) (-2) Symbol.one)) 1 :=
    (exec_wrmv' hh rfl o L).congr (by simp) rfl
  have e2 : MExec (wrmv 1 z L) (τ.set 1 (-3) (Function.update (τ.tapes 1) (-2) Symbol.one))
      (τ.set 1 (-4) (Function.update (Function.update (τ.tapes 1) (-2) Symbol.one) (-3)
        Symbol.zero)) 1 :=
    (exec_wrmvL_at τ 1 (-3) _ z).congr (by simp) rfl
  have e3 := exec_trimHome
    (τ := τ.set 1 (-4) (Function.update (Function.update (τ.tapes 1) (-2) Symbol.one) (-3)
        Symbol.zero))
    (h := -4)
    (f := Function.update (Function.update (τ.tapes 1) (-2) Symbol.one) (-3) Symbol.zero)
    (j := l.length - 2) (g := 0) (r := 2) (by simp) (by simp)
    (fun i hi => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have := ha.cell_ne_blank (i := i + 2) (by omega)
      rwa [show (-2 : ℤ) - ((i + 2 : ℕ) : ℤ) = -4 - i by push_cast; ring] at this)
    (by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ha.accEnd _ (by omega))
    (fun i hi => absurd hi (by omega))
    (fun i hi => by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp)
    (by norm_num)
    (by simpa using hgap)
  rw [Tapes.set_set] at e3
  refine ⟨_, (MExec.seq e1 (MExec.seq e2 e3)).congr (by congr 1) (by omega), ?_, ?_⟩
  · refine ⟨fun i hi => ?_, fun p hp => ?_, by simp⟩
    · have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · rw [blankIoc_of_gt (by simp)]; simp
      · rw [blankIoc_of_gt (by simp)]; simp
    · simp only [List.length_cons, List.length_nil] at hp
      by_cases hp' : -4 - ((l.length - 2 : ℕ) : ℤ) < p
      · exact blankIoc_of_mem hp' (by push_cast at hp; omega)
      · rw [blankIoc_of_le (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact ha.accEnd p (by omega)
  · intro p hp
    rw [blankIoc_of_gt (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-! ### `halve` -/

/-- The body of `halve`'s loop: copy the scanned digit one cell to the right. -/
def halveBody : MStmt :=
  .ite (is 1 z) (mv 1 Rt ;; wr 1 z ;; mv 1 L ;; mv 1 L) (mv 1 Rt ;; wr 1 o ;; mv 1 L ;; mv 1 L)

theorem halve_eq : halve =
    (mv 1 L ;; .ite (is 1 bl) (mv 1 Rt)
      (.while (isnt 1 bl) halveBody ;; mv 1 Rt ;; wrmv 1 bl Rt ;; homeA)) := rfl

theorem exec_halveBody (τ : Tapes) (h : ℤ) (f : ℤ → Symbol) (hx : f h ≠ .blank) :
    MExec halveBody (τ.set 1 h f) (τ.set 1 (h - 1) (Function.update f (h + 1) (f h))) 5 := by
  have key : ∀ x, MExec (mv 1 Rt ;; wr 1 x ;; mv 1 L ;; mv 1 L) (τ.set 1 h f)
      (τ.set 1 (h - 1) (Function.update f (h + 1) x)) 4 := fun x =>
    (MExec.seq (exec_mvR_at τ 1 h f) (MExec.seq (exec_wr_at τ 1 (h + 1) f x)
      (MExec.seq (exec_mvL_at τ 1 (h + 1) _) (exec_mvL_at τ 1 (h + 1 - 1) _)))).congr
      (by congr 1; ring) rfl
  by_cases hz : f h = .zero
  · rw [hz]; exact exec_ite_is_pos_at hz (key _)
  · have ho : f h = .one := by
      cases hfh : f h <;> simp_all
    rw [ho]; exact exec_ite_is_neg_at hz (key _)

/-- `halve`'s loop: shift the `j` nonblank cells `h, h-1, …` one cell to the right. -/
theorem exec_halveLoop (τ : Tapes) :
    ∀ (j : ℕ) (h : ℤ) (f : ℤ → Symbol),
      (∀ i : ℕ, i < j → f (h - i) ≠ .blank) → f (h - j) = .blank →
      MExec (.while (isnt 1 bl) halveBody) (τ.set 1 h f)
        (τ.set 1 (h - j) (shiftIoc f (h + 1 - j) (h + 1))) (6 * j + 1)
  | 0, h, f, _, hb =>
    (exec_while_isnt_done (by simpa using hb)).congr (by simp) rfl
  | j + 1, h, f, hnb, hb => by
    have h0 : f h ≠ .blank := by simpa using hnb 0 (by omega)
    have hnb' : ∀ i : ℕ, i < j → Function.update f (h + 1) (f h) (h - 1 - i) ≠ .blank := by
      intro i hi
      rw [Function.update_of_ne (by omega)]
      have := hnb (i + 1) (by omega)
      rwa [show h - ((i + 1 : ℕ) : ℤ) = h - 1 - i by push_cast; ring] at this
    have hb' : Function.update f (h + 1) (f h) (h - 1 - j) = .blank := by
      rw [Function.update_of_ne (by omega)]
      rwa [show h - ((j + 1 : ℕ) : ℤ) = h - 1 - j by push_cast; ring] at hb
    have ih := exec_halveLoop τ j (h - 1) (Function.update f (h + 1) (f h)) hnb' hb'
    refine (exec_while_isnt_step (by simpa using h0) (exec_halveBody τ h f h0) ih).congr ?_
      (by omega)
    congr 1
    · push_cast; ring
    · funext p
      simp only [shiftIoc, Function.update_apply]
      push_cast
      split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- `halve`: drop the lowest digit (a one-digit accumulator is left alone);
cells `≥ -1` are untouched. -/
theorem exec_halve {τ : Tapes} {x : Symbol} {l : List Symbol} (hh : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) (x :: l)) (hgap : τ.tapes 1 (-1) = .blank) :
    ∃ f' t, MExec halve τ (τ.set 1 (-2) f') t ∧ t ≤ 8 * l.length + 7 ∧
      AccLay f' (if l = [] then [x] else l) ∧ ∀ p, -1 ≤ p → f' p = τ.tapes 1 p := by
  have e1 : MExec (mv 1 L) τ (τ.set 1 (-3) (τ.tapes 1)) 1 :=
    (exec_mv' hh rfl L).congr (by simp) rfl
  by_cases hl : l = []
  · subst hl
    have hb3 : τ.tapes 1 (-3) = .blank := ha.accEnd _ (by simp)
    have e2 : MExec (mv 1 Rt) (τ.set 1 (-3) (τ.tapes 1)) (τ.set 1 (-2) (τ.tapes 1)) 1 :=
      (exec_mvR_at τ 1 (-3) _).congr (by simp) rfl
    refine ⟨τ.tapes 1, _, MExec.seq e1 (exec_ite_is_pos_at hb3 e2), by simp, ?_, fun _ _ => rfl⟩
    simpa using ha
  · have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
    have hc3 : τ.tapes 1 (-3) ≠ .blank := by
      have := ha.cell_ne_blank (i := 1) (by simp; omega)
      simpa using this
    have e2 := exec_halveLoop τ l.length (-3) (τ.tapes 1)
      (fun i hi => by
        have := ha.cell_ne_blank (i := i + 1) (by simpa using hi)
        rwa [show (-2 : ℤ) - ((i + 1 : ℕ) : ℤ) = -3 - i by push_cast; ring] at this)
      (by
        have := ha.left_blank
        rwa [show (-2 : ℤ) - (((x :: l).length : ℕ) : ℤ) = -3 - l.length by
          simp; ring] at this)
    have e3 := exec_mvR_at τ 1 (-3 - (l.length : ℤ)) (shiftIoc (τ.tapes 1) (-3 + 1 - l.length)
      (-3 + 1))
    have e4 := exec_wrmvR_at τ 1 (-3 - (l.length : ℤ) + 1) (shiftIoc (τ.tapes 1)
      (-3 + 1 - l.length) (-3 + 1)) bl
    have e5 := exec_homeA_at τ (h := -3 - (l.length : ℤ) + 1 + 1)
      (f := Function.update (shiftIoc (τ.tapes 1) (-3 + 1 - l.length) (-3 + 1))
        (-3 - (l.length : ℤ) + 1) bl) (j := l.length)
      (fun i hi => by
        rw [Function.update_of_ne (by omega), shiftIoc_of_mem (by omega) (by omega)]
        have := ha.cell_ne_blank (i := l.length - i) (by rw [List.length_cons]; omega)
        rwa [show (-2 : ℤ) - ((l.length - i : ℕ) : ℤ) = -3 - (l.length : ℤ) + 1 + 1 + i - 1 by
          omega] at this)
      (by
        rw [Function.update_of_ne (by omega), shiftIoc_of_gt (by omega)]
        rw [show (-3 - (l.length : ℤ) + 1 + 1 + l.length) = -1 by ring]; exact hgap)
    rw [show (-3 - (l.length : ℤ) + 1 + 1 + l.length - 1) = -2 by ring] at e5
    refine ⟨_, _, MExec.seq e1 (exec_ite_is_neg_at hc3
      (MExec.seq e2 (MExec.seq e3 (MExec.seq e4 e5)))), by omega, ?_, ?_⟩
    · simp only [hl, if_false]
      refine ⟨fun i hi => ?_, fun p hp => ?_, fun y hy => ha.nb y (List.mem_cons_of_mem _ hy)⟩
      · rw [Function.update_of_ne (by omega), shiftIoc_of_mem (by omega) (by omega)]
        have := ha.cell (i := i + 1) (by simpa using hi)
        rw [show (-2 : ℤ) - ((i + 1 : ℕ) : ℤ) = -2 - i - 1 by push_cast; ring] at this
        simpa using this
      · by_cases hp' : p = -3 - (l.length : ℤ) + 1
        · rw [hp']; simp
        · rw [Function.update_of_ne hp', shiftIoc_of_le (by omega)]
          exact ha.accEnd p (by simp; omega)
    · intro p hp
      rw [Function.update_of_ne (by omega), shiftIoc_of_gt (by omega)]

/-! ### `emit` -/

/-- `emit x`: append the nonblank symbol `x` to the output and return to cell -2. -/
theorem exec_emit_sym {τ : Tapes} {out : List Bool} {x : Symbol} (hx : x ≠ .blank)
    (hh : τ.heads 1 = -2) (ho : OutLay (τ.tapes 1) out) :
    MExec (emit x) τ (τ.set 1 (-2) (Function.update (τ.tapes 1) out.length x))
      (4 * out.length + 8) := by
  have e1 : MExec (mv 1 Rt) τ (τ.set 1 (-1) (τ.tapes 1)) 1 :=
    (exec_mv' hh rfl Rt).congr (by simp) rfl
  have e2 : MExec (mv 1 Rt) (τ.set 1 (-1) (τ.tapes 1)) (τ.set 1 0 (τ.tapes 1)) 1 :=
    (exec_mvR_at τ 1 (-1) _).congr (by simp) rfl
  have e3 : MExec (scanTo 1 Rt) (τ.set 1 0 (τ.tapes 1)) (τ.set 1 out.length (τ.tapes 1))
      (2 * out.length + 1) :=
    (exec_scanTo_right_at τ 1 (h := 0) (f := τ.tapes 1) (j := out.length)
      (fun i hi => by simpa using ho.cell_ne_blank hi) (by simpa using ho.end_blank)).congr
      (by simp) rfl
  have e4 := exec_wr_at τ 1 (out.length : ℤ) (τ.tapes 1) x
  have e5 : MExec (scanTo 1 L) (τ.set 1 out.length (Function.update (τ.tapes 1) out.length x))
      (τ.set 1 (-1) (Function.update (τ.tapes 1) out.length x)) (2 * (out.length + 1) + 1) :=
    (exec_scanTo_left_at τ 1 (h := (out.length : ℤ))
      (f := Function.update (τ.tapes 1) out.length x) (j := out.length + 1)
      (fun i hi => by
        by_cases hi0 : i = 0
        · subst hi0; simpa using hx
        · rw [Function.update_of_ne (by omega)]
          have := ho.cell_ne_blank (i := out.length - i) (by omega)
          rwa [show (((out.length - i : ℕ) : ℤ)) = (out.length : ℤ) - i by omega] at this)
      (by
        rw [Function.update_of_ne (by push_cast; omega)]
        rw [← ho.gap]; congr 1; push_cast; ring)).congr
      (by congr 1; push_cast; ring) rfl
  have e6 : MExec (mv 1 L) (τ.set 1 (-1) (Function.update (τ.tapes 1) out.length x))
      (τ.set 1 (-2) (Function.update (τ.tapes 1) out.length x)) 1 :=
    (exec_mvL_at τ 1 (-1) _).congr (by simp) rfl
  exact (MExec.seq e1 (MExec.seq e2 (MExec.seq e3 (MExec.seq e4 (MExec.seq e5 e6))))).congr rfl
    (by omega)

/-! ### Tests on the accumulator -/

/-- The zero test of `jz` and `outsym`: run `A` if the accumulator is `[zero]`, `B` if
it is another even value, `C` if it is odd. -/
def zeroTest (A B C : MStmt) : MStmt :=
  .ite (is 1 z) (mv 1 L ;; .ite (is 1 bl) (mv 1 Rt ;; A) (mv 1 Rt ;; B)) C

theorem opCode_jz : opCode 8 = zeroTest jumpFwd skipArg skipArg := rfl
theorem opCode_outsym : opCode 14 = (zeroTest (emit z) (emit o) (emit o) ;; skipArg) := rfl

theorem exec_zeroTest_odd {τ τ' : Tapes} {t : ℕ} {A B C : MStmt}
    (h : τ.tapes 1 (τ.heads 1) ≠ .zero) (hC : MExec C τ τ' t) :
    MExec (zeroTest A B C) τ τ' (t + 1) := exec_ite_is_neg h hC

theorem exec_zeroTest_zero {τ τ' : Tapes} {t : ℕ} {A B C : MStmt}
    (h : τ.tapes 1 (τ.heads 1) = .zero) (h' : τ.tapes 1 (τ.heads 1 - 1) = .blank)
    (hA : MExec A τ τ' t) : MExec (zeroTest A B C) τ τ' (t + 4) := by
  have e : (τ.moveBy 1 (-1)).moveBy 1 1 = τ := by simp
  have hA' : MExec A ((τ.moveBy 1 (-1)).moveBy 1 1) τ' t := by rw [e]; exact hA
  refine (exec_ite_is_pos h (MExec.seq (exec_mv_left τ 1)
    (exec_ite_is_pos (by simpa [sub_eq_add_neg] using h')
      (MExec.seq (exec_mv_right _ 1) hA')))).congr rfl (by omega)

theorem exec_zeroTest_even {τ τ' : Tapes} {t : ℕ} {A B C : MStmt}
    (h : τ.tapes 1 (τ.heads 1) = .zero) (h' : τ.tapes 1 (τ.heads 1 - 1) ≠ .blank)
    (hB : MExec B τ τ' t) : MExec (zeroTest A B C) τ τ' (t + 4) := by
  have e : (τ.moveBy 1 (-1)).moveBy 1 1 = τ := by simp
  have hB' : MExec B ((τ.moveBy 1 (-1)).moveBy 1 1) τ' t := by rw [e]; exact hB
  refine (exec_ite_is_pos h (MExec.seq (exec_mv_left τ 1)
    (exec_ite_is_neg (by simpa [sub_eq_add_neg] using h')
      (MExec.seq (exec_mv_right _ 1) hB')))).congr rfl (by omega)

/-- The sign test of `jneg`: go to the sign cell, test it, come home; then run `A` if
the sign symbol is `one` and `B` otherwise. -/
def signTest (A B : MStmt) : MStmt :=
  scanTo 1 L ;; mv 1 Rt ;; .ite (is 1 o) (homeA ;; A) (homeA ;; B)

theorem opCode_jneg : opCode 9 = signTest jumpFwd skipArg := rfl

/-- The walk shared by both outcomes of the sign test: to the blank left of the
accumulator, one step back onto the sign cell, and (after the test) home again. -/
theorem exec_signTest_aux {τ : Tapes} {l : List Symbol} (hh : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) l) (hgap : τ.tapes 1 (-1) = .blank) (hl : l ≠ []) :
    MExec (scanTo 1 L) τ (τ.set 1 (-2 - (l.length : ℤ)) (τ.tapes 1)) (2 * l.length + 1) ∧
      MExec (mv 1 Rt) (τ.set 1 (-2 - (l.length : ℤ)) (τ.tapes 1))
        (τ.set 1 (-2 - (l.length : ℤ) + 1) (τ.tapes 1)) 1 ∧
      τ.tapes 1 (-2 - (l.length : ℤ) + 1) = l.getLast hl ∧
      MExec homeA (τ.set 1 (-2 - (l.length : ℤ) + 1) (τ.tapes 1)) τ (2 * l.length + 2) := by
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  refine ⟨?_, exec_mvR_at τ 1 _ _, ?_, ?_⟩
  · exact exec_scanTo_left' (j := l.length) hh rfl (fun i hi => ha.cell_ne_blank hi)
      ha.left_blank
  · have := ha.cell (i := l.length - 1) (by omega)
    rw [List.getLast_eq_getElem, ← this]; congr 1; omega
  · refine (exec_homeA_at τ (h := -2 - (l.length : ℤ) + 1) (f := τ.tapes 1) (j := l.length)
      (fun i hi => ?_) ?_).congr ?_ rfl
    · have := ha.cell_ne_blank (i := l.length - 1 - i) (by omega)
      rwa [show (-2 : ℤ) - ((l.length - 1 - i : ℕ) : ℤ) = -2 - (l.length : ℤ) + 1 + i by
        omega] at this
    · rw [show (-2 - (l.length : ℤ) + 1 + l.length) = -1 by ring]; exact hgap
    · rw [show (-2 - (l.length : ℤ) + 1 + l.length - 1) = -2 by ring, ← hh]; simp

theorem exec_signTest_neg {τ τ' : Tapes} {l : List Symbol} {t : ℕ} {A B : MStmt}
    (hh : τ.heads 1 = -2) (ha : AccLay (τ.tapes 1) l) (hgap : τ.tapes 1 (-1) = .blank)
    (hl : l ≠ []) (hs : l.getLast hl = .one) (hA : MExec A τ τ' t) :
    MExec (signTest A B) τ τ' (t + 4 * l.length + 5) := by
  obtain ⟨e1, e2, e3, e4⟩ := exec_signTest_aux hh ha hgap hl
  have e := MExec.seq e1 (MExec.seq e2
    (exec_ite_is_pos_at (b := homeA ;; B) (e3.trans hs) (MExec.seq e4 hA)))
  exact e.congr rfl (by omega)

theorem exec_signTest_nonneg {τ τ' : Tapes} {l : List Symbol} {t : ℕ} {A B : MStmt}
    (hh : τ.heads 1 = -2) (ha : AccLay (τ.tapes 1) l) (hgap : τ.tapes 1 (-1) = .blank)
    (hl : l ≠ []) (hs : l.getLast hl ≠ .one) (hB : MExec B τ τ' t) :
    MExec (signTest A B) τ τ' (t + 4 * l.length + 5) := by
  obtain ⟨e1, e2, e3, e4⟩ := exec_signTest_aux hh ha hgap hl
  have e := MExec.seq e1 (MExec.seq e2
    (exec_ite_is_neg_at (a := homeA ;; A) (by rw [e3]; exact hs) (MExec.seq e4 hB)))
  exact e.congr rfl (by omega)

end Mc

/-! ## `Rep1`-level specifications -/

open Mc

/-- `Rep1` after replacing the tape-1 contents by `f'` with accumulator `acc'`. -/
theorem Rep1.set_acc {acc acc' : ℤ} {out : List Bool} {τ : Tapes} {f' : ℤ → Symbol}
    (h : Rep1 acc out τ) (ha : AccLay f' (canon acc')) (hfr : ∀ p, -1 ≤ p → f' p = τ.tapes 1 p) :
    Rep1 acc' out (τ.set 1 (-2) f') :=
  ⟨by simp, by simpa using ha, by simpa using h.outL.congr hfr⟩

theorem Rep1.exec_setAZero {acc : ℤ} {out : List Bool} {τ : Tapes} (h : Rep1 acc out τ) :
    ∃ f', MExec setAZero τ (τ.set 1 (-2) f') (4 * (canon acc).length + 4) ∧
      Rep1 0 out (τ.set 1 (-2) f') := by
  obtain ⟨f', he, ha, hfr⟩ := Mc.exec_setAZero h.head1 h.accL (canon_ne_nil acc) h.outL.gap
  exact ⟨f', he, h.set_acc (by simpa using ha) hfr⟩

theorem Rep1.exec_setAOne {acc : ℤ} {out : List Bool} {τ : Tapes} (h : Rep1 acc out τ) :
    ∃ f', MExec setAOne τ (τ.set 1 (-2) f') (4 * ((canon acc).length - 2) + 11) ∧
      Rep1 1 out (τ.set 1 (-2) f') := by
  obtain ⟨f', he, ha, hfr⟩ := Mc.exec_setAOne h.head1 h.accL h.outL.gap
  exact ⟨f', he, h.set_acc (by simpa using ha) hfr⟩

theorem Rep1.exec_halve {acc : ℤ} {out : List Bool} {τ : Tapes} (h : Rep1 acc out τ) :
    ∃ f' t, MExec halve τ (τ.set 1 (-2) f') t ∧ t ≤ 8 * (canon acc).length ∧
      Rep1 (acc / 2) out (τ.set 1 (-2) f') := by
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (canon_ne_nil acc)
  have hacc := h.accL
  rw [hxl] at hacc
  obtain ⟨f', t, he, ht, ha, hfr⟩ := Mc.exec_halve h.head1 hacc h.outL.gap
  refine ⟨f', t, he, by rw [hxl]; simp; omega, h.set_acc ?_ hfr⟩
  by_cases hl : l = []
  · rw [canon_half_of_length_one (by rw [hxl, hl]; rfl), hxl, hl]
    simpa [hl] using ha
  · have h2 : 2 ≤ (canon acc).length := by
      have := List.length_pos_iff.2 hl
      rw [hxl]; simp; omega
    rw [canon_half_of_two_le h2, hxl]
    simpa [hl] using ha

/-- `emit (boolSym b)` appends `b` to the output. -/
theorem Rep1.exec_emit {acc : ℤ} {out : List Bool} {τ : Tapes} (h : Rep1 acc out τ) (b : Bool) :
    ∃ f', MExec (emit (boolSym b)) τ (τ.set 1 (-2) f') (4 * out.length + 8) ∧
      Rep1 acc (out ++ [b]) (τ.set 1 (-2) f') := by
  refine ⟨_, exec_emit_sym (boolSym_ne_blank b) h.head1 h.outL, by simp, ?_, ?_⟩
  · simpa using h.accL.congr fun p hp => Function.update_of_ne (by omega) _ _
  · simpa using h.outL.snoc b

/-- The three outcomes of the zero test, at rest. -/
theorem Rep1.exec_zeroTest_zero {out : List Bool} {τ τ' : Tapes} {t : ℕ} {A B C : MStmt}
    (h : Rep1 0 out τ) (hA : MExec A τ τ' t) : MExec (zeroTest A B C) τ τ' (t + 4) := by
  refine Mc.exec_zeroTest_zero (by rw [h.scan]; simp) ?_ hA
  rw [h.head1]; exact h.accL.accEnd _ (by simp)

theorem Rep1.exec_zeroTest_even {acc : ℤ} {out : List Bool} {τ τ' : Tapes} {t : ℕ}
    {A B C : MStmt} (h : Rep1 acc out τ) (h0 : acc ≠ 0) (h2 : acc % 2 = 0)
    (hB : MExec B τ τ' t) : MExec (zeroTest A B C) τ τ' (t + 4) := by
  refine Mc.exec_zeroTest_even (by rw [h.scan, canon_head]; simp [h2]) ?_ hB
  have hlen := canon_two_le_length h0 (by omega)
  have := h.accL.cell_ne_blank (i := 1) (by omega)
  rw [h.head1]; simpa using this

theorem Rep1.exec_zeroTest_odd {acc : ℤ} {out : List Bool} {τ τ' : Tapes} {t : ℕ}
    {A B C : MStmt} (h : Rep1 acc out τ) (h2 : acc % 2 ≠ 0) (hC : MExec C τ τ' t) :
    MExec (zeroTest A B C) τ τ' (t + 1) :=
  Mc.exec_zeroTest_odd (by rw [h.scan, canon_head]; simp [h2]) hC

/-- All three outcomes at once, when the branches share final tapes and cost. -/
theorem Rep1.exec_zeroTest {acc : ℤ} {out : List Bool} {τ τ' : Tapes} {t : ℕ} {A B C : MStmt}
    (h : Rep1 acc out τ) (hA : acc = 0 → MExec A τ τ' t)
    (hB : acc ≠ 0 → acc % 2 = 0 → MExec B τ τ' t) (hC : acc % 2 ≠ 0 → MExec C τ τ' t) :
    ∃ t', MExec (zeroTest A B C) τ τ' t' ∧ t' ≤ t + 4 := by
  by_cases h0 : acc = 0
  · subst h0; exact ⟨_, h.exec_zeroTest_zero (hA rfl), le_rfl⟩
  · by_cases h2 : acc % 2 = 0
    · exact ⟨_, h.exec_zeroTest_even h0 h2 (hB h0 h2), le_rfl⟩
    · exact ⟨_, h.exec_zeroTest_odd h2 (hC h2), by omega⟩

/-- The sign test at rest. -/
theorem Rep1.exec_signTest_neg {acc : ℤ} {out : List Bool} {τ τ' : Tapes} {t : ℕ}
    {A B : MStmt} (h : Rep1 acc out τ) (hneg : acc < 0) (hA : MExec A τ τ' t) :
    MExec (signTest A B) τ τ' (t + 4 * (canon acc).length + 5) :=
  Mc.exec_signTest_neg h.head1 h.accL h.outL.gap (canon_ne_nil acc) (canon_getLast_eq_one.2 hneg) hA

theorem Rep1.exec_signTest_nonneg {acc : ℤ} {out : List Bool} {τ τ' : Tapes} {t : ℕ}
    {A B : MStmt} (h : Rep1 acc out τ) (hnn : 0 ≤ acc) (hB : MExec B τ τ' t) :
    MExec (signTest A B) τ τ' (t + 4 * (canon acc).length + 5) :=
  Mc.exec_signTest_nonneg h.head1 h.accL h.outL.gap (canon_ne_nil acc)
    (by rw [canon_getLast_eq_zero.2 hnn]; simp) hB

/-- Opcode `halt`: the accumulator is erased, leaving exactly the output on tape 1,
with the head on a blank. -/
theorem Rep1.exec_halt {acc : ℤ} {out : List Bool} {τ : Tapes} (h : Rep1 acc out τ) :
    ∃ f', MExec (opCode 15) τ (τ.set 1 (-2 - ((canon acc).length : ℤ)) f')
        (2 * (canon acc).length + 1) ∧
      f' = tapeOf (out.map boolSym) ∧ f' (-2 - ((canon acc).length : ℤ)) = .blank := by
  have e := exec_eraseLeft 1 (canon acc).length τ (-2) (τ.tapes 1) h.head1 rfl
    (fun i hi => h.accL.cell_ne_blank hi) h.accL.left_blank
  have hf : blankIoc (τ.tapes 1) (-2 - ((canon acc).length : ℤ)) (-2) = tapeOf (out.map boolSym) := by
    refine (h.outL.congr fun p hp => blankIoc_of_gt (by omega)).eq_tapeOf fun p hp => ?_
    by_cases hp' : -2 - ((canon acc).length : ℤ) < p
    · exact blankIoc_of_mem hp' hp
    · rw [blankIoc_of_le (by omega)]; exact h.accL.accEnd p (by omega)
  refine ⟨_, e, hf, ?_⟩
  rw [blankIoc_of_le le_rfl]; exact h.accL.left_blank

/-! ## `RepAt`-level corollaries -/

/-- A routine that only rewrites tape 1 (in set-normal form) preserves `RepAt` for any
state that differs only in `acc` and `out`. -/
theorem RepAt.set1 {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    {f' : ℤ → Symbol} (hr : RepAt prog s τ P c off) (h1 : Rep1 s'.acc s'.out (τ.set 1 (-2) f'))
    (hpc : s'.pc = s.pc) (hret : s'.ret = s.ret) (hlog : s'.log = s.log) (hinp : s'.inp = s.inp) :
    RepAt prog s' (τ.set 1 (-2) f') P c off := by
  refine RepAt.of_parts ?_ h1 ?_
  · rw [hpc, hret]; exact hr.rep0.congr (by simp) (by simp)
  · rw [hlog, hinp]; exact hr.rep2.congr (by simp) (by simp)

/-- Skipping the argument finishes an instruction that does not jump. -/
theorem RepAt.skipArg {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    (hr : RepAt prog s τ P c 3) (hpc : s'.pc = s.pc + 1) (hacc : s'.acc = s.acc)
    (hout : s'.out = s.out) (hret : s'.ret = s.ret) (hlog : s'.log = s.log)
    (hinp : s'.inp = s.inp) :
    MExec Mc.skipArg τ (τ.moveBy 0 4) 4 ∧ RepAt prog s' (τ.moveBy 0 4) P c 0 := by
  refine ⟨exec_skipArg τ, RepAt.of_parts ?_ ?_ ?_⟩
  · rw [hpc, hret]; exact hr.rep0.skip4
  · rw [hacc, hout]; exact hr.rep1.congr (by simp) rfl
  · rw [hlog, hinp]; exact hr.rep2.congr (by simp) rfl

theorem RepAt.exec_setAZero {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {off : ℤ} (hr : RepAt prog s τ P c off) :
    ∃ τ', MExec setAZero τ τ' (4 * (canon s.acc).length + 4) ∧
      RepAt prog { s with acc := 0 } τ' P c off := by
  obtain ⟨f', he, h1⟩ := hr.rep1.exec_setAZero
  exact ⟨_, he, hr.set1 h1 rfl rfl rfl rfl⟩

theorem RepAt.exec_setAOne {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {off : ℤ} (hr : RepAt prog s τ P c off) :
    ∃ τ', MExec setAOne τ τ' (4 * ((canon s.acc).length - 2) + 11) ∧
      RepAt prog { s with acc := 1 } τ' P c off := by
  obtain ⟨f', he, h1⟩ := hr.rep1.exec_setAOne
  exact ⟨_, he, hr.set1 h1 rfl rfl rfl rfl⟩

theorem RepAt.exec_halve {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {off : ℤ} (hr : RepAt prog s τ P c off) :
    ∃ τ' t, MExec halve τ τ' t ∧ t ≤ 8 * (canon s.acc).length ∧
      RepAt prog { s with acc := s.acc / 2 } τ' P c off := by
  obtain ⟨f', t, he, ht, h1⟩ := hr.rep1.exec_halve
  exact ⟨_, t, he, ht, hr.set1 h1 rfl rfl rfl rfl⟩

theorem RepAt.exec_emit {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {off : ℤ} (hr : RepAt prog s τ P c off) (b : Bool) :
    ∃ τ', MExec (emit (boolSym b)) τ τ' (4 * s.out.length + 8) ∧
      RepAt prog { s with out := s.out ++ [b] } τ' P c off := by
  obtain ⟨f', he, h1⟩ := hr.rep1.exec_emit b
  exact ⟨_, he, hr.set1 h1 rfl rfl rfl rfl⟩

/-! ## Instruction-level theorems -/

theorem step_half {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {a : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.half, a⟩) (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 6) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1, acc := s.acc / 2 } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  obtain ⟨τ₁, t, he, ht, hr₁⟩ := hr.exec_halve
  obtain ⟨hk, hr₂⟩ := hr₁.skipArg (s' := { s with pc := s.pc + 1, acc := s.acc / 2 })
    rfl rfl rfl rfl rfl rfl
  refine ⟨_, _, MExec.seq he hk, hr₂, ?_⟩
  have := acc_le_extent prog s c
  omega

theorem step_one {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {a : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.one, a⟩) (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 7) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1, acc := 1 } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  obtain ⟨τ₁, he, hr₁⟩ := hr.exec_setAOne
  obtain ⟨hk, hr₂⟩ := hr₁.skipArg (s' := { s with pc := s.pc + 1, acc := 1 })
    rfl rfl rfl rfl rfl rfl
  refine ⟨_, _, MExec.seq he hk, hr₂, ?_⟩
  have := acc_le_extent prog s c
  omega

theorem step_label {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {a : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.label, a⟩)
    (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 12) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1 } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  obtain ⟨hk, hr₂⟩ := hr.skipArg (s' := { s with pc := s.pc + 1 }) rfl rfl rfl rfl rfl rfl
  refine ⟨_, _, hk, hr₂, ?_⟩
  have := extent_pos prog s c
  omega

theorem step_outsym {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {a : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.outsym, a⟩)
    (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 14) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1, out := s.out ++ [decide (s.acc ≠ 0)] } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  obtain ⟨τ₁, he, hr₁⟩ := hr.exec_emit (decide (s.acc ≠ 0))
  obtain ⟨t', hz, ht'⟩ := hr.rep1.exec_zeroTest (A := emit z) (B := emit o) (C := emit o)
    (τ' := τ₁) (t := 4 * s.out.length + 8)
    (fun h0 => by simpa [h0, boolSym] using he)
    (fun h0 _ => by simpa [h0, boolSym] using he)
    (fun h2 => by
      have h0 : s.acc ≠ 0 := by rintro h; rw [h] at h2; simp at h2
      simpa [h0, boolSym] using he)
  obtain ⟨hk, hr₂⟩ := hr₁.skipArg
    (s' := { s with pc := s.pc + 1, out := s.out ++ [decide (s.acc ≠ 0)] }) rfl rfl rfl rfl rfl rfl
  refine ⟨_, _, MExec.seq hz hk, hr₂, ?_⟩
  have := out_le_extent prog s c
  omega

theorem step_halt {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {a : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.halt, a⟩) :
    ∃ τ' t, MExec (Mc.opCode 15) τ τ' t ∧ FinalTapes τ' s.out ∧
      τ'.tapes 1 (τ'.heads 1) = .blank ∧ t ≤ 1000 * extent prog s c := by
  have _ := hi
  obtain ⟨f', he, hf, hb⟩ := hr.rep1.exec_halt
  refine ⟨_, _, he, ?_, ?_, ?_⟩
  · simpa [FinalTapes] using hf
  · simpa using hb
  · have := acc_le_extent prog s c
    omega

-- All five depend only on `propext`, `Classical.choice`, `Quot.sound`:
-- #print axioms step_half
-- #print axioms step_one
-- #print axioms step_label
-- #print axioms step_outsym
-- #print axioms step_halt

end HermiteSVP.Candidate
