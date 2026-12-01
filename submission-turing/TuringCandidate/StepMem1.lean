import TuringCandidate.StepTape1
import TuringCandidate.OpSpecs

/-!
# Memory opcodes, part 1: generic tape tools and the small routines

* `putSeg` / `putSegL`: writing a list onto a tape (rightwards / leftwards).
* Copy loops between two tapes, the comparison loop of the searches.
* Tape 1: `loadRegion`, `zeroRegion`, `eraseScratch`, `copyValue`, `appendAcc`.
* Tape 2: `skipEntry`, `seekEnd`, `afterFind`.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Writing a list onto a tape -/

/-- Tape content with the cells `a, a+1, …` overwritten by `l`. -/
def putSeg (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) : ℤ → Symbol :=
  fun p => if a ≤ p ∧ p < a + l.length then l.getD (p - a).toNat .blank else f p

/-- Tape content with the cells `a, a-1, …` overwritten by `l`. -/
def putSegL (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) : ℤ → Symbol :=
  fun p => if a - l.length < p ∧ p ≤ a then l.getD (a - p).toNat .blank else f p

theorem putSeg_of_lt {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} {p : ℤ} (h : p < a) :
    putSeg f a l p = f p := by
  unfold putSeg; rw [if_neg (by omega)]

theorem putSeg_of_ge {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} {p : ℤ} (h : a + l.length ≤ p) :
    putSeg f a l p = f p := by
  unfold putSeg; rw [if_neg (by omega)]

theorem putSeg_seg (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) : Seg (putSeg f a l) a l := by
  intro i hi
  unfold putSeg
  rw [if_pos (by omega), show (a + (i : ℤ) - a).toNat = i by omega]
  simp [hi]

@[simp] theorem putSeg_nil (f : ℤ → Symbol) (a : ℤ) : putSeg f a [] = f := by
  funext p; unfold putSeg; rw [if_neg (by simp)]

theorem putSeg_cons (f : ℤ → Symbol) (a : ℤ) (x : Symbol) (l : List Symbol) :
    putSeg f a (x :: l) = putSeg (Function.update f a x) (a + 1) l := by
  funext p
  unfold putSeg
  simp only [List.length_cons, Function.update_apply]
  push_cast
  by_cases h1 : p = a
  · subst h1; rw [if_pos (by omega), if_neg (by omega), if_pos rfl]; simp
  · by_cases h2 : a ≤ p ∧ p < a + ((l.length : ℤ) + 1)
    · rw [if_pos h2, if_pos (by omega)]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (p - a).toNat = k + 1 := ⟨(p - a).toNat - 1, by omega⟩
      rw [hk, show (p - (a + 1)).toNat = k by omega]; simp
    · rw [if_neg h2, if_neg (by omega), if_neg h1]

theorem putSeg_append (f : ℤ → Symbol) (a : ℤ) (l₁ l₂ : List Symbol) :
    putSeg f a (l₁ ++ l₂) = putSeg (putSeg f a l₁) (a + l₁.length) l₂ := by
  induction l₁ generalizing f a with
  | nil => simp
  | cons x l₁ ih =>
    rw [List.cons_append, putSeg_cons, ih, putSeg_cons]
    congr 1; simp only [List.length_cons]; push_cast; ring

theorem putSeg_update_of_ge {f : ℤ → Symbol} {a h : ℤ} {l : List Symbol} (x : Symbol)
    (hh : a + l.length ≤ h) :
    putSeg (Function.update f h x) a l = Function.update (putSeg f a l) h x := by
  funext p
  unfold putSeg
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Characterisation: `f'` spells `l` from `a` and agrees with `f` elsewhere. -/
theorem eq_putSeg {f f' : ℤ → Symbol} {a : ℤ} {l : List Symbol} (hs : Seg f' a l)
    (hfr : ∀ p, p < a ∨ a + l.length ≤ p → f' p = f p) : f' = putSeg f a l := by
  funext p
  by_cases h : a ≤ p ∧ p < a + l.length
  · have := hs (p - a).toNat (by omega)
    rw [show a + ((p - a).toNat : ℤ) = p by omega] at this
    rw [this]; unfold putSeg; rw [if_pos h]
    simp [show (p - a).toNat < l.length by omega]
  · rw [hfr p (by omega)]; unfold putSeg; rw [if_neg h]

theorem putSegL_of_le {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} {p : ℤ} (h : p ≤ a - l.length) :
    putSegL f a l p = f p := by
  unfold putSegL; rw [if_neg (by omega)]

theorem putSegL_of_gt {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} {p : ℤ} (h : a < p) :
    putSegL f a l p = f p := by
  unfold putSegL; rw [if_neg (by omega)]

theorem putSegL_segL (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) : SegL (putSegL f a l) a l := by
  intro i hi
  unfold putSegL
  rw [if_pos (by omega), show (a - (a - (i : ℤ))).toNat = i by omega]
  simp [hi]

@[simp] theorem putSegL_nil (f : ℤ → Symbol) (a : ℤ) : putSegL f a [] = f := by
  funext p; unfold putSegL; rw [if_neg (by simp)]

theorem putSegL_cons (f : ℤ → Symbol) (a : ℤ) (x : Symbol) (l : List Symbol) :
    putSegL f a (x :: l) = putSegL (Function.update f a x) (a - 1) l := by
  funext p
  unfold putSegL
  simp only [List.length_cons, Function.update_apply]
  push_cast
  by_cases h1 : p = a
  · subst h1; rw [if_pos (by omega), if_neg (by omega), if_pos rfl]; simp
  · by_cases h2 : a - ((l.length : ℤ) + 1) < p ∧ p ≤ a
    · rw [if_pos h2, if_pos (by omega)]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (a - p).toNat = k + 1 := ⟨(a - p).toNat - 1, by omega⟩
      rw [hk, show (a - 1 - p).toNat = k by omega]; simp
    · rw [if_neg h2, if_neg (by omega), if_neg h1]

/-- Writing `l` cell by cell in direction `d`, starting at `a`. -/
def putDir (f : ℤ → Symbol) (a d : ℤ) : List Symbol → ℤ → Symbol
  | [] => f
  | x :: l => putDir (Function.update f a x) (a + d) d l

theorem putDir_one (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) : putDir f a 1 l = putSeg f a l := by
  induction l generalizing f a with
  | nil => simp [putDir]
  | cons x l ih => rw [putSeg_cons, putDir, ih]

theorem putDir_neg_one (f : ℤ → Symbol) (a : ℤ) (l : List Symbol) :
    putDir f a (-1) l = putSegL f a l := by
  induction l generalizing f a with
  | nil => simp [putDir]
  | cons x l ih => rw [putSegL_cons, putDir, ih]; rfl

/-! ## Normal order of nested `set`s: tape 0 innermost, tape 2 outermost -/

theorem Tapes.set_2_1 (τ : Tapes) (a b : ℤ) (f g : ℤ → Symbol) :
    (τ.set 2 a f).set 1 b g = (τ.set 1 b g).set 2 a f := Tapes.set_comm _ _ _ _ _ (by decide)
theorem Tapes.set_2_0 (τ : Tapes) (a b : ℤ) (f g : ℤ → Symbol) :
    (τ.set 2 a f).set 0 b g = (τ.set 0 b g).set 2 a f := Tapes.set_comm _ _ _ _ _ (by decide)
theorem Tapes.set_1_0 (τ : Tapes) (a b : ℤ) (f g : ℤ → Symbol) :
    (τ.set 1 a f).set 0 b g = (τ.set 0 b g).set 1 a f := Tapes.set_comm _ _ _ _ _ (by decide)

/-- Setting a tape to what it already is. -/
theorem Tapes.set_eq_self {τ : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} (hh : τ.heads k = h)
    (hf : τ.tapes k = f) : τ.set k h f = τ := by
  subst hh; subst hf; simp

private theorem ite_eq_apply' {β : Type} (g : ℤ → β) (p h : ℤ) :
    (if p = h then g h else g p) = g p := by
  split_ifs with e <;> simp [e]

/-- Write on tape 1 and move tape 0 right (the last action of `loadRegion`'s step). -/
theorem Tapes.apply_wr1_mv0 (τ : Tapes) (x : Symbol) :
    τ.apply (((Act.noop τ.scan).setW 1 x).setM 0 .right) = (τ.write 1 x).moveBy 0 1 := by
  apply Tapes.ext
  · funext j; fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setW, Act.setM]
  · funext j p
    fin_cases j <;>
      simp [Tapes.apply, Act.write, Act.noop, Act.setW, Act.setM, ite_eq_apply',
        Function.update_apply]

namespace Mc

/-! ## Loops over two tapes -/

/-- The copy loop: `l` is read from tape `src` in direction `ms` up to a blank and
written onto tape `dst` in direction `md`. -/
theorem exec_copyLoop {src dst : Fin 3} (hk : src ≠ dst) (ms md : Move) :
    ∀ (l : List Symbol) (τ : Tapes),
      (∀ i (hi : i < l.length), τ.tapes src (τ.heads src + i * ms.offset) = l[i]) →
      (∀ x ∈ l, x ≠ Symbol.blank) →
      τ.tapes src (τ.heads src + l.length * ms.offset) = .blank →
      MExec (.while (isnt src bl) (cp src dst ms md)) τ
        ((τ.set src (τ.heads src + l.length * ms.offset) (τ.tapes src)).set dst
          (τ.heads dst + l.length * md.offset) (putDir (τ.tapes dst) (τ.heads dst) md.offset l))
        (2 * l.length + 1)
  | [], τ, _, _, hb => by
    refine (exec_while_isnt_done (by simpa using hb)).congr ?_ rfl
    simp [putDir]
  | x :: l, τ, hs, hnb, hb => by
    have h0 : τ.tapes src (τ.heads src) = x := by
      have := hs 0 (by simp)
      rw [List.getElem_cons_zero] at this
      simpa using this
    have hx : x ≠ .blank := hnb x (by simp)
    have ih := exec_copyLoop hk ms md l
      (((τ.write dst (τ.tapes src (τ.heads src))).moveBy src ms.offset).moveBy dst md.offset)
      (fun i hi => by
        have := hs (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        rw [← this]
        simp [hk, hk.symm]
        congr 1; ring)
      (fun y hy => hnb y (List.mem_cons_of_mem _ hy))
      (by
        rw [← hb]
        simp [hk, hk.symm]
        congr 1; ring)
    refine (exec_while_isnt_step (by rw [h0]; exact hx) (exec_cp τ hk ms md) ih).congr ?_
      (by simp only [List.length_cons]; omega)
    apply Tapes.ext
    · funext k
      by_cases h1 : k = src
      · subst h1; simp [hk]; ring
      · by_cases h2 : k = dst
        · subst h2; simp [h1]; ring
        · simp [h1, h2]
    · funext k
      by_cases h1 : k = src
      · subst h1; simp [hk]
      · by_cases h2 : k = dst
        · subst h2; simp [h1, hk, h0, putDir]
        · simp [h2]

/-- Copy rightwards-stored `l` (tape 1) to the right on tape 2. -/
theorem exec_copy12_RR {τ : Tapes} {h1 h2 : ℤ} {l : List Symbol} (hh1 : τ.heads 1 = h1)
    (hh2 : τ.heads 2 = h2) (hs : Seg (τ.tapes 1) h1 l) (hnb : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes 1 (h1 + l.length) = .blank) :
    MExec (.while (isnt 1 bl) (cp 1 2 Rt Rt)) τ
      ((τ.set 1 (h1 + l.length) (τ.tapes 1)).set 2 (h2 + l.length) (putSeg (τ.tapes 2) h2 l))
      (2 * l.length + 1) := by
  subst hh1; subst hh2
  refine (exec_copyLoop (src := 1) (dst := 2) (by decide) Rt Rt l τ (fun i hi => by simpa using hs i hi)
    hnb (by simpa using hb)).congr ?_ rfl
  simp [putDir_one]

/-- Copy leftwards-stored `l` (tape 1) to the right on tape 2. -/
theorem exec_copy12_LR {τ : Tapes} {h1 h2 : ℤ} {l : List Symbol} (hh1 : τ.heads 1 = h1)
    (hh2 : τ.heads 2 = h2) (hs : SegL (τ.tapes 1) h1 l) (hnb : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes 1 (h1 - l.length) = .blank) :
    MExec (.while (isnt 1 bl) (cp 1 2 L Rt)) τ
      ((τ.set 1 (h1 - l.length) (τ.tapes 1)).set 2 (h2 + l.length) (putSeg (τ.tapes 2) h2 l))
      (2 * l.length + 1) := by
  subst hh1; subst hh2
  refine (exec_copyLoop (src := 1) (dst := 2) (by decide) L Rt l τ
    (fun i hi => by simpa [sub_eq_add_neg] using hs i hi)
    hnb (by simpa [sub_eq_add_neg] using hb)).congr ?_ rfl
  simp [putDir_one, sub_eq_add_neg]

/-- Copy rightwards-stored `l` (tape 2) to the left on tape 1. -/
theorem exec_copy21_RL {τ : Tapes} {h1 h2 : ℤ} {l : List Symbol} (hh1 : τ.heads 1 = h1)
    (hh2 : τ.heads 2 = h2) (hs : Seg (τ.tapes 2) h2 l) (hnb : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes 2 (h2 + l.length) = .blank) :
    MExec (.while (isnt 2 bl) (cp 2 1 Rt L)) τ
      ((τ.set 1 (h1 - l.length) (putSegL (τ.tapes 1) h1 l)).set 2 (h2 + l.length) (τ.tapes 2))
      (2 * l.length + 1) := by
  subst hh1; subst hh2
  refine (exec_copyLoop (src := 2) (dst := 1) (by decide) Rt L l τ (fun i hi => by simpa using hs i hi)
    hnb (by simpa using hb)).congr ?_ rfl
  rw [Tapes.set_2_1]
  simp [putDir_neg_one, sub_eq_add_neg]

theorem cmp_scan_true {τ : Tapes} :
    (fun s : Sym3 => decide (s.b ≠ bl) && decide (s.b = s.c)) τ.scan = true ↔
      (τ.tapes 1 (τ.heads 1) ≠ .blank ∧ τ.tapes 1 (τ.heads 1) = τ.tapes 2 (τ.heads 2)) := by
  show (decide (τ.scan.b ≠ bl) && decide (τ.scan.b = τ.scan.c)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; rfl

theorem cmp_scan_false {τ : Tapes} :
    (fun s : Sym3 => decide (s.b ≠ bl) && decide (s.b = s.c)) τ.scan = false ↔
      ¬ (τ.tapes 1 (τ.heads 1) ≠ .blank ∧ τ.tapes 1 (τ.heads 1) = τ.tapes 2 (τ.heads 2)) := by
  rw [← cmp_scan_true, Bool.not_eq_true]

/-- The comparison loop of the searches: tape 1 moves in direction `m1`, tape 2 left,
while tape 1 is nonblank and both scanned symbols agree. Exactly `j` iterations. -/
theorem exec_cmpLoop (m1 : Move) :
    ∀ (j : ℕ) (τ : Tapes),
      (∀ i : ℕ, i < j → τ.tapes 1 (τ.heads 1 + i * m1.offset) ≠ .blank ∧
        τ.tapes 1 (τ.heads 1 + i * m1.offset) = τ.tapes 2 (τ.heads 2 - i)) →
      ¬ (τ.tapes 1 (τ.heads 1 + j * m1.offset) ≠ .blank ∧
        τ.tapes 1 (τ.heads 1 + j * m1.offset) = τ.tapes 2 (τ.heads 2 - j)) →
      MExec (.while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 m1 2 L)) τ
        ((τ.moveBy 1 (j * m1.offset)).moveBy 2 (-j)) (2 * j + 1)
  | 0, τ, _, hstop => by
    refine (MExec.while_done (cmp_scan_false.2 ?_)).congr (by simp) rfl
    simpa using hstop
  | j + 1, τ, hgo, hstop => by
    have h0 := hgo 0 (by omega)
    have ih := exec_cmpLoop m1 j ((τ.moveBy 1 m1.offset).moveBy 2 L.offset)
      (fun i hi => by
        have := hgo (i + 1) (by omega)
        simpa [add_mul, add_assoc, add_comm, add_left_comm, sub_eq_add_neg] using this)
      (by simpa [add_mul, add_assoc, add_comm, add_left_comm, sub_eq_add_neg] using hstop)
    refine (MExec.while_step (cmp_scan_true.2 ?_) (exec_mv2 τ (by decide) m1 L) ih).congr ?_
      (by omega)
    · simpa using h0
    · apply Tapes.ext
      · funext k; fin_cases k <;> simp <;> (ring)
      · simp

/-- The comparison loop stops within `n` iterations if tape 1 has a blank `n` cells ahead. -/
theorem exec_cmpLoop_exists (m1 : Move) (n : ℕ) (τ : Tapes)
    (hbl : τ.tapes 1 (τ.heads 1 + n * m1.offset) = .blank) :
    ∃ j, j ≤ n ∧
      MExec (.while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 m1 2 L)) τ
        ((τ.moveBy 1 (j * m1.offset)).moveBy 2 (-j)) (2 * j + 1) ∧
      (∀ i : ℕ, i < j → τ.tapes 1 (τ.heads 1 + i * m1.offset) ≠ .blank ∧
        τ.tapes 1 (τ.heads 1 + i * m1.offset) = τ.tapes 2 (τ.heads 2 - i)) ∧
      (τ.tapes 1 (τ.heads 1 + j * m1.offset) = .blank ∨
        τ.tapes 1 (τ.heads 1 + j * m1.offset) ≠ τ.tapes 2 (τ.heads 2 - j)) := by
  classical
  have hex : ∃ j : ℕ, ¬ (τ.tapes 1 (τ.heads 1 + j * m1.offset) ≠ .blank ∧
      τ.tapes 1 (τ.heads 1 + j * m1.offset) = τ.tapes 2 (τ.heads 2 - j)) :=
    ⟨n, fun h => h.1 hbl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (fun h => h.1 hbl), ?_, ?_, ?_⟩
  · exact exec_cmpLoop m1 _ τ (fun i hi => not_not.1 (Nat.find_min hex hi)) (Nat.find_spec hex)
  · exact fun i hi => not_not.1 (Nat.find_min hex hi)
  · have := Nat.find_spec hex
    by_cases hb : τ.tapes 1 (τ.heads 1 + (Nat.find hex : ℕ) * m1.offset) = .blank
    · exact Or.inl hb
    · exact Or.inr fun he => this ⟨hb, he⟩

end Mc

end HermiteSVP.Candidate
