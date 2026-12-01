import TuringCandidate.StepTape1

/-!
# Tape-level behaviour of the jump microcode

`stash`, `eraseStash`, `argCmp`, `candidate`, the label-search loops and
`jumpFwd` / `jumpBwd`, described on raw tapes. Tape 0 is only read and tape 2
only holds the stash, so every intermediate state is written `τ.J h e g`:
head 0 at `h`, head 2 at `e`, tape 2 contents `g`, everything else as in `τ`.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- Head 0 at `h`, head 2 at `e`, tape 2 contents `g`; the rest as in `τ`. -/
def Tapes.J (τ : Tapes) (h e : ℤ) (g : ℤ → Symbol) : Tapes :=
  (τ.set 0 h (τ.tapes 0)).set 2 e g

namespace Tapes

variable (τ : Tapes) (h e h' e' d : ℤ) (g g' : ℤ → Symbol) (x : Symbol)

@[simp] theorem J_heads0 : (τ.J h e g).heads 0 = h := by simp [J]
@[simp] theorem J_heads1 : (τ.J h e g).heads 1 = τ.heads 1 := by simp [J]
@[simp] theorem J_heads2 : (τ.J h e g).heads 2 = e := by simp [J]
@[simp] theorem J_tapes0 : (τ.J h e g).tapes 0 = τ.tapes 0 := by simp [J]
@[simp] theorem J_tapes1 : (τ.J h e g).tapes 1 = τ.tapes 1 := by simp [J]
@[simp] theorem J_tapes2 : (τ.J h e g).tapes 2 = g := by simp [J]

theorem J_ext {σ : Tapes} (h0 : σ.heads 0 = h) (h1 : σ.heads 1 = τ.heads 1) (h2 : σ.heads 2 = e)
    (t0 : σ.tapes 0 = τ.tapes 0) (t1 : σ.tapes 1 = τ.tapes 1) (t2 : σ.tapes 2 = g) :
    σ = τ.J h e g := by
  apply Tapes.ext
  · funext k; fin_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · funext k; fin_cases k
    · simpa using t0
    · simpa using t1
    · simpa using t2

theorem J_self : τ.J (τ.heads 0) (τ.heads 2) (τ.tapes 2) = τ :=
  (J_ext τ _ _ _ rfl rfl rfl rfl rfl rfl).symm

@[simp] theorem J_moveBy0 : (τ.J h e g).moveBy 0 d = τ.J (h + d) e g :=
  J_ext _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem J_moveBy2 : (τ.J h e g).moveBy 2 d = τ.J h (e + d) g :=
  J_ext _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem J_write2 : (τ.J h e g).write 2 x = τ.J h e (Function.update g e x) :=
  J_ext _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Leaving the normal form when tape 2 is back to its original state. -/
theorem J_eq_moveBy : τ.J (τ.heads 0 + d) (τ.heads 2) (τ.tapes 2) = τ.moveBy 0 d :=
  (J_ext _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).symm

end Tapes

namespace Mc

/-! ### Single steps in `J` form -/

section steps

variable (τ : Tapes) (h e : ℤ) (g : ℤ → Symbol)

theorem exec_mv0R_J {h' : ℤ} (hh : h' = h + 1) :
    MExec (mv 0 Rt) (τ.J h e g) (τ.J h' e g) 1 :=
  (exec_mv _ 0 Rt).congr (by subst hh; simp) rfl

theorem exec_mv2L_J {e' : ℤ} (he : e' = e - 1) :
    MExec (mv 2 L) (τ.J h e g) (τ.J h e' g) 1 :=
  (exec_mv _ 2 L).congr (by subst he; simp [sub_eq_add_neg]) rfl

theorem exec_wrmv2R_J (x : Symbol) {e' : ℤ} (he : e' = e + 1) :
    MExec (wrmv 2 x Rt) (τ.J h e g) (τ.J h e' (Function.update g e x)) 1 :=
  (exec_wrmv _ 2 x Rt).congr (by subst he; simp) rfl

theorem exec_wrmv2L_J (x : Symbol) {e' : ℤ} (he : e' = e - 1) :
    MExec (wrmv 2 x L) (τ.J h e g) (τ.J h e' (Function.update g e x)) 1 :=
  (exec_wrmv _ 2 x L).congr (by subst he; simp [sub_eq_add_neg]) rfl

theorem exec_wr2_J (x : Symbol) :
    MExec (wr 2 x) (τ.J h e g) (τ.J h e (Function.update g e x)) 1 :=
  (exec_wr _ 2 x).congr (by simp) rfl

theorem exec_mv02_J {h' e' : ℤ} (hh : h' = h + 1) (he : e' = e + 1) :
    MExec (mv2 0 Rt 2 Rt) (τ.J h e g) (τ.J h' e' g) 1 :=
  (exec_mv2 _ (by decide) Rt Rt).congr (by subst hh; subst he; simp) rfl

theorem exec_cp02_J {h' e' : ℤ} (hh : h' = h + 1) (he : e' = e + 1) :
    MExec (cp 0 2 Rt Rt) (τ.J h e g) (τ.J h' e' (Function.update g e (τ.tapes 0 h))) 1 :=
  (exec_cp _ (by decide) Rt Rt).congr (by subst hh; subst he; simp) rfl

theorem exec_seqN_mv0R_J (n : ℕ) (hn : 1 ≤ n) {h' : ℤ} (hh : h' = h + n) :
    MExec (seqN n (mv 0 Rt)) (τ.J h e g) (τ.J h' e g) n :=
  (exec_seqN_mv_right 0 n _ hn).congr (by subst hh; simp) rfl

theorem exec_seqN_mv0L_J (n : ℕ) (hn : 1 ≤ n) {h' : ℤ} (hh : h' = h - n) :
    MExec (seqN n (mv 0 L)) (τ.J h e g) (τ.J h' e g) n :=
  (exec_seqN_mv_left 0 n _ hn).congr (by subst hh; simp [sub_eq_add_neg]) rfl

theorem exec_seqN_mv2L_J (n : ℕ) (hn : 1 ≤ n) {e' : ℤ} (he : e' = e - n) :
    MExec (seqN n (mv 2 L)) (τ.J h e g) (τ.J h e' g) n :=
  (exec_seqN_mv_left 2 n _ hn).congr (by subst he; simp [sub_eq_add_neg]) rfl

end steps

/-! ### The stash -/

/-- Tape 2 with a stash at `E`: the marker `one`, then four argument symbols. -/
def stashT (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol) : ℤ → Symbol :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update g E .one) (E + 1) a₀) (E + 2) a₁) (E + 3) a₂) (E + 4) a₃

/-- Tape 2 with the five stash cells at `E` blanked. -/
def eraseT (g : ℤ → Symbol) (E : ℤ) : ℤ → Symbol :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update g (E + 4) .blank) (E + 3) .blank) (E + 2) .blank) (E + 1) .blank) E .blank

theorem stashT_0 (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol) :
    stashT g E a₀ a₁ a₂ a₃ E = .one := by
  simp [stashT]

theorem stashT_1 (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol) :
    stashT g E a₀ a₁ a₂ a₃ (E + 1) = a₀ := by
  simp [stashT]

theorem stashT_2 (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol) :
    stashT g E a₀ a₁ a₂ a₃ (E + 2) = a₁ := by
  simp [stashT]

theorem stashT_3 (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol) :
    stashT g E a₀ a₁ a₂ a₃ (E + 3) = a₂ := by
  simp [stashT]

theorem stashT_4 (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol) :
    stashT g E a₀ a₁ a₂ a₃ (E + 4) = a₃ := by
  simp [stashT]

theorem eraseT_self (g : ℤ → Symbol) (E : ℤ) : eraseT g E E = .blank := by
  simp [eraseT]

/-- Erasing a stash written over blank cells restores the tape. -/
theorem eraseT_stashT (g : ℤ → Symbol) (E : ℤ) (a₀ a₁ a₂ a₃ : Symbol)
    (hg : ∀ p, E ≤ p → p ≤ E + 4 → g p = .blank) : eraseT (stashT g E a₀ a₁ a₂ a₃) E = g := by
  funext p
  simp only [eraseT, stashT, Function.update_apply]
  split_ifs <;> first | rfl | (symm; apply hg <;> omega)

/-- `stash`: tape 0 advances over the four argument symbols; tape 2 returns to the marker. -/
theorem exec_stash (τ : Tapes) (h E : ℤ) (g : ℤ → Symbol) :
    MExec stash (τ.J h E g)
      (τ.J (h + 4) E (stashT g E (τ.tapes 0 h) (τ.tapes 0 (h + 1)) (τ.tapes 0 (h + 2))
        (τ.tapes 0 (h + 3)))) 10 := by
  have s1 := exec_wrmv2R_J τ h E g .one (e' := E + 1) rfl
  have c1 := exec_cp02_J τ h (E + 1) (Function.update g E .one) (h' := h + 1) (e' := E + 2) rfl
    (by ring)
  have c2 := exec_cp02_J τ (h + 1) (E + 2) (Function.update (Function.update g E .one) (E + 1)
    (τ.tapes 0 h)) (h' := h + 2) (e' := E + 3) (by ring) (by ring)
  have c3 := exec_cp02_J τ (h + 2) (E + 3) (Function.update (Function.update
    (Function.update g E .one) (E + 1) (τ.tapes 0 h)) (E + 2) (τ.tapes 0 (h + 1)))
    (h' := h + 3) (e' := E + 4) (by ring) (by ring)
  have c4 := exec_cp02_J τ (h + 3) (E + 4) (Function.update (Function.update (Function.update
    (Function.update g E .one) (E + 1) (τ.tapes 0 h)) (E + 2) (τ.tapes 0 (h + 1))) (E + 3)
    (τ.tapes 0 (h + 2))) (h' := h + 4) (e' := E + 5) (by ring) (by ring)
  have m := exec_seqN_mv2L_J τ (h + 4) (E + 5) (stashT g E (τ.tapes 0 h) (τ.tapes 0 (h + 1))
    (τ.tapes 0 (h + 2)) (τ.tapes 0 (h + 3))) 5 (by omega) (e' := E) (by push_cast; ring)
  exact (MExec.seq s1 (MExec.seq (MExec.seq c1 (MExec.seq c2 (MExec.seq c3 c4))) m)).congr rfl rfl

/-- `eraseStash`, entered one cell past the stash. -/
theorem exec_eraseStash (τ : Tapes) (h E : ℤ) (g : ℤ → Symbol) :
    MExec eraseStash (τ.J h (E + 5) g) (τ.J h E (eraseT g E)) 6 := by
  have m := exec_mv2L_J τ h (E + 5) g (e' := E + 4) (by ring)
  have w1 := exec_wrmv2L_J τ h (E + 4) g .blank (e' := E + 3) (by ring)
  have w2 := exec_wrmv2L_J τ h (E + 3) (Function.update g (E + 4) .blank) .blank (e' := E + 2)
    (by ring)
  have w3 := exec_wrmv2L_J τ h (E + 2) (Function.update (Function.update g (E + 4) .blank)
    (E + 3) .blank) .blank (e' := E + 1) (by ring)
  have w4 := exec_wrmv2L_J τ h (E + 1) (Function.update (Function.update (Function.update g
    (E + 4) .blank) (E + 3) .blank) (E + 2) .blank) .blank (e' := E) (by ring)
  have w5 := exec_wr2_J τ h E (Function.update (Function.update (Function.update
    (Function.update g (E + 4) .blank) (E + 3) .blank) (E + 2) .blank) (E + 1) .blank) .blank
  exact (MExec.seq m (MExec.seq (MExec.seq w1 (MExec.seq w2 (MExec.seq w3 w4))) w5)).congr rfl rfl

/-! ### Comparing a candidate with the stash -/

/-- The `miss` family moves tape 0 from offset `j` of a candidate to offset `D`. -/
def MissSpec (τ : Tapes) (miss : ℕ → MStmt) (D : ℤ) (cm : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ 6 → ∀ (h e : ℤ) (g : ℤ → Symbol),
    MExecLe (miss j) (τ.J h e g) (τ.J (h - j + D) e g) cm

/-- The last `i` argument symbols of the candidate at `q` agree with the stash at `E`. -/
def ArgMatch (f g : ℤ → Symbol) (q E : ℤ) (i : ℕ) : Prop :=
  ∀ p : ℤ, q + 7 - i ≤ p → p < q + 7 → f p = g (p - q + E - 2)

theorem argMatch_succ {f g : ℤ → Symbol} {q E : ℤ} {i : ℕ} :
    ArgMatch f g q E (i + 1) ↔
      f (q + 7 - (i + 1 : ℕ)) = g (E + 5 - (i + 1 : ℕ)) ∧ ArgMatch f g q E i := by
  constructor
  · intro H
    refine ⟨?_, fun p hp1 hp2 => H p (by push_cast; omega) hp2⟩
    have := H (q + 7 - (i + 1 : ℕ)) le_rfl (by push_cast; omega)
    rwa [show q + 7 - ((i + 1 : ℕ) : ℤ) - q + E - 2 = E + 5 - ((i + 1 : ℕ) : ℤ) by ring] at this
  · rintro ⟨h0, H⟩ p hp1 hp2
    by_cases hp : p = q + 7 - ((i + 1 : ℕ) : ℤ)
    · subst hp
      rw [show q + 7 - ((i + 1 : ℕ) : ℤ) - q + E - 2 = E + 5 - ((i + 1 : ℕ) : ℤ) by ring]
      exact h0
    · exact H p (by push_cast at hp1 hp; omega) hp2

theorem exec_argCmp (τ : Tapes) (miss : ℕ → MStmt) (D : ℤ) (cm : ℕ) (hmiss : MissSpec τ miss D cm)
    (q E : ℤ) (g : ℤ → Symbol) :
    ∀ i : ℕ, i ≤ 4 →
      (ArgMatch (τ.tapes 0) g q E i →
        MExecLe (argCmp (fun j => miss (3 + j)) i) (τ.J (q + 7 - i) (E + 5 - i) g)
          (τ.J (q + 7) E (eraseT g E)) (2 * i + 6)) ∧
      (¬ ArgMatch (τ.tapes 0) g q E i →
        MExecLe (argCmp (fun j => miss (3 + j)) i) (τ.J (q + 7 - i) (E + 5 - i) g)
          (τ.J (q + D) E g) (2 * i + cm + 5))
  | 0, _ => by
    refine ⟨fun _ => ?_, fun hn => absurd (fun p hp1 hp2 => by simp at hp1; omega) hn⟩
    have := exec_eraseStash τ (q + 7) E g
    simp only [Nat.cast_zero, sub_zero]
    exact this.le (by omega)
  | i + 1, hi => by
    obtain ⟨ih1, ih2⟩ := exec_argCmp τ miss D cm hmiss q E g i (by omega)
    have hstep : MExec (mv2 0 Rt 2 Rt) (τ.J (q + 7 - (i + 1 : ℕ)) (E + 5 - (i + 1 : ℕ)) g)
        (τ.J (q + 7 - i) (E + 5 - i) g) 1 :=
      exec_mv02_J τ _ _ g (by push_cast; ring) (by push_cast; ring)
    by_cases h0 : τ.tapes 0 (q + 7 - (i + 1 : ℕ)) = g (E + 5 - (i + 1 : ℕ))
    · have htest : (fun s : Sym3 => decide (s.a = s.c))
          (τ.J (q + 7 - (i + 1 : ℕ)) (E + 5 - (i + 1 : ℕ)) g).scan = true := by
        simpa using h0
      constructor
      · intro hall
        obtain ⟨t, ht, hle⟩ := ih1 (argMatch_succ.1 hall).2
        exact (MExec.ite_true htest (MExec.seq hstep ht)).le (by omega)
      · intro hnot
        obtain ⟨t, ht, hle⟩ := ih2 fun H => hnot (argMatch_succ.2 ⟨h0, H⟩)
        exact (MExec.ite_true htest (MExec.seq hstep ht)).le (by omega)
    · have htest : (fun s : Sym3 => decide (s.a = s.c))
          (τ.J (q + 7 - (i + 1 : ℕ)) (E + 5 - (i + 1 : ℕ)) g).scan = false := by
        simpa using h0
      refine ⟨fun hall => absurd (argMatch_succ.1 hall).1 h0, fun _ => ?_⟩
      obtain ⟨t, ht, hle⟩ := hmiss (3 + (3 - i)) (by omega) (q + 7 - (i + 1 : ℕ))
        (E + 5 - (i + 1 : ℕ)) g
      have hback := exec_seqN_mv2L_J τ (q + 7 - ((i + 1 : ℕ) : ℤ) - ((3 + (3 - i) : ℕ) : ℤ) + D)
        (E + 5 - (i + 1 : ℕ)) g (4 - i) (by omega) (e' := E) (by omega)
      have hq : q + 7 - ((i + 1 : ℕ) : ℤ) - ((3 + (3 - i) : ℕ) : ℤ) + D = q + D := by omega
      rw [hq] at hback ht
      exact (MExec.ite_false htest (MExec.seq ht hback)).le (by omega)

/-- The instruction at `q` on tape `f` is `label` with the argument symbols found at `h`. -/
def LabelAt (f : ℤ → Symbol) (q h : ℤ) : Prop :=
  f q = .one ∧ f (q + 1) = .zero ∧ f (q + 2) = .blank ∧
    f (q + 3) = f h ∧ f (q + 4) = f (h + 1) ∧ f (q + 5) = f (h + 2) ∧ f (q + 6) = f (h + 3)

/-- Tape 2 contents `g` hold at `E` a stash of the argument symbols found at `h` on `f`. -/
def StashOf (f g : ℤ → Symbol) (E h : ℤ) : Prop :=
  g (E + 1) = f h ∧ g (E + 2) = f (h + 1) ∧ g (E + 3) = f (h + 2) ∧ g (E + 4) = f (h + 3)

theorem argMatch_four {f g : ℤ → Symbol} {q E h : ℤ} (hst : StashOf f g E h) :
    ArgMatch f g q E 4 ↔
      f (q + 3) = f h ∧ f (q + 4) = f (h + 1) ∧ f (q + 5) = f (h + 2) ∧ f (q + 6) = f (h + 3) := by
  obtain ⟨s1, s2, s3, s4⟩ := hst
  rw [← s1, ← s2, ← s3, ← s4]
  constructor
  · intro H
    have h1 := H (q + 3) (by push_cast; omega) (by omega)
    have h2 := H (q + 4) (by push_cast; omega) (by omega)
    have h3 := H (q + 5) (by push_cast; omega) (by omega)
    have h4 := H (q + 6) (by push_cast; omega) (by omega)
    rw [show q + 3 - q + E - 2 = E + 1 by ring] at h1
    rw [show q + 4 - q + E - 2 = E + 2 by ring] at h2
    rw [show q + 5 - q + E - 2 = E + 3 by ring] at h3
    rw [show q + 6 - q + E - 2 = E + 4 by ring] at h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩ p hp1 hp2
    push_cast at hp1
    obtain rfl | rfl | rfl | rfl : p = q + 3 ∨ p = q + 4 ∨ p = q + 5 ∨ p = q + 6 := by omega
    · rw [show q + 3 - q + E - 2 = E + 1 by ring]; exact h1
    · rw [show q + 4 - q + E - 2 = E + 2 by ring]; exact h2
    · rw [show q + 5 - q + E - 2 = E + 3 by ring]; exact h3
    · rw [show q + 6 - q + E - 2 = E + 4 by ring]; exact h4

/-- One candidate: a match erases the stash and leaves tape 0 just after the label;
a mismatch moves tape 0 by `D` and leaves tape 2 as it was. -/
theorem exec_candidate (τ : Tapes) (miss : ℕ → MStmt) (D : ℤ) (cm : ℕ)
    (hmiss : MissSpec τ miss D cm) (q E h : ℤ) (g : ℤ → Symbol)
    (hst : StashOf (τ.tapes 0) g E h) :
    (LabelAt (τ.tapes 0) q h →
      MExecLe (candidate miss) (τ.J q E g) (τ.J (q + 7) E (eraseT g E)) (cm + 20)) ∧
    (¬ LabelAt (τ.tapes 0) q h →
      MExecLe (candidate miss) (τ.J q E g) (τ.J (q + D) E g) (cm + 20)) := by
  obtain ⟨a1, a2⟩ := exec_argCmp τ miss D cm hmiss q E g 4 le_rfl
  have hpos : q + 7 - ((4 : ℕ) : ℤ) = q + 3 := by push_cast; ring
  have hpos' : E + 5 - ((4 : ℕ) : ℤ) = E + 1 := by push_cast; ring
  rw [hpos, hpos'] at a1 a2
  have m1 := exec_mv0R_J τ q E g (h' := q + 1) rfl
  have m2 := exec_mv0R_J τ (q + 1) E g (h' := q + 2) (by ring)
  have m3 := exec_mv02_J τ (q + 2) E g (h' := q + 3) (e' := E + 1) (by ring) rfl
  by_cases h1 : τ.tapes 0 q = .one
  · by_cases h2 : τ.tapes 0 (q + 1) = .zero
    · by_cases h3 : τ.tapes 0 (q + 2) = .blank
      · -- the opcode is `label`: compare the arguments
        have wrap : ∀ {σ : Tapes} {t : ℕ},
            MExec (argCmp (fun j => miss (3 + j)) 4) (τ.J (q + 3) (E + 1) g) σ t →
            MExec (candidate miss) (τ.J q E g) σ (t + 6) := fun ht =>
          (exec_ite_is_pos (by simpa using h1) (MExec.seq m1
            (exec_ite_is_pos (by simpa using h2) (MExec.seq m2
              (exec_ite_is_pos (by simpa using h3) (MExec.seq m3 ht)))))).congr rfl (by omega)
        constructor
        · intro hl
          obtain ⟨t, ht, hle⟩ := a1 ((argMatch_four hst).2 hl.2.2.2)
          exact (wrap ht).le (by omega)
        · intro hl
          obtain ⟨t, ht, hle⟩ := a2 fun H => hl ⟨h1, h2, h3, (argMatch_four hst).1 H⟩
          exact (wrap ht).le (by omega)
      · refine ⟨fun hl => absurd hl.2.2.1 h3, fun _ => ?_⟩
        obtain ⟨t, ht, hle⟩ := hmiss 2 (by omega) (q + 2) E g
        rw [show q + 2 - ((2 : ℕ) : ℤ) + D = q + D by push_cast; ring] at ht
        exact (exec_ite_is_pos (by simpa using h1) (MExec.seq m1
          (exec_ite_is_pos (by simpa using h2) (MExec.seq m2
            (exec_ite_is_neg (by simpa using h3) ht))))).le (by omega)
    · refine ⟨fun hl => absurd hl.2.1 h2, fun _ => ?_⟩
      obtain ⟨t, ht, hle⟩ := hmiss 1 (by omega) (q + 1) E g
      rw [show q + 1 - ((1 : ℕ) : ℤ) + D = q + D by push_cast; ring] at ht
      exact (exec_ite_is_pos (by simpa using h1) (MExec.seq m1
        (exec_ite_is_neg (by simpa using h2) ht))).le (by omega)
  · refine ⟨fun hl => absurd hl.1 h1, fun _ => ?_⟩
    obtain ⟨t, ht, hle⟩ := hmiss 0 (by omega) q E g
    rw [show q - ((0 : ℕ) : ℤ) + D = q + D by push_cast; ring] at ht
    exact (exec_ite_is_neg (by simpa using h1) ht).le (by omega)

/-- The label search: `n` candidates fail, the next one matches. -/
theorem exec_search (τ : Tapes) (miss : ℕ → MStmt) (D : ℤ) (cm : ℕ)
    (hmiss : MissSpec τ miss D cm) (E h : ℤ) (g : ℤ → Symbol)
    (hst : StashOf (τ.tapes 0) g E h) (hone : g E = .one) :
    ∀ (n : ℕ) (q : ℤ), (∀ k : ℕ, k < n → ¬ LabelAt (τ.tapes 0) (q + D * k) h) →
      LabelAt (τ.tapes 0) (q + D * n) h →
      MExecLe (.while (is 2 o) (candidate miss)) (τ.J q E g)
        (τ.J (q + D * n + 7) E (eraseT g E)) ((n + 1) * (cm + 21) + 1)
  | 0, q, _, hyes => by
    obtain ⟨t, ht, hle⟩ := (exec_candidate τ miss D cm hmiss q E h g hst).1 (by simpa using hyes)
    have hdone : MExec (.while (is 2 o) (candidate miss)) (τ.J (q + 7) E (eraseT g E))
        (τ.J (q + 7) E (eraseT g E)) 1 :=
      exec_while_is_done (by simp [eraseT_self])
    have := exec_while_is_step (by simpa using hone) ht hdone
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact this.le (by omega)
  | n + 1, q, hno, hyes => by
    obtain ⟨t, ht, hle⟩ := (exec_candidate τ miss D cm hmiss q E h g hst).2
      (by simpa using hno 0 (by omega))
    obtain ⟨t', ht', hle'⟩ := exec_search τ miss D cm hmiss E h g hst hone n (q + D)
      (fun k hk => by
        have := hno (k + 1) (by omega)
        rwa [show q + D * ((k + 1 : ℕ) : ℤ) = q + D + D * k by push_cast; ring] at this)
      (by rwa [show q + D * ((n + 1 : ℕ) : ℤ) = q + D + D * n by push_cast; ring] at hyes)
    have := exec_while_is_step (by simpa using hone) ht ht'
    rw [show q + D + D * (n : ℤ) + 7 = q + D * ((n + 1 : ℕ) : ℤ) + 7 by push_cast; ring] at this
    refine this.le ?_
    have : (n + 1 + 1) * (cm + 21) = (n + 1) * (cm + 21) + (cm + 21) := by ring
    omega

theorem missSpec_fwd (τ : Tapes) : MissSpec τ (fun j => seqN (7 - j) (mv 0 Rt)) 7 7 := by
  intro j hj h e g
  exact (exec_seqN_mv0R_J τ h e g (7 - j) (by omega) (by omega)).le (by omega)

theorem missSpec_bwd (τ : Tapes) : MissSpec τ (fun j => seqN (7 + j) (mv 0 L)) (-7) 13 := by
  intro j hj h e g
  exact (exec_seqN_mv0L_J τ h e g (7 + j) (by omega) (by push_cast; ring)).le (by omega)

theorem stashOf_stashT (f g : ℤ → Symbol) (E h : ℤ) :
    StashOf f (stashT g E (f h) (f (h + 1)) (f (h + 2)) (f (h + 3))) E h :=
  ⟨stashT_1 .., stashT_2 .., stashT_3 .., stashT_4 ..⟩

/-- `jumpFwd` on raw tapes: tape 0 on the first argument symbol, tape 2 on five blank
cells; `n` candidates fail and the next is the wanted label. Only head 0 changes. -/
theorem exec_jumpFwd (τ : Tapes) (n : ℕ)
    (hg : ∀ p, τ.heads 2 ≤ p → p ≤ τ.heads 2 + 4 → τ.tapes 2 p = .blank)
    (hno : ∀ k : ℕ, k < n → ¬ LabelAt (τ.tapes 0) (τ.heads 0 + 4 + 7 * k) (τ.heads 0))
    (hyes : LabelAt (τ.tapes 0) (τ.heads 0 + 4 + 7 * n) (τ.heads 0)) :
    MExecLe jumpFwd τ (τ.moveBy 0 (7 * n + 11)) (28 * n + 39) := by
  have hs := exec_stash τ (τ.heads 0) (τ.heads 2) (τ.tapes 2)
  rw [Tapes.J_self] at hs
  obtain ⟨t, ht, hle⟩ := exec_search τ _ 7 7 (missSpec_fwd τ) (τ.heads 2) (τ.heads 0) _
    (stashOf_stashT (τ.tapes 0) (τ.tapes 2) (τ.heads 2) (τ.heads 0)) (stashT_0 ..) n
    (τ.heads 0 + 4) hno hyes
  rw [eraseT_stashT _ _ _ _ _ _ hg,
    show τ.heads 0 + 4 + 7 * (n : ℤ) + 7 = τ.heads 0 + (7 * n + 11) by ring,
    Tapes.J_eq_moveBy] at ht
  refine (MExec.seq hs ht).le ?_
  have : (n + 1) * (7 + 21) = 28 * n + 28 := by ring
  omega

/-- `jumpBwd` on raw tapes; candidates are `10, 17, …` cells to the left. -/
theorem exec_jumpBwd (τ : Tapes) (n : ℕ)
    (hg : ∀ p, τ.heads 2 ≤ p → p ≤ τ.heads 2 + 4 → τ.tapes 2 p = .blank)
    (hno : ∀ k : ℕ, k < n → ¬ LabelAt (τ.tapes 0) (τ.heads 0 - 10 + -7 * k) (τ.heads 0))
    (hyes : LabelAt (τ.tapes 0) (τ.heads 0 - 10 + -7 * n) (τ.heads 0)) :
    MExecLe jumpBwd τ (τ.moveBy 0 (-(7 * n) - 3)) (34 * n + 59) := by
  have hs := exec_stash τ (τ.heads 0) (τ.heads 2) (τ.tapes 2)
  rw [Tapes.J_self] at hs
  have hm := exec_seqN_mv0L_J τ (τ.heads 0 + 4) (τ.heads 2) (stashT (τ.tapes 2) (τ.heads 2)
    (τ.tapes 0 (τ.heads 0)) (τ.tapes 0 (τ.heads 0 + 1)) (τ.tapes 0 (τ.heads 0 + 2))
    (τ.tapes 0 (τ.heads 0 + 3))) 14 (by omega) (h' := τ.heads 0 - 10) (by push_cast; ring)
  obtain ⟨t, ht, hle⟩ := exec_search τ _ (-7) 13 (missSpec_bwd τ) (τ.heads 2) (τ.heads 0) _
    (stashOf_stashT (τ.tapes 0) (τ.tapes 2) (τ.heads 2) (τ.heads 0)) (stashT_0 ..) n
    (τ.heads 0 - 10) hno hyes
  rw [eraseT_stashT _ _ _ _ _ _ hg,
    show τ.heads 0 - 10 + -7 * (n : ℤ) + 7 = τ.heads 0 + (-(7 * n) - 3) by ring,
    Tapes.J_eq_moveBy] at ht
  refine (MExec.seq hs (MExec.seq hm ht)).le ?_
  have : (n + 1) * (13 + 21) = 34 * n + 34 := by ring
  omega

end Mc

end HermiteSVP.Candidate
