import TuringCandidate.Prog
import TuringCandidate.Sem
import TuringCandidate.HoareAttr

/-!
# A Hoare-style toolkit for the structured language

Everything here serves proofs of statements of the form

  `∃ s' t, Exec procedures S s s' t ∧ (facts about s') ∧ t ≤ bound`.

## Contents

* **State lemmas** (`LState.get_set`, `LState.mem_set`, …) normalize reads of updated states;
  simprocs make reads through writes to *other* regions one-step.
* **Frames** `FrameMem rs s s'` (memory outside the regions `rs` is unchanged) and
  `Frame rs s s'` (additionally the input and the output are unchanged).
* **`Run S s Q`** is *by definition* `∃ s' t, Exec procedures S s s' t ∧ Q s' t`: a
  weakest-precondition view of the same statement, in which the postcondition also receives
  the exact cost. With `Q := fun s' t => P s' ∧ t ≤ b` it *is* the standard shape, so
  `change Run _ _ _` converts a goal, and an `∃`-specification can be passed wherever a `Run`
  is expected.
* **Rules** `Run.assign_iff`, `Run.seq_iff`, …: one equivalence per statement form, collected
  in the simp set `hoare` (declared in `HoareAttr.lean`).
* **Loop rules** `while_potential`, `while_measure`, `while_count`, `countdown_rule`,
  `forN_rule`, `forN_rule_uniform`, and the unfolding lemmas `Run.while_iff`,
  `Run.while_step`, `Run.while_done` for direct inductions.
* **`mulBody_spec`, `mulS_spec`**: multiplication.

Worked examples are in `HoareExamples.lean`; `ReadInput.lean` is a larger application.

## How to use it

**Straight-line code.** `simp only [hoare, h₁, h₂, …]` on a goal `Run S s Q` symbolically
executes `S` and normalizes all reads of the final state. Pass the facts about `s` it should
use (`hz : s.get R.zero = 0`, `ho : s.get R.one = 1`, the current input
`hinp : s.inp = b :: rest`, …). The rules are pre-order rewrites and the state lemmas are
demand driven, so this is fast (≈ 2 ms per statement) and only simplifies values that are
actually read. Plain `simp [hoare, …]` also works and uses the whole default simp set.
Trivial conjuncts of the postcondition (frames, costs of loop-free code) are closed on the way;
what remains is the mathematical content, usually for `omega` / `ring` / `push_cast`.

**Where it stops.** `simp only [hoare]` does not unfold definitions and has no rule for
`.while`, for `.ite` (see `Run.ite_iff`), or for calls other than `.call 0`. It stops with the
goal `Run X s₁ (fun s₂ t₂ => rest)`, where `rest` has already been executed symbolically as
far as possible *under the binder*. Then:
* `X` has a specification `h : Run X s₁ P` (or in `∃`-form):
  `refine Run.mono h ?_; rintro s₂ t₂ ⟨…⟩`, re-run `simp only [hoare, …]`, repeat. The frame in
  the specification moves facts across: `hfr.get_eq (by decide)`, `hfr.mem_eq (by decide) i`.
  In an `∃`-form specification the frame is a bare `∀`; name it with a type ascription,
  `rintro s₂ t₂ ⟨h₁, (hfr : FrameMem _ _ _), …⟩`.
* `X` is a loop: `refine (while_measure … ).mono ?_` (or another loop rule), or name the loop
  as a definition, prove its specification by induction with `Run.while_step` /
  `Run.while_done`, and proceed as in the previous item. To keep `simp` from looking inside,
  state `foo_eq : foo = (… ;; fooLoop ;; …) := rfl` and `rw [foo_eq]`.
* `X` is a conditional: `refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)`, or add
  `Run.ite_iff` to the simp set and `split_ifs`; both duplicate `rest`. To avoid that, give
  the joined assertion: `refine Run.mono (P := fun s₃ t₃ => …) ?_ ?_`.

**Regions.** `R.i`, `R.x`, … are numerals; distinctness is decided automatically, and
`r ∉ [..]`, `rs₁ ⊆ rs₂` are proved `by decide`. For a symbolic region (as in `mulS x y z`)
pass the hypotheses (`hzr : z ≠ R.ma`) to `simp`.

**Costs.** `Run.seq_iff` adds the costs as `t₁ + t₂`; numerals are folded, so the final cost
goal looks like `2 + (t₂ + 3) ≤ bound` with the `tᵢ` bounded by the specifications used.
-/

namespace HermiteSVP.Candidate

open Stmt

/-! ## States -/

open Lean Meta in
/-- Numeric value of a region expression such as `R.i` or `16`. -/
def regLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfR e
  match e.nat? with
  | some n => return some n
  | none => return e.rawNatLit?

namespace LState

/-- Replace the pending input. `Exec.inp` uses `(s.setInp rest).set x 0 _`. -/
def setInp (s : LState) (l : List Bool) : LState := { s with inp := l }

/-- Append one output symbol. `Exec.out` produces `s.pushOut (decide (s.get x ≠ 0))`. -/
def pushOut (s : LState) (b : Bool) : LState := { s with out := s.out ++ [b] }

theorem get_def (s : LState) (x : ℕ) : s.get x = s.mem x 0 := rfl

@[ext] theorem ext' {s s' : LState} (hm : ∀ r i, s.mem r i = s'.mem r i) (hi : s.inp = s'.inp)
    (ho : s.out = s'.out) : s = s' := by
  cases s; cases s'
  simp only [mk.injEq] at *
  exact ⟨funext fun r => funext fun i => hm r i, hi, ho⟩

/-! ### `set` -/

/-- Reading any cell of an updated state. -/
@[simp, hoare] theorem mem_set (s : LState) (r r' : ℕ) (i i' v : ℤ) :
    (s.set r i v).mem r' i' = if r' = r ∧ i' = i then v else s.mem r' i' := rfl

theorem mem_set_same (s : LState) (r : ℕ) (i v : ℤ) : (s.set r i v).mem r i = v := by
  simp

/-- A read at a different region or a different index sees through a `set`. -/
theorem mem_set_ne (s : LState) {r r' : ℕ} {i i' : ℤ} (v : ℤ) (h : r' ≠ r ∨ i' ≠ i) :
    (s.set r i v).mem r' i' = s.mem r' i' := by
  rw [mem_set, if_neg]; rintro ⟨h₁, h₂⟩; exact h.elim (· h₁) (· h₂)

theorem mem_set_ne_region (s : LState) {r r' : ℕ} (i i' v : ℤ) (h : r' ≠ r) :
    (s.set r i v).mem r' i' = s.mem r' i' := mem_set_ne s v (Or.inl h)

theorem mem_set_ne_index (s : LState) (r r' : ℕ) {i i' : ℤ} (v : ℤ) (h : i' ≠ i) :
    (s.set r i v).mem r' i' = s.mem r' i' := mem_set_ne s v (Or.inr h)

/-- Reading a variable of an updated state. -/
@[simp, hoare] theorem get_set (s : LState) (r r' : ℕ) (i v : ℤ) :
    (s.set r i v).get r' = if r' = r ∧ i = 0 then v else s.get r' := by
  simp only [get, mem_set, eq_comm (a := (0 : ℤ))]

@[simp ↓, hoare ↓] theorem get_set_same (s : LState) (r : ℕ) (v : ℤ) :
    (s.set r 0 v).get r = v := by
  simp

/-- A variable in a different region is not affected by a `set`. -/
theorem get_set_ne (s : LState) {r r' : ℕ} (i v : ℤ) (h : r' ≠ r) :
    (s.set r i v).get r' = s.get r' := by
  simp [h]

/-- A write at a nonzero index does not affect any variable. -/
theorem get_set_ne_index (s : LState) (r r' : ℕ) {i : ℤ} (v : ℤ) (h : i ≠ 0) :
    (s.set r i v).get r' = s.get r' := by
  simp [h]

@[simp, hoare] theorem inp_set (s : LState) (r : ℕ) (i v : ℤ) : (s.set r i v).inp = s.inp := rfl
@[simp, hoare] theorem out_set (s : LState) (r : ℕ) (i v : ℤ) : (s.set r i v).out = s.out := rfl

/-- Overwriting the same cell. -/
@[simp, hoare] theorem set_set (s : LState) (r : ℕ) (i v w : ℤ) :
    (s.set r i v).set r i w = s.set r i w := by
  refine ext' (fun r' i' => ?_) rfl rfl
  simp only [mem_set]; split_ifs <;> rfl

/-- Writing back the value a cell already has. -/
theorem set_mem_self (s : LState) (r : ℕ) (i : ℤ) : s.set r i (s.mem r i) = s := by
  refine ext' (fun r' i' => ?_) rfl rfl
  simp only [mem_set]; split_ifs with h
  · rw [h.1, h.2]
  · rfl

/-- Writes to different regions commute. -/
theorem set_comm (s : LState) {r r' : ℕ} (i i' v v' : ℤ) (h : r ≠ r') :
    (s.set r i v).set r' i' v' = (s.set r' i' v').set r i v := by
  refine ext' (fun r'' i'' => ?_) rfl rfl
  simp only [mem_set]
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₂.1.symm.trans h₁.1) h

/-! ### Fast paths for distinct regions

Region numbers such as `R.i` are reducible abbreviations of numerals. The two simprocs below
see through them and discard a `set` to a *different* region in one step, before `simp` looks
at the value written (so dead values are never simplified). They fire in both `simp` and
`simp only [hoare]`. Reads with symbolic regions fall back to `get_set` / `mem_set`. -/

open Lean Meta Simp in
/-- `(s.set r i v).get r' = s.get r'` when `r` and `r'` are distinct numerals. -/
simproc ↓ [simp, hoare] getSetNe (LState.get (LState.set _ _ _ _) _) := fun e => do
  let_expr LState.get st r' := e | return .continue
  let_expr LState.set s r i v := st | return .continue
  let some n' ← regLit? r' | return .continue
  let some n ← regLit? r | return .continue
  if n == n' then return .continue
  let h ← mkDecideProof (← mkAppM ``Ne #[r', r])
  return .visit { expr := mkApp2 (mkConst ``LState.get) s r',
                  proof? := mkAppN (mkConst ``LState.get_set_ne) #[s, r, r', i, v, h] }

open Lean Meta Simp in
/-- `(s.set r i v).mem r' i' = s.mem r' i'` when `r` and `r'` are distinct numerals. -/
simproc ↓ [simp, hoare] memSetNe (LState.mem (LState.set _ _ _ _) _ _) := fun e => do
  let_expr LState.mem st r' i' := e | return .continue
  let_expr LState.set s r i v := st | return .continue
  let some n' ← regLit? r' | return .continue
  let some n ← regLit? r | return .continue
  if n == n' then return .continue
  let h ← mkDecideProof (← mkAppM ``Ne #[r', r])
  return .visit { expr := mkApp3 (mkConst ``LState.mem) s r' i',
                  proof? := mkAppN (mkConst ``LState.mem_set_ne_region) #[s, r, r', i, i', v, h] }

/-! ### `setInp`, `pushOut` -/

@[simp, hoare] theorem mem_setInp (s : LState) (l : List Bool) (r : ℕ) (i : ℤ) :
    (s.setInp l).mem r i = s.mem r i := rfl
@[simp, hoare] theorem get_setInp (s : LState) (l : List Bool) (r : ℕ) :
    (s.setInp l).get r = s.get r := rfl
@[simp, hoare] theorem inp_setInp (s : LState) (l : List Bool) : (s.setInp l).inp = l := rfl
@[simp, hoare] theorem out_setInp (s : LState) (l : List Bool) : (s.setInp l).out = s.out := rfl
theorem setInp_inp (s : LState) : s.setInp s.inp = s := rfl

@[simp, hoare] theorem mem_pushOut (s : LState) (b : Bool) (r : ℕ) (i : ℤ) :
    (s.pushOut b).mem r i = s.mem r i := rfl
@[simp, hoare] theorem get_pushOut (s : LState) (b : Bool) (r : ℕ) :
    (s.pushOut b).get r = s.get r := rfl
@[simp, hoare] theorem inp_pushOut (s : LState) (b : Bool) : (s.pushOut b).inp = s.inp := rfl
@[simp, hoare] theorem out_pushOut (s : LState) (b : Bool) :
    (s.pushOut b).out = s.out ++ [b] := rfl

end LState

/-! Basic logic and list lemmas, so that `simp only [hoare]` is self-contained. -/
attribute [hoare] ne_eq not_true_eq_false not_false_eq_true and_true true_and and_false false_and
  or_true true_or or_false false_or if_true if_false and_self not_not
  List.mem_cons_self OfNat.ofNat_eq_ofNat
  List.cons_ne_nil List.tail_cons List.head?_cons Option.some.injEq decide_eq_true_eq
  add_zero zero_add sub_zero zero_sub

/-! `simp only` does not run the default literal-arithmetic simprocs; the `hoare` set does. -/
attribute [hoare_proc] reduceIte Nat.reduceAdd Nat.reduceMul Nat.reduceSub Nat.reduceEqDiff
  Nat.reduceLeDiff Nat.reduceLT Nat.reduceGT Int.reduceAdd Int.reduceSub Int.reduceMul
  Int.reduceNeg Int.reduceEq Int.reduceNe Int.reduceLT Int.reduceLE Int.reduceGT Int.reduceGE

/-! ## Frames -/

/-- `s'` agrees with `s` on every memory cell outside the listed regions. -/
def FrameMem (rs : List ℕ) (s s' : LState) : Prop :=
  ∀ r, r ∉ rs → ∀ i, s'.mem r i = s.mem r i

/-- `s'` agrees with `s` outside the listed regions and has the same input and output. -/
def Frame (rs : List ℕ) (s s' : LState) : Prop :=
  (∀ r, r ∉ rs → ∀ i, s'.mem r i = s.mem r i) ∧ s'.inp = s.inp ∧ s'.out = s.out

theorem frameMem_iff {rs : List ℕ} {s s' : LState} :
    FrameMem rs s s' ↔ ∀ r, r ∉ rs → ∀ i, s'.mem r i = s.mem r i := Iff.rfl

theorem frame_iff {rs : List ℕ} {s s' : LState} :
    Frame rs s s' ↔ FrameMem rs s s' ∧ s'.inp = s.inp ∧ s'.out = s.out := Iff.rfl

namespace FrameMem

variable {rs rs₁ rs₂ : List ℕ} {s s₁ s₂ s' : LState}

@[simp, hoare] theorem refl (rs : List ℕ) (s : LState) : FrameMem rs s s := fun _ _ _ => rfl

theorem mem_eq (h : FrameMem rs s s') {r : ℕ} (hr : r ∉ rs) (i : ℤ) : s'.mem r i = s.mem r i :=
  h r hr i

theorem get_eq (h : FrameMem rs s s') {r : ℕ} (hr : r ∉ rs) : s'.get r = s.get r :=
  h r hr 0

theorem mono (h : FrameMem rs₁ s s') (hs : rs₁ ⊆ rs) : FrameMem rs s s' :=
  fun r hr i => h r (fun hr' => hr (hs hr')) i

theorem trans (h₁ : FrameMem rs s s₁) (h₂ : FrameMem rs s₁ s₂) : FrameMem rs s s₂ :=
  fun r hr i => (h₂ r hr i).trans (h₁ r hr i)

/-- Transitivity with both lists enlarged; the inclusions default to `by decide`. -/
theorem trans' (h₁ : FrameMem rs₁ s s₁) (h₂ : FrameMem rs₂ s₁ s₂)
    (hs₁ : rs₁ ⊆ rs := by decide) (hs₂ : rs₂ ⊆ rs := by decide) : FrameMem rs s s₂ :=
  (h₁.mono hs₁).trans (h₂.mono hs₂)

theorem set (h : FrameMem rs s s') {r : ℕ} (hr : r ∈ rs) (i v : ℤ) :
    FrameMem rs s (s'.set r i v) := by
  intro r' hr' i'
  rw [LState.mem_set_ne_region _ _ _ _ (by rintro rfl; exact hr' hr)]
  exact h r' hr' i'

end FrameMem

/-- A write inside the frame can be dropped from the right-hand state. -/
@[simp, hoare] theorem frameMem_set_right {rs : List ℕ} {s s' : LState} {r : ℕ} (i v : ℤ)
    (hr : r ∈ rs) : FrameMem rs s (s'.set r i v) ↔ FrameMem rs s s' := by
  refine ⟨fun h r' hr' i' => ?_, fun h => h.set hr i v⟩
  rw [← h r' hr' i', LState.mem_set_ne_region _ _ _ _ (by rintro rfl; exact hr' hr)]

/-- A write inside the frame can be dropped from the left-hand state. -/
@[simp, hoare] theorem frameMem_set_left {rs : List ℕ} {s s' : LState} {r : ℕ} (i v : ℤ)
    (hr : r ∈ rs) : FrameMem rs (s.set r i v) s' ↔ FrameMem rs s s' := by
  constructor <;> intro h r' hr' i' <;> have := h r' hr' i' <;>
    rw [LState.mem_set_ne_region _ _ _ _ (by rintro rfl; exact hr' hr)] at * <;> exact this

@[simp, hoare] theorem frameMem_setInp_right {rs : List ℕ} {s s' : LState} (l : List Bool) :
    FrameMem rs s (s'.setInp l) ↔ FrameMem rs s s' := Iff.rfl
@[simp, hoare] theorem frameMem_setInp_left {rs : List ℕ} {s s' : LState} (l : List Bool) :
    FrameMem rs (s.setInp l) s' ↔ FrameMem rs s s' := Iff.rfl
@[simp, hoare] theorem frameMem_pushOut_right {rs : List ℕ} {s s' : LState} (b : Bool) :
    FrameMem rs s (s'.pushOut b) ↔ FrameMem rs s s' := Iff.rfl
@[simp, hoare] theorem frameMem_pushOut_left {rs : List ℕ} {s s' : LState} (b : Bool) :
    FrameMem rs (s.pushOut b) s' ↔ FrameMem rs s s' := Iff.rfl

namespace Frame

variable {rs rs₁ rs₂ : List ℕ} {s s₁ s₂ s' : LState}

@[simp, hoare] theorem refl (rs : List ℕ) (s : LState) : Frame rs s s :=
  ⟨fun _ _ _ => rfl, rfl, rfl⟩

theorem frameMem (h : Frame rs s s') : FrameMem rs s s' := h.1
theorem inp_eq (h : Frame rs s s') : s'.inp = s.inp := h.2.1
theorem out_eq (h : Frame rs s s') : s'.out = s.out := h.2.2

theorem mem_eq (h : Frame rs s s') {r : ℕ} (hr : r ∉ rs) (i : ℤ) : s'.mem r i = s.mem r i :=
  h.1 r hr i

theorem get_eq (h : Frame rs s s') {r : ℕ} (hr : r ∉ rs) : s'.get r = s.get r :=
  h.1 r hr 0

theorem mono (h : Frame rs₁ s s') (hs : rs₁ ⊆ rs) : Frame rs s s' :=
  ⟨h.frameMem.mono hs, h.2⟩

theorem trans (h₁ : Frame rs s s₁) (h₂ : Frame rs s₁ s₂) : Frame rs s s₂ :=
  ⟨h₁.frameMem.trans h₂.frameMem, h₂.inp_eq.trans h₁.inp_eq, h₂.out_eq.trans h₁.out_eq⟩

/-- Transitivity with both lists enlarged; the inclusions default to `by decide`. -/
theorem trans' (h₁ : Frame rs₁ s s₁) (h₂ : Frame rs₂ s₁ s₂)
    (hs₁ : rs₁ ⊆ rs := by decide) (hs₂ : rs₂ ⊆ rs := by decide) : Frame rs s s₂ :=
  (h₁.mono hs₁).trans (h₂.mono hs₂)

theorem set (h : Frame rs s s') {r : ℕ} (hr : r ∈ rs) (i v : ℤ) : Frame rs s (s'.set r i v) :=
  ⟨h.frameMem.set hr i v, h.2⟩

end Frame

/-- A write inside the frame can be dropped from the right-hand state. -/
@[simp, hoare] theorem frame_set_right {rs : List ℕ} {s s' : LState} {r : ℕ} (i v : ℤ)
    (hr : r ∈ rs) : Frame rs s (s'.set r i v) ↔ Frame rs s s' := by
  simp only [frame_iff, frameMem_set_right i v hr, LState.inp_set, LState.out_set]

/-- A write inside the frame can be dropped from the left-hand state. -/
@[simp, hoare] theorem frame_set_left {rs : List ℕ} {s s' : LState} {r : ℕ} (i v : ℤ)
    (hr : r ∈ rs) : Frame rs (s.set r i v) s' ↔ Frame rs s s' := by
  simp only [frame_iff, frameMem_set_left i v hr, LState.inp_set, LState.out_set]

/-! ### Fast path for frames

The four simprocs below drop a `set` to a region that occurs (as a numeral) in an explicit
frame list, building the membership proof directly. They make `simp only [hoare]` prove frame
facts about symbolically executed states without unfolding list membership (which would also
rewrite a user's `r ∉ [..]`). With symbolic regions, use `frame_set_right` etc. by hand or
plain `simp`. -/

open Lean Meta in
/-- A proof of `r ∈ rs`, where `r` is the numeral `n` and `rs` is (reducibly) an explicit
list with a numeral equal to `n` among its elements. -/
partial def regMemProof? (r : Expr) (n : Nat) (rs : Expr) : MetaM (Option Expr) := do
  let rs ← whnfR rs
  match_expr rs with
  | List.cons α a tl =>
    if (← regLit? a) == some n then
      return some (← mkAppOptM ``List.mem_cons_self #[α, r, tl])
    else
      let some h ← regMemProof? r n tl | return none
      return some (← mkAppOptM ``List.mem_cons_of_mem #[α, a, r, tl, h])
  | _ => return none

open Lean Meta Simp in
simproc ↓ [simp, hoare] frameMemSetRight (FrameMem _ _ (LState.set _ _ _ _)) := fun e => do
  let_expr FrameMem rs s st := e | return .continue
  let_expr LState.set s' r i v := st | return .continue
  let some n ← regLit? r | return .continue
  let some h ← regMemProof? r n rs | return .continue
  let pf ← mkAppM ``propext #[mkAppN (mkConst ``frameMem_set_right) #[rs, s, s', r, i, v, h]]
  return .visit { expr := mkApp3 (mkConst ``FrameMem) rs s s', proof? := pf }

open Lean Meta Simp in
simproc ↓ [simp, hoare] frameMemSetLeft (FrameMem _ (LState.set _ _ _ _) _) := fun e => do
  let_expr FrameMem rs st s' := e | return .continue
  let_expr LState.set s r i v := st | return .continue
  let some n ← regLit? r | return .continue
  let some h ← regMemProof? r n rs | return .continue
  let pf ← mkAppM ``propext #[mkAppN (mkConst ``frameMem_set_left) #[rs, s, s', r, i, v, h]]
  return .visit { expr := mkApp3 (mkConst ``FrameMem) rs s s', proof? := pf }

open Lean Meta Simp in
simproc ↓ [simp, hoare] frameSetRight (Frame _ _ (LState.set _ _ _ _)) := fun e => do
  let_expr Frame rs s st := e | return .continue
  let_expr LState.set s' r i v := st | return .continue
  let some n ← regLit? r | return .continue
  let some h ← regMemProof? r n rs | return .continue
  let pf ← mkAppM ``propext #[mkAppN (mkConst ``frame_set_right) #[rs, s, s', r, i, v, h]]
  return .visit { expr := mkApp3 (mkConst ``Frame) rs s s', proof? := pf }

open Lean Meta Simp in
simproc ↓ [simp, hoare] frameSetLeft (Frame _ (LState.set _ _ _ _) _) := fun e => do
  let_expr Frame rs st s' := e | return .continue
  let_expr LState.set s r i v := st | return .continue
  let some n ← regLit? r | return .continue
  let some h ← regMemProof? r n rs | return .continue
  let pf ← mkAppM ``propext #[mkAppN (mkConst ``frame_set_left) #[rs, s, s', r, i, v, h]]
  return .visit { expr := mkApp3 (mkConst ``Frame) rs s s', proof? := pf }

/-! ## Conditions -/

@[simp, hoare] theorem Cond.holds_nz (x : ℕ) (s : LState) : (Cond.nz x).holds s ↔ s.get x ≠ 0 :=
  Iff.rfl
@[simp, hoare] theorem Cond.holds_neg (x : ℕ) (s : LState) : (Cond.neg x).holds s ↔ s.get x < 0 :=
  Iff.rfl
@[simp, hoare] theorem Cond.exitCost_nz (x : ℕ) : (Cond.nz x).exitCost = 3 := rfl
@[simp, hoare] theorem Cond.exitCost_neg (x : ℕ) : (Cond.neg x).exitCost = 4 := rfl
theorem Cond.exitCost_le (c : Cond) : c.exitCost ≤ 4 := by cases c <;> simp

/-! ## One-step executions with exact cost

The primitive statements are the constructors `Exec.assign`, `Exec.const1`, `Exec.add`,
`Exec.sub`, `Exec.half`, `Exec.get`, `Exec.put`, `Exec.inp`, `Exec.out` of `Sem.lean`.
Here are the derived macros and the conditional rules.
-/

section ExecLemmas

variable {procs : List Stmt}

theorem Exec.inc (s : LState) (x : ℕ) :
    Exec procs (inc x) s (s.set x 0 (s.get x + s.get R.one)) 3 := Exec.add s x x R.one

theorem Exec.dec (s : LState) (x : ℕ) :
    Exec procs (dec x) s (s.set x 0 (s.get x - s.get R.one)) 3 := Exec.sub s x x R.one

theorem Exec.clear (s : LState) (x : ℕ) :
    Exec procs (clear x) s (s.set x 0 (s.get R.zero)) 2 := Exec.assign s x R.zero

theorem Exec.negate (s : LState) (x : ℕ) :
    Exec procs (negate x) s (s.set x 0 (s.get R.zero - s.get x)) 3 := Exec.sub s x R.zero x

/-- `put` with the index register spelled `R.idx`. -/
theorem Exec.put' (s : LState) (r y z : ℕ) :
    Exec procs (.put r y z) s
      ((s.set R.idx 0 (s.get y)).set r (s.get y) ((s.set R.idx 0 (s.get y)).get z)) 4 :=
  Exec.put s r y z

/-- `inp` with the state written using `LState.setInp`. -/
theorem Exec.inp' (s : LState) (x : ℕ) {b : Bool} {rest : List Bool} (h : s.inp = b :: rest) :
    Exec procs (.inp x) s ((s.setInp rest).set x 0 (if b then 1 else 0)) 2 :=
  Exec.inp s x b rest h

/-- `out` with the state written using `LState.pushOut`. -/
theorem Exec.out' (s : LState) (x : ℕ) :
    Exec procs (.out x) s (s.pushOut (decide (s.get x ≠ 0))) 2 := Exec.out s x

/-- Sequencing with the total cost stated separately. -/
theorem Exec.seq' {a b : Stmt} {s s₁ s₂ : LState} {t₁ t₂ t : ℕ}
    (h₁ : Exec procs a s s₁ t₁) (h₂ : Exec procs b s₁ s₂ t₂) (ht : t = t₁ + t₂) :
    Exec procs (a ;; b) s s₂ t := ht ▸ Exec.seq h₁ h₂

/-- Change the cost of an execution along an equality. -/
theorem Exec.cast {S : Stmt} {s s' : LState} {t t' : ℕ} (h : Exec procs S s s' t) (ht : t = t') :
    Exec procs S s s' t' := ht ▸ h

theorem Exec.ite_nz_true {x : ℕ} {a b : Stmt} {s s' : LState} {t : ℕ} (h : s.get x ≠ 0)
    (ha : Exec procs a s s' t) : Exec procs (.ite (.nz x) a b) s s' (t + 3) :=
  Exec.ite_true (c := .nz x) h ha

theorem Exec.ite_nz_false {x : ℕ} {a b : Stmt} {s s' : LState} {t : ℕ} (h : s.get x = 0)
    (hb : Exec procs b s s' t) : Exec procs (.ite (.nz x) a b) s s' (t + 3) :=
  Exec.ite_false (c := .nz x) (fun h' => h' h) hb

theorem Exec.ite_neg_true {x : ℕ} {a b : Stmt} {s s' : LState} {t : ℕ} (h : s.get x < 0)
    (ha : Exec procs a s s' t) : Exec procs (.ite (.neg x) a b) s s' (t + 3) :=
  Exec.ite_true (c := .neg x) h ha

theorem Exec.ite_neg_false {x : ℕ} {a b : Stmt} {s s' : LState} {t : ℕ} (h : 0 ≤ s.get x)
    (hb : Exec procs b s s' t) : Exec procs (.ite (.neg x) a b) s s' (t + 3) :=
  Exec.ite_false (c := .neg x) (not_lt.mpr h) hb

theorem Exec.while_nz_done {x : ℕ} {body : Stmt} {s : LState} (h : s.get x = 0) :
    Exec procs (.while (.nz x) body) s s 3 :=
  Exec.while_done (c := .nz x) (fun h' => h' h)

theorem Exec.while_neg_done {x : ℕ} {body : Stmt} {s : LState} (h : 0 ≤ s.get x) :
    Exec procs (.while (.neg x) body) s s 4 :=
  Exec.while_done (c := .neg x) (not_lt.mpr h)

/-- The semantics is deterministic: final state and cost are unique. -/
theorem Exec.det {S : Stmt} {s s₁ s₂ : LState} {t₁ t₂ : ℕ}
    (h₁ : Exec procs S s s₁ t₁) (h₂ : Exec procs S s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | assign => cases h₂; exact ⟨rfl, rfl⟩
  | const1 => cases h₂; exact ⟨rfl, rfl⟩
  | add => cases h₂; exact ⟨rfl, rfl⟩
  | sub => cases h₂; exact ⟨rfl, rfl⟩
  | half => cases h₂; exact ⟨rfl, rfl⟩
  | get => cases h₂; exact ⟨rfl, rfl⟩
  | put => cases h₂; exact ⟨rfl, rfl⟩
  | inp s x b rest h =>
    cases h₂ with
    | inp _ _ b' rest' h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  | out => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | ite_true hc _ ih =>
    cases h₂ with
    | ite_true _ h' => obtain ⟨rfl, rfl⟩ := ih h'; exact ⟨rfl, rfl⟩
    | ite_false hn _ => exact absurd hc hn
  | ite_false hc _ ih =>
    cases h₂ with
    | ite_true hn _ => exact absurd hn hc
    | ite_false _ h' => obtain ⟨rfl, rfl⟩ := ih h'; exact ⟨rfl, rfl⟩
  | while_done hc =>
    cases h₂ with
    | while_done _ => exact ⟨rfl, rfl⟩
    | while_step hn _ _ => exact absurd hn hc
  | while_step hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | while_done hn => exact absurd hc hn
    | while_step _ h₁' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | call hp _ ih =>
    cases h₂ with
    | call hp' h' =>
      rw [hp] at hp'; cases hp'
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

end ExecLemmas

/-! ## `Run`: total correctness with cost -/

/-- From `s`, statement `S` (with the program's procedures) terminates in some state `s'`
after exactly `t` register-machine instructions, and `Q s' t` holds. Unfolds *by definition*
to `∃ s' t, Exec procedures S s s' t ∧ Q s' t`; with `Q := fun s' t => P s' ∧ t ≤ b` this is
the standard specification shape. -/
def Run (S : Stmt) (s : LState) (Q : LState → ℕ → Prop) : Prop :=
  ∃ s' t, Exec procedures S s s' t ∧ Q s' t

theorem Run.iff_exists {S : Stmt} {s : LState} {Q : LState → ℕ → Prop} :
    Run S s Q ↔ ∃ s' t, Exec procedures S s s' t ∧ Q s' t := Iff.rfl

namespace Run

variable {S A B : Stmt} {s : LState} {P Q : LState → ℕ → Prop}

theorem intro {s' : LState} {t : ℕ} (h : Exec procedures S s s' t) (hQ : Q s' t) : Run S s Q :=
  ⟨s', t, h, hQ⟩

/-- Consequence rule: weaken the postcondition. Also the way to *use* a specification
`h` when the goal is `Run S s (fun s₁ t₁ => …)`. -/
theorem mono (h : Run S s P) (hPQ : ∀ s' t, P s' t → Q s' t) : Run S s Q := by
  obtain ⟨s', t, he, hP⟩ := h
  exact ⟨s', t, he, hPQ s' t hP⟩

/-- Sequencing with an explicit intermediate assertion. -/
theorem seq (hA : Run A s P) (hB : ∀ s₁ t₁, P s₁ t₁ → Run B s₁ (fun s' t => Q s' (t₁ + t))) :
    Run (A ;; B) s Q := by
  obtain ⟨s₁, t₁, he₁, hP⟩ := hA
  obtain ⟨s₂, t₂, he₂, hQ⟩ := hB s₁ t₁ hP
  exact ⟨s₂, t₁ + t₂, he₁.seq he₂, hQ⟩

/-- Two terminating runs from the same state agree (the semantics is deterministic). -/
theorem and (h₁ : Run S s P) (h₂ : Run S s Q) : Run S s (fun s' t => P s' t ∧ Q s' t) := by
  obtain ⟨s₁, t₁, he₁, hP⟩ := h₁
  obtain ⟨s₂, t₂, he₂, hQ⟩ := h₂
  obtain ⟨rfl, rfl⟩ := he₁.det he₂
  exact ⟨s₁, t₁, he₁, hP, hQ⟩

end Run

section RunRules

variable {s : LState} {Q : LState → ℕ → Prop}

@[hoare ↓] theorem Run.skip_iff : Run .skip s Q ↔ Q s 0 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .skip s, h⟩⟩

@[hoare ↓] theorem Run.assign_iff {x y : ℕ} : Run (.assign x y) s Q ↔ Q (s.set x 0 (s.get y)) 2 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .assign s x y, h⟩⟩

@[hoare ↓] theorem Run.const1_iff {x : ℕ} : Run (.const1 x) s Q ↔ Q (s.set x 0 1) 2 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .const1 s x, h⟩⟩

@[hoare ↓] theorem Run.add_iff {x y z : ℕ} :
    Run (.add x y z) s Q ↔ Q (s.set x 0 (s.get y + s.get z)) 3 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .add s x y z, h⟩⟩

@[hoare ↓] theorem Run.sub_iff {x y z : ℕ} :
    Run (.sub x y z) s Q ↔ Q (s.set x 0 (s.get y - s.get z)) 3 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .sub s x y z, h⟩⟩

@[hoare ↓] theorem Run.half_iff {x y : ℕ} : Run (.half x y) s Q ↔ Q (s.set x 0 (s.get y / 2)) 3 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .half s x y, h⟩⟩

@[hoare ↓] theorem Run.get_iff {x r y : ℕ} :
    Run (.get x r y) s Q ↔ Q (s.set x 0 (s.mem r (s.get y))) 3 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .get s x r y, h⟩⟩

/-- `put r y z` first copies the index `y` into `R.idx`, then stores `z` at `r[y]`. -/
@[hoare ↓] theorem Run.put_iff {r y z : ℕ} :
    Run (.put r y z) s Q ↔
      Q ((s.set R.idx 0 (s.get y)).set r (s.get y) ((s.set R.idx 0 (s.get y)).get z)) 4 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .put s r y z, h⟩⟩

/-- Reading an input symbol; give `simp` the current input as `hinp : s.inp = b :: rest`
(or in any form from which `≠ []`, `tail` and `head?` simplify). -/
@[hoare ↓] theorem Run.inp_iff {x : ℕ} :
    Run (.inp x) s Q ↔ s.inp ≠ [] ∧
      Q ((s.setInp s.inp.tail).set x 0 (if s.inp.head? = some true then 1 else 0)) 2 := by
  constructor
  · rintro ⟨_, _, h, hQ⟩
    cases h with
    | inp _ _ b rest hi =>
      rw [hi]
      refine ⟨by simp, ?_⟩
      cases b <;> simpa [LState.setInp] using hQ
  · rintro ⟨hne, hQ⟩
    obtain ⟨b, rest, hi⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨_, _, .inp s x b rest hi, ?_⟩
    rw [hi] at hQ
    cases b <;> simpa [LState.setInp] using hQ

theorem Run.inp_cons {x : ℕ} {b : Bool} {rest : List Bool} (h : s.inp = b :: rest) :
    Run (.inp x) s Q ↔ Q ((s.setInp rest).set x 0 (if b then 1 else 0)) 2 := by
  rw [Run.inp_iff, h]; cases b <;> simp

@[hoare ↓] theorem Run.out_iff {x : ℕ} : Run (.out x) s Q ↔ Q (s.pushOut (decide (s.get x ≠ 0))) 2 :=
  ⟨by rintro ⟨_, _, h, hQ⟩; cases h; exact hQ, fun h => ⟨_, _, .out s x, h⟩⟩

/-- Sequencing in continuation-passing form: this is what lets `simp [hoare]` walk through
a program. -/
@[hoare ↓] theorem Run.seq_iff {A B : Stmt} :
    Run (A ;; B) s Q ↔ Run A s (fun s₁ t₁ => Run B s₁ (fun s₂ t₂ => Q s₂ (t₁ + t₂))) := by
  constructor
  · rintro ⟨_, _, h, hQ⟩
    cases h with
    | seq h₁ h₂ => exact ⟨_, _, h₁, _, _, h₂, hQ⟩
  · rintro ⟨_, _, h₁, _, _, h₂, hQ⟩
    exact ⟨_, _, h₁.seq h₂, hQ⟩

/-- Conditional: the test costs three instructions on either branch. For `Cond.nz x` the
condition simplifies to `¬ s.get x = 0`, for `Cond.neg x` to `s.get x < 0`.

This lemma is deliberately **not** in the `hoare` simp set, because it duplicates the
continuation: `simp only [hoare]` stops at a conditional, leaving
`Run (.ite c a b) s (fun s₁ t₁ => rest)`. Then either
* `simp only [hoare, Run.ite_iff]` followed by `split_ifs` (two copies of the rest), or
* `refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)` (the same, with the test as hypothesis), or
* `refine Run.mono (P := fun s₁ t₁ => …) ?_ ?_` to join the branches with an assertion `P`. -/
theorem Run.ite_iff {c : Cond} {a b : Stmt} :
    Run (.ite c a b) s Q ↔
      if c.holds s then Run a s (fun s' t => Q s' (t + 3))
      else Run b s (fun s' t => Q s' (t + 3)) := by
  constructor
  · rintro ⟨_, _, h, hQ⟩
    cases h with
    | ite_true hc h => rw [if_pos hc]; exact ⟨_, _, h, hQ⟩
    | ite_false hc h => rw [if_neg hc]; exact ⟨_, _, h, hQ⟩
  · intro h
    split_ifs at h with hc
    · obtain ⟨_, _, h, hQ⟩ := h; exact ⟨_, _, .ite_true hc h, hQ⟩
    · obtain ⟨_, _, h, hQ⟩ := h; exact ⟨_, _, .ite_false hc h, hQ⟩

/-- Conditional as a two-premise rule, with the test available as a hypothesis. -/
theorem Run.ite_cases {c : Cond} {a b : Stmt}
    (ha : c.holds s → Run a s (fun s' t => Q s' (t + 3)))
    (hb : ¬ c.holds s → Run b s (fun s' t => Q s' (t + 3))) : Run (.ite c a b) s Q := by
  rw [Run.ite_iff]; split_ifs with hc
  · exact ha hc
  · exact hb hc

/-- One unfolding of a loop. Not in the `hoare` simp set (it would loop). -/
theorem Run.while_iff {c : Cond} {body : Stmt} :
    Run (.while c body) s Q ↔
      if c.holds s then
        Run body s (fun s₁ t₁ => Run (.while c body) s₁ (fun s₂ t₂ => Q s₂ (t₁ + t₂ + 3)))
      else Q s c.exitCost := by
  constructor
  · rintro ⟨_, _, h, hQ⟩
    cases h with
    | while_done hc => rw [if_neg hc]; exact hQ
    | while_step hc h₁ h₂ => rw [if_pos hc]; exact ⟨_, _, h₁, _, _, h₂, hQ⟩
  · intro h
    split_ifs at h with hc
    · obtain ⟨_, _, h₁, _, _, h₂, hQ⟩ := h; exact ⟨_, _, .while_step hc h₁ h₂, hQ⟩
    · exact ⟨_, _, .while_done hc, h⟩

theorem Run.while_done {c : Cond} {body : Stmt} (h : ¬ c.holds s) :
    Run (.while c body) s Q ↔ Q s c.exitCost := by
  rw [Run.while_iff, if_neg h]

theorem Run.while_step {c : Cond} {body : Stmt} (h : c.holds s) :
    Run (.while c body) s Q ↔
      Run body s (fun s₁ t₁ => Run (.while c body) s₁ (fun s₂ t₂ => Q s₂ (t₁ + t₂ + 3))) := by
  rw [Run.while_iff, if_pos h]

/-- Re-associating a sequence does not change its behaviour or cost. -/
theorem Run.seq_assoc {A B C : Stmt} : Run ((A ;; B) ;; C) s Q ↔ Run (A ;; B ;; C) s Q := by
  simp only [Run.seq_iff, Nat.add_assoc]

/-- A call costs two instructions more than the procedure body. -/
theorem Run.call_iff {p : ℕ} {body : Stmt} (hp : procedures[p]? = some body) :
    Run (.call p) s Q ↔ Run body s (fun s' t => Q s' (t + 2)) := by
  constructor
  · rintro ⟨_, _, h, hQ⟩
    cases h with
    | call hp' h => rw [hp] at hp'; cases hp'; exact ⟨_, _, h, hQ⟩
  · rintro ⟨_, _, h, hQ⟩
    exact ⟨_, _, .call hp h, hQ⟩

/-- Procedure 0 is `mulBody`; use `mulBody_spec` on the result (or `mulS_spec` directly). -/
@[hoare ↓] theorem Run.call_mulBody :
    Run (.call 0) s Q ↔ Run mulBody s (fun s' t => Q s' (t + 2)) :=
  Run.call_iff rfl

/-! ### The macros `inc`, `dec`, `clear`, `negate` -/

@[hoare ↓] theorem Run.inc_iff {x : ℕ} : Run (inc x) s Q ↔ Q (s.set x 0 (s.get x + s.get R.one)) 3 :=
  Run.add_iff

@[hoare ↓] theorem Run.dec_iff {x : ℕ} : Run (dec x) s Q ↔ Q (s.set x 0 (s.get x - s.get R.one)) 3 :=
  Run.sub_iff

@[hoare ↓] theorem Run.clear_iff {x : ℕ} : Run (clear x) s Q ↔ Q (s.set x 0 (s.get R.zero)) 2 :=
  Run.assign_iff

@[hoare ↓] theorem Run.negate_iff {x : ℕ} :
    Run (negate x) s Q ↔ Q (s.set x 0 (s.get R.zero - s.get x)) 3 :=
  Run.sub_iff

end RunRules

/-! ## Loop rules -/

/-- **General loop rule, potential form.** `Φ` is a credit: every iteration must pay its own
cost plus the three instructions of the loop test out of the decrease of `Φ`. This both proves
termination and bounds the total cost, and lets the cost of an iteration depend on the state. -/
theorem while_potential (c : Cond) (body : Stmt) (Inv : LState → Prop) (Φ : LState → ℕ)
    (hbody : ∀ s, Inv s → c.holds s →
      Run body s (fun s₁ t₁ => Inv s₁ ∧ t₁ + 3 + Φ s₁ ≤ Φ s))
    (s : LState) (h : Inv s) :
    Run (.while c body) s
      (fun s' t => Inv s' ∧ ¬ c.holds s' ∧ t + Φ s' ≤ Φ s + c.exitCost) := by
  induction hn : Φ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rw [Run.while_iff]
    split_ifs with hc
    · refine (hbody s h hc).mono ?_
      rintro s₁ t₁ ⟨h₁, hcost⟩
      refine (ih (Φ s₁) (by omega) s₁ h₁ rfl).mono ?_
      rintro s₂ t₂ ⟨h₂, hc₂, hcost₂⟩
      exact ⟨h₂, hc₂, by omega⟩
    · exact ⟨h, hc, by omega⟩

/-- **General loop rule, measure form.** Invariant `Inv`, natural-number measure `μ`
decreasing in every iteration, uniform bound `cb` on the cost of the body. The loop costs at
most `μ s * (cb + 3) + c.exitCost` (`exitCost` is 3 for `nz`, 4 for `neg`). -/
theorem while_measure (c : Cond) (body : Stmt) (Inv : LState → Prop) (μ : LState → ℕ) (cb : ℕ)
    (hbody : ∀ s, Inv s → c.holds s →
      Run body s (fun s₁ t₁ => Inv s₁ ∧ μ s₁ < μ s ∧ t₁ ≤ cb))
    (s : LState) (h : Inv s) :
    Run (.while c body) s
      (fun s' t => Inv s' ∧ ¬ c.holds s' ∧ t ≤ μ s * (cb + 3) + c.exitCost) := by
  refine (while_potential c body Inv (fun s => μ s * (cb + 3)) ?_ s h).mono ?_
  · intro s hs hc
    refine (hbody s hs hc).mono ?_
    rintro s₁ t₁ ⟨h₁, hμ, ht⟩
    refine ⟨h₁, ?_⟩
    have : (μ s₁ + 1) * (cb + 3) ≤ μ s * (cb + 3) := Nat.mul_le_mul_right _ hμ
    simp only [Nat.add_mul, Nat.one_mul] at this
    omega
  · rintro s' t ⟨h', hc, ht⟩
    exact ⟨h', hc, by omega⟩

/-- `while_measure` in the literal `∃`-form with the constant `4`. -/
theorem while_measure' (c : Cond) (body : Stmt) (Inv : LState → Prop) (μ : LState → ℕ) (cb : ℕ)
    (hbody : ∀ s, Inv s → c.holds s →
      ∃ s₁ t₁, Exec procedures body s s₁ t₁ ∧ Inv s₁ ∧ μ s₁ < μ s ∧ t₁ ≤ cb)
    (s : LState) (h : Inv s) :
    ∃ s' t, Exec procedures (.while c body) s s' t ∧
      Inv s' ∧ ¬ c.holds s' ∧ t ≤ μ s * (cb + 3) + 4 := by
  refine (while_measure c body Inv μ cb hbody s h).mono ?_
  rintro s' t ⟨h', hc, ht⟩
  exact ⟨h', hc, ht.trans (Nat.add_le_add_left c.exitCost_le _)⟩

/-- **Counted loop.** `x` holds the number of iterations still to run; `I k` is the invariant
after `k` completed iterations; `body` is the *whole* loop body (including the decrement of
`x`) and iteration `k` may cost up to `cb k`. -/
theorem while_count (x : ℕ) (body : Stmt) (n : ℕ) (I : ℕ → LState → Prop) (cb : ℕ → ℕ)
    (hbody : ∀ k s, k < n → I k s → s.get x = (n : ℤ) - k →
      Run body s (fun s₁ t₁ => I (k + 1) s₁ ∧ s₁.get x = (n : ℤ) - (k + 1) ∧ t₁ ≤ cb k))
    (s : LState) (h0 : I 0 s) (hx : s.get x = n) :
    Run (.while (.nz x) body) s
      (fun s' t => I n s' ∧ s'.get x = 0 ∧ t ≤ ∑ k ∈ Finset.range n, (cb k + 3) + 3) := by
  suffices H : ∀ m k s, k + m = n → I k s → s.get x = m →
      Run (.while (.nz x) body) s (fun s' t => I n s' ∧ s'.get x = 0 ∧
        t + ∑ j ∈ Finset.range k, (cb j + 3) ≤ ∑ j ∈ Finset.range n, (cb j + 3) + 3) by
    refine (H n 0 s (by omega) h0 hx).mono ?_
    rintro s' t ⟨h', hx', ht⟩
    exact ⟨h', hx', by simpa using ht⟩
  intro m
  induction m with
  | zero =>
    intro k s hk hI hxs
    obtain rfl : k = n := by omega
    rw [Run.while_done (by simpa using hxs)]
    exact ⟨hI, by simpa using hxs, by simp; omega⟩
  | succ m ih =>
    intro k s hk hI hxs
    have hkn : k < n := by omega
    rw [Run.while_step (by simp [hxs]; omega)]
    refine (hbody k s hkn hI (by rw [hxs]; push_cast; omega)).mono ?_
    rintro s₁ t₁ ⟨h₁, hx₁, ht₁⟩
    refine (ih (k + 1) s₁ (by omega) h₁ (by rw [hx₁]; omega)).mono ?_
    rintro s₂ t₂ ⟨h₂, hx₂, ht₂⟩
    refine ⟨h₂, hx₂, ?_⟩
    rw [Finset.sum_range_succ] at ht₂
    omega

/-- **Countdown idiom** `while (nz x) (body ;; dec x)`. The body gets `x = n - k` and
`R.one = 1`, must preserve both, and must establish `I (k+1)` for the state in which `x` has
already been decremented. -/
theorem countdown_rule (x : ℕ) (body : Stmt) (n : ℕ) (I : ℕ → LState → Prop) (cb : ℕ → ℕ)
    (hx1 : x ≠ R.one)
    (hbody : ∀ k s, k < n → I k s → s.get x = (n : ℤ) - k → s.get R.one = 1 →
      Run body s (fun s₁ t₁ => I (k + 1) (s₁.set x 0 ((n : ℤ) - (k + 1))) ∧
        s₁.get x = (n : ℤ) - k ∧ s₁.get R.one = 1 ∧ t₁ ≤ cb k))
    (s : LState) (h0 : I 0 s) (hx : s.get x = n) (h1 : s.get R.one = 1) :
    Run (.while (.nz x) (body ;; dec x)) s
      (fun s' t => I n s' ∧ s'.get x = 0 ∧ s'.get R.one = 1 ∧
        t ≤ ∑ k ∈ Finset.range n, (cb k + 6) + 3) := by
  refine (while_count x (body ;; dec x) n (fun k s => I k s ∧ s.get R.one = 1)
    (fun k => cb k + 3) ?_ s ⟨h0, h1⟩ hx).mono ?_
  · rintro k s hk ⟨hI, hone⟩ hxs
    rw [Run.seq_iff]
    refine (hbody k s hk hI hxs hone).mono ?_
    rintro s₁ t₁ ⟨hI₁, hx₁, hone₁, ht₁⟩
    rw [Run.dec_iff, hx₁, hone₁, show (n : ℤ) - k - 1 = (n : ℤ) - (k + 1) by ring]
    refine ⟨⟨hI₁, ?_⟩, ?_, by omega⟩
    · rw [LState.get_set_ne _ _ _ (Ne.symm hx1)]; exact hone₁
    · simp
  · rintro s' t ⟨⟨h', hone⟩, hx', ht⟩
    exact ⟨h', hx', hone, ht⟩

/-- **`forN` rule.** `I k` is the invariant after `k` iterations, stated for the state in
which the loop bookkeeping (`R.i = k`, `R.x = n - k`) has already been done. The body gets
`R.i = k`, `R.x = n - k`, `R.one = 1` and must preserve these three registers. Iteration `k`
of the body may cost up to `cb k`. -/
theorem forN_rule (body : Stmt) (n : ℕ) (I : ℕ → LState → Prop) (cb : ℕ → ℕ)
    (hbody : ∀ k s, k < n → I k s → s.get R.i = k → s.get R.x = (n : ℤ) - k →
      s.get R.one = 1 →
      Run body s (fun s₁ t₁ =>
        I (k + 1) ((s₁.set R.i 0 ((k : ℤ) + 1)).set R.x 0 ((n : ℤ) - (k + 1))) ∧
        s₁.get R.i = k ∧ s₁.get R.x = (n : ℤ) - k ∧ s₁.get R.one = 1 ∧ t₁ ≤ cb k))
    (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0) (h1 : s.get R.one = 1)
    (h0 : I 0 ((s.set R.i 0 0).set R.x 0 n)) :
    Run (forN body) s
      (fun s' t => I n s' ∧ s'.get R.i = n ∧ s'.get R.x = 0 ∧ s'.get R.one = 1 ∧
        t ≤ ∑ k ∈ Finset.range n, (cb k + 9) + 7) := by
  unfold forN
  rw [Run.seq_iff, Run.clear_iff, Run.seq_iff, Run.assign_iff]
  have hn' : (s.set R.i 0 0).get R.n = n := by simpa using hn
  rw [hz, hn']
  refine (while_count R.x (body ;; inc R.i ;; dec R.x) n
    (fun k s => I k s ∧ s.get R.i = k ∧ s.get R.one = 1) (fun k => cb k + 6) ?_ _
    ⟨h0, by simp, by simpa using h1⟩ (by simp)).mono ?_
  · rintro k s hk ⟨hI, hi, hone⟩ hxs
    rw [Run.seq_iff]
    refine (hbody k s hk hI hi hxs hone).mono ?_
    rintro s₁ t₁ ⟨hI₁, hi₁, hx₁, hone₁, ht₁⟩
    rw [Run.seq_iff, Run.inc_iff, Run.dec_iff]
    have e₁ : (s₁.set R.i 0 (s₁.get R.i + s₁.get R.one)).get R.x = (n : ℤ) - k := by
      simpa using hx₁
    have e₂ : (s₁.set R.i 0 (s₁.get R.i + s₁.get R.one)).get R.one = 1 := by
      simpa using hone₁
    rw [e₁, e₂, hi₁, hone₁, show (n : ℤ) - k - 1 = (n : ℤ) - (k + 1) by ring]
    refine ⟨⟨hI₁, by simp, by simpa using hone₁⟩, by simp, by omega⟩
  · rintro s' t ⟨⟨h', hi', hone'⟩, hx', ht⟩
    refine ⟨h', hi', hx', hone', ?_⟩
    have : ∑ k ∈ Finset.range n, (cb k + 6 + 3) = ∑ k ∈ Finset.range n, (cb k + 9) :=
      Finset.sum_congr rfl fun _ _ => by omega
    omega

/-- `forN_rule` with a uniform bound `cb` on the cost of the body:
the loop costs at most `n * (cb + 9) + 7`. -/
theorem forN_rule_uniform (body : Stmt) (n : ℕ) (I : ℕ → LState → Prop) (cb : ℕ)
    (hbody : ∀ k s, k < n → I k s → s.get R.i = k → s.get R.x = (n : ℤ) - k →
      s.get R.one = 1 →
      Run body s (fun s₁ t₁ =>
        I (k + 1) ((s₁.set R.i 0 ((k : ℤ) + 1)).set R.x 0 ((n : ℤ) - (k + 1))) ∧
        s₁.get R.i = k ∧ s₁.get R.x = (n : ℤ) - k ∧ s₁.get R.one = 1 ∧ t₁ ≤ cb))
    (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0) (h1 : s.get R.one = 1)
    (h0 : I 0 ((s.set R.i 0 0).set R.x 0 n)) :
    Run (forN body) s
      (fun s' t => I n s' ∧ s'.get R.i = n ∧ s'.get R.x = 0 ∧ s'.get R.one = 1 ∧
        t ≤ n * (cb + 9) + 7) := by
  refine (forN_rule body n I (fun _ => cb) hbody s hn hz h1 h0).mono ?_
  rintro s' t ⟨h', hi', hx', hone', ht⟩
  refine ⟨h', hi', hx', hone', ?_⟩
  simpa using ht

/-! ## Multiplication -/

/-- The regions clobbered by `mulBody` / `mulS`. -/
abbrev mulTemps : List ℕ := [R.ma, R.mb, R.mh, R.md, R.mp]

/-- The shift-and-add loop of `mulBody`. -/
def mulLoop : Stmt :=
  .while (.nz R.mb)
    (.half R.mh R.mb ;; .sub R.md R.mb R.mh ;; .sub R.md R.md R.mh ;;
     .ite (.nz R.md) (.add R.mp R.mp R.ma) .skip ;;
     .add R.ma R.ma R.ma ;; .assign R.mb R.mh)

theorem mulBody_eq :
    mulBody = (.ite (.neg R.mb) (negate R.ma ;; negate R.mb) .skip ;; clear R.mp ;; mulLoop) := rfl

/-- Halving a positive number shortens its binary representation by one digit. -/
theorem size_half_succ_le {m : ℕ} (h : 0 < m) : Nat.size (m / 2) + 1 ≤ Nat.size m := by
  have hpos : 0 < Nat.size m := Nat.size_pos.2 h
  have hlt : m < 2 ^ Nat.size m := Nat.lt_size_self m
  have : Nat.size (m / 2) ≤ Nat.size m - 1 := by
    rw [Nat.size_le]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_succ', Nat.sub_add_cancel hpos]
    exact hlt
  omega

theorem size_natAbs_half_succ_le {m : ℤ} (h : 0 < m) :
    Nat.size (m / 2).natAbs + 1 ≤ Nat.size m.natAbs := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  have hk : 0 < k := by exact_mod_cast h
  have : ((k : ℤ) / 2).natAbs = k / 2 := by
    rw [show ((k : ℤ) / 2) = ((k / 2 : ℕ) : ℤ) by norm_cast, Int.natAbs_natCast]
  rw [this, Int.natAbs_natCast]
  exact size_half_succ_le hk

/-- The loop of `mulBody`: adds `ma * mb` to `mp`, for `mb ≥ 0`, in `Nat.size mb` iterations
of at most 23 instructions each. -/
theorem mulLoop_spec (s : LState) (hb : 0 ≤ s.get R.mb) :
    Run mulLoop s (fun s' t =>
      s'.get R.mp = s.get R.mp + s.get R.ma * s.get R.mb ∧ Frame mulTemps s s' ∧
      t ≤ 23 * Nat.size (s.get R.mb).natAbs + 3) := by
  refine (while_potential (.nz R.mb) _
    (fun s₁ => s₁.get R.mp + s₁.get R.ma * s₁.get R.mb = s.get R.mp + s.get R.ma * s.get R.mb ∧
      0 ≤ s₁.get R.mb ∧ Frame mulTemps s s₁)
    (fun s₁ => 23 * Nat.size (s₁.get R.mb).natAbs) ?_ s ⟨rfl, hb, Frame.refl _ _⟩).mono ?_
  · rintro s₁ ⟨hinv, hnn, hfr⟩ hc
    have hpos : 0 < s₁.get R.mb := lt_of_le_of_ne hnn (Ne.symm hc)
    have hsize := size_natAbs_half_succ_le hpos
    have hhalf : 0 ≤ s₁.get R.mb / 2 := by omega
    simp only [hoare, Run.ite_iff]
    obtain ⟨h, hh⟩ : ∃ h, s₁.get R.mb / 2 = h := ⟨_, rfl⟩
    rw [hh] at hsize hhalf ⊢
    split_ifs with hd
    · have hm : s₁.get R.mb = 2 * h := by omega
      rw [hm] at hinv
      exact ⟨⟨by linear_combination hinv, hhalf, hfr⟩, by omega⟩
    · have hm : s₁.get R.mb = 2 * h + 1 := by omega
      rw [hm] at hinv
      exact ⟨⟨by linear_combination hinv, hhalf, hfr⟩, by omega⟩
  · rintro s' t ⟨⟨hinv, -, hfr⟩, hc, ht⟩
    have hz : s'.get R.mb = 0 := by simpa using hc
    rw [hz, mul_zero, add_zero] at hinv
    refine ⟨hinv, hfr, ?_⟩
    simp only [Cond.exitCost_nz] at ht
    omega

/-- Procedure 0: `mp := ma * mb` for arbitrary signs. Needs `R.zero = 0`. -/
theorem mulBody_spec (s : LState) (hz : s.get R.zero = 0) :
    Run mulBody s (fun s' t =>
      s'.get R.mp = s.get R.ma * s.get R.mb ∧ Frame mulTemps s s' ∧
      t ≤ 23 * Nat.size (s.get R.mb).natAbs + 14) := by
  rw [mulBody_eq]
  simp only [hoare, Run.ite_iff, hz]
  split_ifs with hneg
  · refine (mulLoop_spec _ (by simp only [hoare]; omega)).mono ?_
    rintro s' t ⟨hmp, hfr, ht⟩
    simp only [hoare, Int.natAbs_neg] at hmp hfr ht
    exact ⟨by rw [hmp]; ring, hfr, by omega⟩
  · refine (mulLoop_spec _ (by simp only [hoare]; omega)).mono ?_
    rintro s' t ⟨hmp, hfr, ht⟩
    simp only [hoare] at hmp hfr ht
    exact ⟨hmp, hfr, by omega⟩

/-- **`mulS x y z`**: `x := y * z`, with the exact cost bound `23 * size |z| + 22`. The only
side condition on the operands is `z ≠ R.ma` (`mulS` writes `ma := y` before reading `z`);
`y = z`, and `x` equal to an operand or to a temporary, are all allowed. -/
theorem mulS_spec_tight (x y z : ℕ) (s : LState) (hz : s.get R.zero = 0) (hzr : z ≠ R.ma) :
    Run (mulS x y z) s (fun s' t =>
      s'.get x = s.get y * s.get z ∧ Frame (x :: mulTemps) s s' ∧
      t ≤ 23 * Nat.size (s.get z).natAbs + 22) := by
  unfold mulS
  simp only [hoare, hzr]
  refine (mulBody_spec _ (by simpa only [hoare] using hz)).mono ?_
  rintro s' t ⟨hmp, hfr, ht⟩
  simp only [hoare] at hmp ht
  refine ⟨hmp, ?_, by omega⟩
  have hfr' : Frame (x :: mulTemps) (s.set R.ma 0 (s.get y) |>.set R.mb 0 (s.get z)) s' :=
    hfr.mono (List.subset_cons_self _ _)
  rwa [frame_set_left _ _ (by simp), frame_set_left _ _ (by simp)] at hfr'

/-- **`mulS x y z`** in the standard form, with round constants. -/
theorem mulS_spec (x y z : ℕ) (s : LState) (hz : s.get R.zero = 0) (hzr : z ≠ R.ma) :
    ∃ s' t, Exec procedures (mulS x y z) s s' t ∧
      s'.get x = s.get y * s.get z ∧
      Frame (x :: mulTemps) s s' ∧
      t ≤ 40 * Nat.size (s.get z).natAbs + 60 := by
  refine (mulS_spec_tight x y z s hz hzr).mono ?_
  rintro s' t ⟨hx, hfr, ht⟩
  exact ⟨hx, hfr, by omega⟩

end HermiteSVP.Candidate
