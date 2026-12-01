import TuringCandidate.StepTape1
import TuringCandidate.OpSpecs

/-!
# The fetch–decode step of the instruction cycle

`Mc.cycle` reads the three opcode symbols under tape 0 and dispatches to
`Mc.opCode i`. This file shows that the dispatch selects `opCode op.index`, and
lifts the per-opcode statements (`StepSpec`, `HaltStepSpec`) to statements about
the whole cycle.

## The call mark

While a call is active (`s.ret = some r`) the first symbol of instruction
`r - 1` is blank on the tape. `cycle` tests that symbol only with `is 0 z`, so a
blank is read as `one`: an instruction with `9 ≤ op.index` is decoded correctly
even when marked, one with `op.index < 9` is decoded as opcode `op.index + 9`.

`RepAt` alone does not exclude the second situation (it constrains the tapes,
not the relation between `s.ret` and the program), so `CycleSpec` as stated in
`MachineSpecs.lean` is false: `not_cycleSpec` at the end of this file refutes it
for the program `[half]`. The missing fact is the invariant `RetOK`: the marked
instruction is a `call`. It holds initially (`retOK_vinit`) and is preserved by
`vstep` (`RetOK.step`, `RetOK.runs`). `CycleSpecR` is `CycleSpec` with that
hypothesis added, and `StepSpecR` is `StepSpec` with it added: `StepSpec` itself
is also false for `ret` (`not_stepSpec_ret`), whose code restores the mark as
`one`.

`HaltSpec` needs no invariant, because `halt` has index 15.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## The invariant on the return address -/

/-- The return address of the active call, if any, is just after a `call`
instruction: exactly the instruction whose first text symbol is blanked. -/
def RetOK (prog : List Instr) (s : VState) : Prop :=
  ∀ r, s.ret = some r → 1 ≤ r ∧ ∃ a, prog[r - 1]? = some ⟨.call, a⟩

theorem retOK_of_ret_none {prog : List Instr} {s : VState} (h : s.ret = none) : RetOK prog s := by
  intro r hr; rw [h] at hr; cases hr

theorem retOK_vinit (prog : List Instr) (inp : List Bool) : RetOK prog (vinit inp) :=
  retOK_of_ret_none rfl

/-- A step that succeeds executes some instruction other than `halt`. -/
theorem vstep_instr {prog : List Instr} {s s' : VState} (hs : vstep prog s = some s') :
    ∃ op a, prog[s.pc]? = some ⟨op, a⟩ ∧ op ≠ .halt := by
  cases hi : prog[s.pc]? with
  | none => unfold vstep at hs; rw [hi] at hs; cases hs
  | some i =>
    obtain ⟨op, a⟩ := i
    refine ⟨op, a, rfl, ?_⟩
    rintro rfl
    unfold vstep at hs; rw [hi] at hs; cases hs

/-- How one step changes the return address. -/
theorem vstep_ret_cy {prog : List Instr} {s s' : VState} {op : Op} {a : ℕ}
    (hi : prog[s.pc]? = some ⟨op, a⟩) (hs : vstep prog s = some s') :
    s'.ret = s.ret ∨ s'.ret = none ∨ (op = .call ∧ s'.ret = some (s.pc + 1)) := by
  unfold vstep at hs; rw [hi] at hs
  cases op <;> simp only [] at hs
  case jz | jneg =>
    split_ifs at hs
    · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hs; exact Or.inl rfl
    · cases hs; exact Or.inl rfl
  case jmpf | jmpb =>
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hs; exact Or.inl rfl
  case insym =>
    split at hs
    · cases hs
    · cases hs; exact Or.inl rfl
  case halt => cases hs
  case call =>
    split at hs
    · cases hs
    · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hs; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  case ret =>
    split at hs
    · cases hs
    · split_ifs at hs
      cases hs; exact Or.inr (Or.inl rfl)
  all_goals (cases hs; exact Or.inl rfl)

theorem RetOK.step {prog : List Instr} {s s' : VState} (h : RetOK prog s)
    (hs : vstep prog s = some s') : RetOK prog s' := by
  obtain ⟨op, a, hi, -⟩ := vstep_instr hs
  intro r hr
  rcases vstep_ret_cy hi hs with h1 | h1 | ⟨rfl, h1⟩
  · exact h r (h1 ▸ hr)
  · rw [h1] at hr; cases hr
  · rw [h1] at hr; cases hr
    exact ⟨by omega, a, by simpa using hi⟩

theorem RetOK.runs {prog : List Instr} {t : ℕ} {s s' : VState} (h : RetOK prog s)
    (hs : VRuns prog t s s') : RetOK prog s' := by
  induction t generalizing s with
  | zero => cases hs; exact h
  | succ t ih => obtain ⟨m, hm, hs⟩ := hs; exact ih (h.step hm) hs

/-- Under `RetOK` a step never executes the marked instruction. -/
theorem RetOK.unmarked {prog : List Instr} {s s' : VState} (h : RetOK prog s)
    (hs : vstep prog s = some s') : ∀ q, s.ret = some q → q - 1 ≠ s.pc := by
  intro q hq hpc
  obtain ⟨-, a, ha⟩ := h q hq
  rw [hpc] at ha
  unfold vstep at hs; rw [ha] at hs; simp only [] at hs; rw [hq] at hs; cases hs

/-! ## Decoding -/

namespace Mc

/-- Three-way selection on a symbol. -/
def pick3 {α : Type} (x : Symbol) (b zr on : α) : α :=
  match x with
  | .blank => b
  | .zero => zr
  | .one => on

theorem exec_sw3 {b zr on : MStmt} {τ τ' : Tapes} {t : ℕ}
    (h : MExec (pick3 (τ.tapes 0 (τ.heads 0)) b zr on) (τ.moveBy 0 1) τ' t) :
    MExecLe (sw3 b zr on) τ τ' (t + 3) := by
  unfold sw3
  generalize hx : τ.tapes 0 (τ.heads 0) = x at h
  cases x
  · exact (exec_ite_is_pos hx ((exec_mv_right τ 0).seq h)).le (by omega)
  · exact (exec_ite_is_neg (by rw [hx]; simp)
      (exec_ite_is_pos hx ((exec_mv_right τ 0).seq h))).le (by omega)
  · exact (exec_ite_is_neg (by rw [hx]; simp)
      (exec_ite_is_neg (by rw [hx]; simp) ((exec_mv_right τ 0).seq h))).le (by omega)

/-- The last level of the decision tree: opcodes `i`, `i + 1`, `i + 2`. -/
def thirdS (i : ℕ) : MStmt := sw3 (opCode i) (opCode (i + 1)) (opCode (i + 2))

/-- The middle level: opcodes `i … i + 8`. -/
def halfS (i : ℕ) : MStmt := sw3 (thirdS i) (thirdS (i + 3)) (thirdS (i + 6))

theorem cycle_eq : cycle = .ite (is 0 z) (mv 0 Rt ;; halfS 0) (mv 0 Rt ;; halfS 9) := rfl

/-- The opcode number that `cycle` selects for the three symbols it reads. -/
def decodeIdx (x₀ x₁ x₂ : Symbol) : ℕ :=
  (if x₀ = .zero then 0 else 9) + 3 * symCode x₁ + symCode x₂

theorem exec_thirdS (i : ℕ) {τ τ' : Tapes} {t : ℕ} {x : Symbol}
    (hx : τ.tapes 0 (τ.heads 0) = x)
    (h : MExec (opCode (i + symCode x)) (τ.moveBy 0 1) τ' t) :
    MExecLe (thirdS i) τ τ' (t + 3) := by
  apply exec_sw3
  rw [hx]
  cases x <;> exact h

theorem exec_halfS (i : ℕ) {τ τ' : Tapes} {t : ℕ} {x₁ x₂ : Symbol}
    (h1 : τ.tapes 0 (τ.heads 0) = x₁) (h2 : τ.tapes 0 (τ.heads 0 + 1) = x₂)
    (h : MExec (opCode (i + 3 * symCode x₁ + symCode x₂)) (τ.moveBy 0 2) τ' t) :
    MExecLe (halfS i) τ τ' (t + 6) := by
  have e : (τ.moveBy 0 1).moveBy 0 1 = τ.moveBy 0 2 := by
    rw [Tapes.moveBy_moveBy]; norm_num
  have h3 : MExecLe (thirdS (i + 3 * symCode x₁)) (τ.moveBy 0 1) τ' (t + 3) :=
    exec_thirdS _ (by simpa using h2) (by rw [e]; exact h)
  obtain ⟨t', h3, ht'⟩ := h3
  have : MExecLe (halfS i) τ τ' (t' + 3) := by
    apply exec_sw3
    rw [h1]
    cases x₁ <;> exact h3
  exact this.mono (by omega)

/-- `cycle` moves tape 0 past the three opcode symbols and runs the code of the
opcode they spell. At most eight steps are spent on decoding. -/
theorem exec_cycle {τ τ' : Tapes} {t : ℕ} {x₀ x₁ x₂ : Symbol}
    (h0 : τ.tapes 0 (τ.heads 0) = x₀) (h1 : τ.tapes 0 (τ.heads 0 + 1) = x₁)
    (h2 : τ.tapes 0 (τ.heads 0 + 2) = x₂)
    (h : MExec (opCode (decodeIdx x₀ x₁ x₂)) (τ.moveBy 0 3) τ' t) :
    MExecLe cycle τ τ' (t + 8) := by
  have e : (τ.moveBy 0 1).moveBy 0 2 = τ.moveBy 0 3 := by
    rw [Tapes.moveBy_moveBy]; norm_num
  have hh : ∀ i, decodeIdx x₀ x₁ x₂ = i + 3 * symCode x₁ + symCode x₂ →
      MExecLe (halfS i) (τ.moveBy 0 1) τ' (t + 6) := fun i hi =>
    exec_halfS i (by simpa using h1)
      (by simpa [add_assoc] using h2) (by rw [e, ← hi]; exact h)
  rw [cycle_eq]
  by_cases hz : x₀ = .zero
  · obtain ⟨t', hh, ht'⟩ := hh 0 (by simp [decodeIdx, hz])
    exact (exec_ite_is_pos (h0.trans hz) ((exec_mv_right τ 0).seq hh)).le (by omega)
  · obtain ⟨t', hh, ht'⟩ := hh 9 (by simp [decodeIdx, hz])
    exact (exec_ite_is_neg (by rw [h0]; exact hz) ((exec_mv_right τ 0).seq hh)).le (by omega)

end Mc

theorem symCode_codeSym {n : ℕ} (hn : n < 3) : symCode (codeSym n) = n := by
  interval_cases n <;> rfl

/-- The first symbol of instruction `i` as it stands on the tape. -/
theorem textCells_getElem_first (prog : List Instr) (r : Option ℕ) {i : ℕ} (hi : i < prog.length) :
    (textCells prog r)[7 * i]'(by simp; omega) =
      if ∃ q, r = some q ∧ q - 1 = i then Symbol.blank else (encodeInstr prog[i])[0] := by
  split_ifs with h
  · obtain ⟨q, rfl, rfl⟩ := h
    exact textCells_getElem_mark prog hi
  · exact textCells_getElem_zero prog r hi fun q hq hqi => h ⟨q, hq, hqi⟩

/-- The three opcode symbols of the current instruction, as scanned from a rest state. -/
theorem RepAt.opcode_syms {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a : ℕ} (hr : RepAt prog s τ P c 0) (hi : prog[s.pc]? = some ⟨op, a⟩) :
    τ.tapes 0 (τ.heads 0) =
      (if ∃ q, s.ret = some q ∧ q - 1 = s.pc then Symbol.blank
        else if op.index < 9 then .zero else .one) ∧
    τ.tapes 0 (τ.heads 0 + 1) = codeSym (op.index % 9 / 3) ∧
    τ.tapes 0 (τ.heads 0 + 2) = codeSym (op.index % 3) := by
  obtain ⟨hpc, hget⟩ := List.getElem?_eq_some_iff.1 hi
  have hop := encodeInstr_opcode prog[s.pc]
  have hopi : prog[s.pc].op.index = op.index := by rw [hget]
  refine ⟨?_, ?_, ?_⟩
  · have := hr.text (7 * s.pc) (by simp; omega)
    rw [textCells_getElem_first prog s.ret hpc, hop.1, hopi] at this
    rw [hr.head0, ← this]; congr 1; push_cast; ring
  · have := ((hr.text (7 * s.pc + 1) (by simp; omega)).trans
      (textCells_getElem prog s.ret hpc (by omega) (by omega))).trans hop.2.1
    rw [hopi] at this
    rw [hr.head0, ← this]; congr 1; push_cast; ring
  · have := ((hr.text (7 * s.pc + 2) (by simp; omega)).trans
      (textCells_getElem prog s.ret hpc (by omega) (by omega))).trans hop.2.2
    rw [hopi] at this
    rw [hr.head0, ← this]; congr 1; push_cast; ring

/-- What `cycle` decodes from a rest state: the opcode itself, except that a
marked instruction with a low opcode is read nine too high. -/
theorem RepAt.decodeIdx_eq {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a : ℕ} (hr : RepAt prog s τ P c 0) (hi : prog[s.pc]? = some ⟨op, a⟩) :
    Mc.decodeIdx (τ.tapes 0 (τ.heads 0)) (τ.tapes 0 (τ.heads 0 + 1)) (τ.tapes 0 (τ.heads 0 + 2)) =
      if (∃ q, s.ret = some q ∧ q - 1 = s.pc) ∧ op.index < 9 then op.index + 9 else op.index := by
  obtain ⟨h0, h1, h2⟩ := hr.opcode_syms hi
  have hlt := op.index_lt
  rw [h0, h1, h2, Mc.decodeIdx, symCode_codeSym (by omega), symCode_codeSym (by omega)]
  by_cases hm : ∃ q, s.ret = some q ∧ q - 1 = s.pc
  · by_cases h9 : op.index < 9
    · simp only [hm, h9, if_true, and_self]; simp; omega
    · simp only [hm, h9, if_true, and_false, if_false]; simp; omega
  · by_cases h9 : op.index < 9
    · simp only [hm, h9, if_true, if_false, false_and]; simp; omega
    · simp only [hm, h9, if_false, false_and]; simp; omega

/-- **Decoding.** From a rest state, `cycle` runs the code of the current
opcode from the state with tape 0 moved past the opcode, provided the current
instruction is not a marked one with a low opcode. -/
theorem RepAt.exec_cycle {prog : List Instr} {s : VState} {τ τ' : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a : ℕ} {t : ℕ} (hr : RepAt prog s τ P c 0) (hi : prog[s.pc]? = some ⟨op, a⟩)
    (hm : ∀ q, s.ret = some q → q - 1 = s.pc → 9 ≤ op.index)
    (h : MExec (Mc.opCode op.index) (τ.moveBy 0 3) τ' t) :
    ∃ t', MExec Mc.cycle τ τ' t' ∧ t' ≤ t + 8 := by
  refine Mc.exec_cycle rfl rfl rfl ?_
  rw [hr.decodeIdx_eq hi, if_neg]
  · exact h
  · rintro ⟨⟨q, hq, hpc⟩, h9⟩
    have := hm q hq hpc
    omega

/-- The state `cycle` hands to the opcode's code. -/
theorem RepAt.past_opcode {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    (hr : RepAt prog s τ P c 0) : RepAt prog s (τ.moveBy 0 3) P c 3 := by
  simpa using hr.moveBy0 3

/-! ## Cycle-level statements -/

/-- `StepSpec` for states satisfying the return-address invariant. -/
def StepSpecR (prog : List Instr) (op : Op) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c a : ℕ), RetOK prog s →
    RepAt prog s τ P c 3 → prog[s.pc]? = some ⟨op, a⟩ → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec (Mc.opCode op.index) τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c')

/-- `CycleSpec` for states satisfying the return-address invariant. -/
def CycleSpecR (prog : List Instr) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c : ℕ), RetOK prog s →
    RepAt prog s τ P c 0 → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec Mc.cycle τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c') + 100

theorem StepSpec.toR {prog : List Instr} {op : Op} (h : StepSpec prog op) : StepSpecR prog op :=
  fun s s' τ P c a _ => h s s' τ P c a

theorem CycleSpec.toR {prog : List Instr} (h : CycleSpec prog) : CycleSpecR prog :=
  fun s s' τ P c _ => h s s' τ P c

/-- One cycle simulates one instruction, given the per-opcode statements. -/
theorem cycleSpecR_of (prog : List Instr) (h : ∀ op : Op, op ≠ .halt → StepSpecR prog op) :
    CycleSpecR prog := by
  intro s s' τ P c hok hr hs
  obtain ⟨op, a, hi, hop⟩ := vstep_instr hs
  obtain ⟨τ', t, c', he, hr', hc, ht⟩ := h op hop s s' (τ.moveBy 0 3) P c a hok hr.past_opcode hi hs
  obtain ⟨t', he', ht'⟩ := hr.exec_cycle hi
    (fun q hq hpc => absurd hpc (hok.unmarked hs q hq)) he
  exact ⟨τ', t', c', he', hr', hc, by omega⟩

/-- The requested statement, with the conclusion weakened to states satisfying
`RetOK` (see the header). -/
theorem cycleSpec_of (prog : List Instr) (h : ∀ op : Op, op ≠ .halt → StepSpec prog op) :
    CycleSpecR prog :=
  cycleSpecR_of prog fun op hop => (h op hop).toR

/-- On `halt` the cycle leaves exactly the output on tape 1. No invariant is
needed: `halt` is decoded correctly even where it is marked. -/
theorem haltSpec_of (prog : List Instr) (h : HaltStepSpec prog) : HaltSpec prog := by
  intro s τ P c hr hv
  obtain ⟨a, hi⟩ := hv
  obtain ⟨τ', t, he, hf, hb, ht⟩ := h s (τ.moveBy 0 3) P c a hr.past_opcode hi
  obtain ⟨t', he', ht'⟩ := hr.exec_cycle hi (fun _ _ _ => by simp [Op.index]) he
  exact ⟨τ', t', he', hf, hb, by omega⟩

/-! ## The per-opcode statements proved in `StepTape1` -/

theorem stepSpec_half (prog : List Instr) : StepSpec prog .half := by
  intro s s' τ P c a hr hi hs
  obtain ⟨τ', t, he, hr', ht⟩ := step_half hr hi hs
  refine ⟨τ', t, c, he, hr', ?_, ht⟩
  unfold vstep at hs; rw [hi] at hs; cases hs; rfl

theorem stepSpec_one (prog : List Instr) : StepSpec prog .one := by
  intro s s' τ P c a hr hi hs
  obtain ⟨τ', t, he, hr', ht⟩ := step_one hr hi hs
  refine ⟨τ', t, c, he, hr', ?_, ht⟩
  unfold vstep at hs; rw [hi] at hs; cases hs; rfl

theorem stepSpec_label (prog : List Instr) : StepSpec prog .label := by
  intro s s' τ P c a hr hi hs
  obtain ⟨τ', t, he, hr', ht⟩ := step_label hr hi hs
  refine ⟨τ', t, c, he, hr', ?_, ht⟩
  unfold vstep at hs; rw [hi] at hs; cases hs; rfl

theorem stepSpec_outsym (prog : List Instr) : StepSpec prog .outsym := by
  intro s s' τ P c a hr hi hs
  obtain ⟨τ', t, he, hr', ht⟩ := step_outsym hr hi hs
  refine ⟨τ', t, c, he, hr', ?_, ht⟩
  unfold vstep at hs; rw [hi] at hs; cases hs; rfl

theorem haltStepSpec (prog : List Instr) : HaltStepSpec prog :=
  fun _ _ _ _ _ hr hi => step_halt hr hi

/-! ## Why `CycleSpec` needs the invariant

The remaining results are not used above. They record, machine-checked, that
the hypothesis `RetOK` cannot simply be dropped. -/

/-- A marked instruction with a low opcode is decoded nine too high. -/
theorem RepAt.cycle_marked_low {prog : List Instr} {s : VState} {τ τ' : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a q : ℕ} {t : ℕ} (hr : RepAt prog s τ P c 0) (hi : prog[s.pc]? = some ⟨op, a⟩)
    (hq : s.ret = some q) (hpc : q - 1 = s.pc) (h9 : op.index < 9)
    (h : MExec (Mc.opCode (op.index + 9)) (τ.moveBy 0 3) τ' t) :
    ∃ t', MExec Mc.cycle τ τ' t' ∧ t' ≤ t + 8 := by
  refine Mc.exec_cycle rfl rfl rfl ?_
  rw [hr.decodeIdx_eq hi, if_pos ⟨⟨q, hq, hpc⟩, h9⟩]
  exact h

theorem AutoRun.det {k : ℕ} {δ : ℕ → Sym3 → Act × Option ℕ} {q : ℕ} {τ τ₁ τ₂ : Tapes}
    {t₁ t₂ : ℕ} (h₁ : AutoRun k δ q τ τ₁ t₁) (h₂ : AutoRun k δ q τ τ₂ t₂) :
    τ₁ = τ₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing τ₂ t₂ with
  | exit _ hn =>
    cases h₂ with
    | exit _ _ => exact ⟨rfl, rfl⟩
    | step _ hs _ => rw [hn] at hs; cases hs
  | step _ hs _ ih =>
    cases h₂ with
    | exit _ hn => rw [hn] at hs; cases hs
    | step _ hs' h' =>
      rw [hs] at hs'; cases hs'
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- Microcode execution is deterministic. -/
theorem MExec.det {s : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ} (h₁ : MExec s τ τ₁ t₁)
    (h₂ : MExec s τ τ₂ t₂) : τ₁ = τ₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing τ₂ t₂ with
  | act f τ => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ iha ihb =>
    cases h₂ with
    | seq ha hb =>
      obtain ⟨rfl, rfl⟩ := iha ha
      obtain ⟨rfl, rfl⟩ := ihb hb
      exact ⟨rfl, rfl⟩
  | ite_true hp _ ih =>
    cases h₂ with
    | ite_true _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | ite_false hp' _ => rw [hp] at hp'; cases hp'
  | ite_false hp _ ih =>
    cases h₂ with
    | ite_true hp' _ => rw [hp] at hp'; cases hp'
    | ite_false _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | while_done hp =>
    cases h₂ with
    | while_done _ => exact ⟨rfl, rfl⟩
    | while_step hp' _ _ => rw [hp] at hp'; cases hp'
  | while_step hp _ _ ih₁ ih₂ =>
    cases h₂ with
    | while_done hp' => rw [hp] at hp'; cases hp'
    | while_step _ hb hw =>
      obtain ⟨rfl, rfl⟩ := ih₁ hb
      obtain ⟨rfl, rfl⟩ := ih₂ hw
      exact ⟨rfl, rfl⟩
  | auto h => cases h₂ with | auto h' => exact h.det h'

theorem tapeOf_getElem (l : List Symbol) {i : ℕ} (hi : i < l.length) : tapeOf l i = l[i] := by
  rw [tapeOf_nat, List.getElem?_eq_getElem hi]; rfl

theorem tapeOf_of_length_le (l : List Symbol) {p : ℤ} (hp : (l.length : ℤ) ≤ p) :
    tapeOf l p = .blank := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  rw [tapeOf_nat, List.getElem?_eq_none (by omega)]; rfl

/-- Every register-machine state is represented by some tapes. -/
theorem exists_repAt (prog : List Instr) (s : VState) : ∃ τ, RepAt prog s τ 0 0 0 := by
  refine ⟨⟨fun k => if k = 0 then 7 * s.pc else if k = 1 then -2
      else 1 + ((logCells s.log).length : ℤ),
    fun k p => if k = 0 then tapeOf (textCells prog s.ret) p
      else if k = 1 then
        (if 0 ≤ p then tapeOf (s.out.map boolSym) p
          else if p ≤ -2 then tapeOf (canon s.acc) (-2 - p) else .blank)
      else
        (if 1 ≤ p then tapeOf (logCells s.log) (p - 1)
          else if p ≤ -2 then tapeOf (s.inp.map boolSym) (-2 - p) else .blank)⟩, ?_⟩
  constructor
  · intro i hi
    simpa using tapeOf_getElem _ hi
  · simp
  · intro i hi
    simpa using tapeOf_getElem _ hi
  · intro p hp
    have : (0 : ℤ) ≤ p := by omega
    simpa [this] using tapeOf_of_length_le (s.out.map boolSym) (by simpa using hp)
  · simp
  · intro i hi
    have h1 : ¬ (0 : ℤ) ≤ -2 - (i : ℤ) := by omega
    have h2 : (-2 : ℤ) - (i : ℤ) ≤ -2 := by omega
    have e : (-2 : ℤ) - (-2 - (i : ℤ)) = i := by ring
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, h1, h2, e]
    exact tapeOf_getElem _ hi
  · intro p hp
    have h1 : ¬ (0 : ℤ) ≤ p := by omega
    have h2 : p ≤ -2 := by omega
    simpa [h1, h2] using tapeOf_of_length_le (canon s.acc) (p := -2 - p) (by omega)
  · simp
  · simp
  · simp
  · intro p hp hp'
    omega
  · intro i hi
    have h1 : ¬ (1 : ℤ) ≤ -2 - ((0 : ℕ) : ℤ) - (i : ℤ) := by omega
    have h2 : (-2 : ℤ) - ((0 : ℕ) : ℤ) - (i : ℤ) ≤ -2 := by omega
    have e : (-2 : ℤ) - (-2 - ((0 : ℕ) : ℤ) - (i : ℤ)) = i := by push_cast; ring
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h1, h2, e]
    exact tapeOf_getElem _ hi
  · intro p hp
    have h1 : ¬ (1 : ℤ) ≤ p := by omega
    have h2 : p ≤ -2 := by omega
    simpa [h1, h2] using tapeOf_of_length_le (s.inp.map boolSym) (p := -2 - p)
      (by simp at hp ⊢; omega)
  · intro i hi
    simpa using tapeOf_getElem _ hi
  · intro p hp
    have h1 : (1 : ℤ) ≤ p := by omega
    simpa [h1] using tapeOf_of_length_le (logCells s.log) (p := p - 1) (by omega)
  · simp

/-- `CycleSpec` fails without `RetOK`: for the one-instruction program `half`,
in the state whose return address marks that instruction, the cycle decodes
`halt` (opcode `6 + 9`) and never moves tape 0 to the next instruction. -/
theorem not_cycleSpec : ¬ CycleSpec [⟨.half, 0⟩] := by
  intro h
  obtain ⟨τ, hr⟩ := exists_repAt [⟨.half, 0⟩] ⟨0, 0, [], [], [], some 1⟩
  obtain ⟨τ', t, c', he, hr', -, -⟩ := h _ ⟨1, 0 / 2, [], [], [], some 1⟩ τ 0 0 hr rfl
  obtain ⟨f', he15, -, -⟩ := hr.past_opcode.rep1.exec_halt
  obtain ⟨t', hc, -⟩ := hr.cycle_marked_low (op := .half) (a := 0) (q := 1) rfl rfl rfl
    (by simp [Op.index]) he15
  obtain ⟨rfl, -⟩ := he.det hc
  have h0 := hr'.head0
  have h0' := hr.head0
  simp at h0 h0'
  omega

/-- `StepSpec` for `ret` fails for the same reason: `ret` restores the marked
symbol as `one`, which is right only when the marked instruction has a high
opcode (as `call` does). Here the mark sits on a `load`. -/
theorem not_stepSpec_ret : ¬ StepSpec [⟨.load, 0⟩, ⟨.ret, 0⟩] .ret := by
  intro h
  obtain ⟨τ, hr⟩ := exists_repAt [⟨.load, 0⟩, ⟨.ret, 0⟩] ⟨1, 0, [], [], [], some 1⟩
  obtain ⟨τ', t, c', he, hr', -, -⟩ :=
    h _ ⟨1, 0, [], [], [], none⟩ _ 0 0 0 hr.past_opcode rfl rfl
  have hh : τ.heads 0 = 7 := by simpa using hr.head0
  have hb : τ.tapes 0 0 = .blank := by simpa [textCells] using hr.text 0 (by simp)
  have e1 := Mc.exec_seqN_mv_left 0 10 (τ.moveBy 0 3) (by norm_num)
  have e2 : MExec (.while (Mc.isnt 0 Mc.bl) (Mc.seqN 7 (Mc.mv 0 Mc.L)))
      ((τ.moveBy 0 3).moveBy 0 (-(10 : ℕ))) _ 1 :=
    Mc.exec_while_isnt_done (by simpa [hh] using hb)
  have e3 := Mc.exec_wr ((τ.moveBy 0 3).moveBy 0 (-(10 : ℕ))) 0 Mc.o
  have e4 := Mc.exec_seqN_mv_right 0 7 (((τ.moveBy 0 3).moveBy 0 (-(10 : ℕ))).write 0 Mc.o)
    (by norm_num)
  obtain ⟨rfl, -⟩ := he.det (e1.seq (e2.seq (e3.seq e4)))
  have h0 := hr'.text 0 (by simp)
  simp [hh, textCells, encodeInstr, Op.index] at h0

-- All depend only on `propext`, `Classical.choice`, `Quot.sound`:
-- #print axioms cycleSpecR_of
-- #print axioms cycleSpec_of
-- #print axioms haltSpec_of
-- #print axioms stepSpec_half
-- #print axioms stepSpec_one
-- #print axioms stepSpec_label
-- #print axioms stepSpec_outsym
-- #print axioms haltStepSpec
-- #print axioms RetOK.step
-- #print axioms RetOK.runs
-- #print axioms retOK_vinit
-- #print axioms not_cycleSpec
-- #print axioms not_stepSpec_ret

end HermiteSVP.Candidate
