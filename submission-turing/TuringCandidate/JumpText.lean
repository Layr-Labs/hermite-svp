import TuringCandidate.JumpTape
import TuringCandidate.OpSpecs

/-!
# Jump targets, the call invariant, and reading labels off the program text

* `fwdTarget_eq_some`, `bwdTarget_eq_some`: what a jump target is.
* `JRetOK`: the invariant on the return address that the jump opcodes need.
* `labelAt_iff`: a candidate on tape 0 passes the microcode's test exactly when
  the instruction there is the wanted `label`.
* `seg_mark`, `seg_unmark`: blanking and restoring the first symbol of a call.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Jump targets -/

theorem fwdTarget_eq_some {prog : List Instr} {pc l t : ℕ} (h : fwdTarget prog pc l = some t) :
    ∃ j, t = j + 1 ∧ pc < j ∧ j < prog.length ∧ prog[j]? = some ⟨.label, l⟩ ∧
      ∀ i, pc < i → i < j → prog[i]? ≠ some ⟨.label, l⟩ := by
  unfold fwdTarget at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [List.find?_range_eq_some] at hj
  obtain ⟨hp, hmem, hlt⟩ := hj
  simp only [decide_eq_true_eq] at hp
  refine ⟨j, rfl, hp.1, List.mem_range.1 hmem, hp.2, fun i hi1 hi2 hi => ?_⟩
  have := hlt i hi2
  simp [hi1, hi] at this

theorem find?_range_reverse {p : ℕ → Bool} :
    ∀ {n j : ℕ}, (List.range n).reverse.find? p = some j →
      j < n ∧ p j = true ∧ ∀ i, j < i → i < n → p i = false
  | 0, j, h => by simp at h
  | n + 1, j, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append] at h
    cases hp : p n with
    | true =>
      simp only [List.find?_cons, hp] at h
      obtain rfl := Option.some.inj h
      exact ⟨by omega, hp, fun i h1 h2 => by omega⟩
    | false =>
      simp only [List.find?_cons, hp] at h
      obtain ⟨h1, h2, h3⟩ := find?_range_reverse h
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      by_cases e : i = n
      · subst e; exact hp
      · exact h3 i hi1 (by omega)

theorem bwdTarget_eq_some {prog : List Instr} {pc l t : ℕ} (h : bwdTarget prog pc l = some t) :
    ∃ j, t = j + 1 ∧ j < pc ∧ prog[j]? = some ⟨.label, l⟩ ∧
      ∀ i, j < i → i < pc → prog[i]? ≠ some ⟨.label, l⟩ := by
  unfold bwdTarget at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := find?_range_reverse hj
  simp only [decide_eq_true_eq] at h2
  refine ⟨j, rfl, h1, h2, fun i hi1 hi2 hi => ?_⟩
  have := h3 i hi1 hi2
  simp [hi] at this

/-! ## The call invariant -/

/-- An active return address points just past a `call` instruction. The tape
representation alone does not record this, and the jump microcode relies on it:
the marked instruction is skipped by label searches and restored as a `call`. -/
def JRetOK (prog : List Instr) (s : VState) : Prop :=
  ∀ r, s.ret = some r → 1 ≤ r ∧ ∃ a, prog[r - 1]? = some ⟨.call, a⟩

theorem jretOK_vinit (prog : List Instr) (inp : List Bool) : JRetOK prog (vinit inp) := by
  intro r hr; simp [vinit] at hr

/-- What one instruction does to the return address. -/
theorem vstep_ret_jp {prog : List Instr} {s s' : VState} (h : vstep prog s = some s') :
    s'.ret = s.ret ∨ s'.ret = none ∨
      (s'.ret = some (s.pc + 1) ∧ ∃ a, prog[s.pc]? = some ⟨.call, a⟩) := by
  unfold vstep at h
  cases hi : prog[s.pc]? with
  | none => simp [hi] at h
  | some ins =>
    obtain ⟨op, a⟩ := ins
    rw [hi] at h
    cases op <;> simp only [] at h
    case jz =>
      split_ifs at h
      · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Or.inl rfl
      · obtain rfl := Option.some.inj h; exact Or.inl rfl
    case jneg =>
      split_ifs at h
      · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Or.inl rfl
      · obtain rfl := Option.some.inj h; exact Or.inl rfl
    case jmpf => obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Or.inl rfl
    case jmpb => obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Or.inl rfl
    case insym =>
      cases hinp : s.inp with
      | nil => rw [hinp] at h; simp at h
      | cons b rest => rw [hinp] at h; obtain rfl := Option.some.inj h; exact Or.inl rfl
    case halt => simp at h
    case call =>
      cases hret : s.ret with
      | some r => rw [hret] at h; simp at h
      | none =>
        rw [hret] at h
        obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact Or.inr (Or.inr ⟨rfl, a, rfl⟩)
    case ret =>
      cases hret : s.ret with
      | none => rw [hret] at h; simp at h
      | some r =>
        rw [hret] at h
        simp only [] at h
        split_ifs at h
        obtain rfl := Option.some.inj h; exact Or.inr (Or.inl rfl)
    all_goals (obtain rfl := Option.some.inj h; exact Or.inl rfl)

theorem JRetOK.vstep {prog : List Instr} {s s' : VState} (h : vstep prog s = some s')
    (hr : JRetOK prog s) : JRetOK prog s' := by
  intro r hr'
  rcases vstep_ret_jp h with e | e | ⟨e, a, ha⟩
  · exact hr r (e ▸ hr')
  · rw [e] at hr'; simp at hr'
  · rw [e] at hr'
    obtain rfl := Option.some.inj hr'
    exact ⟨by omega, a, by simpa using ha⟩

theorem JRetOK.vruns {prog : List Instr} : ∀ {t : ℕ} {s s' : VState}, VRuns prog t s s' →
    JRetOK prog s → JRetOK prog s'
  | 0, _, _, h, hr => by cases h; exact hr
  | _ + 1, _, _, ⟨_, hm, hrun⟩, hr => JRetOK.vruns hrun (hr.vstep hm)

/-- `StepSpec` for states satisfying the call invariant. -/
def StepSpecRet (prog : List Instr) (op : Op) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c a : ℕ), JRetOK prog s →
    RepAt prog s τ P c 3 → prog[s.pc]? = some ⟨op, a⟩ → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec (Mc.opCode op.index) τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c')

theorem StepSpec.toRet {prog : List Instr} {op : Op} (h : StepSpec prog op) :
    StepSpecRet prog op := fun s s' τ P c a _ => h s s' τ P c a

/-! ## Reading the text -/

theorem Seg.text_cell {prog : List Instr} {ret : Option ℕ} {f : ℤ → Symbol} {P : ℤ}
    (hseg : Seg f P (textCells prog ret)) {i j : ℕ} (hi : i < prog.length) (hj : j < 7) :
    f (P + 7 * i + j) = (textCells prog ret)[7 * i + j]'(by simp; omega) := by
  have := hseg (7 * i + j) (by simp; omega)
  rw [← this]; congr 1; push_cast; ring

/-- Symbols 1 to 6 of instruction `i`, whatever the call mark. -/
theorem text_tail {prog : List Instr} {ret : Option ℕ} {f : ℤ → Symbol} {P : ℤ}
    (hseg : Seg f P (textCells prog ret)) {i : ℕ} (hi : i < prog.length) :
    f (P + 7 * i + 1) = codeSym (prog[i].op.index % 9 / 3) ∧
    f (P + 7 * i + 2) = codeSym (prog[i].op.index % 3) ∧
    f (P + 7 * i + 3) = codeSym (prog[i].arg / 27 % 3) ∧
    f (P + 7 * i + 4) = codeSym (prog[i].arg / 9 % 3) ∧
    f (P + 7 * i + 5) = codeSym (prog[i].arg / 3 % 3) ∧
    f (P + 7 * i + 6) = codeSym (prog[i].arg % 3) := by
  have key : ∀ (j : ℕ) (hj0 : 0 < j) (hj : j < 7),
      f (P + 7 * i + j) = (encodeInstr prog[i])[j]'(by simpa using hj) := fun j hj0 hj => by
    rw [← textCells_getElem prog ret hi hj0 hj]; exact hseg.text_cell hi hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [encodeInstr] using key 1 (by omega) (by omega)
  · simpa [encodeInstr] using key 2 (by omega) (by omega)
  · simpa [encodeInstr] using key 3 (by omega) (by omega)
  · simpa [encodeInstr] using key 4 (by omega) (by omega)
  · simpa [encodeInstr] using key 5 (by omega) (by omega)
  · simpa [encodeInstr] using key 6 (by omega) (by omega)

/-- The first symbol of instruction `i`, unless it is the marked call. -/
theorem text_head {prog : List Instr} {ret : Option ℕ} {f : ℤ → Symbol} {P : ℤ}
    (hseg : Seg f P (textCells prog ret)) {i : ℕ} (hi : i < prog.length)
    (hr : ∀ q, ret = some q → q - 1 ≠ i) :
    f (P + 7 * i) = if prog[i].op.index < 9 then .zero else .one := by
  have := hseg (7 * i) (by simp; omega)
  rw [textCells_getElem_zero prog ret hi hr] at this
  rw [← (encodeInstr_opcode prog[i]).1, ← this]; congr 1

theorem text_head_ne_blank {prog : List Instr} {ret : Option ℕ} {f : ℤ → Symbol} {P : ℤ}
    (hseg : Seg f P (textCells prog ret)) {i : ℕ} (hi : i < prog.length)
    (hr : ∀ q, ret = some q → q - 1 ≠ i) : f (P + 7 * i) ≠ .blank := by
  rw [text_head hseg hi hr]; split_ifs <;> simp

/-- The first symbol of the marked call is blank. -/
theorem text_mark {prog : List Instr} {q : ℕ} {f : ℤ → Symbol} {P : ℤ}
    (hseg : Seg f P (textCells prog (some q))) (hq : q - 1 < prog.length) :
    f (P + 7 * ((q - 1 : ℕ) : ℤ)) = .blank := by
  have := hseg (7 * (q - 1)) (by simp; omega)
  rw [textCells_getElem_mark prog hq] at this
  rw [← this]; congr 1

/-- The microcode's candidate test succeeds exactly on the wanted label. -/
theorem labelAt_iff {prog : List Instr} {ret : Option ℕ} {f : ℤ → Symbol} {P : ℤ}
    (hseg : Seg f P (textCells prog ret)) (hargs : ArgsOK prog)
    (hret : ∀ r, ret = some r → ∃ a, prog[r - 1]? = some ⟨.call, a⟩)
    {i pc : ℕ} {op : Op} {a : ℕ} (hi : i < prog.length) (hpc : prog[pc]? = some ⟨op, a⟩) :
    Mc.LabelAt f (P + 7 * i) (P + 7 * pc + 3) ↔ prog[i]? = some ⟨.label, a⟩ := by
  obtain ⟨hpcl, hpce⟩ := List.getElem?_eq_some_iff.1 hpc
  obtain ⟨-, -, p3, p4, p5, p6⟩ := text_tail hseg hpcl
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := text_tail hseg hi
  simp only [hpce] at p3 p4 p5 p6
  have ha : a < 81 := hargs ⟨op, a⟩ (hpce ▸ List.getElem_mem hpcl)
  have hai : prog[i].arg < 81 := hargs _ (List.getElem_mem hi)
  rw [List.getElem?_eq_getElem hi]
  unfold Mc.LabelAt
  rw [show P + 7 * (pc : ℤ) + 3 + 1 = P + 7 * pc + 4 by ring,
    show P + 7 * (pc : ℤ) + 3 + 2 = P + 7 * pc + 5 by ring,
    show P + 7 * (pc : ℤ) + 3 + 3 = P + 7 * pc + 6 by ring, i1, i2, i3, i4, i5, i6, p3, p4, p5, p6]
  by_cases hm : ∃ r, ret = some r ∧ r - 1 = i
  · obtain ⟨r, hr, rfl⟩ := hm
    subst hr
    obtain ⟨a', ha'⟩ := hret r rfl
    rw [List.getElem?_eq_getElem hi] at ha'
    rw [text_mark hseg hi, Option.some.inj ha']
    simp
  · rw [text_head hseg hi fun q hq e => hm ⟨q, hq, e⟩]
    generalize prog[i] = x at *
    obtain ⟨opx, ax⟩ := x
    simp only at hai
    cases opx
    case label =>
      constructor
      · rintro ⟨-, -, -, e3, e4, e5, e6⟩
        simp only at e3 e4 e5 e6
        have d3 := codeSym_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e3
        have d4 := codeSym_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e4
        have d5 := codeSym_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e5
        have d6 := codeSym_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e6
        have : ax = a := by omega
        rw [this]
      · intro e
        obtain rfl : ax = a := by simpa using e
        simp [Op.index, codeSym]
    all_goals simp [Op.index, codeSym]

/-! ## Marking and restoring a call -/

/-- Blanking the first symbol of instruction `r - 1` gives the text of a call
returning to `r`. -/
theorem seg_mark {prog : List Instr} {f : ℤ → Symbol} {P : ℤ} (hseg : Seg f P (encodeText prog))
    (r : ℕ) :
    Seg (Function.update f (P + 7 * ((r - 1 : ℕ) : ℤ)) .blank) P (textCells prog (some r)) := by
  intro k hk
  simp only [textCells]
  rw [List.getElem_set]
  by_cases e : 7 * (r - 1) = k
  · subst e; rw [if_pos rfl]; push_cast; simp
  · rw [if_neg e, Function.update_of_ne (by omega)]
    exact hseg k (by simpa using hk)

/-- Writing `one` back over the mark restores the plain text. -/
theorem seg_unmark {prog : List Instr} {f : ℤ → Symbol} {P : ℤ} {r a : ℕ}
    (hseg : Seg f P (textCells prog (some r))) (hcall : prog[r - 1]? = some ⟨.call, a⟩) :
    Seg (Function.update f (P + 7 * ((r - 1 : ℕ) : ℤ)) .one) P (encodeText prog) := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hcall
  intro k hk
  by_cases e : 7 * (r - 1) = k
  · subst e
    have h0 := encodeText_getElem prog hl (j := 0) (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, he]
    push_cast; simp [encodeInstr, Op.index]
  · rw [Function.update_of_ne (by omega)]
    have := hseg k (by simpa using hk)
    rw [this]
    simp only [textCells]
    rw [List.getElem_set_ne e]

end HermiteSVP.Candidate
