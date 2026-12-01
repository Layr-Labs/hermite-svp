import TuringCandidate.Micro

/-!
# Correctness of the microcode compiler

`tableProgram s` is a valid machine program, and it simulates the big-step
semantics `MExec` step for step.  The reusable form is `contains_runs`: any
program that contains the compiled states of `s` at `base` with continuation
`cont` runs `s` from control state `base` and ends in `cont`.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Packing and unpacking one rule -/

theorem symCode_lt (s : Symbol) : symCode s < 3 := by cases s <;> simp [symCode]

theorem moveCode_lt (m : Move) : moveCode m < 3 := by cases m <;> simp [moveCode]

@[simp] theorem codeSym_symCode (s : Symbol) : codeSym (symCode s) = s := by cases s <;> rfl

@[simp] theorem codeMove_moveCode (m : Move) : codeMove (moveCode m) = m := by cases m <;> rfl

theorem symbol_index_eq (s : Symbol) : s.index = symCode s := by cases s <;> rfl

/-- The mixed-radix digits of a packed rule. -/
theorem pack_arith (n a b c d e f : ℕ) (hn : n < 4097) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hd : d < 3) (he : e < 3) (hf : f < 3) :
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) % 4097 = n ∧
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) / 4097 % 3 = a ∧
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) / 4097 / 3 % 3 = b ∧
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) / 4097 / 9 % 3 = c ∧
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) / 110619 % 3 = d ∧
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) / 110619 / 3 % 3 = e ∧
    (n + 4097 * ((a + 3 * b + 9 * c) + 27 * (d + 3 * e + 9 * f))) / 110619 / 9 % 3 = f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The packed successor field. -/
def nextCode : Option ℕ → ℕ
  | none => 0
  | some q => q + 1

theorem packRule_eq (r : Act × Option ℕ) :
    packRule r = nextCode r.2 +
      4097 * ((symCode r.1.w0 + 3 * symCode r.1.w1 + 9 * symCode r.1.w2) +
        27 * (moveCode r.1.m0 + 3 * moveCode r.1.m1 + 9 * moveCode r.1.m2)) := by
  obtain ⟨a, nx⟩ := r
  cases nx <;> rfl

theorem nextCode_lt {nx : Option ℕ} (h : ∀ q, nx = some q → q < 4096) : nextCode nx < 4097 := by
  cases nx with
  | none => simp [nextCode]
  | some q => have := h q rfl; simp only [nextCode]; omega

theorem unpackRule_write (r : Act × Option ℕ) (hr : ∀ q, r.2 = some q → q < 4096) :
    (unpackRule (packRule r)).write = r.1.write := by
  have h := pack_arith (nextCode r.2) _ _ _ _ _ _ (nextCode_lt hr) (symCode_lt r.1.w0)
    (symCode_lt r.1.w1) (symCode_lt r.1.w2) (moveCode_lt r.1.m0) (moveCode_lt r.1.m1)
    (moveCode_lt r.1.m2)
  rw [← packRule_eq] at h
  obtain ⟨-, h0, h1, h2, -, -, -⟩ := h
  funext k
  fin_cases k
  · show codeSym (packRule r / 4097 / 3 ^ 0 % 3) = r.1.w0
    rw [pow_zero, Nat.div_one, h0, codeSym_symCode]
  · show codeSym (packRule r / 4097 / 3 ^ 1 % 3) = r.1.w1
    rw [pow_one, h1, codeSym_symCode]
  · show codeSym (packRule r / 4097 / 3 ^ 2 % 3) = r.1.w2
    rw [show (3 : ℕ) ^ 2 = 9 from rfl, h2, codeSym_symCode]

theorem unpackRule_move (r : Act × Option ℕ) (hr : ∀ q, r.2 = some q → q < 4096) :
    (unpackRule (packRule r)).move = r.1.move := by
  have h := pack_arith (nextCode r.2) _ _ _ _ _ _ (nextCode_lt hr) (symCode_lt r.1.w0)
    (symCode_lt r.1.w1) (symCode_lt r.1.w2) (moveCode_lt r.1.m0) (moveCode_lt r.1.m1)
    (moveCode_lt r.1.m2)
  rw [← packRule_eq] at h
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := h
  funext k
  fin_cases k
  · show codeMove (packRule r / (4097 * 27) / 3 ^ 0 % 3) = r.1.m0
    rw [pow_zero, Nat.div_one, show (4097 : ℕ) * 27 = 110619 from rfl, h0, codeMove_moveCode]
  · show codeMove (packRule r / (4097 * 27) / 3 ^ 1 % 3) = r.1.m1
    rw [pow_one, show (4097 : ℕ) * 27 = 110619 from rfl, h1, codeMove_moveCode]
  · show codeMove (packRule r / (4097 * 27) / 3 ^ 2 % 3) = r.1.m2
    rw [show (3 : ℕ) ^ 2 = 9 from rfl, show (4097 : ℕ) * 27 = 110619 from rfl, h2,
      codeMove_moveCode]

theorem unpackRule_next (r : Act × Option ℕ) (hr : ∀ q, r.2 = some q → q < 4096) :
    (unpackRule (packRule r)).next = r.2 := by
  have h := pack_arith (nextCode r.2) _ _ _ _ _ _ (nextCode_lt hr) (symCode_lt r.1.w0)
    (symCode_lt r.1.w1) (symCode_lt r.1.w2) (moveCode_lt r.1.m0) (moveCode_lt r.1.m1)
    (moveCode_lt r.1.m2)
  rw [← packRule_eq] at h
  obtain ⟨h0, -⟩ := h
  show (if packRule r % 4097 = 0 then none else some (packRule r % 4097 - 1)) = r.2
  rw [h0]
  obtain ⟨a, nx⟩ := r
  cases nx <;> simp [nextCode]

/-- Successors `≥ 4096` are not representable, but decoding still never produces a
successor other than the packed one. -/
theorem unpackRule_next_some (r : Act × Option ℕ) (hr : ∀ q, r.2 = some q → q < 4096) {q : ℕ}
    (h : (unpackRule (packRule r)).next = some q) : r.2 = some q := by
  rw [unpackRule_next r hr] at h; exact h

/-! ## One machine step -/

/-- The control state selected by a continuation. -/
def ctl : Option ℕ → Control
  | some q => .running q
  | none => .halted

@[simp] theorem ctl_some (q : ℕ) : ctl (some q) = .running q := rfl
@[simp] theorem ctl_none : ctl none = .halted := rfl

theorem scannedIndex_config (τ : Tapes) (c : Control) :
    scannedIndex (τ.config c) =
      9 * symCode τ.scan.a + 3 * symCode τ.scan.b + symCode τ.scan.c := by
  simp only [scannedIndex, Tapes.config, Tapes.scan, symbol_index_eq]

theorem tripleOf_code (a b c : Symbol) :
    tripleOf (9 * symCode a + 3 * symCode b + symCode c) = ⟨a, b, c⟩ := by
  cases a <;> cases b <;> cases c <;> rfl

theorem scannedIndex_lt (τ : Tapes) (c : Control) : scannedIndex (τ.config c) < 27 := by
  rw [scannedIndex_config]
  have := symCode_lt τ.scan.a
  have := symCode_lt τ.scan.b
  have := symCode_lt τ.scan.c
  omega

theorem tripleOf_scannedIndex (τ : Tapes) (c : Control) :
    tripleOf (scannedIndex (τ.config c)) = τ.scan := by
  rw [scannedIndex_config, tripleOf_code]

/-- A `noop` test state leaves the tapes and heads unchanged. -/
theorem Tapes.apply_noop (τ : Tapes) : τ.apply (Act.noop τ.scan) = τ := by
  obtain ⟨heads, tapes⟩ := τ
  simp only [Tapes.apply, Act.noop, Tapes.scan, Tapes.mk.injEq]
  constructor
  · funext k
    fin_cases k <;> simp [Act.move, Move.offset]
  · funext k pos
    fin_cases k <;> simp only [Act.write] <;> split_ifs with h <;> simp [h]

/-- One step of a program holding the packed state `g` at control state `q`. -/
theorem step_config {prog : Program} {τ : Tapes} {q : ℕ} {g : Sym3 → Act × Option ℕ}
    (hg : ∀ j < 27, prog[27 * q + j]? = some (unpackRule (packRule (g (tripleOf j)))))
    (hn : ∀ q', (g τ.scan).2 = some q' → q' < 4096) :
    step prog (τ.config (.running q)) = (τ.apply (g τ.scan).1).config (ctl (g τ.scan).2) := by
  have h1 := hg _ (scannedIndex_lt τ (.running q))
  rw [tripleOf_scannedIndex] at h1
  have hstep : step prog (τ.config (.running q)) =
      { control := match (unpackRule (packRule (g τ.scan))).next with
          | none => .halted
          | some next => .running next
        heads := fun k => τ.heads k + ((unpackRule (packRule (g τ.scan))).move k).offset
        tapes := fun k position =>
          if position = τ.heads k then (unpackRule (packRule (g τ.scan))).write k
          else τ.tapes k position } := by
    show (match prog[27 * q + scannedIndex (τ.config (.running q))]? with
      | none => { τ.config (.running q) with control := .faulted }
      | some rule => _) = _
    rw [h1]
    rfl
  rw [hstep, unpackRule_next _ hn, unpackRule_move _ hn, unpackRule_write _ hn]
  simp only [Tapes.apply, Tapes.config, Configuration.mk.injEq, and_true]
  cases (g τ.scan).2 <;> rfl

/-! ## Runs -/

theorem run_succ (p : Program) (t : ℕ) (c : Configuration) :
    run p (t + 1) c = run p t (step p c) := rfl

theorem run_add (p : Program) (a b : ℕ) (c : Configuration) :
    run p (a + b) c = run p b (run p a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => rw [Nat.add_right_comm, run_succ, ih, run_succ]

theorem run_one (p : Program) (c : Configuration) : run p 1 c = step p c := rfl

/-! ## Layout facts -/

theorem compileM_length (s : MStmt) (base : ℕ) (cont : Option ℕ) :
    (compileM s base cont).length = s.size := by
  induction s generalizing base cont with
  | act f => rfl
  | seq a b iha ihb => simp [compileM, MStmt.size, iha, ihb]
  | ite p a b iha ihb => simp [compileM, MStmt.size, iha, ihb]; omega
  | «while» p b ih => simp [compileM, MStmt.size, ih]; omega
  | auto k δ => simp [compileM, MStmt.size]

theorem MStmt.Closed.size_pos {s : MStmt} (hc : s.Closed) : 0 < s.size := by
  induction s with
  | act f => simp [MStmt.size]
  | seq a b iha _ => have := iha hc.1; simp only [MStmt.size]; omega
  | ite p a b _ _ => simp only [MStmt.size]; omega
  | «while» p b _ => simp only [MStmt.size]; omega
  | auto k δ => exact hc.1

/-! ## Containment -/

/-- The single state of `act f`. -/
def actState (f : Sym3 → Act) (cont : Option ℕ) : Sym3 → Act × Option ℕ :=
  fun tr => (f tr, cont)

/-- The test state of `ite p a b` placed at `base`, where `asize = a.size`. -/
def iteTest (p : Sym3 → Bool) (base asize : ℕ) : Sym3 → Act × Option ℕ :=
  fun tr => (Act.noop tr, some (if p tr then base + 1 else base + 1 + asize))

/-- The test state of `while p body` placed at `base`. -/
def whileTest (p : Sym3 → Bool) (base : ℕ) (cont : Option ℕ) : Sym3 → Act × Option ℕ :=
  fun tr => (Act.noop tr, if p tr then some (base + 1) else cont)

/-- State `q` of `auto k δ` placed at `base`. -/
def autoState (δ : ℕ → Sym3 → Act × Option ℕ) (base : ℕ) (cont : Option ℕ) (q : ℕ) :
    Sym3 → Act × Option ℕ :=
  fun tr => ((δ q tr).1, match (δ q tr).2 with | none => cont | some q' => some (base + q'))

/-- `prog` holds the compiled states of `s` at control states `base, …, base + s.size - 1`,
with continuation `cont`. -/
def Contains (prog : Program) (s : MStmt) (base : ℕ) (cont : Option ℕ) : Prop :=
  ∀ i g, (compileM s base cont)[i]? = some g →
    ∀ j < 27, prog[27 * (base + i) + j]? = some (unpackRule (packRule (g (tripleOf j))))

/-- The indexed form of `Contains` from the specification. -/
theorem contains_iff {prog : Program} {s : MStmt} {base : ℕ} {cont : Option ℕ} :
    Contains prog s base cont ↔
      ∀ (i : ℕ) (hi : i < s.size), ∀ j < 27, prog[27 * (base + i) + j]? =
        some (unpackRule (packRule
          (((compileM s base cont)[i]'(by rw [compileM_length]; exact hi)) (tripleOf j)))) := by
  constructor
  · intro h i hi j hj
    exact h i _ (List.getElem?_eq_getElem (by rw [compileM_length]; exact hi)) j hj
  · intro h i g hg j hj
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
    exact h i (by rw [compileM_length] at hi; exact hi) j hj

theorem Contains.seq_left {prog : Program} {a b : MStmt} {base : ℕ} {cont : Option ℕ}
    (h : Contains prog (.seq a b) base cont) : Contains prog a base (some (base + a.size)) := by
  intro i g hg j hj
  refine h i g ?_ j hj
  have hi : i < (compileM a base (some (base + a.size))).length :=
    (List.getElem?_eq_some_iff.mp hg).1
  simp only [compileM]
  rw [List.getElem?_append_left hi]
  exact hg

theorem Contains.seq_right {prog : Program} {a b : MStmt} {base : ℕ} {cont : Option ℕ}
    (h : Contains prog (.seq a b) base cont) : Contains prog b (base + a.size) cont := by
  intro i g hg j hj
  have := h (a.size + i) g (by
    simp only [compileM]
    rw [List.getElem?_append_right (by rw [compileM_length]; omega), compileM_length,
      Nat.add_sub_cancel_left]
    exact hg) j hj
  rw [← this]
  congr 2
  omega

theorem Contains.ite_test {prog : Program} {p : Sym3 → Bool} {a b : MStmt} {base : ℕ}
    {cont : Option ℕ} (h : Contains prog (.ite p a b) base cont) :
    ∀ j < 27, prog[27 * base + j]? =
      some (unpackRule (packRule (iteTest p base a.size (tripleOf j)))) := by
  intro j hj
  have := h 0 (iteTest p base a.size) rfl j hj
  rwa [Nat.add_zero] at this

theorem Contains.ite_left {prog : Program} {p : Sym3 → Bool} {a b : MStmt} {base : ℕ}
    {cont : Option ℕ} (h : Contains prog (.ite p a b) base cont) :
    Contains prog a (base + 1) cont := by
  intro i g hg j hj
  have hi : i < (compileM a (base + 1) cont).length := (List.getElem?_eq_some_iff.mp hg).1
  have := h (1 + i) g (by
    simp only [compileM]
    rw [Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_append_left hi]
    exact hg) j hj
  rw [← this]
  congr 2
  omega

theorem Contains.ite_right {prog : Program} {p : Sym3 → Bool} {a b : MStmt} {base : ℕ}
    {cont : Option ℕ} (h : Contains prog (.ite p a b) base cont) :
    Contains prog b (base + 1 + a.size) cont := by
  intro i g hg j hj
  have := h (1 + a.size + i) g (by
    simp only [compileM]
    rw [show 1 + a.size + i = (a.size + i) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [compileM_length]; omega), compileM_length,
      Nat.add_sub_cancel_left]
    exact hg) j hj
  rw [← this]
  congr 2
  omega

theorem Contains.while_test {prog : Program} {p : Sym3 → Bool} {body : MStmt} {base : ℕ}
    {cont : Option ℕ} (h : Contains prog (.while p body) base cont) :
    ∀ j < 27, prog[27 * base + j]? =
      some (unpackRule (packRule (whileTest p base cont (tripleOf j)))) := by
  intro j hj
  have := h 0 (whileTest p base cont) rfl j hj
  rwa [Nat.add_zero] at this

theorem Contains.while_body {prog : Program} {p : Sym3 → Bool} {body : MStmt} {base : ℕ}
    {cont : Option ℕ} (h : Contains prog (.while p body) base cont) :
    Contains prog body (base + 1) (some base) := by
  intro i g hg j hj
  have := h (1 + i) g (by
    simp only [compileM]
    rw [Nat.add_comm 1 i, List.getElem?_cons_succ]
    exact hg) j hj
  rw [← this]
  congr 2
  omega

theorem Contains.act_state {prog : Program} {f : Sym3 → Act} {base : ℕ} {cont : Option ℕ}
    (h : Contains prog (.act f) base cont) :
    ∀ j < 27, prog[27 * base + j]? =
      some (unpackRule (packRule (actState f cont (tripleOf j)))) := by
  intro j hj
  have := h 0 (actState f cont) rfl j hj
  rwa [Nat.add_zero] at this

theorem Contains.auto_state {prog : Program} {k : ℕ} {δ : ℕ → Sym3 → Act × Option ℕ} {base : ℕ}
    {cont : Option ℕ} (h : Contains prog (.auto k δ) base cont) {q : ℕ} (hq : q < k) :
    ∀ j < 27, prog[27 * (base + q) + j]? =
      some (unpackRule (packRule (autoState δ base cont q (tripleOf j)))) := by
  intro j hj
  exact h q (autoState δ base cont q) (by simp only [compileM, List.getElem?_map, List.getElem?_range hq, Option.map_some]; rfl) j hj

/-- Containment only depends on the rows of `s`: a larger program still contains `s`. -/
theorem Contains.mono {prog prog' : Program} {s : MStmt} {base : ℕ} {cont : Option ℕ}
    (h : Contains prog s base cont)
    (hp : ∀ i < s.size, ∀ j < 27, prog'[27 * (base + i) + j]? = prog[27 * (base + i) + j]?) :
    Contains prog' s base cont := by
  intro i g hg j hj
  have hi : i < s.size := by
    have := (List.getElem?_eq_some_iff.mp hg).1
    rwa [compileM_length] at this
  rw [hp i hi j hj]
  exact h i g hg j hj

/-! ## Simulation -/

theorem autoRun_runs {prog : Program} {k : ℕ} {δ : ℕ → Sym3 → Act × Option ℕ} {base : ℕ}
    {cont : Option ℕ} (hprog : Contains prog (.auto k δ) base cont)
    (hcl : ∀ q < k, ∀ tr q', (δ q tr).2 = some q' → q' < k)
    (hsz : base + k ≤ 4096) (hcont : ∀ q, cont = some q → q < 4096)
    {q : ℕ} {τ τ' : Tapes} {t : ℕ} (h : AutoRun k δ q τ τ' t) :
    run prog t (τ.config (.running (base + q))) = τ'.config (ctl cont) := by
  induction h with
  | @exit q τ hq hnone =>
    rw [run_one, step_config (hprog.auto_state hq)]
    · simp only [autoState, hnone]
    · intro q' hq'
      simp only [autoState, hnone] at hq'
      exact hcont q' hq'
  | @step q q' τ τ' t hq hsome _ ih =>
    rw [run_succ, step_config (hprog.auto_state hq)]
    · simp only [autoState, hsome, ctl_some]
      exact ih
    · intro q'' hq''
      simp only [autoState, hsome, Option.some.injEq] at hq''
      have := hcl q hq _ _ hsome
      omega

/-- **Simulation.** A program containing the compiled states of `s` at `base` runs `s`
from control state `base` and then continues at `cont`. -/
theorem contains_runs {prog : Program} {s : MStmt} {τ τ' : Tapes} {t : ℕ} (h : MExec s τ τ' t)
    {base : ℕ} {cont : Option ℕ} (hc : s.Closed) (hprog : Contains prog s base cont)
    (hsz : base + s.size ≤ 4096) (hcont : ∀ q, cont = some q → q < 4096) :
    run prog t (τ.config (.running base)) = τ'.config (ctl cont) := by
  induction h generalizing base cont with
  | act f τ =>
    rw [run_one, step_config hprog.act_state]
    · rfl
    · exact hcont
  | @seq a b τ τ₁ τ₂ t₁ t₂ _ _ iha ihb =>
    have hbpos := hc.2.size_pos
    simp only [MStmt.size] at hsz
    rw [run_add, iha hc.1 hprog.seq_left (by omega) (by intro q hq; cases hq; omega), ctl_some,
      ihb hc.2 hprog.seq_right (by omega) hcont]
  | @ite_true p a b τ τ' t hp _ ih =>
    have hbpos := hc.2.size_pos
    simp only [MStmt.size] at hsz
    rw [run_succ, step_config hprog.ite_test]
    · simp only [iteTest, hp, if_true, ctl_some, Tapes.apply_noop]
      exact ih hc.1 hprog.ite_left (by omega) hcont
    · intro q' hq'
      simp only [iteTest, hp, if_true, Option.some.injEq] at hq'
      omega
  | @ite_false p a b τ τ' t hp _ ih =>
    have hbpos := hc.2.size_pos
    simp only [MStmt.size] at hsz
    rw [run_succ, step_config hprog.ite_test]
    · simp only [iteTest, hp, Bool.false_eq_true, if_false, ctl_some, Tapes.apply_noop]
      exact ih hc.2 hprog.ite_right (by omega) hcont
    · intro q' hq'
      simp only [iteTest, hp, Bool.false_eq_true, if_false, Option.some.injEq] at hq'
      omega
  | @while_done p body τ hp =>
    rw [run_one, step_config hprog.while_test]
    · simp only [whileTest, hp, Bool.false_eq_true, if_false, Tapes.apply_noop]
    · intro q' hq'
      simp only [whileTest, hp, Bool.false_eq_true, if_false] at hq'
      exact hcont q' hq'
  | @while_step p body τ τ₁ τ₂ t₁ t₂ hp _ _ ihb ihw =>
    have hbpos := MStmt.Closed.size_pos (s := body) hc
    simp only [MStmt.size] at hsz
    rw [run_succ, step_config hprog.while_test]
    · simp only [whileTest, hp, if_true, ctl_some, Tapes.apply_noop]
      rw [run_add, ihb hc hprog.while_body (by omega) (by intro q hq; cases hq; omega), ctl_some]
      exact ihw hc hprog (by simp only [MStmt.size]; omega) hcont
    · intro q' hq'
      simp only [whileTest, hp, if_true, Option.some.injEq] at hq'
      omega
  | @auto k δ τ τ' t hrun =>
    have := autoRun_runs hprog hc.2 hsz hcont hrun
    simpa using this

/-! ## The table program -/

theorem packState_length (g : Sym3 → Act × Option ℕ) : (packState g).length = 27 := by
  simp [packState]

theorem packState_getElem? (g : Sym3 → Act × Option ℕ) {j : ℕ} (hj : j < 27) :
    (packState g)[j]? = some (packRule (g (tripleOf j))) := by
  simp [packState, hj]

theorem flatMap_packState_length (l : List (Sym3 → Act × Option ℕ)) :
    (l.flatMap packState).length = 27 * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, List.length_append, ih, packState_length, List.length_cons]
    omega

theorem flatMap_packState_getElem? (l : List (Sym3 → Act × Option ℕ)) {i : ℕ}
    {g : Sym3 → Act × Option ℕ} (hg : l[i]? = some g) {j : ℕ} (hj : j < 27) :
    (l.flatMap packState)[27 * i + j]? = some (packRule (g (tripleOf j))) := by
  induction l generalizing i with
  | nil => simp at hg
  | cons g0 l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      rw [List.getElem?_append_left (by rw [packState_length]; omega)]
      simpa using packState_getElem? g0 hj
    | succ i =>
      rw [List.getElem?_cons_succ] at hg
      rw [List.getElem?_append_right (by rw [packState_length]; omega), packState_length,
        show 27 * (i + 1) + j - 27 = 27 * i + j by omega]
      exact ih hg

theorem tableProgram_length (s : MStmt) : (tableProgram s).length = 27 * s.size := by
  simp only [tableProgram, packedTable, List.length_map, flatMap_packState_length,
    compileM_length]

/-- The table program of `s` contains `s` at state `0`, halting at the end. -/
theorem tableProgram_contains (s : MStmt) : Contains (tableProgram s) s 0 none := by
  intro i g hg j hj
  simp only [tableProgram, packedTable, List.getElem?_map, Nat.zero_add]
  rw [flatMap_packState_getElem? _ hg hj]
  rfl

/-- Every successor of a compiled state lies inside the block of `s`, or is the
continuation. -/
theorem compileM_next {s : MStmt} (hc : s.Closed) {base : ℕ} {cont : Option ℕ}
    {g : Sym3 → Act × Option ℕ} (hg : g ∈ compileM s base cont) {tr : Sym3} {q : ℕ}
    (hq : (g tr).2 = some q) : (base ≤ q ∧ q < base + s.size) ∨ cont = some q := by
  induction s generalizing base cont with
  | act f =>
    simp only [compileM, List.mem_singleton] at hg
    subst hg
    exact Or.inr hq
  | seq a b iha ihb =>
    have hapos := hc.1.size_pos
    have hbpos := hc.2.size_pos
    simp only [compileM, List.mem_append] at hg
    simp only [MStmt.size]
    rcases hg with hg | hg
    · rcases iha hc.1 hg with h | h
      · left; omega
      · left; simp only [Option.some.injEq] at h; omega
    · rcases ihb hc.2 hg with h | h
      · left; omega
      · exact Or.inr h
  | ite p a b iha ihb =>
    have hapos := hc.1.size_pos
    have hbpos := hc.2.size_pos
    simp only [compileM, List.mem_cons, List.mem_append] at hg
    simp only [MStmt.size]
    rcases hg with hg | hg | hg
    · subst hg
      simp only [Option.some.injEq] at hq
      left
      split_ifs at hq <;> omega
    · rcases iha hc.1 hg with h | h
      · left; omega
      · exact Or.inr h
    · rcases ihb hc.2 hg with h | h
      · left; omega
      · exact Or.inr h
  | «while» p b ih =>
    have hbpos := MStmt.Closed.size_pos (s := b) hc
    simp only [compileM, List.mem_cons] at hg
    simp only [MStmt.size]
    rcases hg with hg | hg
    · subst hg
      simp only at hq
      split_ifs at hq
      · simp only [Option.some.injEq] at hq
        left; omega
      · exact Or.inr hq
    · rcases ih hc hg with h | h
      · left; omega
      · left; simp only [Option.some.injEq] at h; omega
  | auto k δ =>
    simp only [compileM, List.mem_map, List.mem_range] at hg
    obtain ⟨q0, hq0, rfl⟩ := hg
    simp only [MStmt.size]
    simp only at hq
    cases hδ : (δ q0 tr).2 with
    | none => rw [hδ] at hq; exact Or.inr hq
    | some q' =>
      rw [hδ] at hq
      simp only [Option.some.injEq] at hq
      have := hc.2 q0 hq0 tr q' hδ
      left; omega

theorem tableProgram_valid (s : MStmt) (hc : s.Closed) (h0 : 0 < s.size)
    (hsz : s.size ≤ maxStates) : (tableProgram s).Valid := by
  have hsz' : s.size ≤ 4096 := hsz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tableProgram_length]; omega
  · rw [tableProgram_length]; omega
  · rw [tableProgram_length]; exact Nat.mul_le_mul_left 27 hsz
  · intro rule hrule q hq
    rw [tableProgram_length, Nat.mul_div_cancel_left _ (by norm_num : 0 < 27)]
    simp only [tableProgram, packedTable, List.mem_map, List.mem_flatMap, packState,
      List.mem_range] at hrule
    obtain ⟨_, ⟨g, hg, j, -, rfl⟩, rfl⟩ := hrule
    have hin : ∀ q', (g (tripleOf j)).2 = some q' → q' < s.size := by
      intro q' hq'
      rcases compileM_next hc hg hq' with h | h
      · omega
      · exact absurd h (by simp)
    have := unpackRule_next_some _ (fun q' hq' => lt_of_lt_of_le (hin q' hq') hsz') hq
    exact hin q this

theorem tableProgram_runs (s : MStmt) (hc : s.Closed) (hsz : s.size ≤ maxStates)
    {τ τ' : Tapes} {t : ℕ} (h : MExec s τ τ' t) :
    run (tableProgram s) t (τ.config (.running 0)) = τ'.config .halted := by
  have hsz' : s.size ≤ 4096 := hsz
  have := contains_runs h hc (tableProgram_contains s) (by omega) (by simp)
  simpa using this

-- #print axioms tableProgram_runs
-- #print axioms tableProgram_valid
-- #print axioms contains_runs

end HermiteSVP.Candidate
