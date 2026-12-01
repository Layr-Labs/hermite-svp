import TuringCandidate.Sem

/-!
# Correctness of the compiler from the structured language to the register machine

`compileProgram_runs`: if `Exec procs main s s' t` and the program is well formed, the
compiled program started at `pc = 0` in a state agreeing with `s` executes exactly `t`
instructions and arrives at the `halt` instruction in a state agreeing with `s'`.
-/

namespace HermiteSVP.Candidate

/-! ## Runs -/

theorem VRuns.refl (prog : List Instr) (s : VState) : VRuns prog 0 s s := rfl

theorem VRuns.step {prog : List Instr} {t : ℕ} {s m s' : VState}
    (h : vstep prog s = some m) (h' : VRuns prog t m s') : VRuns prog (t + 1) s s' :=
  ⟨m, h, h'⟩

theorem VRuns.cast {prog : List Instr} {a b : ℕ} {x y : VState}
    (h : VRuns prog a x y) (e : a = b) : VRuns prog b x y := e ▸ h

/-- Composition of runs. -/
theorem VRuns.trans {prog : List Instr} : ∀ {a b : ℕ} {x y z : VState},
    VRuns prog a x y → VRuns prog b y z → VRuns prog (a + b) x z
  | 0, b, x, y, z, h1, h2 => by
    have hxy : x = y := h1
    subst hxy
    exact h2.cast (by omega)
  | a + 1, b, x, y, z, h1, h2 => by
    obtain ⟨m, hm, h1'⟩ := h1
    exact (VRuns.step hm (VRuns.trans h1' h2)).cast (by omega)

/-! ## Jump targets -/

/-- The forward target is just after the least matching label beyond `pc`. -/
theorem fwdTarget_eq {prog : List Instr} {pc l tgt : ℕ} (k : ℕ) (htgt : tgt = k + 1) (hk : pc < k)
    (hlab : prog[k]? = some ⟨.label, l⟩)
    (hno : ∀ j, pc < j → j < k → prog[j]? ≠ some ⟨.label, l⟩) :
    fwdTarget prog pc l = some tgt := by
  subst htgt
  have hklt : k < prog.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hlab
    cases hlab
  have hfind : (List.range prog.length).find?
      (fun j => decide (pc < j ∧ prog[j]? = some ⟨.label, l⟩)) = some k := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [hk, hlab], List.mem_range.mpr hklt, ?_⟩
    intro j hj
    by_cases hpj : pc < j
    · have := hno j hpj hj
      simp [this]
    · simp [hpj]
  unfold fwdTarget
  rw [hfind]
  rfl

/-- The backward target is just after the greatest matching label before `pc`. -/
theorem bwdTarget_eq {prog : List Instr} {l tgt : ℕ} (k : ℕ) (htgt : tgt = k + 1)
    (hlab : prog[k]? = some ⟨.label, l⟩) :
    ∀ pc, k < pc → (∀ j, k < j → j < pc → prog[j]? ≠ some ⟨.label, l⟩) →
      bwdTarget prog pc l = some tgt := by
  subst htgt
  intro pc
  induction pc with
  | zero => intro h; omega
  | succ pc ih =>
    intro hk hno
    unfold bwdTarget
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    by_cases hpk : pc = k
    · subst hpk
      simp [hlab]
    · have h1 : prog[pc]? ≠ some ⟨.label, l⟩ := hno pc (by omega) (by omega)
      have h2 := ih (by omega) (fun j a b => hno j a (by omega))
      unfold bwdTarget at h2
      simp only [h1, decide_false]
      exact h2

/-! ## Code embedded in a program -/

/-- `code` occupies positions `n, n+1, …` of `prog`. -/
def CodeAt (prog : List Instr) (n : ℕ) (code : List Instr) : Prop :=
  ∀ i, i < code.length → prog[n + i]? = code[i]?

theorem codeAt_nil (prog : List Instr) (n : ℕ) : CodeAt prog n [] := by
  intro i hi
  simp at hi

theorem codeAt_cons {prog : List Instr} {n : ℕ} {x : Instr} {c : List Instr} :
    CodeAt prog n (x :: c) ↔ prog[n]? = some x ∧ CodeAt prog (n + 1) c := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), ?_⟩
    intro i hi
    have := h (i + 1) (by simpa using hi)
    rw [show n + 1 + i = n + (i + 1) by omega, this]
    simp
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h1 i (by simpa using hi)
      rw [show n + (i + 1) = n + 1 + i by omega, this]
      simp

theorem codeAt_append {prog : List Instr} {n : ℕ} {a b : List Instr} :
    CodeAt prog n (a ++ b) ↔ CodeAt prog n a ∧ CodeAt prog (n + a.length) b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [h i (by simp; omega), List.getElem?_append_left hi]
    · intro i hi
      rw [Nat.add_assoc, h (a.length + i) (by simp; omega),
        List.getElem?_append_right (by omega)]
      simp
  · rintro ⟨ha, hb⟩ i hi
    by_cases hia : i < a.length
    · rw [ha i hia, List.getElem?_append_left hia]
    · have hi' : i - a.length < b.length := by
        simp at hi; omega
      have := hb (i - a.length) hi'
      rw [List.getElem?_append_right (by omega), ← this]
      congr 1
      omega

theorem codeAt_of_eq {prog pre code post : List Instr} (h : prog = pre ++ code ++ post) :
    CodeAt prog pre.length code := by
  intro i hi
  subst h
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

theorem ne_label_of {prog : List Instr} {j l : ℕ} {i : Instr} (h : prog[j]? = some i)
    (hi : i ≠ ⟨.label, l⟩) : prog[j]? ≠ some ⟨.label, l⟩ := by
  rw [h]
  intro e
  exact hi (Option.some.inj e)

theorem CodeAt.noLabel {prog code : List Instr} {n l : ℕ} (hc : CodeAt prog n code)
    (hl : (⟨.label, l⟩ : Instr) ∉ code) (j : ℕ) (h1 : n ≤ j) (h2 : j < n + code.length) :
    prog[j]? ≠ some ⟨.label, l⟩ := by
  have := hc (j - n) (by omega)
  rw [show n + (j - n) = j by omega] at this
  rw [this]
  intro e
  exact hl (List.mem_of_getElem? e)

theorem not_label_of_prefix {X Y : List Instr} {l j : ℕ} (h : (⟨.label, l⟩ : Instr) ∉ X)
    (hj : j < X.length) : (X ++ Y)[j]? ≠ some ⟨.label, l⟩ := by
  rw [List.getElem?_append_left hj]
  intro e
  exact h (List.mem_of_getElem? e)

/-! ## Single steps -/

section Steps

variable {prog : List Instr} {v : VState} {n a : ℕ}

theorem vstep_load (h : prog[n]? = some ⟨.load, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := lookup v.log a 0 } := by
  subst hpc; simp [vstep, h]

theorem vstep_store (h : prog[n]? = some ⟨.store, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, log := ⟨v.acc, a, 0⟩ :: v.log } := by
  subst hpc; simp [vstep, h]

theorem vstep_add (h : prog[n]? = some ⟨.add, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := v.acc + lookup v.log a 0 } := by
  subst hpc; simp [vstep, h]

theorem vstep_sub (h : prog[n]? = some ⟨.sub, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := v.acc - lookup v.log a 0 } := by
  subst hpc; simp [vstep, h]

theorem vstep_get (h : prog[n]? = some ⟨.get, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := lookup v.log a v.acc } := by
  subst hpc; simp [vstep, h]

theorem vstep_put (h : prog[n]? = some ⟨.put, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := lookup v.log idxReg 0,
                                 log := ⟨v.acc, a, lookup v.log idxReg 0⟩ :: v.log } := by
  subst hpc; simp [vstep, h]

theorem vstep_half (h : prog[n]? = some ⟨.half, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := v.acc / 2 } := by
  subst hpc; simp [vstep, h]

theorem vstep_one (h : prog[n]? = some ⟨.one, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, acc := 1 } := by
  subst hpc; simp [vstep, h]

theorem vstep_label (h : prog[n]? = some ⟨.label, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1 } := by
  subst hpc; simp [vstep, h]

theorem vstep_insym {b : Bool} {rest : List Bool} (h : prog[n]? = some ⟨.insym, a⟩)
    (hpc : v.pc = n) (hinp : v.inp = b :: rest) :
    vstep prog v = some { v with pc := n + 1, acc := if b then 1 else 0, inp := rest } := by
  subst hpc; simp [vstep, h, hinp]

theorem vstep_outsym (h : prog[n]? = some ⟨.outsym, a⟩) (hpc : v.pc = n) :
    vstep prog v = some { v with pc := n + 1, out := v.out ++ [decide (v.acc ≠ 0)] } := by
  subst hpc; simp [vstep, h]

theorem vstep_jz_taken {k : ℕ} (h : prog[n]? = some ⟨.jz, a⟩) (hpc : v.pc = n)
    (hacc : v.acc = 0) (ht : fwdTarget prog n a = some k) :
    vstep prog v = some { v with pc := k } := by
  subst hpc; simp [vstep, h, hacc, ht]

theorem vstep_jz_fall (h : prog[n]? = some ⟨.jz, a⟩) (hpc : v.pc = n) (hacc : v.acc ≠ 0) :
    vstep prog v = some { v with pc := n + 1 } := by
  subst hpc; simp [vstep, h, hacc]

theorem vstep_jneg_taken {k : ℕ} (h : prog[n]? = some ⟨.jneg, a⟩) (hpc : v.pc = n)
    (hacc : v.acc < 0) (ht : fwdTarget prog n a = some k) :
    vstep prog v = some { v with pc := k } := by
  subst hpc; simp [vstep, h, hacc, ht]

theorem vstep_jneg_fall (h : prog[n]? = some ⟨.jneg, a⟩) (hpc : v.pc = n) (hacc : ¬ v.acc < 0) :
    vstep prog v = some { v with pc := n + 1 } := by
  subst hpc; simp [vstep, h, hacc]

theorem vstep_jmpf {k : ℕ} (h : prog[n]? = some ⟨.jmpf, a⟩) (hpc : v.pc = n)
    (ht : fwdTarget prog n a = some k) :
    vstep prog v = some { v with pc := k } := by
  subst hpc; simp [vstep, h, ht]

theorem vstep_jmpb {k : ℕ} (h : prog[n]? = some ⟨.jmpb, a⟩) (hpc : v.pc = n)
    (ht : bwdTarget prog n a = some k) :
    vstep prog v = some { v with pc := k } := by
  subst hpc; simp [vstep, h, ht]

theorem vstep_call {k : ℕ} (h : prog[n]? = some ⟨.call, a⟩) (hpc : v.pc = n)
    (hret : v.ret = none) (ht : fwdTarget prog n a = some k) :
    vstep prog v = some { v with pc := k, ret := some (n + 1) } := by
  subst hpc; simp [vstep, h, hret, ht]

theorem vstep_ret {k : ℕ} (h : prog[n]? = some ⟨.ret, a⟩) (hpc : v.pc = n)
    (hret : v.ret = some k) (hk : k ≤ n) :
    vstep prog v = some { v with pc := k, ret := none } := by
  subst hpc; simp [vstep, h, hret, hk]

theorem lt_of_fwdTarget {prog : List Instr} {pc l t : ℕ} (h : fwdTarget prog pc l = some t) :
    pc + 1 < t := by
  unfold fwdTarget at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  have := List.find?_some hj
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

end Steps

/-- A run that starts on a `label` and ends elsewhere begins with that no-op. -/
theorem VRuns.peel_label {prog : List Instr} {n l t : ℕ} {v v' : VState}
    (h : VRuns prog t v v') (hl : prog[n]? = some ⟨.label, l⟩) (hpc : v.pc = n)
    (hne : v'.pc ≠ n) : ∃ t', t = t' + 1 ∧ VRuns prog t' { v with pc := n + 1 } v' := by
  cases t with
  | zero =>
    have hvv : v = v' := h
    subst hvv
    exact absurd hpc hne
  | succ t =>
    obtain ⟨m, hm, hrest⟩ := h
    rw [vstep_label hl hpc] at hm
    cases hm
    exact ⟨t, rfl, hrest⟩

/-! ## Agreement -/

theorem Agrees.store {v w : VState} {σ : LState} {val val' : ℤ} {x : ℕ} {i i' : ℤ}
    (hag : Agrees v σ) (hlog : w.log = ⟨val, x, i⟩ :: v.log) (hval : val = val')
    (hidx : i = i') (hinp : w.inp = v.inp) (hout : w.out = v.out) :
    Agrees w (σ.set x i' val') := by
  subst hval hidx
  refine ⟨fun r j => ?_, hinp.trans hag.2.1, hout.trans hag.2.2⟩
  rw [hlog]
  simp only [lookup, LState.set]
  by_cases h : x = r ∧ i = j
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
    exact hag.1 r j

/-! ## Well-formedness -/

/-- Nesting height: `ite` and `while` add one level. -/
def Stmt.height : Stmt → ℕ
  | .seq a b => max a.height b.height
  | .ite _ a b => max a.height b.height + 1
  | .while _ b => b.height + 1
  | _ => 0

/-- The statement contains no `call`. -/
def Stmt.noCall : Stmt → Bool
  | .seq a b => a.noCall && b.noCall
  | .ite _ a b => a.noCall && b.noCall
  | .while _ b => b.noCall
  | .call _ => false
  | _ => true

/-- Every `call p` refers to an existing procedure (`p < np`). Not needed for the
correctness theorem (a call to a missing procedure has no `Exec` derivation). -/
def Stmt.callsBelow (np : ℕ) : Stmt → Bool
  | .seq a b => a.callsBelow np && b.callsBelow np
  | .ite _ a b => a.callsBelow np && b.callsBelow np
  | .while _ b => b.callsBelow np
  | .call p => decide (p < np)
  | _ => true

/-- Structured labels (`< 3 * height`) never collide with procedure labels (`≥ 70`), and
procedures are leaves. -/
def WellFormed (main : Stmt) (procs : List Stmt) : Bool :=
  decide (3 * main.height ≤ 70) &&
    procs.all fun b => b.noCall && decide (3 * b.height ≤ 70)

/-- Labels emitted at depth `d` lie in `[3d, 3(d + height))`. -/
theorem compile_label_bounds (s : Stmt) : ∀ (d l : ℕ), (⟨.label, l⟩ : Instr) ∈ compile s d →
    3 * d ≤ l ∧ l < 3 * (d + s.height) := by
  induction s with
  | seq a b iha ihb =>
    intro d l h
    simp only [compile, List.mem_append] at h
    simp only [Stmt.height]
    rcases h with h | h
    · have := iha d l h; omega
    · have := ihb d l h; omega
  | ite c a b iha ihb =>
    intro d l h
    simp only [Stmt.height]
    cases c with
    | nz x =>
      simp only [compile, List.mem_append, List.mem_cons, Instr.mk.injEq, reduceCtorEq,
        false_and, true_and, List.not_mem_nil, or_false, false_or] at h
      rcases h with ((h | h) | h) | h
      · have := iha (d + 1) l h; omega
      · omega
      · have := ihb (d + 1) l h; omega
      · omega
    | neg x =>
      simp only [compile, List.mem_append, List.mem_cons, Instr.mk.injEq, reduceCtorEq,
        false_and, true_and, List.not_mem_nil, or_false, false_or] at h
      rcases h with ((h | h) | h) | h
      · have := ihb (d + 1) l h; omega
      · omega
      · have := iha (d + 1) l h; omega
      · omega
  | «while» c b ih =>
    intro d l h
    simp only [Stmt.height]
    cases c with
    | nz x =>
      simp only [compile, List.mem_append, List.mem_cons, Instr.mk.injEq, reduceCtorEq,
        false_and, true_and, List.not_mem_nil, or_false, false_or] at h
      rcases h with (h | h) | h
      · omega
      · have := ih (d + 1) l h; omega
      · omega
    | neg x =>
      simp only [compile, List.mem_append, List.mem_cons, Instr.mk.injEq, reduceCtorEq,
        false_and, true_and, List.not_mem_nil, or_false, false_or] at h
      rcases h with ((h | h) | h) | h
      · omega
      · omega
      · have := ih (d + 1) l h; omega
      · omega
  | _ =>
    intro d l h
    simp [compile] at h

theorem compile_noLabel {s : Stmt} {d l : ℕ} (h : l < 3 * d) :
    (⟨.label, l⟩ : Instr) ∉ compile s d := fun hm => by
  have := (compile_label_bounds s d l hm).1
  omega

theorem CodeAt.ne_label {prog : List Instr} {m d l : ℕ} {s : Stmt}
    (hc : CodeAt prog m (compile s d)) (hl : l < 3 * d) (j : ℕ) (h1 : m ≤ j)
    (h2 : j < m + (compile s d).length) : prog[j]? ≠ some ⟨.label, l⟩ :=
  hc.noLabel (compile_noLabel hl) j h1 h2

/-! ## Layout of the compound constructs -/

theorem codeAt_ite {prog : List Instr} {n : ℕ} {i1 i2 i3 i4 i5 : Instr} {A B : List Instr}
    (h : CodeAt prog n ([i1, i2] ++ A ++ [i3, i4] ++ B ++ [i5])) :
    prog[n]? = some i1 ∧ prog[n + 1]? = some i2 ∧ CodeAt prog (n + 2) A ∧
      prog[n + 2 + A.length]? = some i3 ∧ prog[n + 3 + A.length]? = some i4 ∧
      CodeAt prog (n + 4 + A.length) B ∧ prog[n + 4 + A.length + B.length]? = some i5 := by
  simp only [codeAt_append, codeAt_cons, List.length_append, List.length_cons,
    List.length_nil] at h
  obtain ⟨⟨⟨⟨⟨h1, h2, -⟩, hA⟩, h3, h4, -⟩, hB⟩, h5, -⟩ := h
  refine ⟨h1, h2, hA, ?_, ?_, ?_, ?_⟩
  · rw [← h3]; congr 1; omega
  · rw [← h4]; congr 1; omega
  · have e : n + 4 + A.length = n + (0 + 1 + 1 + A.length + (0 + 1 + 1)) := by omega
    rw [e]; exact hB
  · rw [← h5]; congr 1; omega

theorem codeAt_while_nz {prog : List Instr} {n : ℕ} {i1 i2 i3 i4 i5 : Instr} {B : List Instr}
    (h : CodeAt prog n ([i1, i2, i3] ++ B ++ [i4, i5])) :
    prog[n]? = some i1 ∧ prog[n + 1]? = some i2 ∧ prog[n + 2]? = some i3 ∧
      CodeAt prog (n + 3) B ∧ prog[n + 3 + B.length]? = some i4 ∧
      prog[n + 4 + B.length]? = some i5 := by
  simp only [codeAt_append, codeAt_cons, List.length_append, List.length_cons,
    List.length_nil] at h
  obtain ⟨⟨⟨h1, h2, h3, -⟩, hB⟩, h4, h5, -⟩ := h
  refine ⟨h1, h2, h3, hB, ?_, ?_⟩
  · rw [← h4]; congr 1; omega
  · rw [← h5]; congr 1; omega

theorem codeAt_while_neg {prog : List Instr} {n : ℕ} {i1 i2 i3 i4 i5 i6 i7 : Instr}
    {B : List Instr} (h : CodeAt prog n ([i1, i2, i3, i4, i5] ++ B ++ [i6, i7])) :
    prog[n]? = some i1 ∧ prog[n + 1]? = some i2 ∧ prog[n + 2]? = some i3 ∧
      prog[n + 3]? = some i4 ∧ prog[n + 4]? = some i5 ∧
      CodeAt prog (n + 5) B ∧ prog[n + 5 + B.length]? = some i6 ∧
      prog[n + 6 + B.length]? = some i7 := by
  simp only [codeAt_append, codeAt_cons, List.length_append, List.length_cons,
    List.length_nil] at h
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, -⟩, hB⟩, h6, h7, -⟩ := h
  refine ⟨h1, h2, h3, h4, h5, hB, ?_, ?_⟩
  · rw [← h6]; congr 1; omega
  · rw [← h7]; congr 1; omega

/-! ## The simulation -/

/-- What a `call` needs from the surrounding program: procedure `p` sits somewhere, is a
leaf, ends with `ret`, and is the forward target of `procLabel p` from every `pc < M`. -/
def CallOK (prog : List Instr) (procs : List Stmt) (M : ℕ) : Prop :=
  ∀ p body, procs[p]? = some body → body.noCall = true ∧
    ∃ k, CodeAt prog (k + 1) (compile body 0) ∧
      prog[k + 1 + (compile body 0).length]? = some ⟨.ret, 0⟩ ∧
      ∀ pc, pc < M → fwdTarget prog pc (procLabel p) = some (k + 1)

/-- Code embedded anywhere in a program simulates the big-step semantics exactly.
Either the statement is call-free (then `ret` is arbitrary and preserved), or no call is
active and the code lies in the region `< M` from which procedures are reachable. -/
theorem exec_runs {prog : List Instr} {procs : List Stmt} {M : ℕ} (hcall : CallOK prog procs M)
    {s : Stmt} {σ σ' : LState} {t : ℕ} (h : Exec procs s σ σ' t) :
    ∀ (d n : ℕ) (v : VState), CodeAt prog n (compile s d) → Agrees v σ → v.pc = n →
      (s.noCall = true ∨ (v.ret = none ∧ n + (compile s d).length ≤ M)) →
      ∃ v', VRuns prog t v v' ∧ Agrees v' σ' ∧ v'.pc = n + (compile s d).length ∧
        v'.ret = v.ret := by
  induction h with
  | skip σ =>
    intro d n v _ hag hpc _
    exact ⟨v, rfl, hag, by simpa [compile] using hpc, rfl⟩
  | assign σ x y =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_store h1 rfl) (VRuns.refl _ _)),
      ?_, rfl, rfl⟩
    exact hag.store rfl (hag.1 y 0) rfl rfl rfl
  | const1 σ x =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_one h0 hpc) (VRuns.step (vstep_store h1 rfl) (VRuns.refl _ _)),
      ?_, rfl, rfl⟩
    exact hag.store rfl rfl rfl rfl rfl
  | add σ x y z =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, h2, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_add h1 rfl)
      (VRuns.step (vstep_store h2 rfl) (VRuns.refl _ _))), ?_, rfl, rfl⟩
    refine hag.store rfl ?_ rfl rfl rfl
    show lookup v.log y 0 + lookup v.log z 0 = σ.mem y 0 + σ.mem z 0
    rw [hag.1, hag.1]
  | sub σ x y z =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, h2, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_sub h1 rfl)
      (VRuns.step (vstep_store h2 rfl) (VRuns.refl _ _))), ?_, rfl, rfl⟩
    refine hag.store rfl ?_ rfl rfl rfl
    show lookup v.log y 0 - lookup v.log z 0 = σ.mem y 0 - σ.mem z 0
    rw [hag.1, hag.1]
  | half σ x y =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, h2, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_half h1 rfl)
      (VRuns.step (vstep_store h2 rfl) (VRuns.refl _ _))), ?_, rfl, rfl⟩
    refine hag.store rfl ?_ rfl rfl rfl
    show lookup v.log y 0 / 2 = σ.mem y 0 / 2
    rw [hag.1]
  | get σ x r y =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, h2, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_get h1 rfl)
      (VRuns.step (vstep_store h2 rfl) (VRuns.refl _ _))), ?_, rfl, rfl⟩
    refine hag.store rfl ?_ rfl rfl rfl
    show lookup v.log r (lookup v.log y 0) = σ.mem r (σ.mem y 0)
    rw [hag.1, hag.1]
  | put σ r y z =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, h2, h3, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_store h1 rfl)
      (VRuns.step (vstep_load h2 rfl) (VRuns.step (vstep_put h3 rfl) (VRuns.refl _ _)))),
      ?_, rfl, rfl⟩
    have hag2 : Agrees { v with log := ⟨lookup v.log y 0, idxReg, 0⟩ :: v.log }
        (σ.set idxReg 0 (σ.get y)) := hag.store rfl (hag.1 y 0) rfl rfl rfl
    refine hag2.store rfl (hag2.1 z 0) ?_ rfl rfl
    refine (hag2.1 idxReg 0).trans ?_
    simp [LState.set]
  | inp σ x b rest hin =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_insym h0 hpc (hag.2.1.trans hin))
      (VRuns.step (vstep_store h1 rfl) (VRuns.refl _ _)), ?_, rfl, rfl⟩
    have hag1 : Agrees { v with inp := rest } ({ σ with inp := rest } : LState) :=
      ⟨hag.1, rfl, hag.2.2⟩
    exact hag1.store rfl rfl rfl rfl rfl
  | out σ x =>
    intro d n v hc hag hpc _
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, h1, -⟩ := hc
    refine ⟨_, VRuns.step (vstep_load h0 hpc) (VRuns.step (vstep_outsym h1 rfl) (VRuns.refl _ _)),
      ⟨hag.1, hag.2.1, ?_⟩, rfl, rfl⟩
    show v.out ++ [decide (lookup v.log x 0 ≠ 0)] = σ.out ++ [decide (σ.mem x 0 ≠ 0)]
    rw [hag.2.2, hag.1]
  | @seq a b σ σ₁ σ₂ t₁ t₂ _ _ iha ihb =>
    intro d n v hc hag hpc hm
    have hlen : (compile (.seq a b) d).length = (compile a d).length + (compile b d).length := by
      simp [compile]
    simp only [compile, codeAt_append] at hc
    obtain ⟨hca, hcb⟩ := hc
    obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := iha d n v hca hag hpc (by
      rcases hm with hm | ⟨hm1, hm2⟩
      · left; simp only [Stmt.noCall, Bool.and_eq_true] at hm; exact hm.1
      · right; exact ⟨hm1, by omega⟩)
    obtain ⟨v₂, hr₂, hag₂, hpc₂, hret₂⟩ := ihb d _ v₁ hcb hag₁ hpc₁ (by
      rcases hm with hm | ⟨hm1, hm2⟩
      · left; simp only [Stmt.noCall, Bool.and_eq_true] at hm; exact hm.2
      · right; exact ⟨hret₁.trans hm1, by omega⟩)
    exact ⟨v₂, hr₁.trans hr₂, hag₂, by rw [hpc₂, hlen]; omega, hret₂.trans hret₁⟩
  | @ite_true c a b σ σ' t hc' _ ih =>
    intro d n v hc hag hpc hm
    cases c with
    | nz x =>
      have hx : σ.mem x 0 ≠ 0 := hc'
      have hlen : (compile (.ite (.nz x) a b) d).length =
          5 + (compile a (d + 1)).length + (compile b (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [compile] at hc
      obtain ⟨h1, h2, hA, h3, h4, hB, h5⟩ := codeAt_ite hc
      have hjump : fwdTarget prog (n + 2 + (compile a (d + 1)).length) (3 * d + 1) =
          some (n + (compile (.ite (.nz x) a b) d).length) := by
        refine fwdTarget_eq (n + 4 + (compile a (d + 1)).length + (compile b (d + 1)).length)
          (by omega) (by omega) h5 ?_
        intro j hj1 hj2
        by_cases hj : j = n + 3 + (compile a (d + 1)).length
        · subst hj; exact ne_label_of h4 (by simp)
        · exact hB.ne_label (by omega) j (by omega) (by omega)
      obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ih (d + 1) (n + 2)
        { v with pc := n + 1 + 1, acc := lookup v.log x 0 } hA hag rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; simp only [Stmt.noCall, Bool.and_eq_true] at hm; exact hm.1
          · right; exact ⟨hm1, by omega⟩)
      refine ⟨{ v₁ with pc := n + (compile (.ite (.nz x) a b) d).length }, ?_, hag₁, rfl, hret₁⟩
      have s1 := vstep_load (v := v) h1 hpc
      have s2 := vstep_jz_fall (v := { v with pc := n + 1, acc := lookup v.log x 0 }) h2 rfl
        (by show lookup v.log x 0 ≠ 0; rw [hag.1]; exact hx)
      have s3 := vstep_jmpf (v := v₁) h3 hpc₁ hjump
      exact ((VRuns.step s1 (VRuns.step s2 hr₁)).trans (VRuns.step s3 (VRuns.refl _ _))).cast
        (by omega)
    | neg x =>
      have hx : σ.mem x 0 < 0 := hc'
      have hlen : (compile (.ite (.neg x) a b) d).length =
          5 + (compile b (d + 1)).length + (compile a (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [compile] at hc
      obtain ⟨h1, h2, hB, h3, h4, hA, h5⟩ := codeAt_ite hc
      have hjump : fwdTarget prog (n + 1) (3 * d) =
          some (n + 4 + (compile b (d + 1)).length) := by
        refine fwdTarget_eq (n + 3 + (compile b (d + 1)).length) (by omega) (by omega) h4 ?_
        intro j hj1 hj2
        by_cases hj : j = n + 2 + (compile b (d + 1)).length
        · subst hj; exact ne_label_of h3 (by simp)
        · exact hB.ne_label (by omega) j (by omega) (by omega)
      obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ih (d + 1) (n + 4 + (compile b (d + 1)).length)
        { v with pc := n + 4 + (compile b (d + 1)).length, acc := lookup v.log x 0 } hA hag rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; simp only [Stmt.noCall, Bool.and_eq_true] at hm; exact hm.1
          · right; exact ⟨hm1, by omega⟩)
      refine ⟨{ v₁ with pc := n + 4 + (compile b (d + 1)).length +
        (compile a (d + 1)).length + 1 }, ?_, hag₁, by simp only [hlen]; omega, hret₁⟩
      have s1 := vstep_load (v := v) h1 hpc
      have s2 := vstep_jneg_taken (v := { v with pc := n + 1, acc := lookup v.log x 0 }) h2 rfl
        (by show lookup v.log x 0 < 0; rw [hag.1]; exact hx) hjump
      have s3 := vstep_label (v := v₁) h5 hpc₁
      exact ((VRuns.step s1 (VRuns.step s2 hr₁)).trans (VRuns.step s3 (VRuns.refl _ _))).cast
        (by omega)
  | @ite_false c a b σ σ' t hc' _ ih =>
    intro d n v hc hag hpc hm
    cases c with
    | nz x =>
      have hx : σ.mem x 0 = 0 := not_not.mp hc'
      have hlen : (compile (.ite (.nz x) a b) d).length =
          5 + (compile a (d + 1)).length + (compile b (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [compile] at hc
      obtain ⟨h1, h2, hA, h3, h4, hB, h5⟩ := codeAt_ite hc
      have hjump : fwdTarget prog (n + 1) (3 * d) =
          some (n + 4 + (compile a (d + 1)).length) := by
        refine fwdTarget_eq (n + 3 + (compile a (d + 1)).length) (by omega) (by omega) h4 ?_
        intro j hj1 hj2
        by_cases hj : j = n + 2 + (compile a (d + 1)).length
        · subst hj; exact ne_label_of h3 (by simp)
        · exact hA.ne_label (by omega) j (by omega) (by omega)
      obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ih (d + 1) (n + 4 + (compile a (d + 1)).length)
        { v with pc := n + 4 + (compile a (d + 1)).length, acc := lookup v.log x 0 } hB hag rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; simp only [Stmt.noCall, Bool.and_eq_true] at hm; exact hm.2
          · right; exact ⟨hm1, by omega⟩)
      refine ⟨{ v₁ with pc := n + 4 + (compile a (d + 1)).length +
        (compile b (d + 1)).length + 1 }, ?_, hag₁, by simp only [hlen]; omega, hret₁⟩
      have s1 := vstep_load (v := v) h1 hpc
      have s2 := vstep_jz_taken (v := { v with pc := n + 1, acc := lookup v.log x 0 }) h2 rfl
        (by show lookup v.log x 0 = 0; rw [hag.1]; exact hx) hjump
      have s3 := vstep_label (v := v₁) h5 hpc₁
      exact ((VRuns.step s1 (VRuns.step s2 hr₁)).trans (VRuns.step s3 (VRuns.refl _ _))).cast
        (by omega)
    | neg x =>
      have hx : ¬ σ.mem x 0 < 0 := hc'
      have hlen : (compile (.ite (.neg x) a b) d).length =
          5 + (compile b (d + 1)).length + (compile a (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [compile] at hc
      obtain ⟨h1, h2, hB, h3, h4, hA, h5⟩ := codeAt_ite hc
      have hjump : fwdTarget prog (n + 2 + (compile b (d + 1)).length) (3 * d + 1) =
          some (n + (compile (.ite (.neg x) a b) d).length) := by
        refine fwdTarget_eq (n + 4 + (compile b (d + 1)).length + (compile a (d + 1)).length)
          (by omega) (by omega) h5 ?_
        intro j hj1 hj2
        by_cases hj : j = n + 3 + (compile b (d + 1)).length
        · subst hj; exact ne_label_of h4 (by simp)
        · exact hA.ne_label (by omega) j (by omega) (by omega)
      obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ih (d + 1) (n + 2)
        { v with pc := n + 1 + 1, acc := lookup v.log x 0 } hB hag rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; simp only [Stmt.noCall, Bool.and_eq_true] at hm; exact hm.2
          · right; exact ⟨hm1, by omega⟩)
      refine ⟨{ v₁ with pc := n + (compile (.ite (.neg x) a b) d).length }, ?_, hag₁, rfl, hret₁⟩
      have s1 := vstep_load (v := v) h1 hpc
      have s2 := vstep_jneg_fall (v := { v with pc := n + 1, acc := lookup v.log x 0 }) h2 rfl
        (by show ¬ lookup v.log x 0 < 0; rw [hag.1]; exact hx)
      have s3 := vstep_jmpf (v := v₁) h3 hpc₁ hjump
      exact ((VRuns.step s1 (VRuns.step s2 hr₁)).trans (VRuns.step s3 (VRuns.refl _ _))).cast
        (by omega)
  | @while_done c body σ hc' =>
    intro d n v hc hag hpc hm
    cases c with
    | nz x =>
      have hx : σ.mem x 0 = 0 := not_not.mp hc'
      have hlen : (compile (.while (.nz x) body) d).length =
          5 + (compile body (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [compile] at hc
      obtain ⟨h1, h2, h3, hB, h4, h5⟩ := codeAt_while_nz hc
      have hjump : fwdTarget prog (n + 1 + 1) (3 * d + 1) =
          some (n + (compile (.while (.nz x) body) d).length) := by
        refine fwdTarget_eq (n + 4 + (compile body (d + 1)).length) (by omega) (by omega) h5 ?_
        intro j hj1 hj2
        by_cases hj : j = n + 3 + (compile body (d + 1)).length
        · subst hj; exact ne_label_of h4 (by simp)
        · exact hB.ne_label (by omega) j (by omega) (by omega)
      have s1 := vstep_label (v := v) h1 hpc
      have s2 := vstep_load (v := { v with pc := n + 1 }) h2 rfl
      have s3 := vstep_jz_taken (v := { v with pc := n + 1 + 1, acc := lookup v.log x 0 }) h3 rfl
        (by show lookup v.log x 0 = 0; rw [hag.1]; exact hx) hjump
      exact ⟨_, VRuns.step s1 (VRuns.step s2 (VRuns.step s3 (VRuns.refl _ _))), hag, rfl, rfl⟩
    | neg x =>
      have hx : ¬ σ.mem x 0 < 0 := hc'
      have hlen : (compile (.while (.neg x) body) d).length =
          7 + (compile body (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [compile] at hc
      obtain ⟨h1, h2, h3, h4, h5, hB, h6, h7⟩ := codeAt_while_neg hc
      have hjump : fwdTarget prog (n + 1 + 1 + 1) (3 * d + 1) =
          some (n + (compile (.while (.neg x) body) d).length) := by
        refine fwdTarget_eq (n + 6 + (compile body (d + 1)).length) (by omega) (by omega) h7 ?_
        intro j hj1 hj2
        by_cases hj : j = n + 4
        · subst hj; exact ne_label_of h5 (by simp)
        · by_cases hjb : j = n + 5 + (compile body (d + 1)).length
          · subst hjb; exact ne_label_of h6 (by simp)
          · exact hB.ne_label (by omega) j (by omega) (by omega)
      have s1 := vstep_label (v := v) h1 hpc
      have s2 := vstep_load (v := { v with pc := n + 1 }) h2 rfl
      have s3 := vstep_jneg_fall (v := { v with pc := n + 1 + 1, acc := lookup v.log x 0 }) h3 rfl
        (by show ¬ lookup v.log x 0 < 0; rw [hag.1]; exact hx)
      have s4 := vstep_jmpf (v := { v with pc := n + 1 + 1 + 1, acc := lookup v.log x 0 }) h4 rfl
        hjump
      exact ⟨_, VRuns.step s1 (VRuns.step s2 (VRuns.step s3 (VRuns.step s4 (VRuns.refl _ _)))),
        hag, rfl, rfl⟩
  | @while_step c body σ σ₁ σ₂ t₁ t₂ hc' _ _ ihb ihw =>
    intro d n v hc hag hpc hm
    cases c with
    | nz x =>
      have hx : σ.mem x 0 ≠ 0 := hc'
      have hlen : (compile (.while (.nz x) body) d).length =
          5 + (compile body (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      have hc0 := hc
      simp only [compile] at hc
      obtain ⟨h1, h2, h3, hB, h4, h5⟩ := codeAt_while_nz hc
      have hback : bwdTarget prog (n + 3 + (compile body (d + 1)).length) (3 * d) =
          some (n + 1) := by
        refine bwdTarget_eq n rfl h1 _ (by omega) ?_
        intro j hj1 hj2
        by_cases hj : j = n + 1
        · subst hj; exact ne_label_of h2 (by simp)
        · by_cases hjb : j = n + 2
          · subst hjb; exact ne_label_of h3 (by simp)
          · exact hB.ne_label (by omega) j (by omega) (by omega)
      have s1 := vstep_label (v := v) h1 hpc
      have s2 := vstep_load (v := { v with pc := n + 1 }) h2 rfl
      have s3 := vstep_jz_fall (v := { v with pc := n + 1 + 1, acc := lookup v.log x 0 }) h3 rfl
        (by show lookup v.log x 0 ≠ 0; rw [hag.1]; exact hx)
      obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ihb (d + 1) (n + 3)
        { v with pc := n + 1 + 1 + 1, acc := lookup v.log x 0 } hB hag rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; exact hm
          · right; exact ⟨hm1, by omega⟩)
      have s4 := vstep_jmpb (v := v₁) h4 hpc₁ hback
      obtain ⟨v₂, hr₂, hag₂, hpc₂, hret₂⟩ := ihw d n { v₁ with pc := n } hc0 hag₁ rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; exact hm
          · right; exact ⟨hret₁.trans hm1, hm2⟩)
      obtain ⟨t', ht', hr₂'⟩ := hr₂.peel_label h1 rfl (by rw [hpc₂, hlen]; omega)
      refine ⟨v₂, ?_, hag₂, hpc₂, hret₂.trans hret₁⟩
      exact (((VRuns.step s1 (VRuns.step s2 (VRuns.step s3 hr₁))).trans
        (VRuns.step s4 (VRuns.refl _ _))).trans hr₂').cast (by omega)
    | neg x =>
      have hx : σ.mem x 0 < 0 := hc'
      have hlen : (compile (.while (.neg x) body) d).length =
          7 + (compile body (d + 1)).length := by
        simp only [compile, List.length_append, List.length_cons, List.length_nil]; omega
      have hc0 := hc
      simp only [compile] at hc
      obtain ⟨h1, h2, h3, h4, h5, hB, h6, h7⟩ := codeAt_while_neg hc
      have hjump : fwdTarget prog (n + 1 + 1) (3 * d + 2) = some (n + 5) := by
        refine fwdTarget_eq (n + 4) (by omega) (by omega) h5 ?_
        intro j hj1 hj2
        have hj : j = n + 3 := by omega
        subst hj; exact ne_label_of h4 (by simp)
      have hback : bwdTarget prog (n + 5 + (compile body (d + 1)).length) (3 * d) =
          some (n + 1) := by
        refine bwdTarget_eq n rfl h1 _ (by omega) ?_
        intro j hj1 hj2
        by_cases hj : j = n + 1
        · subst hj; exact ne_label_of h2 (by simp)
        · by_cases hjb : j = n + 2
          · subst hjb; exact ne_label_of h3 (by simp)
          · by_cases hjc : j = n + 3
            · subst hjc; exact ne_label_of h4 (by simp)
            · by_cases hjd : j = n + 4
              · subst hjd; exact ne_label_of h5 (by simp)
              · exact hB.ne_label (by omega) j (by omega) (by omega)
      have s1 := vstep_label (v := v) h1 hpc
      have s2 := vstep_load (v := { v with pc := n + 1 }) h2 rfl
      have s3 := vstep_jneg_taken (v := { v with pc := n + 1 + 1, acc := lookup v.log x 0 }) h3 rfl
        (by show lookup v.log x 0 < 0; rw [hag.1]; exact hx) hjump
      obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ihb (d + 1) (n + 5)
        { v with pc := n + 5, acc := lookup v.log x 0 } hB hag rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; exact hm
          · right; exact ⟨hm1, by omega⟩)
      have s4 := vstep_jmpb (v := v₁) h6 hpc₁ hback
      obtain ⟨v₂, hr₂, hag₂, hpc₂, hret₂⟩ := ihw d n { v₁ with pc := n } hc0 hag₁ rfl (by
          rcases hm with hm | ⟨hm1, hm2⟩
          · left; exact hm
          · right; exact ⟨hret₁.trans hm1, hm2⟩)
      obtain ⟨t', ht', hr₂'⟩ := hr₂.peel_label h1 rfl (by rw [hpc₂, hlen]; omega)
      refine ⟨v₂, ?_, hag₂, hpc₂, hret₂.trans hret₁⟩
      exact (((VRuns.step s1 (VRuns.step s2 (VRuns.step s3 hr₁))).trans
        (VRuns.step s4 (VRuns.refl _ _))).trans hr₂').cast (by omega)
  | @call p body σ σ' t hp _ ih =>
    intro d n v hc hag hpc hm
    simp only [compile, codeAt_cons] at hc
    obtain ⟨h0, -⟩ := hc
    rcases hm with hm | ⟨hret, hM⟩
    · simp [Stmt.noCall] at hm
    obtain ⟨hnc, k, hck, hretI, hfw⟩ := hcall p body hp
    have hlt : n < M := by
      simp only [compile, List.length_cons, List.length_nil] at hM; omega
    obtain ⟨v₁, hr₁, hag₁, hpc₁, hret₁⟩ := ih 0 (k + 1)
      { v with pc := k + 1, ret := some (n + 1) } hck hag rfl (Or.inl hnc)
    refine ⟨{ v₁ with pc := n + 1, ret := none }, ?_, hag₁, rfl, hret.symm⟩
    exact ((VRuns.step (vstep_call h0 hpc hret (hfw n hlt)) hr₁).trans
      (VRuns.step (vstep_ret hretI hpc₁ hret₁ (by have := lt_of_fwdTarget (hfw n hlt); omega))
        (VRuns.refl _ _))).cast (by omega)

/-! ## The whole program -/

/-- Procedure `p` inside the procedure area, with no earlier occurrence of its label. -/
theorem compileProcs_split : ∀ (procs : List Stmt) (q p : ℕ) (body : Stmt),
    (∀ b ∈ procs, 3 * b.height ≤ 70) → procs[p]? = some body →
    ∃ A B, compileProcs q procs =
        A ++ (⟨.label, procLabel (q + p)⟩ :: (compile body 0 ++ [⟨.ret, 0⟩])) ++ B ∧
      (⟨.label, procLabel (q + p)⟩ : Instr) ∉ A
  | [], q, p, body, _, h => by simp at h
  | b :: rest, q, 0, body, _, h => by
    have hb : b = body := by simpa using h
    subst hb
    exact ⟨[], compileProcs (q + 1) rest, by simp [compileProcs, compileProc], by simp⟩
  | b :: rest, q, p + 1, body, hh, h => by
    obtain ⟨A, B, hAB, hA⟩ := compileProcs_split rest (q + 1) p body
      (fun b' hb' => hh b' (List.mem_cons_of_mem _ hb')) (by simpa using h)
    have e : q + 1 + p = q + (p + 1) := by omega
    rw [e] at hAB hA
    refine ⟨compileProc q b ++ A, B, ?_, ?_⟩
    · rw [compileProcs, hAB]
      simp only [List.append_assoc]
    · intro hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · simp only [compileProc, List.mem_append, List.mem_cons, Instr.mk.injEq, reduceCtorEq,
          false_and, true_and, List.not_mem_nil, or_false, procLabel] at hmem
        rcases hmem with hmem | hmem
        · omega
        · have h1 := (compile_label_bounds b 0 _ hmem).2
          have h2 := hh b List.mem_cons_self
          omega
      · exact hA hmem

theorem callOK_compileProgram (main : Stmt) (procs : List Stmt)
    (hwf : WellFormed main procs = true) :
    CallOK (compileProgram main procs) procs (compile main 0).length := by
  simp only [WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨hmain, hprocs⟩ := hwf
  intro p body hp
  have hmem : body ∈ procs := List.mem_of_getElem? hp
  refine ⟨(hprocs body hmem).1, ?_⟩
  obtain ⟨A, B, hAB, hA⟩ := compileProcs_split procs 0 p body
    (fun b hb => (hprocs b hb).2) hp
  rw [Nat.zero_add] at hAB hA
  have hprog : compileProgram main procs =
      (compile main 0 ++ [⟨.halt, 0⟩] ++ A) ++
        (⟨.label, procLabel p⟩ :: (compile body 0 ++ [⟨.ret, 0⟩])) ++ B := by
    rw [compileProgram, hAB]
    simp only [List.append_assoc]
  have hX : (⟨.label, procLabel p⟩ : Instr) ∉ compile main 0 ++ [⟨.halt, 0⟩] ++ A := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · have h1 := (compile_label_bounds main 0 _ hm).2
        simp only [procLabel] at h1
        omega
      · simp at hm
    · exact hA hm
  have hcode := codeAt_of_eq hprog
  rw [codeAt_cons, codeAt_append, codeAt_cons] at hcode
  obtain ⟨hlab, hbody, hret, -⟩ := hcode
  refine ⟨(compile main 0 ++ [(⟨.halt, 0⟩ : Instr)] ++ A).length, hbody, hret, ?_⟩
  intro pc hpc
  refine fwdTarget_eq _ rfl ?_ hlab ?_
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro j _ hj
    rw [hprog, List.append_assoc]
    exact not_label_of_prefix hX hj

/-- **Compiler correctness.** The compiled program, started at `pc = 0` in a machine state
agreeing with `s`, executes exactly `t` instructions and arrives at its `halt` instruction
in a state agreeing with `s'`. -/
theorem compileProgram_runs (main : Stmt) (procs : List Stmt)
    (hwf : WellFormed main procs = true)
    {s s' : LState} {t : ℕ} (h : Exec procs main s s' t)
    (v : VState) (hv : Agrees v s) (hpc : v.pc = 0) (hret : v.ret = none) :
    ∃ v', VRuns (compileProgram main procs) t v v' ∧ Agrees v' s' ∧
      v'.pc = (compile main 0).length ∧ v'.ret = none := by
  have hc : CodeAt (compileProgram main procs) 0 (compile main 0) :=
    codeAt_of_eq (pre := []) (post := (⟨.halt, 0⟩ : Instr) :: compileProcs 0 procs)
      (by simp [compileProgram])
  obtain ⟨v', hr, hag, hpc', hret'⟩ := exec_runs (callOK_compileProgram main procs hwf) h 0 0 v
    hc hv hpc (Or.inr ⟨hret, by omega⟩)
  exact ⟨v', hr, hag, by rw [hpc']; omega, hret'.trans hret⟩

/-- The instruction at index `(compile main 0).length` of the compiled program is `halt`. -/
theorem compileProgram_halted (main : Stmt) (procs : List Stmt) (v' : VState)
    (h : v'.pc = (compile main 0).length) : VHalted (compileProgram main procs) v' := by
  refine ⟨0, ?_⟩
  rw [h, compileProgram, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
  simp

-- Checked: each depends only on [propext, Classical.choice, Quot.sound] (or a subset).
-- #print axioms compileProgram_runs
-- #print axioms compileProgram_halted
-- #print axioms VRuns.trans

end HermiteSVP.Candidate
