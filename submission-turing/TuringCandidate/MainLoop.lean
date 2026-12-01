import TuringCandidate.MachineSpecs

/-!
# The main loop: from the three microprogram statements to the whole machine

`machine_runs` : if start-up (`InitSpec`), one cycle (`CycleSpec`) and the
halting cycle (`HaltSpec`) behave as specified, then `Mc.machine prog`
simulates every halting run of `prog` of `t` instructions within
`C (t + ℓ + 1)^3` machine steps, `ℓ` the input length.

The size argument: every instruction lengthens the values in play by at most
one bit (`Bounded`), adds at most one log entry and one output symbol, so the
tape extent after `i` instructions is quadratic in `i` (`extent_le`).
-/

namespace HermiteSVP.Candidate.MainLoop

open HermiteSVP

/-! ## Canonical digit strings -/

/-- `canon z` is nonempty and starts with a nonblank symbol. -/
theorem canon_cons (z : ℤ) : ∃ x l, canon z = x :: l ∧ x ≠ Symbol.blank := by
  rw [canon]
  split_ifs <;> exact ⟨_, _, rfl, by simp⟩

theorem canon_ne_nil_ml (z : ℤ) : canon z ≠ [] := by
  obtain ⟨x, l, h, -⟩ := canon_cons z
  simp [h]

/-- A value of absolute value at most `2 ^ b` has at most `b + 2` canonical digits. -/
theorem canon_length_le_pow : ∀ (b : ℕ) (z : ℤ), z.natAbs ≤ 2 ^ b → (canon z).length ≤ b + 2 := by
  intro b
  induction b with
  | zero =>
    intro z hz
    have hz' : z = 0 ∨ z = -1 ∨ z = 1 := by
      simp only [pow_zero] at hz
      omega
    rcases hz' with rfl | rfl | rfl
    · rw [canon]; simp
    · rw [canon]; simp
    · rw [canon]; simp only [one_ne_zero, if_false]
      rw [canon]; simp
  | succ b ih =>
    intro z hz
    rw [pow_succ] at hz
    have hrec : (canon (z / 2)).length ≤ b + 2 := ih (z / 2) (by omega)
    rw [canon]
    split_ifs <;> simp <;> omega

/-! ## Values grow by at most one bit per instruction -/

/-- The accumulator and every logged value and index are at most `P` in absolute value. -/
def BoundedBy (P : ℕ) (s : VState) : Prop :=
  s.acc.natAbs ≤ P ∧ ∀ e ∈ s.log, e.val.natAbs ≤ P ∧ e.idx.natAbs ≤ P

/-- All values in the state have absolute value at most `2 ^ b`. -/
def Bounded (b : ℕ) (s : VState) : Prop := BoundedBy (2 ^ b) s

theorem lookup_natAbs_le {P : ℕ} {log : List Entry}
    (h : ∀ e ∈ log, e.val.natAbs ≤ P ∧ e.idx.natAbs ≤ P) (r : ℕ) (i : ℤ) :
    (lookup log r i).natAbs ≤ P := by
  induction log with
  | nil => simp [lookup]
  | cons e es ih =>
    simp only [lookup]
    split_ifs
    · exact (h e (by simp)).1
    · exact ih fun e' he' => h e' (by simp [he'])

/-- One instruction: values at most double, the log and the output grow by at most one. -/
theorem vstep_sizes {prog : List Instr} {s s' : VState} {P : ℕ} (hP : 1 ≤ P)
    (h : vstep prog s = some s') (hb : BoundedBy P s) :
    BoundedBy (2 * P) s' ∧ s'.log.length ≤ s.log.length + 1 ∧
      s'.out.length ≤ s.out.length + 1 := by
  obtain ⟨ha, hl⟩ := hb
  have hlk : ∀ r i, (lookup s.log r i).natAbs ≤ P := lookup_natAbs_le hl
  have hl' : ∀ e ∈ s.log, e.val.natAbs ≤ 2 * P ∧ e.idx.natAbs ≤ 2 * P := fun e he =>
    ⟨by have := (hl e he).1; omega, by have := (hl e he).2; omega⟩
  have hsame : BoundedBy (2 * P) s := ⟨by omega, hl'⟩
  unfold vstep at h
  split at h
  · exact absurd h (by simp)
  · rename_i op a _
    cases op
    case load =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨by have := hlk a 0; simp only; omega, hl'⟩, by simp, by simp⟩
    case store =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨⟨by simp only; omega, ?_⟩, by simp, by simp⟩
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp only; omega, by simp⟩
      · exact hl' e he
    case add =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨by have := hlk a 0; simp only; omega, hl'⟩, by simp, by simp⟩
    case sub =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨by have := hlk a 0; simp only; omega, hl'⟩, by simp, by simp⟩
    case get =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨by have := hlk a s.acc; simp only; omega, hl'⟩, by simp, by simp⟩
    case put =>
      simp only [Option.some.injEq] at h; subst h
      have h0 := hlk idxReg 0
      refine ⟨⟨by simp only; omega, ?_⟩, by simp, by simp⟩
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp only; omega, by simp only; omega⟩
      · exact hl' e he
    case half =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨by simp only; omega, hl'⟩, by simp, by simp⟩
    case one =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨by simp only [Int.natAbs_one]; omega, hl'⟩, by simp, by simp⟩
    case jz =>
      simp only at h
      split_ifs at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, -, rfl⟩ := h
        exact ⟨hsame, by simp, by simp⟩
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨hsame, by simp, by simp⟩
    case jneg =>
      simp only at h
      split_ifs at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, -, rfl⟩ := h
        exact ⟨hsame, by simp, by simp⟩
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨hsame, by simp, by simp⟩
    case jmpf =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, -, rfl⟩ := h
      exact ⟨hsame, by simp, by simp⟩
    case jmpb =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, -, rfl⟩ := h
      exact ⟨hsame, by simp, by simp⟩
    case label =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hsame, by simp, by simp⟩
    case insym =>
      simp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i b rest _
        simp only [Option.some.injEq] at h; subst h
        refine ⟨⟨?_, hl'⟩, by simp, by simp⟩
        simp only
        cases b <;> simp
        omega
    case outsym =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hsame, by simp, by simp⟩
    case halt => exact absurd h (by simp)
    case call =>
      simp only at h
      split at h
      · exact absurd h (by simp)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, -, rfl⟩ := h
        exact ⟨hsame, by simp, by simp⟩
    case ret =>
      simp only at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨hsame, by simp, by simp⟩
        · exact absurd h (by simp)

theorem bounded_vinit (bits : List Bool) : Bounded 0 (vinit bits) := by
  simp [Bounded, BoundedBy, vinit]

/-- One instruction costs one bit. -/
theorem Bounded.step {prog : List Instr} {s s' : VState} {b : ℕ}
    (h : vstep prog s = some s') (hb : Bounded b s) : Bounded (b + 1) s' := by
  have := (vstep_sizes (Nat.one_le_two_pow) h hb).1
  rwa [← pow_succ'] at this

theorem exists_boundedBy (s : VState) : ∃ P, 1 ≤ P ∧ BoundedBy P s := by
  have hl : ∃ Q, ∀ e ∈ s.log, e.val.natAbs ≤ Q ∧ e.idx.natAbs ≤ Q := by
    generalize s.log = l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨max Q (max x.val.natAbs x.idx.natAbs), fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · omega
      · have := hQ e he
        omega
  obtain ⟨Q, hQ⟩ := hl
  exact ⟨max 1 (max s.acc.natAbs Q), by omega, by omega, fun e he => by
    have := hQ e he
    omega⟩

/-- One instruction adds at most one log entry. -/
theorem vstep_log_length {prog : List Instr} {s s' : VState}
    (h : vstep prog s = some s') : s'.log.length ≤ s.log.length + 1 := by
  obtain ⟨P, hP, hb⟩ := exists_boundedBy s
  exact (vstep_sizes hP h hb).2.1

/-- One instruction adds at most one output symbol. -/
theorem vstep_out_length {prog : List Instr} {s s' : VState}
    (h : vstep prog s = some s') : s'.out.length ≤ s.out.length + 1 := by
  obtain ⟨P, hP, hb⟩ := exists_boundedBy s
  exact (vstep_sizes hP h hb).2.2

/-! ## The log on tape -/

theorem regionBits_length (r : ℕ) : (regionBits r).length = 8 := by
  simp [regionBits, List.range_succ]

theorem encodeEntry_length (e : Entry) :
    (encodeEntry e).length = (canon e.val).length + (canon e.idx).length + 10 := by
  simp only [encodeEntry, List.length_append, regionBits_length, List.length_cons,
    List.length_nil]
  omega

theorem flatMap_encodeEntry_length_le (K : ℕ) (l : List Entry)
    (h : ∀ e ∈ l, (encodeEntry e).length ≤ K) :
    (l.flatMap encodeEntry).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons e es ih =>
    have h1 := h e (by simp)
    have h2 := ih fun e' he' => h e' (by simp [he'])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.add_mul]
    omega

theorem logCells_length_le {b : ℕ} {log : List Entry}
    (h : ∀ e ∈ log, e.val.natAbs ≤ 2 ^ b ∧ e.idx.natAbs ≤ 2 ^ b) :
    (logCells log).length ≤ 12 + log.length * (2 * b + 14) := by
  have hd : (encodeEntry dummyEntry).length = 12 := by
    rw [encodeEntry_length]
    simp only [dummyEntry]
    rw [canon]
    simp
  have hl : (log.reverse.flatMap encodeEntry).length ≤ log.reverse.length * (2 * b + 14) := by
    apply flatMap_encodeEntry_length_le
    intro e he
    rw [List.mem_reverse] at he
    rw [encodeEntry_length]
    have h1 := canon_length_le_pow b e.val (h e he).1
    have h2 := canon_length_le_pow b e.idx (h e he).2
    omega
  rw [List.length_reverse] at hl
  simp only [logCells, List.length_append, hd]
  omega

/-! ## The tape extent -/

/-- Bound on the tape extent after `i` instructions, for a program of `n`
instructions and an input of `L` symbols. -/
def extentBound (n L i : ℕ) : ℕ := 7 * n + L + 2 * (i * i) + 16 * i + 30

theorem extentBound_mono (n L : ℕ) {i j : ℕ} (h : i ≤ j) :
    extentBound n L i ≤ extentBound n L j := by
  have := Nat.mul_le_mul h h
  unfold extentBound
  omega

theorem extent_le {prog : List Instr} {s : VState} {c i L : ℕ} (hb : Bounded i s)
    (hlog : s.log.length ≤ i) (hout : s.out.length ≤ i) (hc : c + s.inp.length = L) :
    extent prog s c ≤ extentBound prog.length L i := by
  have h1 := canon_length_le_pow i s.acc hb.1
  have h2 := logCells_length_le hb.2
  have h3 : s.log.length * (2 * i + 14) ≤ i * (2 * i + 14) := Nat.mul_le_mul_right _ hlog
  have h4 : i * (2 * i + 14) = 2 * (i * i) + 14 * i := by ring
  unfold extent extentBound
  omega

/-! ## The loop guard -/

/-- At a rest state tape 1 scans the first accumulator digit, which is not blank. -/
theorem guard_true {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    (h : RepAt prog s τ P c 0) : Mc.isnt 1 Mc.bl τ.scan = true := by
  obtain ⟨x, l, hx, hne⟩ := canon_cons s.acc
  have h0 := h.acc 0 (by rw [hx]; simp)
  simp only [hx, List.getElem_cons_zero, Nat.cast_zero, sub_zero] at h0
  simp [Mc.isnt, Tapes.scan, Sym3.get, h.head1, h0, hne]

theorem guard_false {τ : Tapes} (h : τ.tapes 1 (τ.heads 1) = Symbol.blank) :
    Mc.isnt 1 Mc.bl τ.scan = false := by
  simp [Mc.isnt, Tapes.scan, Sym3.get, h]

/-! ## The main loop -/

/-- From a rest state reached after `i` instructions, with `t` more to go
before a halt, the interpreter loop finishes within
`(t + 1) (2000 E(i + t + 1) + 200)` steps. -/
theorem loop_runs (prog : List Instr) (I : VState → Prop)
    (hIstep : ∀ s s', I s → vstep prog s = some s' → I s')
    (hcycle : CycleSpecI prog I) (hhalt : HaltSpec prog)
    (L : ℕ) :
    ∀ (t i : ℕ) (s v : VState) (τ : Tapes) (P : ℤ) (c : ℕ), I s →
      RepAt prog s τ P c 0 → Bounded i s → s.log.length ≤ i → s.out.length ≤ i →
      c + s.inp.length = L → VRuns prog t s v → VHalted prog v →
      ∃ τ' T, MExec (.while (Mc.isnt 1 Mc.bl) Mc.cycle) τ τ' T ∧ FinalTapes τ' v.out ∧
        T ≤ (t + 1) * (2000 * extentBound prog.length L (i + t + 1) + 200) := by
  intro t
  induction t with
  | zero =>
    intro i s v τ P c _hI hrep hb hlog hout hc hruns hv
    have hsv : s = v := hruns
    subst hsv
    obtain ⟨τ', th, hex, hfin, hbl, hth⟩ := hhalt s τ P c hrep hv
    refine ⟨τ', th + 1 + 1,
      MExec.while_step (guard_true hrep) hex (MExec.while_done (guard_false hbl)), hfin, ?_⟩
    have he := extent_le (prog := prog) hb hlog hout hc
    have hm := extentBound_mono prog.length L (show i ≤ i + 0 + 1 by omega)
    omega
  | succ t ih =>
    intro i s v τ P c hI hrep hb hlog hout hc hruns hv
    obtain ⟨m, hstep, hruns'⟩ := hruns
    obtain ⟨τ₁, tc, c', hex, hrep', hc', htc⟩ := hcycle s m τ P c hI hrep hstep
    have hb' : Bounded (i + 1) m := hb.step hstep
    have hlog' : m.log.length ≤ i + 1 := le_trans (vstep_log_length hstep) (by omega)
    have hout' : m.out.length ≤ i + 1 := le_trans (vstep_out_length hstep) (by omega)
    have hcL : c' + m.inp.length = L := by omega
    obtain ⟨τ', T', hex', hfin, hT'⟩ :=
      ih (i + 1) m v τ₁ P c' (hIstep s m hI hstep) hrep' hb' hlog' hout' hcL hruns' hv
    refine ⟨τ', tc + T' + 1, MExec.while_step (guard_true hrep) hex hex', hfin, ?_⟩
    have hX : i + 1 + t + 1 = i + (t + 1) + 1 := by omega
    rw [hX] at hT'
    have he := extent_le (prog := prog) hb hlog hout hc
    have he' := extent_le (prog := prog) hb' hlog' hout' hcL
    have hm := extentBound_mono prog.length L (show i ≤ i + (t + 1) + 1 by omega)
    have hm' := extentBound_mono prog.length L (show i + 1 ≤ i + (t + 1) + 1 by omega)
    generalize extentBound prog.length L (i + (t + 1) + 1) = X at hT' hm hm' ⊢
    have hsplit : (t + 1 + 1) * (2000 * X + 200) =
        (t + 1) * (2000 * X + 200) + (2000 * X + 200) := by ring
    rw [hsplit]
    generalize (t + 1) * (2000 * X + 200) = Z at hT' ⊢
    omega

/-! ## The whole machine -/

/-- The interpreter simulates every halting run of `prog` in cubic time. -/
theorem machine_runs (prog : List Instr) (I : VState → Prop)
    (hI0 : ∀ inp, I (vinit inp)) (hIstep : ∀ s s', I s → vstep prog s = some s' → I s')
    (hinit : InitSpec prog) (hcycle : CycleSpecI prog I) (hhalt : HaltSpec prog) :
    ∃ C : ℕ, ∀ (inp : List Symbol), inp ≠ [] → (∀ x ∈ inp, x ≠ Symbol.blank) →
      ∀ (t : ℕ) (v : VState), VRuns prog t (vinit (inp.map symBool)) v → VHalted prog v →
        ∃ τ' T, MExec (Mc.machine prog) (inputTapes inp) τ' T ∧ FinalTapes τ' v.out ∧
          T ≤ C * (t + inp.length + 1) ^ 3 := by
  refine ⟨100000 * (prog.length + 1), fun inp hne hnb t v hruns hv => ?_⟩
  obtain ⟨τ₁, τ, t₁, t₂, P, hex1, hex2, hrep, ht⟩ := hinit inp hne hnb
  obtain ⟨τ', T, hex, hfin, hT⟩ :=
    loop_runs prog I hIstep hcycle hhalt inp.length t 0 _ v τ P 0 (hI0 _) hrep (bounded_vinit _)
      (by simp [vinit]) (by simp [vinit]) (by simp [vinit]) hruns hv
  refine ⟨τ', t₁ + (t₂ + T), MExec.seq hex1 (MExec.seq hex2 hex), hfin, ?_⟩
  -- the arithmetic
  generalize prog.length = n at ht hT ⊢
  generalize inp.length = L at ht hT ⊢
  have ha : 0 + t + 1 = t + 1 := by omega
  rw [ha] at hT
  set N := t + L + 1 with hNdef
  have haN : t + 1 ≤ N := by omega
  have hLN : L ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNN : N ≤ N * N := Nat.le_mul_self N
  have h1NN : 1 ≤ N * N := le_trans hN1 hNN
  have haa : (t + 1) * (t + 1) ≤ N * N := Nat.mul_le_mul haN haN
  have hnNN : n ≤ n * (N * N) := Nat.le_mul_of_pos_right _ (by omega)
  have hE : extentBound n L (t + 1) ≤ 49 * (n + 1) * (N * N) := by
    unfold extentBound
    have : 49 * (n + 1) * (N * N) = 49 * (n * (N * N)) + 49 * (N * N) := by ring
    omega
  have hY : 2000 * extentBound n L (t + 1) + 200 ≤ 98200 * (n + 1) * (N * N) := by
    have : 98200 * (n + 1) * (N * N) =
        2000 * (49 * (n + 1) * (N * N)) + 200 * (n * (N * N)) + 200 * (N * N) := by ring
    omega
  have hT2 : T ≤ N * (98200 * (n + 1) * (N * N)) := le_trans hT (Nat.mul_le_mul haN hY)
  have hN3 : N ^ 3 = N * (N * N) := by ring
  have hNN3 : N * N ≤ N * (N * N) := Nat.le_mul_of_pos_left _ (by omega)
  have hn3 : n ≤ n * (N * (N * N)) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : 100000 * (n + 1) * N ^ 3 =
      100000 * (n * (N * (N * N))) + 100000 * (N * (N * N)) := by rw [hN3]; ring
  have e2 : N * (98200 * (n + 1) * (N * N)) =
      98200 * (n * (N * (N * N))) + 98200 * (N * (N * N)) := by ring
  omega

-- #print axioms machine_runs

end HermiteSVP.Candidate.MainLoop
