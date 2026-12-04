import RiscvCandidate.MainReduceColumn
import RiscvCandidate.ReductionDividendBounds
import RiscvCandidate.LazyRun

/-! The complete descending-column loop, refined to native size reduction.

The lower coefficients `ν[k][col]` of the active row are updated lazily: a reducing column `j`
only appends the pending term `(q_j, j)` to the list in slot 270, and the coefficient of column
`c` is caught up against all pending terms right before column `c` is processed
(`Lazy.run_catchup`). The invariant `LazyStored` records the exact region (`col ≥ lo`) and the
pending region (`col < lo`), whose stored value is still the initial `ν0 col`. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def reductionFold {n : Nat} (k : Fin n) (count : Nat) (inside : count ≤ k.val)
    (state : LLLState n n) : LLLState n n :=
  Fin.foldr count (fun j current =>
    reduceColumn k current ⟨j.val,Nat.lt_of_lt_of_le j.isLt inside⟩) state

theorem reductionFold_succ {n : Nat} (k : Fin n) (count : Nat)
    (inside : count+1 ≤ k.val) (state : LLLState n n) :
    reductionFold k (count+1) inside state =
      reductionFold k count (by omega) (reduceColumn k state ⟨count,by omega⟩) := by
  unfold reductionFold
  rw [Fin.foldr_succ_last]
  rfl

theorem reductionFold_all {n : Nat} (k : Fin n) (state : LLLState n n) :
    reductionFold k k.val (by omega) state = state.sizeReduce k.val := by
  unfold reductionFold LLLState.sizeReduce
  rw [dif_pos k.isLt]
  rfl

theorem ColumnMemory.widen {a b : State} {k j upper : Nat}
    (memory : ColumnMemory a b k j) (le : j ≤ upper) : ColumnMemory a b k upper := by
  intro index hi outside
  exact memory index hi ⟨outside.1,outside.2.1,fun col hc => outside.2.2 col (by omega)⟩

def SweepRegisters (start finish : State) : Prop :=
  ∀ reg, SweepKept reg → reg ≠ .x20 → reg ≠ .x21 → reg ≠ .x24 →
    finish.getReg reg = start.getReg reg
theorem SweepRegisters.trans {a b c : State}
    (ab : SweepRegisters a b) (bc : SweepRegisters b c) : SweepRegisters a c :=
  fun reg h n20 n21 n24 => (bc reg h n20 n21 n24).trans (ab reg h n20 n21 n24)
theorem ColumnRegisters.sweep {a b : State} (registers : ColumnRegisters a b) : SweepRegisters a b :=
  fun reg h _ n21 n24 => registers reg h n21 n24

def PrefixBounds {n : Nat} (initial : LLLState n n) (k : Fin n) : Prop :=
  ∀ (visited : List (Fin k.val)) (j : Fin k.val), visited.length+j.val+1 ≤ k.val →
    ColumnBounds (visited.foldl (reduceColumn k) initial)
      ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k

structure ReduceSweepResult {n : Nat} (start finish : State) (native : LLLState n n)
    (k : Fin n) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*291)
  native : NativeStored finish native
  counter : finish.getReg .x20 = 0#64
  registers : SweepRegisters start finish
  memory : ColumnMemory start finish k.val 7

private theorem counter_zero (index : Nat) (inside : index < 8) :
    (BitVec.ofNat 64 index = 0#64) ↔ index = 0 := by
  constructor
  · intro eq
    have value := congrArg BitVec.toNat eq
    change index % 2^64 = 0 at value
    rwa [Nat.mod_eq_of_lt (by omega)] at value
  · rintro rfl; rfl

/-! ### The lazy invariant -/

structure LazyStored {n : Nat} (state : State) (s : LLLState n n) (ν0 : ℕ → ℤ) (k : Fin n)
    (lo emin R : ℕ) (q : ℕ → ℤ) (jr : ℕ → Fin n) : Prop where
  basis : ShadowStored state s.b
  determinants : DeterminantsStored state s
  exact : ∀ i j : Fin n, j.val ≤ i.val → (i ≠ k ∨ lo ≤ j.val) →
    StoresInt state (coefficientSlot i.val j.val) ((s.ν.getRow i).get j)
  lazyStored : ∀ col, col < lo → StoresInt state (workSlot (64 + 8 * k.val + col)) (ν0 col)
  lazyValue : ∀ col, col < lo → rowValue s.ν k col =
    ν0 col - ∑ r ∈ Finset.range R, q r * rowValue s.ν (jr r) col
  count : state.getMem (workSlot 270) = BitVec.ofNat 64 R
  mq : ∀ r, r < R → state.getMem (Lazy.listAddr (16 + 16 * r)) = BitVec.ofInt 64 (-q r)
  mj : ∀ r, r < R → state.getMem (Lazy.listAddr (24 + 16 * r)) = workSlot (64 + 8 * (jr r).val)
  hq : ∀ r, r < R → |q r| ≤ 2 ^ 27
  hj : ∀ r, r < R → emin ≤ (jr r).val ∧ (jr r).val < k.val
  hsrc : ∀ r, r < R → ∀ col, col < (jr r).val →
    (rowValue s.ν (jr r) col).natAbs ≤ 2 ^ (35 * col + 34)
  hR : R + emin ≤ k.val
  hν0 : ∀ col, col < lo → (ν0 col).natAbs ≤ 2 ^ (35 * col + 62)

theorem LazyStored.memEq {n : Nat} {a b : State} {s : LLLState n n} {ν0 : ℕ → ℤ} {k : Fin n}
    {lo emin R : ℕ} {q : ℕ → ℤ} {jr : ℕ → Fin n}
    (h : LazyStored a s ν0 k lo emin R q jr) (mem : ∀ x, b.getMem x = a.getMem x) :
    LazyStored b s ν0 k lo emin R q jr := by
  have fr : ∀ addr, SlotMemoryEq a b addr := fun _ _ _ => mem _
  exact {
    basis := fun i j => (mem _).trans (h.basis i j)
    determinants := fun i => (h.determinants i).frame (fr _)
    exact := fun i j hle hor => (h.exact i j hle hor).frame (fr _)
    lazyStored := fun col hc => (h.lazyStored col hc).frame (fr _)
    lazyValue := h.lazyValue
    count := (mem _).trans h.count
    mq := fun r hr => (mem _).trans (h.mq r hr)
    mj := fun r hr => (mem _).trans (h.mj r hr)
    hq := h.hq, hj := h.hj, hsrc := h.hsrc, hR := h.hR, hν0 := h.hν0 }

theorem rowValue_reduceOther {n : Nat} (s : LLLState n n) (j k : Fin n) (hjk : j.val < k.val)
    (i : Fin n) (hi : i ≠ k) (col : ℕ) :
    rowValue (s.sizeReduceColumn j k hjk).ν i col = rowValue s.ν i col := by
  unfold rowValue
  split
  · by_cases reduce : columnReduces s j k
    · rw [column_coefficients s j k hjk reduce, if_pos hi]
    · rw [column_noop s j k hjk reduce]
  · rfl

private theorem quotient_abs {n : Nat} (s : LLLState n n) (j k : Fin n) (hjk : j.val < k.val)
    (bounds : ColumnBounds s j k) (kb : k.val < 8) : |columnQuotient s j k| ≤ 2 ^ 27 := by
  have b := bounds.quotient
  have le : reductionPrefixBits k.val (j.val+1) ≤ 27 := by
    unfold reductionPrefixBits reductionInitialBits reductionGrowthBits
    omega
  have := b.trans (Nat.pow_le_pow_right (by decide) le)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- One column step on the invariant: after column `j ≥ 1` (pre-column region `lo = j`, pending
sources above `j`), the exact region still starts at `j`, and a reducing column appends its term. -/
theorem lazy_column {n : Nat} (start finish : State) (s : LLLState n n) (ν0 : ℕ → ℤ)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8) (jpos : j.val ≠ 0)
    (R : ℕ) (q : ℕ → ℤ) (jr : ℕ → Fin n)
    (before : LazyStored start s ν0 k j.val (j.val+1) R q jr)
    (bounds : ColumnBounds s j k)
    (result : ReduceColumnResult start finish s j k hjk R) :
    ∃ R' q' jr', LazyStored finish (s.sizeReduceColumn j k hjk) ν0 k j.val j.val R' q' jr' ∧
      (¬columnReduces s j k → R' = R) := by
  have kb : k.val < 8 := by have := k.isLt; omega
  have hRk := before.hR
  have rowsSame : ∀ i : Fin n, i ≠ k → ∀ col,
      rowValue (s.sizeReduceColumn j k hjk).ν i col = rowValue s.ν i col :=
    fun i hi col => rowValue_reduceOther s j k hjk i hi col
  have dets : DeterminantsStored finish (s.sizeReduceColumn j k hjk) := by
    intro i
    rw [show (s.sizeReduceColumn j k hjk).d = s.d from column_determinants s j k hjk]
    have st := before.determinants i
    rw [determinantSlot_work] at st ⊢
    exact result.memory.frame (by have := i.isLt; omega)
      (columnOutside_determinant k.val j.val i.val kb (by omega) (by have := i.isLt; omega)) st
  have exact : ∀ i jj : Fin n, jj.val ≤ i.val → (i ≠ k ∨ j.val ≤ jj.val) →
      StoresInt finish (coefficientSlot i.val jj.val)
        (((s.sizeReduceColumn j k hjk).ν.getRow i).get jj) := by
    intro i jj hle hor
    by_cases hi : i = k
    · rw [hi] at hle ⊢
      have hjj : j.val ≤ jj.val := hor.resolve_left (not_not.mpr hi)
      rcases Nat.eq_or_lt_of_le hjj with e | lt
      · have : jj = j := Fin.ext e.symm
        rw [this]
        exact result.pivot
      · have val : (((s.sizeReduceColumn j k hjk).ν.getRow k).get jj) = (s.ν.getRow k).get jj := by
          by_cases reduce : columnReduces s j k
          · rw [column_coefficients s j k hjk reduce, if_neg (by simp),
              if_neg (fun e => by rw [e] at lt; omega), if_neg (by omega)]
          · rw [column_noop s j k hjk reduce]
        rw [val]
        have st := before.exact k jj hle (Or.inr (by omega))
        rw [coefficientSlot_work] at st ⊢
        exact result.memory.frame (by have := jj.isLt; omega)
          (columnOutside_coefficient k.val j.val k.val jj.val kb (by omega) kb (by have := jj.isLt; omega)
            (Or.inr lt)) st
    · have val : (((s.sizeReduceColumn j k hjk).ν.getRow i).get jj) = (s.ν.getRow i).get jj := by
        have := rowsSame i hi jj.val
        simpa only [rowValue_fin] using this
      rw [val]
      have st := before.exact i jj hle (Or.inl hi)
      rw [coefficientSlot_work] at st ⊢
      exact result.memory.frame (by have := i.isLt; have := jj.isLt; omega)
        (columnOutside_coefficient k.val j.val i.val jj.val kb (by omega)
          (by have := i.isLt; omega) (by have := jj.isLt; omega)
          (Or.inl (fun e => hi (Fin.ext e)))) st
  have lazyStored : ∀ col, col < j.val →
      StoresInt finish (workSlot (64 + 8 * k.val + col)) (ν0 col) :=
    fun col hc => (before.lazyStored col (by omega)).frame (result.lower col hc)
  have jk : j ≠ k := fun e => by rw [e] at hjk; omega
  by_cases reduce : columnReduces s j k
  · have lst : ∀ off, off < 4096 → finish.getMem (Lazy.listAddr off) =
        listAfter start j.val R (columnQuotient s j k) off := by
      intro off ho
      rw [result.list off ho, if_pos reduce]
    refine ⟨R+1, Function.update q R (columnQuotient s j k), Function.update jr R j,
      ⟨result.basis, dets, exact, lazyStored, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega,
        fun col hc => before.hν0 col (by omega)⟩, fun h => absurd reduce h⟩
    · intro col hc
      have hcn : col < n := by have := j.isLt; omega
      have kval : rowValue (s.sizeReduceColumn j k hjk).ν k col =
          rowValue s.ν k col - columnQuotient s j k * rowValue s.ν j col := by
        unfold rowValue
        rw [dif_pos hcn, dif_pos hcn, dif_pos hcn,
          column_coefficients s j k hjk reduce k ⟨col,hcn⟩, if_neg (by simp),
          if_neg (fun e => by have := congrArg Fin.val e; simp at this; omega), if_pos hc]
      have hs : ∑ r ∈ Finset.range R, Function.update q R (columnQuotient s j k) r *
            rowValue (s.sizeReduceColumn j k hjk).ν (Function.update jr R j r) col =
          ∑ r ∈ Finset.range R, q r * rowValue s.ν (jr r) col := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          rowsSame (jr r) (fun e => by have := (before.hj r hr').2; rw [e] at this; omega) col]
      rw [Finset.sum_range_succ, hs, Function.update_self, Function.update_self, rowsSame j jk col,
        kval, before.lazyValue col (by omega)]
      ring
    · rw [← Lazy.listAddr_zero, lst 0 (by decide)]
      unfold listAfter
      rw [if_neg jpos, if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro r hr
      rw [lst _ (by omega)]
      unfold listAfter
      rw [if_neg jpos, if_neg (by omega)]
      rcases Nat.lt_or_ge r R with h | h
      · rw [if_neg (by omega), if_neg (by omega), Function.update_of_ne (by omega)]
        exact before.mq r h
      · have : r = R := by omega
        subst this
        rw [if_pos rfl, Function.update_self]
    · intro r hr
      rw [lst _ (by omega)]
      unfold listAfter
      rw [if_neg jpos]
      rcases Nat.lt_or_ge r R with h | h
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Function.update_of_ne (by omega)]
        exact before.mj r h
      · have : r = R := by omega
        subst this
        rw [if_pos rfl, Function.update_self]
    · intro r hr
      rcases Nat.lt_or_ge r R with h | h
      · rw [Function.update_of_ne (by omega)]; exact before.hq r h
      · have : r = R := by omega
        subst this
        rw [Function.update_self]; exact quotient_abs s j k hjk bounds kb
    · intro r hr
      rcases Nat.lt_or_ge r R with h | h
      · rw [Function.update_of_ne (by omega)]
        have := before.hj r h; omega
      · have : r = R := by omega
        subst this
        rw [Function.update_self]; exact ⟨le_rfl, hjk⟩
    · intro r hr col hc
      rcases Nat.lt_or_ge r R with h | h
      · rw [Function.update_of_ne (by omega)] at hc ⊢
        rw [rowsSame (jr r) (fun e => by have := (before.hj r h).2; rw [e] at this; omega) col]
        exact before.hsrc r h col hc
      · have : r = R := by omega
        subst this
        rw [Function.update_self] at hc ⊢
        rw [rowsSame j jk col]
        have hcn : col < n := by have := j.isLt; omega
        have := bounds.sourceCoeff ⟨col, hcn⟩ hc
        simpa only [rowValue, hcn, dif_pos] using this
  · have e : s.sizeReduceColumn j k hjk = s := column_noop s j k hjk reduce
    have lst : ∀ off, off < 4096 → finish.getMem (Lazy.listAddr off) =
        start.getMem (Lazy.listAddr off) := by
      intro off ho
      rw [result.list off ho, if_neg reduce]
    refine ⟨R, q, jr, ?_, fun _ => rfl⟩
    have basis := result.basis
    rw [e] at basis dets exact ⊢
    exact ⟨basis, dets, exact, lazyStored, fun col hc => before.lazyValue col (by omega),
      by rw [← Lazy.listAddr_zero, lst 0 (by decide), Lazy.listAddr_zero]; exact before.count,
      fun r hr => (lst _ (by have := before.hR; omega)).trans (before.mq r hr),
      fun r hr => (lst _ (by have := before.hR; omega)).trans (before.mj r hr),
      before.hq, fun r hr => by have := before.hj r hr; omega, before.hsrc, by omega,
      fun col hc => before.hν0 col (by omega)⟩

/-- An empty pending region is the native representation. -/
theorem LazyStored.native {n : Nat} {state : State} {s : LLLState n n} {ν0 : ℕ → ℤ} {k : Fin n}
    {emin R : ℕ} {q : ℕ → ℤ} {jr : ℕ → Fin n}
    (h : LazyStored state s ν0 k 0 emin R q jr) : NativeStored state s :=
  ⟨h.basis, fun i j hle => h.exact i j hle (Or.inr (Nat.zero_le _)), h.determinants⟩

/-- After column 0 every coefficient is exact. -/
theorem lazy_lastColumn {n : Nat} (start finish : State) (s : LLLState n n) (ν0 : ℕ → ℤ)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8) (jzero : j.val = 0)
    (R : ℕ) (q : ℕ → ℤ) (jr : ℕ → Fin n)
    (before : LazyStored start s ν0 k j.val (j.val+1) R q jr)
    (result : ReduceColumnResult start finish s j k hjk R) :
    NativeStored finish (s.sizeReduceColumn j k hjk) := by
  have kb : k.val < 8 := by have := k.isLt; omega
  refine ⟨result.basis, ?_, ?_⟩
  · intro i jj hle
    by_cases hi : i = k
    · rw [hi] at hle ⊢
      rcases Nat.eq_or_lt_of_le (Nat.zero_le jj.val) with e | lt
      · have : jj = j := Fin.ext (by omega)
        rw [this]
        exact result.pivot
      · have val : (((s.sizeReduceColumn j k hjk).ν.getRow k).get jj) = (s.ν.getRow k).get jj := by
          by_cases reduce : columnReduces s j k
          · rw [column_coefficients s j k hjk reduce, if_neg (by simp),
              if_neg (fun e => by rw [e] at lt; omega), if_neg (by omega)]
          · rw [column_noop s j k hjk reduce]
        rw [val]
        have st := before.exact k jj hle (Or.inr (by omega))
        rw [coefficientSlot_work] at st ⊢
        exact result.memory.frame (by have := jj.isLt; omega)
          (columnOutside_coefficient k.val j.val k.val jj.val kb (by omega) kb (by have := jj.isLt; omega)
            (Or.inr (by omega))) st
    · have val : (((s.sizeReduceColumn j k hjk).ν.getRow i).get jj) = (s.ν.getRow i).get jj := by
        have := rowValue_reduceOther s j k hjk i hi jj.val
        simpa only [rowValue_fin] using this
      rw [val]
      have st := before.exact i jj hle (Or.inl hi)
      rw [coefficientSlot_work] at st ⊢
      exact result.memory.frame (by have := i.isLt; have := jj.isLt; omega)
        (columnOutside_coefficient k.val j.val i.val jj.val kb (by omega)
          (by have := i.isLt; omega) (by have := jj.isLt; omega)
          (Or.inl (fun e => hi (Fin.ext e)))) st
  · intro i
    rw [show (s.sizeReduceColumn j k hjk).d = s.d from column_determinants s j k hjk]
    have st := before.determinants i
    rw [determinantSlot_work] at st ⊢
    exact result.memory.frame (by have := i.isLt; omega)
      (columnOutside_determinant k.val j.val i.val kb (by omega) (by have := i.isLt; omega)) st

/-- The catch-up of column `c` from word 176 to the probe at 2194. -/
theorem run_lazyCatchup {n : Nat} (st : State) (s : LLLState n n) (ν0 : ℕ → ℤ) (k : Fin n)
    (c R : ℕ) (q : ℕ → ℤ) (jr : ℕ → Fin n) (nle : n ≤ 8) (hc : c + 1 < k.val)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 176))
    (r19 : st.getReg .x19 = BitVec.ofNat 64 k.val) (r20 : st.getReg .x20 = BitVec.ofNat 64 c)
    (lazy : LazyStored st s ν0 k (c+1) (c+1) R q jr) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧
      cyc ≤ Lazy.catchupCost c R (lazySourceLimbs c) ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 2194) ∧
      LazyStored fin s ν0 k c (c+1) R q jr ∧
      (∀ index, index < 288 → index ≠ 64 + 8 * k.val + c → SlotMemoryEq st fin (workSlot index)) ∧
      fin.getReg .x24 = BitVec.ofNat 64 (c + 1) ∧
      (∀ reg, SweepKept reg → reg ≠ .x24 → fin.getReg reg = st.getReg reg) := by
  have kb : k.val < 8 := by have := k.isLt; omega
  have hRk : R + c + 1 ≤ k.val := lazy.hR
  have srcS : ∀ r, ∃ ρ : Bool, ∃ ds : List ℕ, r < R →
      Stores st (workSlot (64 + 8 * (jr r).val + c)) ρ ds ∧
      signedLimbValue ρ ds = rowValue s.ν (jr r) c ∧ ds.length ≤ lazySourceLimbs c := by
    intro r
    by_cases hr : r < R
    · have hjr := lazy.hj r hr
      have hcn : c < n := by have := (jr r).isLt; omega
      have sto := lazy.exact (jr r) ⟨c, hcn⟩ (by simp only; omega)
        (Or.inl (fun e => by rw [e] at hjr; omega))
      rw [coefficientSlot_work] at sto
      obtain ⟨ρ, ds, sto, val, len⟩ := sto.length_bound (35 * c + 34)
        (by rw [← rowValue_fin]; exact lazy.hsrc r hr c (by omega))
      exact ⟨ρ, ds, fun _ => ⟨sto, by rw [val]; exact (rowValue_fin s.ν (jr r) ⟨c, hcn⟩).symm, len⟩⟩
    · exact ⟨false, [], fun h => absurd h hr⟩
  choose ρ ds hsrc using srcS
  obtain ⟨σ, dT, tS, tV, tL⟩ :=
    (lazy.lazyStored c (by omega)).length_bound (35 * c + 62) (lazy.hν0 c (by omega))
  obtain ⟨fin, steps, cyc, run, cost, pcF, stored, frame, x24, regs⟩ :=
    Lazy.run_catchup st k.val c R (lazySourceLimbs c) kb (by omega) hRk pc r19 r20 q
      (fun r => (jr r).val) ρ ds lazy.hq
      (fun r hr => ⟨by have := lazy.hj r hr; omega, (lazy.hj r hr).2⟩) lazy.count lazy.mq lazy.mj
      (fun r hr => (hsrc r hr).1) (fun r hr => (hsrc r hr).2.2)
      (by unfold Lazy.ncw lazySourceLimbs; omega) σ dT tS
      (fun _ => by unfold Lazy.ncw; omega)
  have value : signedLimbValue σ dT - ∑ r ∈ Finset.range R, q r * signedLimbValue (ρ r) (ds r) =
      rowValue s.ν k c := by
    rw [tV, lazy.lazyValue c (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [(hsrc r (Finset.mem_range.mp hr)).2.1]
  rw [value] at stored
  have listFrame : ∀ off, off < 4096 → fin.getMem (Lazy.listAddr off) = st.getMem (Lazy.listAddr off) :=
    fun off ho => frame 270 (by decide) (by omega) off ho
  refine ⟨fin, steps, cyc, run, cost, pcF, ?_, frame, x24, regs⟩
  refine {
    basis := ?_, determinants := ?_, exact := ?_, lazyStored := ?_
    lazyValue := fun col hc => lazy.lazyValue col (by omega), count := ?_, mq := ?_, mj := ?_
    hq := lazy.hq, hj := lazy.hj, hsrc := lazy.hsrc, hR := lazy.hR, hν0 := fun col hc => lazy.hν0 col (by omega) }
  · intro i j
    rw [basisSlot_work]
    have := lazy.basis i j
    rw [basisSlot_work] at this
    exact (shadow_of_frame (frame _ (by have := i.isLt; have := j.isLt; omega)
      (by have := i.isLt; have := j.isLt; omega))).trans this
  · intro i
    have st' := lazy.determinants i
    rw [determinantSlot_work] at st' ⊢
    exact st'.frame (frame _ (by have := i.isLt; omega) (by have := i.isLt; omega))
  · intro i j hle hor
    by_cases same : i = k ∧ j.val = c
    · obtain ⟨hi, hj⟩ := same
      rw [hi, coefficientSlot_work, hj, ← rowValue_fin, hj]
      exact stored
    · have hor' : i ≠ k ∨ c + 1 ≤ j.val := by
        rcases hor with h | h
        · exact Or.inl h
        · by_cases hi : i = k
          · exact Or.inr (by have := same; omega)
          · exact Or.inl hi
      have st' := lazy.exact i j hle hor'
      rw [coefficientSlot_work] at st' ⊢
      have ne : 64 + 8 * i.val + j.val ≠ 64 + 8 * k.val + c := by
        intro e
        apply same
        have := i.isLt; have := j.isLt
        have hj8 : j.val < 8 := by omega
        have hc8 : c < 8 := by omega
        have hi' : i.val = k.val := by omega
        exact ⟨Fin.ext hi', by omega⟩
      exact st'.frame (frame _ (by have := i.isLt; have := j.isLt; omega) ne)
  · intro col hc
    exact (lazy.lazyStored col (by omega)).frame (frame _ (by omega) (by omega))
  · rw [← Lazy.listAddr_zero, listFrame 0 (by decide), Lazy.listAddr_zero]; exact lazy.count
  · intro r hr; rw [listFrame _ (by have := lazy.hR; omega)]; exact lazy.mq r hr
  · intro r hr; rw [listFrame _ (by have := lazy.hR; omega)]; exact lazy.mj r hr

theorem catchupCost_le (k c R : ℕ) (hc : c + 1 < k) (hR : R + c + 1 ≤ k) :
    Lazy.catchupCost c R (lazySourceLimbs c) ≤ lazyEntryBudget k c := by
  unfold Lazy.catchupCost lazyEntryBudget Lazy.ncw
  rw [if_neg (show ¬(c + 1 = k) by omega)]
  split
  · omega
  · have := Nat.mul_le_mul_right (16 + 11 * lazySourceLimbs c) (show R ≤ k - 1 - c by omega)
    omega

theorem run_reduceRemaining {n : Nat} (initial : LLLState n n) (k : Fin n)
    (nle : n ≤ 8) (bounds : PrefixBounds initial k) (skip : Bool) (ν0 : ℕ → ℤ)
    (count : Nat) (state : State) (visited : List (Fin k.val))
    (R : ℕ) (q : ℕ → ℤ) (jr : ℕ → Fin n)
    (positive : 0 < count) (inside : count ≤ k.val) (budget : visited.length+count ≤ k.val)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*2194))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 (count-1))
    (rnext : state.getReg .x24 = BitVec.ofNat 64 count)
    (before : LazyStored state (visited.foldl (reduceColumn k) initial) ν0 k (count-1) count R q jr)
    (already : skip = true → RowNoops (visited.foldl (reduceColumn k) initial) k ∧ R = 0)
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles + pricedLazyEntry k.val (count-1) skip ≤ pricedReductionSweep k.val count skip ∧
      ReduceSweepResult state finish
        (reductionFold k count inside (visited.foldl (reduceColumn k) initial)) k := by
  induction count generalizing state visited R q jr with
  | zero => omega
  | succ count ih =>
    let index : Fin k.val := ⟨count,by omega⟩
    let j : Fin n := ⟨count,Nat.lt_trans index.isLt k.isLt⟩
    let native := visited.foldl (reduceColumn k) initial
    have countBound : count < 8 := by have := k.isLt; omega
    have kb : k.val < 8 := by have := k.isLt; omega
    have indexReg : state.getReg .x20 = BitVec.ofNat 64 count := by simpa using rj
    have before' : LazyStored state native ν0 k j.val (j.val+1) R q jr := by simpa using before
    have colBounds := bounds visited index (by change visited.length+count+1 ≤ k.val; omega)
    have view : LazyView state native j k :=
      ⟨before'.basis, before'.exact k j (by have := index.isLt; simp only [j]; omega) (Or.inr le_rfl),
        before'.determinants⟩
    have hR8 : R < 8 := by have := before'.hR; omega
    obtain ⟨columnEnd,columnSteps,columnCycles,columnRun,columnCost,noopCost,columnResult⟩ :=
      run_reduceColumn state native j k index.isLt nle R hR8 pc rn rk indexReg rnext
        view colBounds oneStored sp (fun _ => before'.count)
    change columnCycles ≤ reductionProbeBudget k.val (count+1) + reductionDivisionBudget k.val (count+1) +
      reductionRowBudget count + reductionQuotientPrepBudget k.val (count+1) at columnCost
    change ¬columnReduces native j k → columnCycles ≤ reductionProbeBudget k.val (count+1) +
      reductionDivisionBudget k.val (count+1) at noopCost
    have columnPrice : columnCycles+3+pricedLazyEntry k.val count skip ≤
        pricedReductionColumn k.val count skip := by
      cases skip with
      | false =>
        simp only [pricedReductionColumn,pricedLazyEntry,Bool.false_eq_true,if_false]
        unfold reductionColumnCycleBudget
        omega
      | true =>
        have cheap := noopCost ((already rfl).1 j index.isLt)
        simp only [pricedReductionColumn,pricedLazyEntry,if_true]
        omega
    have columnCounter := (columnResult.registers .x20 (by simp [MainRegister])
      (by decide) (by decide)).trans indexReg
    let tailEnd := columnTail columnEnd (decide (count=0))
    have tailFields := columnTail_fields columnEnd count columnResult.pc columnCounter countBound
    have tailRun := run_columnTail columnEnd (decide (count=0)) columnResult.pc
      (by rw [columnCounter,counter_zero count countBound]; simp)
    have tailRegs : SweepRegisters state tailEnd := fun reg h n20 n21 n24 =>
      (tailFields.2.2.1 reg n20).trans (columnResult.registers reg h n21 n24)
    have tailMemory : ColumnMemory state tailEnd k.val 7 :=
      (columnResult.memory.widen (by omega)).trans (ColumnMemory.of_memory k.val 7 tailFields.2.2.2)
    by_cases empty : count = 0
    · subst count
      refine ⟨tailEnd,columnSteps+1,columnCycles+1,?_,
        by rw [pricedReductionSweep_succ]; simp only [Nat.add_sub_cancel] at columnPrice ⊢; omega,
        ?_,?_,?_,tailRegs,tailMemory⟩
      · simpa only [tailEnd,decide_true,ite_true] using columnRun.thenDo tailRun
      · simpa only [tailEnd,decide_true,ite_true] using tailFields.1
      · rw [reductionFold_succ]
        have nat := lazy_lastColumn state columnEnd native ν0 j k index.isLt nle rfl R q jr before'
          columnResult
        have := nat.workFrame nle (fun index _ off _ => tailFields.2.2.2 _)
        exact this
      · simpa [tailEnd] using tailFields.2.1
    · obtain ⟨R', q', jr', lazyEnd, noopR⟩ :=
        lazy_column state columnEnd native ν0 j k index.isLt nle empty R q jr before' colBounds columnResult
      have lazyTail : LazyStored tailEnd (native.sizeReduceColumn j k index.isLt) ν0 k
          (count-1+1) (count-1+1) R' q' jr' := by
        have e : count - 1 + 1 = count := by omega
        rw [e]
        exact lazyEnd.memEq tailFields.2.2.2
      have tailPc : tailEnd.pc = BitVec.ofNat 64 (4096+4*176) := by
        simpa only [tailEnd,empty,decide_false,ite_false] using tailFields.1
      have tailX19 := (tailRegs .x19 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans rk
      obtain ⟨cuEnd, cuSteps, cuCycles, cuRun, cuCost, cuPc, cuLazy, cuFrame, cuX24, cuRegs⟩ :=
        run_lazyCatchup tailEnd (native.sizeReduceColumn j k index.isLt) ν0 k (count-1) R' q' jr' nle
          (by omega) tailPc tailX19 tailFields.2.1 lazyTail
      have cuMemory : ColumnMemory tailEnd cuEnd k.val 7 := by
        intro idx hi outside
        apply cuFrame idx hi
        have := outside.2.2 (count-1) (by omega)
        simpa only [reduceRowWork, ite_true] using this
      have cuSweep : SweepRegisters tailEnd cuEnd := fun reg h _ _ n24 => cuRegs reg h n24
      let nextVisited := visited ++ [index]
      have nextState : nextVisited.foldl (reduceColumn k) initial = reduceColumn k native index := by
        simp only [nextVisited,List.foldl_append,List.foldl_cons,List.foldl_nil,native]
      have nextLazy : LazyStored cuEnd (nextVisited.foldl (reduceColumn k) initial) ν0 k
          (count-1) count R' q' jr' := by
        rw [nextState]
        have e : count - 1 + 1 = count := by omega
        rw [e] at cuLazy
        exact cuLazy
      have nextOne : StoresInt cuEnd (workSlot 282) 1 :=
        (tailMemory.trans cuMemory).frame (by decide)
          (columnOutside_constant k.val 7 282 kb (by decide) (by decide)) oneStored
      have nextAlready (enabled : skip = true) :
          RowNoops (nextVisited.foldl (reduceColumn k) initial) k ∧ R' = 0 := by
        rw [nextState]
        have noop := (already enabled).1 j index.isLt
        refine ⟨?_, by rw [noopR noop]; exact (already enabled).2⟩
        change RowNoops (native.sizeReduceColumn j k index.isLt) k
        rw [column_noop native j k index.isLt noop]
        exact (already enabled).1
      have cuPrice : cuCycles ≤ pricedLazyEntry k.val (count-1) skip := by
        have hR' : R' + (count - 1) + 1 ≤ k.val := by have := lazyTail.hR; omega
        cases skip with
        | false =>
          simp only [pricedLazyEntry, Bool.false_eq_true, if_false]
          exact cuCost.trans (catchupCost_le k.val (count-1) R' (by omega) hR')
        | true =>
          have r0 := (nextAlready rfl).2
          simp only [pricedLazyEntry, if_true]
          unfold lazyNoopEntry
          rw [if_neg (by omega)]
          unfold Lazy.catchupCost at cuCost
          rw [if_pos r0] at cuCost
          exact cuCost
      obtain ⟨finish,restSteps,restCycles,restRun,restCost,restResult⟩ :=
        ih cuEnd nextVisited R' q' jr' (by omega) (by omega)
          (by simp only [nextVisited,List.length_append,List.length_singleton]; omega)
          cuPc
          (((tailRegs.trans cuSweep) .x18 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans rn)
          (((tailRegs.trans cuSweep) .x19 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans rk)
          ((cuRegs .x20 (by simp [MainRegister]) (by decide)).trans tailFields.2.1)
          (by rw [cuX24]; congr 1; omega)
          nextLazy nextAlready nextOne
          (((tailRegs.trans cuSweep) .x2 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans sp)
      refine ⟨finish,columnSteps+3+cuSteps+restSteps,columnCycles+3+cuCycles+restCycles,?_,
        by rw [pricedReductionSweep_succ]; simp only [Nat.add_sub_cancel] at columnPrice ⊢; omega,
        restResult.pc,?_,restResult.counter,(tailRegs.trans cuSweep).trans restResult.registers,
        (tailMemory.trans cuMemory).trans restResult.memory⟩
      · have runTail : Runs Program.image columnEnd tailEnd 3 3 := by
          simpa only [tailEnd,empty,decide_false,Bool.false_eq_true,ite_false] using tailRun
        exact ((columnRun.thenDo runTail).thenDo cuRun).thenDo restRun
      · rw [reductionFold_succ]
        simpa only [nextState] using restResult.native

theorem native_prefixBounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n)
    (index : k.val = (nativeOuter basis hn fuel).index) : PrefixBounds (nativeOuter basis hn fuel).state k := by
  intro visited j length
  obtain ⟨ds,_active,_earlier⟩ := native_reduction_prefix_bounds hn nle basis fits independent fuel k visited (by have := k.isLt; omega)
  have pivot := native_reduction_scaled_bounds hn nle basis fits independent fuel k index visited (k.val-(j.val+1)) (by omega) (by have := k.isLt; omega) j
  have rows := native_reduction_tight_rows hn nle basis fits independent fuel k index visited (by omega) j
  exact ⟨rows.1,rows.2.1,rows.2.2.1,rows.2.2.2,pivot.1,pivot.2.1,(ds _).1,pivot.2.2⟩

/-- The sweep entry state: everything exact, nothing pending. -/
theorem lazy_start {n : Nat} (st fin : State) (s : LLLState n n) (k : Fin n) (kpos : 0 < k.val)
    (nle : n ≤ 8) (stored : NativeStored st s)
    (target : ∀ col, col < k.val - 1 → (rowValue s.ν k col).natAbs ≤ 2 ^ (35 * col + 62))
    (mem : ∀ address, fin.getMem address = if address = workSlot 270 then 0#64 else st.getMem address) :
    LazyStored fin s (rowValue s.ν k) k (k.val - 1) k.val 0 (fun _ => 0) (fun _ => k) := by
  have kb : k.val < 8 := by have := k.isLt; omega
  have frame : ∀ index, index < 288 → index ≠ 270 → SlotMemoryEq st fin (workSlot index) := by
    intro index hi hne off ho
    rw [mem, if_neg]
    rw [← Lazy.listAddr_zero]
    unfold Lazy.listAddr
    exact (ExactDiv.slots_ne 270 index 0 off (by decide) hi (by decide) ho (Ne.symm hne)).symm
  refine {
    basis := ?_, determinants := ?_, exact := ?_, lazyStored := ?_
    lazyValue := fun col _ => by simp
    count := by rw [mem, if_pos rfl]
    mq := fun r hr => absurd hr (by omega), mj := fun r hr => absurd hr (by omega)
    hq := fun r hr => absurd hr (by omega), hj := fun r hr => absurd hr (by omega)
    hsrc := fun r hr => absurd hr (by omega), hR := by omega, hν0 := target }
  · intro i j
    rw [basisSlot_work]
    have := stored.basis i j
    rw [basisSlot_work] at this
    exact (shadow_of_frame (frame _ (by have := i.isLt; have := j.isLt; omega)
      (by have := i.isLt; have := j.isLt; omega))).trans this
  · intro i
    have st' := stored.determinants i
    rw [determinantSlot_work] at st' ⊢
    exact st'.frame (frame _ (by have := i.isLt; omega) (by have := i.isLt; omega))
  · intro i j hle _
    have st' := stored.coefficients i j hle
    rw [coefficientSlot_work] at st' ⊢
    exact st'.frame (frame _ (by have := i.isLt; have := j.isLt; omega) (by have := i.isLt; have := j.isLt; omega))
  · intro col hc
    have hcn : col < n := by omega
    have st' := stored.coefficients k ⟨col, hcn⟩ (by simp only; omega)
    rw [coefficientSlot_work] at st'
    rw [rowValue_fin s.ν k ⟨col, hcn⟩]
    exact st'.frame (frame _ (by omega) (by omega))

theorem run_sizeReduce {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n) (kpos : 0 < k.val)
    (index : k.val = (nativeOuter basis hn fuel).index)
    (skip : Bool) (already : skip = true → RowNoops (nativeOuter basis hn fuel).state k)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*4437))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (before : NativeStored state (nativeOuter basis hn fuel).state)
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ pricedReductionSweep k.val k.val skip ∧
      ReduceSweepResult state finish ((nativeOuter basis hn fuel).state.sizeReduce k.val) k := by
  have kb : k.val < 8 := by have := k.isLt; omega
  obtain ⟨entry, entryRun, entryPc, entryX20, entryX24, entryMem, entryRegs⟩ :=
    Lazy.run_sweepEntry state k.val kpos kb pc rk
  have bounds := native_prefixBounds hn nle basis fits independent fuel k index
  have target : ∀ col, col < k.val - 1 →
      (rowValue (nativeOuter basis hn fuel).state.ν k col).natAbs ≤ 2 ^ (35 * col + 62) := by
    intro col hc
    have cb := bounds [] ⟨k.val - 1, by omega⟩ (by simp; omega)
    have hcn : col < n := by have := k.isLt; omega
    have := cb.targetCoeff ⟨col, hcn⟩ (by simp only; omega)
    simpa only [List.foldl_nil, rowValue, hcn, dif_pos] using this
  have lazy := lazy_start state entry (nativeOuter basis hn fuel).state k kpos nle before target entryMem
  have frame270 : ∀ index, index < 288 → index ≠ 270 → SlotMemoryEq state entry (workSlot index) := by
    intro index hi hne off ho
    rw [entryMem, if_neg]
    rw [← Lazy.listAddr_zero]
    unfold Lazy.listAddr
    exact (ExactDiv.slots_ne 270 index 0 off (by decide) hi (by decide) ho (Ne.symm hne)).symm
  have entryMemory : ColumnMemory state entry k.val 7 := by
    intro idx hi outside
    exact frame270 idx hi (by rcases outside.1 with h | h <;> omega)
  have entrySweep : SweepRegisters state entry := fun reg h n20 _ n24 =>
    entryRegs reg (by intro e; subst e; simp [MainRegister] at h) n20 n24
  obtain ⟨finish,steps,cycles,run,cost,result⟩ :=
    run_reduceRemaining (nativeOuter basis hn fuel).state k nle bounds
      skip (rowValue (nativeOuter basis hn fuel).state.ν k) k.val entry [] 0 (fun _ => 0) (fun _ => k)
      kpos (by omega) (by simp)
      entryPc (by rw [entrySweep .x18 (by simp [MainRegister]) (by decide) (by decide) (by decide)]; exact rn)
      (by rw [entrySweep .x19 (by simp [MainRegister]) (by decide) (by decide) (by decide)]; exact rk)
      entryX20 entryX24 (by simpa using lazy) (fun h => ⟨by simpa using already h, rfl⟩)
      (oneStored.frame (frame270 282 (by decide) (by decide)))
      (by rw [entrySweep .x2 (by simp [MainRegister]) (by decide) (by decide) (by decide)]; exact sp)
  refine ⟨finish, 5 + steps, 5 + cycles, entryRun.thenDo run, ?_, ?_⟩
  · have e : pricedLazyEntry k.val (k.val - 1) skip = 5 := by
      unfold pricedLazyEntry lazyNoopEntry lazyEntryBudget
      have e1 : k.val - 1 + 1 = k.val := by omega
      cases skip <;> simp [e1]
    omega
  · have r := result
    simp only [List.foldl_nil, reductionFold_all] at r
    exact ⟨r.pc, r.native, r.counter, entrySweep.trans r.registers, entryMemory.trans r.memory⟩

end HermiteSVP.RiscvCandidate.MainExecution
