import RiscvCandidate.PotentialBound
import RiscvCandidate.HexLLLTheory.ReductionInvariant

/-!
Logarithmic iteration fuel for the executable integer LLL reducer at δ = 77/96.
The proof tracks the positive product of the stored leading Gram determinants.
A failed Lovász comparison contracts the product by at least 77/96; every other
outer iteration advances the index. An initial potential below 2^1400 and
at most eight basis vectors therefore need at most 16,808 outer iterations.

The resulting theorem identifies that finite run with upstream's complete
reducer. Arithmetic bounds and implementation by RISC-V instructions are
separate proof obligations; this file does not assert a machine cycle score.
-/

namespace HermiteSVP.RiscvCandidate

/-- The only two kinds of iteration in the Native LLL outer loop. -/
inductive ProgressTrace (dimension : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | refl (potential index : Nat) :
      ProgressTrace dimension potential index potential index 0 0
  | advance {before index after finalIndex steps swaps : Nat}
      (running : index < dimension)
      (rest : ProgressTrace dimension before (index + 1) after finalIndex steps swaps) :
      ProgressTrace dimension before index after finalIndex (steps + 1) swaps
  | swap {before reduced index after finalIndex steps swaps : Nat}
      (running : index < dimension)
      (decay : 96 * reduced ≤ 77 * before)
      (rest : ProgressTrace dimension reduced (max (index - 1) 1) after finalIndex steps swaps) :
      ProgressTrace dimension before index after finalIndex (steps + 1) (swaps + 1)

theorem ProgressTrace.index_balance {n before first after last steps swaps : Nat}
    (trace : ProgressTrace n before first after last steps swaps) :
    steps + first ≤ 2 * swaps + last := by
  induction trace with
  | refl => simp
  | advance running rest ih => omega
  | swap running decay rest ih => omega

theorem ProgressTrace.potential_decay {n before first after last steps swaps : Nat}
    (trace : ProgressTrace n before first after last steps swaps) :
    96 ^ swaps * after ≤ 77 ^ swaps * before := by
  induction trace with
  | refl => simp
  | advance running rest ih => exact ih
  | @swap before reduced index after finalIndex steps swaps running decay rest ih =>
      calc
        96 ^ (swaps + 1) * after = 96 * (96 ^ swaps * after) := by ring
        _ ≤ 96 * (77 ^ swaps * reduced) := Nat.mul_le_mul_left _ ih
        _ = 77 ^ swaps * (96 * reduced) := by ring
        _ ≤ 77 ^ swaps * (77 * before) := Nat.mul_le_mul_left _ decay
        _ = 77 ^ (swaps + 1) * before := by ring

theorem swaps_lt_six_times_bits {before after swaps bits : Nat}
    (initial : before < 2 ^ bits) (positive : 0 < after)
    (decay : 96 ^ swaps * after ≤ 77 ^ swaps * before) : swaps < 6 * bits := by
  by_contra tooMany
  have enough : 6 * bits ≤ swaps := by omega
  let extra := swaps - 6 * bits
  have split : swaps = 6 * bits + extra := by omega
  have canceled : 96 ^ extra * (96 ^ (6 * bits) * after) ≤
      96 ^ extra * (77 ^ (6 * bits) * before) := by
    calc
      _ = 96 ^ swaps * after := by rw [split, pow_add]; ring
      _ ≤ 77 ^ swaps * before := decay
      _ = 77 ^ extra * (77 ^ (6 * bits) * before) := by rw [split, pow_add]; ring
      _ ≤ 96 ^ extra * (77 ^ (6 * bits) * before) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) extra)
  have sixes : 96 ^ (6 * bits) * after ≤ 77 ^ (6 * bits) * before :=
    Nat.le_of_mul_le_mul_left canceled (by positivity)
  have halving : 77 ^ (6 * bits) * 2 ^ bits ≤ 96 ^ (6 * bits) := by
    rw [pow_mul, ← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) bits
  have low : 77 ^ (6 * bits) * (2 ^ bits * after) ≤
      77 ^ (6 * bits) * before := by
    calc
      _ = (77 ^ (6 * bits) * 2 ^ bits) * after := by ring
      _ ≤ 96 ^ (6 * bits) * after := Nat.mul_le_mul_right _ halving
      _ ≤ _ := sixes
  have bound : 2 ^ bits * after ≤ before := Nat.le_of_mul_le_mul_left low (by positivity)
  have : 2 ^ bits ≤ before := (Nat.le_mul_of_pos_right _ positive).trans bound
  omega

theorem ProgressTrace.steps_lt {n before first after last steps swaps bits : Nat}
    (trace : ProgressTrace n before first after last steps swaps)
    (initial : before < 2 ^ bits) (positive : 0 < after) (lastBound : last ≤ n) :
    steps + first < 12 * bits + n := by
  have swapBound := swaps_lt_six_times_bits initial positive trace.potential_decay
  have indexBound := trace.index_balance
  omega

/-- A fuelled loop stops when its transition returns `none`. -/
def loopWithin {State : Type*} (next : State → Option State) : Nat → State → State
  | 0, state => state
  | fuel + 1, state => match next state with
    | none => state
    | some state' => loopWithin next fuel state'

/-- The progress facts needed for the LLL loop; `Good` carries its state
invariants, such as independence and correctness of the stored Gram data. -/
structure ProgressRules {State : Type*} (next : State → Option State)
    (index potential : State → Nat) (dimension : Nat) (Good : State → Prop) : Prop where
  index_le : ∀ state, Good state → index state ≤ dimension
  positive : ∀ state, Good state → 0 < potential state
  step : ∀ state state', Good state → next state = some state' →
    Good state' ∧ index state < dimension ∧
      ((potential state' = potential state ∧ index state' = index state + 1) ∨
        (96 * potential state' ≤ 77 * potential state ∧
          index state' = max (index state - 1) 1))

theorem loopWithin_of_done {State : Type*} (next : State → Option State)
    (state : State) (done : next state = none) (fuel : Nat) :
    loopWithin next fuel state = state := by
  cases fuel <;> simp [loopWithin, done]

theorem loopWithin_add {State : Type*} (next : State → Option State)
    (first second : Nat) (state : State) :
    loopWithin next (first + second) state =
      loopWithin next second (loopWithin next first state) := by
  induction first generalizing state with
  | zero => simp [loopWithin]
  | succ first ih =>
      cases step : next state with
      | none => simp [loopWithin, step, loopWithin_of_done next state step]
      | some state' => simpa [Nat.succ_add, loopWithin, step] using ih state'

theorem ProgressRules.preserves {State : Type*} {next : State → Option State}
    {index potential : State → Nat} {dimension : Nat} {Good : State → Prop}
    (rules : ProgressRules next index potential dimension Good)
    (fuel : Nat) (state : State) (good : Good state) : Good (loopWithin next fuel state) := by
  induction fuel generalizing state with
  | zero => exact good
  | succ fuel ih =>
      cases step : next state with
      | none => simpa [loopWithin, step] using good
      | some state' => simpa [loopWithin, step] using ih state' (rules.step _ _ good step).1

theorem ProgressRules.trace_or_done {State : Type*} {next : State → Option State}
    {index potential : State → Nat} {dimension : Nat} {Good : State → Prop}
    (rules : ProgressRules next index potential dimension Good)
    (fuel : Nat) (state : State) (good : Good state) :
    next (loopWithin next fuel state) = none ∨ ∃ swaps,
      ProgressTrace dimension (potential state) (index state)
        (potential (loopWithin next fuel state)) (index (loopWithin next fuel state)) fuel swaps := by
  induction fuel generalizing state with
  | zero => exact .inr ⟨0, .refl _ _⟩
  | succ fuel ih =>
      cases step : next state with
      | none => exact .inl (by simp [loopWithin, step])
      | some state' =>
          obtain ⟨good', running, progress⟩ := rules.step _ _ good step
          rcases ih state' good' with done | ⟨swaps, trace⟩
          · exact .inl (by simpa [loopWithin, step] using done)
          · right
            rcases progress with ⟨same, advance⟩ | ⟨decay, backwards⟩
            · refine ⟨swaps, ?_⟩
              rw [same, advance] at trace
              simpa [loopWithin, step] using ProgressTrace.advance running trace
            · refine ⟨swaps + 1, ?_⟩
              rw [backwards] at trace
              simpa [loopWithin, step] using ProgressTrace.swap running decay trace

/-- A loop with LLL's exact progress laws cannot exhaust this logarithmic fuel
budget while still running. No bound by the numeric value of the potential is
used. -/
theorem ProgressRules.log_fuel_finishes {State : Type*} {next : State → Option State}
    {index potential : State → Nat} {dimension : Nat} {Good : State → Prop}
    (rules : ProgressRules next index potential dimension Good)
    (bits : Nat) (state : State) (good : Good state)
    (initial : potential state < 2 ^ bits) :
    next (loopWithin next (12 * bits + dimension) state) = none := by
  rcases rules.trace_or_done (12 * bits + dimension) state good with done | ⟨swaps, trace⟩
  · exact done
  · have valid := rules.preserves (12 * bits + dimension) state good
    have bound := trace.steps_lt initial (rules.positive _ valid) (rules.index_le _ valid)
    omega

theorem ProgressRules.log_fuel_stable {State : Type*} {next : State → Option State}
    {index potential : State → Nat} {dimension : Nat} {Good : State → Prop}
    (rules : ProgressRules next index potential dimension Good)
    (bits : Nat) (state : State) (good : Good state)
    (initial : potential state < 2 ^ bits) (extra : Nat) :
    loopWithin next (12 * bits + dimension + extra) state =
      loopWithin next (12 * bits + dimension) state := by
  rw [loopWithin_add]
  exact loopWithin_of_done _ _ (rules.log_fuel_finishes bits state good initial) extra

open Hex Hex.Internal

private theorem foldl_mul_pull {α : Type*} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun acc i => acc * f i) a =
      a * xs.foldl (fun acc i => acc * f i) 1 := by
  induction xs generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (a * f x), ih (1 * f x), Nat.one_mul, Nat.mul_assoc]

private theorem foldl_mul_congr {α : Type*} (xs : List α) (f g : α → Nat)
    (heq : ∀ i ∈ xs, f i = g i) (a : Nat) :
    xs.foldl (fun acc i => acc * f i) a = xs.foldl (fun acc i => acc * g i) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [heq x List.mem_cons_self]
    exact ih (fun i hi => heq i (List.mem_cons.mpr (Or.inr hi))) _

private theorem foldl_mul_ratio {α : Type*} {xs : List α} (nodup : xs.Nodup)
    {k : α} (member : k ∈ xs) (f g : α → Nat) (p q : Nat)
    (same : ∀ i ∈ xs, i ≠ k → f i = g i) (ratio : p * g k ≤ q * f k) (a : Nat) :
    p * xs.foldl (fun acc i => acc * g i) a ≤
      q * xs.foldl (fun acc i => acc * f i) a := by
  induction xs generalizing a with
  | nil => exact absurd member List.not_mem_nil
  | cons x rest ih =>
    have head_not_mem := (List.nodup_cons.mp nodup).1
    have rest_nodup := (List.nodup_cons.mp nodup).2
    simp only [List.foldl_cons]
    by_cases hx : x = k
    · subst x
      have rest_same : ∀ i ∈ rest, f i = g i := fun i hi =>
        same i (List.mem_cons.mpr (.inr hi)) (fun h => head_not_mem (h ▸ hi))
      rw [foldl_mul_pull rest g (a * g k), foldl_mul_pull rest f (a * f k),
        ← foldl_mul_congr rest f g rest_same 1]
      calc
        _ = (a * rest.foldl (fun acc i => acc * f i) 1) * (p * g k) := by ring
        _ ≤ (a * rest.foldl (fun acc i => acc * f i) 1) * (q * f k) :=
          Nat.mul_le_mul_left _ ratio
        _ = _ := by ring
    · have rest_member : k ∈ rest := by
        rcases List.mem_cons.mp member with h | h
        · exact False.elim (hx h.symm)
        · exact h
      rw [← same x List.mem_cons_self hx]
      exact ih rest_nodup rest_member
        (fun i hi => same i (List.mem_cons.mpr (.inr hi))) (a * f x)

/-- The integer Lovász failure at δ = 77/96 contracts the changed determinant
slot by at least that ratio. Integer division can only make the slot smaller. -/
theorem swapStep_pivot_ratio {n m : Nat} (s : LLLState n m) (k : Nat)
    (hk0 : 0 < k) (hk : k < n)
    (positive : 0 < s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩)
    (failed :
      (96 : Int) *
          ((s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ : Int) *
              (s.d.get ⟨k - 1,
                Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)⟩ : Int) +
            ((s.ν.getRow ⟨k, hk⟩).get
                ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) ^ 2) <
        77 * (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ : Int) ^ 2) :
    96 * (s.swapStep k).d.get ⟨k, Nat.lt_succ_of_lt hk⟩ ≤
      77 * s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ := by
  rw [LLLState.swapStep_d_pivot s k hk hk0]
  let d : Int := s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩
  let a : Int := (s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ : Int) *
      (s.d.get ⟨k - 1,
        Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)⟩ : Int) +
      ((s.ν.getRow ⟨k, hk⟩).get
          ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) ^ 2
  have dpos : 0 < d := by dsimp [d]; exact_mod_cast positive
  have anonneg : 0 ≤ a := by dsimp [a]; positivity
  have divnonneg : 0 ≤ a / d := Int.ediv_nonneg anonneg (le_of_lt dpos)
  have floor : ((a / d).toNat : Int) * d ≤ a := by
    rw [Int.toNat_of_nonneg divnonneg]
    exact Int.ediv_mul_le _ (ne_of_gt dpos)
  have ratio : 96 * ((a / d).toNat : Int) ≤ 77 * d := by
    apply Int.le_of_mul_le_mul_right (a := d)
    · calc
        _ = 96 * (((a / d).toNat : Int) * d) := by ring
        _ ≤ 96 * a := mul_le_mul_of_nonneg_left floor (by norm_num)
        _ ≤ 77 * d ^ 2 := le_of_lt failed
        _ = _ := by ring
    · exact dpos
  dsimp [a, d] at ratio
  exact_mod_cast ratio

/-- Only one factor in the stored LLL potential changes in a swap. -/
theorem swapStep_potential_ratio {n m : Nat} (s : LLLState n m) (k : Nat)
    (hk0 : 0 < k) (hk : k < n)
    (pivot : 96 * (s.swapStep k).d.get ⟨k, Nat.lt_succ_of_lt hk⟩ ≤
      77 * s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) :
    96 * (s.swapStep k).potential ≤ 77 * s.potential := by
  have offPivot : ∀ (i : Nat) (hi : i < n + 1), i ≠ k →
      (s.swapStep k).d.get ⟨i, hi⟩ = s.d.get ⟨i, hi⟩ := by
    intro i hi hik
    unfold LLLState.swapStep
    rw [dif_pos hk, dif_pos hk0]
    exact _root_.Vector.getElem_set_ne (Nat.lt_succ_of_lt hk) hi (fun h => hik h.symm)
  unfold LLLState.potential
  rw [Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  let i₀ : Fin (n - 1) := ⟨k - 1, by omega⟩
  let f : Fin (n - 1) → Nat := fun i =>
    s.d.get ⟨i.val + 1,
      Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1))⟩
  let g : Fin (n - 1) → Nat := fun i =>
    (s.swapStep k).d.get ⟨i.val + 1,
      Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1))⟩
  have same : ∀ i ∈ List.finRange (n - 1), i ≠ i₀ → f i = g i := by
    intro i _ hi
    have different : i.val + 1 ≠ k := by
      intro eq
      apply hi
      apply Fin.eq_of_val_eq
      dsimp [i₀]
      omega
    exact (offPivot _ _ different).symm
  apply foldl_mul_ratio (List.nodup_finRange _) (List.mem_finRange i₀) f g 96 77 same
  have idx : (⟨i₀.val + 1,
      Nat.succ_lt_succ (Nat.lt_of_lt_of_le i₀.isLt (Nat.sub_le n 1))⟩ : Fin (n + 1)) =
      ⟨k, Nat.lt_succ_of_lt hk⟩ := by apply Fin.eq_of_val_eq; dsimp [i₀]; omega
  dsimp only [f, g]
  rw [idx]
  exact pivot


private theorem foldl_mul_pos {α : Type*} (xs : List α) (f : α → Nat) (a : Nat)
    (ha : 0 < a) (hpos : ∀ i ∈ xs, 0 < f i) :
    0 < xs.foldl (fun acc i => acc * f i) a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hpos x List.mem_cons_self)
    · exact fun i hi => hpos i (List.mem_cons.mpr (.inr hi))

theorem valid_d_pos {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent)
    (i : Nat) (positive : 0 < i) (bound : i ≤ n) :
    0 < s.d.get ⟨i, Nat.lt_succ_of_le bound⟩ := by
  rw [valid.d_eq]
  have predecessor : i - 1 < n := by omega
  have step := independent ⟨i - 1, predecessor⟩
  have eq : i - 1 + 1 = i := by omega
  change 0 < GramSchmidt.Int.gramDet s.b (i - 1 + 1) _ at step
  rw [GramSchmidt.Int.gramDet_subst_val s.b (i - 1 + 1) i _ _ eq] at step
  exact step

theorem valid_potential_pos {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) : 0 < s.potential := by
  unfold LLLState.potential
  rw [Fin.foldl_eq_finRange_foldl]
  apply foldl_mul_pos _ _ _ Nat.one_pos
  intro i _
  apply valid_d_pos s valid independent
  · omega
  · have := i.isLt; omega

/-- State and index of the integer LLL outer loop, with the same index bounds
as `Hex.Internal.lllLoop`. -/
structure NativePosition (n m : Nat) where
  state : LLLState n m
  index : Nat
  index_pos : 1 ≤ index
  index_le : index ≤ n

/-- One exact outer iteration of the vendored native reducer at δ = 77/96.
`none` is returned exactly when its final index has been reached. -/
def nativeNext {n m : Nat} (position : NativePosition n m) : Option (NativePosition n m) :=
  let s := position.state
  let k := position.index
  if done : k = n then none
  else
    have hlt : k < n := Nat.lt_of_le_of_ne position.index_le done
    have hkm1lt : k - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hlt
    let reduced := s.sizeReduce k
    let prev := reduced.d.get ⟨k - 1, Nat.lt_succ_of_lt hkm1lt⟩
    let pivot := reduced.d.get ⟨k, Nat.lt_succ_of_lt hlt⟩
    let next := reduced.d.get ⟨k + 1, Nat.succ_lt_succ hlt⟩
    let coeff := (reduced.ν.getRow ⟨k, hlt⟩).get ⟨k - 1, hkm1lt⟩
    if (96 : Int) * ((next : Int) * (prev : Int) + coeff ^ 2) ≥ 77 * (pivot : Int) ^ 2 then
      some ⟨reduced, k + 1, by omega, by omega⟩
    else
      some ⟨reduced.swapStep k, max (k - 1) 1, by omega, by
        have := position.index_pos; have := position.index_le; omega⟩

def NativePosition.Good {n m : Nat} (position : NativePosition n m) : Prop :=
  position.state.Valid ∧ position.state.b.independent

/-- All logarithmic progress assumptions are theorems of the actual native
state update; they are not extra algorithm assumptions. -/
theorem nativeProgressRules {n m : Nat} :
    ProgressRules (@nativeNext n m) NativePosition.index
      (fun position => position.state.potential) n NativePosition.Good := by
  constructor
  · intro position _; exact position.index_le
  · intro position good; exact valid_potential_pos _ good.1 good.2
  · intro position position' good step
    rcases position with ⟨s, k, hk, hkn⟩
    have valid : s.Valid := good.1
    have independent : s.b.independent := good.2
    by_cases done : k = n
    · simp [nativeNext, done] at step
    · have running : k < n := by omega
      have reducedValid := LLLState.sizeReduce_valid s k valid
      have reducedIndependent := LLLState.sizeReduce_independent s k independent valid reducedValid
      have samePotential := LLLState.sizeReduce_potential s k
      simp only [nativeNext, done, ↓reduceDIte] at step
      split at step
      · cases Option.some.inj step
        exact ⟨⟨reducedValid, reducedIndependent⟩, running, .inl ⟨samePotential, rfl⟩⟩
      · rename_i failed
        have pivotPositive := valid_d_pos (s.sizeReduce k) reducedValid reducedIndependent k
          (by omega) (by omega)
        have pivotRatio := swapStep_pivot_ratio (s.sizeReduce k) k (by omega) running
          pivotPositive (by push Not at failed; exact failed)
        have ratio := swapStep_potential_ratio (s.sizeReduce k) k (by omega) running pivotRatio
        rw [samePotential] at ratio
        cases Option.some.inj step
        exact ⟨⟨LLLState.swapStep_valid _ _ reducedIndependent reducedValid,
          LLLState.swapStep_independent _ _ reducedIndependent reducedValid (by omega) running⟩,
          running, .inr ⟨ratio, rfl⟩⟩


/-- The transition formulation executes exactly the vendored `lllLoop`.
It merely retains the final Gram data and index instead of projecting its basis. -/
theorem nativeLoop_eq {n m : Nat} (position : NativePosition n m) (fuel : Nat) :
    lllLoop position.state position.index (77 / 96) (by norm_num) (by norm_num)
      position.index_pos position.index_le fuel =
      (loopWithin nativeNext fuel position).state.b := by
  induction fuel generalizing position with
  | zero => rfl
  | succ fuel ih =>
      rcases position with ⟨s, k, hk, hkn⟩
      rw [lllLoop]
      by_cases done : k = n
      · simp [loopWithin, nativeNext, done]
      · simp only [loopWithin, nativeNext, done, ↓reduceDIte]
        have numerator : (77 / 96 : Rat).num = 77 := by norm_num
        have denominator : (77 / 96 : Rat).den = 96 := by norm_num
        simp only [numerator, denominator]
        have cast (x : Nat) : Int.ofNat x = (x : Int) := rfl
        simp only [cast]
        norm_num only
        split
        · exact ih ⟨s.sizeReduce k, k + 1, by omega, by omega⟩
        · exact ih ⟨(s.sizeReduce k).swapStep k, max (k - 1) 1, by omega, by omega⟩

/-- Native LLL at δ=77/96 stabilizes after a number of outer iterations linear
in the bit length of the initial potential. -/
theorem nativeLoop_log_fuel_stable {n m : Nat} (position : NativePosition n m)
    (good : position.Good) (bits : Nat) (initial : position.state.potential < 2 ^ bits)
    (extra : Nat) :
    lllLoop position.state position.index (77 / 96) (by norm_num) (by norm_num)
        position.index_pos position.index_le (12 * bits + n + extra) =
      lllLoop position.state position.index (77 / 96) (by norm_num) (by norm_num)
        position.index_pos position.index_le (12 * bits + n) := by
  rw [nativeLoop_eq position, nativeLoop_eq position]
  rw [nativeProgressRules.log_fuel_stable bits position good initial extra]

/-- Replacing upstream's much larger termination fuel by the logarithmic
budget does not change the resulting basis. -/
theorem nativeLoop_log_fuel_eq_aux {n m : Nat} (s : LLLState n m) (hn : 1 ≤ n)
    (valid : s.Valid) (independent : s.b.independent)
    (bits : Nat) (initial : s.potential < 2 ^ bits) :
    lllLoop s 1 (77 / 96) (by norm_num) (by norm_num) (by omega) hn (12 * bits + n) =
      lllAux s 1 (77 / 96) (by norm_num) (by norm_num) (by omega) hn := by
  let position : NativePosition n m := ⟨s, 1, by omega, hn⟩
  have short := nativeLoop_log_fuel_stable position ⟨valid, independent⟩ bits initial (lllFuel s)
  have long := LLLState.lllLoop_fuel_sufficient s (77 / 96) (by norm_num) (by norm_num)
    hn valid independent (fuel' := 12 * bits + n + lllFuel s) (by omega)
  exact short.symm.trans long.symm


/-- For the challenge's maximum dimension and 1400-bit initial potential,
16,808 iterations suffice for the same result as upstream's complete reducer.
This bounds outer iterations; it is not yet a bound on RISC-V instruction cycles. -/
theorem nativeLoop_16808_eq_aux {n m : Nat} (s : LLLState n m)
    (hn : 1 ≤ n) (nle : n ≤ 8) (valid : s.Valid) (independent : s.b.independent)
    (initial : s.potential < 2 ^ 1400) :
    lllLoop s 1 (77 / 96) (by norm_num) (by norm_num) (by omega) hn 16808 =
      lllAux s 1 (77 / 96) (by norm_num) (by norm_num) (by omega) hn := by
  let position : NativePosition n m := ⟨s, 1, by omega, hn⟩
  have stable := nativeLoop_log_fuel_stable position ⟨valid, independent⟩ 1400 initial (8 - n)
  have fuel_eq : 12 * 1400 + n + (8 - n) = 16808 := by omega
  rw [fuel_eq] at stable
  exact stable.trans (nativeLoop_log_fuel_eq_aux s hn valid independent 1400 initial)

end HermiteSVP.RiscvCandidate
