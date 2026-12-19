import Submission.Bkz.BkzEnumExecution
import Submission.BkzMath.BkzMathBridge
import Submission.CellRiscv64Core
import Submission.CellOuter64Output
import DeterministicCertificate

/-!
# RV64IM Execution Proof for the BKZ Coroutine (`blk00..blk02`, `blk20..blk22`) & End-to-End `RiscvPrefixCertificate`

Composes:
1. Transported initial base startup + `Initializer64` + `CellOuter64.native_run_at` (`0 → 2989 → 3524`),
2. Control blocks `0..2` (`bkz_entry`, `bkz_pos_loop`, `bkz_block_setup`) and `20..22`
   (`bkz_no_improve`, `bkz_tour_end`, `bkz_exit`),
3. Exact enumeration blocks `3..15` (`BkzEnumExecution.bkz_enum_at`),
4. Parameterized insertion specification `InsertSpec` matching
   `HermiteSVP.Bkz.InsertExecution.bkz_insert_and_reenter_at` verbatim,
5. Transported re-entry `Initializer64` + `CellOuter64.native_run_at` (`337 → 2989 → 3524`),
6. Transported output epilogue `CellOuter64.output_wide_at` (`5084 → 2990 → HALT`),
to discharge `HermiteSVP.RiscvPrefixCertificate` for every admitted `(n, β, T, γ)` tuple!
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

namespace HermiteSVP.Bkz.CoroutineExecution

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 CellLayout64 CellHeap64 CellControl64 CellPlan64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution

/-! ## Section 1: Parameterized `InsertSpec` & Pure Mathematical Bridges -/

/-- Exact specification of blocks `16..19` (`bkz_insert_copy_neg` through `bkz_reenter_lll`),
matching `HermiteSVP.Bkz.InsertExecution.bkz_insert_and_reenter_at` verbatim. -/
structure InsertSpec (cfg : BkzConfig) (regions : Option MemoryRegions) (heap k : Nat) : Prop where
  run : ∀ {tour pos s B0 pairCap : Nat}
    (_hs1 : 1 ≤ s) (_hsβ : s ≤ cfg.beta) (hstop : pos + s ≤ k)
    (b : Hex.Matrix Int k k) (z : Fin s → Int),
    (∀ u : Fin s, ∀ col : Fin k, ((b.row ⟨pos + u.val, by omega⟩)[col.val]'col.isLt).natAbs ≤ B0) →
    max 1 (∑ u : Fin s, (z u).natAbs) * B0 < 2 ^ (32 * 2) →
    ∑ u : Fin s, (z u).natAbs < 2 ^ 60 →
    (∀ c ≤ ∑ u : Fin s, (z u).natAbs, pairFuel c ≤ pairCap) →
    ∀ {baseCells : Cell → Int} {words : BkzWord → Word},
    (∀ i j : Fin k, baseCells (CellStaging64.basis i.val j.val) = (b.row i)[j.val]'j.isLt) →
    (∀ u : Fin s, words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (z u)) →
    ∀ (s0 : State),
    s0.pc = pcAt IDX_INSERT_COPY_NEG →
    s0.getReg .x29 = BitVec.ofNat 64 heap →
    s0.getReg .x30 = BitVec.ofNat 64 k →
    s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
    s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour →
    s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
    s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
    CellHeap64.Realizes s0 heap baseCells →
    (∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w) →
    let bOut := euclideanInsert b pos (pos + s) (fun u => z ⟨u.val, by omega⟩)
    ∃ (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ s * (k * 167 + 60) + (s - 1) * (pairCap * (k * 1160 + 120) + 40) + 52 ∧
      cycles ≤ s * (k * 171 + 60) + (s - 1) * (pairCap * (k * 1170 + 130) + 40) + 52 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ i j : Fin k, baseCells' (CellStaging64.basis i.val j.val) = (bOut.row i)[j.val]'j.isLt) ∧
      (∀ c : Cell, c.kind = .constant → baseCells' c = baseCells c) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      words' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour ∧
      words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
      words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k

/-! ### Constant Preservation Across `Initializer64` and `CellController64.run` -/

theorem initializer_constant_any (values : Heap) (n : Nat) (c : Cell) (hc : c.kind = .constant) :
    executeCalls ((Initializer64.plan n).map liftCall) values c = values c := by
  apply executeCalls_frame
  intro call member
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  rw [lift_target]
  have apart : ∀ cell : Initializer64.Cell, c ≠ cell.toLayout := fun cell h => by
    cases cell <;> rw [h] at hc <;> simp [Initializer64.Cell.toLayout] at hc
  exact apart original.target

private theorem column_constant_any (heap : Heap) (n j : Nat) (c : Cell) (hc : c.kind = .constant) :
    CellReduction64.reducedColumn heap n j c = heap c := by
  unfold CellReduction64.reducedColumn
  have hneW : c.kind ≠ .wide := by rw [hc]; decide
  have hneAB : c.kind ≠ .activeBasis := by rw [hc]; decide
  have hneAN : c.kind ≠ .activeNu := by rw [hc]; decide
  have hneQ : c ≠ CellReduction64.quotient := by intro h; rw [h] at hc; simp [CellReduction64.quotient] at hc
  split
  · rw [CellReduction64.takenPlan, executeCalls_append,
      CellReduction64.update_frame _ n j c hneW hneAB hneAN,
      CellReduction64.quotient_frame _ j c hneW hneQ]
    exact CellReduction64.guard_frame heap j c hneW
  · exact CellReduction64.guard_frame heap j c hneW

private theorem columns_constant_any (heap : Heap) (n count : Nat) (c : Cell) (hc : c.kind = .constant) :
    CellReductionRow64.columns heap n count c = heap c := by
  induction count generalizing heap with
  | zero => rfl
  | succ count ih => rw [CellReductionRow64.columns_succ, ih, column_constant_any _ _ _ c hc]

private theorem phase_constant_any (heap : Heap) (n k : Nat) (c : Cell) (hc : c.kind = .constant) :
    CellReductionRow64.phase heap n k c = heap c := by
  have hneAB : c.kind ≠ .activeBasis := by rw [hc]; decide
  have hneAN : c.kind ≠ .activeNu := by rw [hc]; decide
  rw [CellReductionRow64.phase,
    CellStaging64.commit_frame _ k n c
      (fun j _ h => by rw [h] at hc; simp [CellStaging64.basis] at hc)
      (fun j _ h => by rw [h] at hc; simp [CellStaging64.nu] at hc),
    columns_constant_any _ _ _ c hc]
  exact CellStaging64.stage_frame heap k n c hneAB hneAN

private theorem lovasz_constant_any (heap : Heap) (k : Nat) (c : Cell) (hc : c.kind = .constant) :
    CellLovasz64.state heap k c = heap c :=
  CellLovasz64.frame heap k c (by rw [hc]; decide)

private theorem swap_constant_any (heap : Heap) (n k : Nat) (c : Cell) (hc : c.kind = .constant) :
    CellSwap64.state heap n k c = heap c := by
  have hneW : c.kind ≠ .wide := by rw [hc]; decide
  have hneSvK : c.kind ≠ .saved := by rw [hc]; decide
  have hneB : c.kind ≠ .basis := by rw [hc]; decide
  have hneN : c.kind ≠ .nu := by rw [hc]; decide
  have hneD : c ≠ CellSwap64.determinant k := by intro h; rw [h] at hc; simp [CellSwap64.determinant] at hc
  have hneSv5 : c ≠ CellSwap64.saved 5 := by intro h; rw [h] at hc; simp [CellSwap64.saved] at hc
  rw [CellSwap64.state_parts, executeCall_frame _ _ c (by simpa [Call.target] using hneD),
    CellSwap64.tails_frame _ n k c hneN hneW hneSv5,
    CellSwap64.coordinates_frame _ .nu k (k - 1) c hneN hneW,
    CellSwap64.coordinates_frame _ .basis k n c hneB hneW]
  exact CellSwap64.prepare_frame heap k c hneSvK hneW

theorem controller_constant_any (heap : Heap) (n k fuel : Nat) (c : Cell) (hc : c.kind = .constant) :
    (CellController64.run heap n k fuel).1 c = heap c := by
  induction fuel generalizing heap k with
  | zero => rfl
  | succ fuel ih =>
    unfold CellController64.run
    split
    · dsimp only
      split
      · rw [ih, swap_constant_any _ _ _ c hc, lovasz_constant_any _ _ c hc, phase_constant_any _ _ _ c hc]
      · rw [ih, lovasz_constant_any _ _ c hc, phase_constant_any _ _ _ c hc]
    · rfl

/-! ### Exact `CountedReachable → Hex.lllNative` Bridge -/

private theorem countedReachable_lllLoop {n : Nat} {basis : Hex.Matrix Int n n}
    {passes swaps k : Nat} {s : Hex.Internal.LLLState n n}
    (hn : 1 ≤ n)
    (hc : LLLBounds.CountedReachable basis passes swaps k s)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (fuel : Nat) :
    Hex.Internal.lllLoop (Hex.Internal.LLLState.ofBasis basis) 1 (3 / 4) (by norm_num) (by norm_num)
      le_rfl hn (passes + fuel) =
    Hex.Internal.lllLoop s k (3 / 4) (by norm_num) (by norm_num) hk1 hkn fuel := by
  induction hc generalizing fuel with
  | initial =>
    simp only [Nat.zero_add]; rfl
  | @advance s0 passes0 swaps0 kFin hpos before hlov ih =>
    have hsplit : passes0 + 1 + fuel = passes0 + (fuel + 1) := by omega
    rw [hsplit, ih (by omega) (by omega) (fuel + 1)]
    have hne : kFin.val ≠ n := Nat.ne_of_lt kFin.isLt
    rw [Hex.Internal.lllLoop, dite_eq_right hne]
    dsimp only
    split_ifs with actual
    · rfl
    · exfalso; apply actual; norm_num
      simpa [LLLBounds.Lovasz, LLLBounds.D, LLLBounds.Nu, Fin.castSucc, Fin.castAdd, Fin.castLE,
        Fin.succ, Hex.GramSchmidt.prevRow] using hlov
  | @swap s0 passes0 swaps0 kFin hpos before hfail ih =>
    have hsplit : passes0 + 1 + fuel = passes0 + (fuel + 1) := by omega
    rw [hsplit, ih (by omega) (by omega) (fuel + 1)]
    have hne : kFin.val ≠ n := Nat.ne_of_lt kFin.isLt
    rw [Hex.Internal.lllLoop, dite_eq_right hne]
    dsimp only
    split_ifs with actual
    · exfalso; apply hfail; norm_num at actual
      simpa [LLLBounds.Lovasz, LLLBounds.D, LLLBounds.Nu, Fin.castSucc, Fin.castAdd, Fin.castLE,
        Fin.succ, Hex.GramSchmidt.prevRow] using actual
    · rfl

theorem countedReachable_eq_lllNative {n : Nat} {basis : Hex.Matrix Int n n}
    {passes swaps : Nat} {s : Hex.Internal.LLLState n n}
    (hn : 1 ≤ n) (hind : basis.independent)
    (hc : LLLBounds.CountedReachable basis passes swaps n s) :
    s.b = Hex.lllNative basis (3 / 4) (by norm_num) (by norm_num) hn := by
  let f := Hex.Internal.lllFuel (Hex.Internal.LLLState.ofBasis basis)
  have hf_pos : 0 < f := by
    unfold f Hex.Internal.lllFuel; positivity
  have h1 := countedReachable_lllLoop hn hc hn le_rfl f
  have h2 := Hex.Internal.LLLState.lllLoop_fuel_sufficient (Hex.Internal.LLLState.ofBasis basis)
    (3 / 4) (by norm_num) (by norm_num) hn (HexLLLTheory.LLLState.ofBasis_valid basis) hind
    (fuel' := passes + f) (Nat.le_add_left f passes)
  have h3 : Hex.Internal.lllLoop s n (3 / 4) (by norm_num) (by norm_num) hn le_rfl f = s.b := by
    obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf_pos)
    rw [hf', Hex.Internal.lllLoop, dite_eq_left rfl]
  rw [h3] at h1
  unfold Hex.lllNative Hex.Internal.lllAux
  exact h1.symm.trans h2.symm

/-! ### Post-Insertion `EntryBound` and `InsertSpec` Bounds for Any Optimal Short Vector `z` -/

theorem postInsert_bounds_of_short {p k beta : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (3 / 4) (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hlen : stop - start ≤ beta) (hβ36 : beta ≤ 36)
    (z : Fin (stop - start) → Int) (hz_ne : z ≠ 0)
    (hz_le : blockClearedNorm sState start stop hstop z ≤
      blockClearedNorm sState start stop hstop (blockUnit0 start stop))
    (hz42 : ∀ u : Fin (stop - start), |z u| < (2 : Int) ^ 42)
    (hcheck : postInsertBoundCheck p k beta (2 ^ 48) = true) :
    let B0 := Nat.sqrt (2 ^ (k - 1) * k * (2 ^ riscvDimensionEntryBits p) ^ 2)
    (∀ u : Fin (stop - start), ∀ col : Fin k,
      ((sState.b.row ⟨start + u.val, by omega⟩)[col.val]'col.isLt).natAbs ≤ B0) ∧
    max 1 (∑ u : Fin (stop - start), (z u).natAbs) * B0 < 2 ^ (32 * 2) ∧
    ∑ u : Fin (stop - start), (z u).natAbs < 2 ^ 60 ∧
    (∀ c ≤ ∑ u : Fin (stop - start), (z u).natAbs, pairFuel c ≤ 122) ∧
    TargetBounds.EntryBound (euclideanInsert sState.b start stop z) := by
  let s := stop - start
  let sMax : Nat := min k beta
  let bits := riscvDimensionEntryBits p
  let Z : Nat := Nat.sqrt (9 ^ (sMax - 1) / 2 ^ (sMax - 1))
  let B0 : Nat := Nat.sqrt (2 ^ (k - 1) * k * (2 ^ bits) ^ 2)
  have hs_le : s ≤ sMax := Nat.le_min.mpr ⟨by omega, hlen⟩
  have hcheck_lt :
      sMax * sMax * 9 ^ (sMax - 1) * 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 <
        2 ^ (sMax - 1) * (2 ^ 48) ^ 2 := by
    simpa [postInsertBoundCheck, sMax, bits] using hcheck
  have hZ_sq : Z ^ 2 * 2 ^ (sMax - 1) ≤ 9 ^ (sMax - 1) := by
    have h1 : Z * Z ≤ 9 ^ (sMax - 1) / 2 ^ (sMax - 1) := Nat.sqrt_le _
    rw [pow_two]
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 2) _)).mp h1
  have hB0_sq : B0 ^ 2 ≤ 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by
    rw [pow_two]; exact Nat.sqrt_le _
  -- Step 1: `∀ u, (z u).natAbs ≤ Z` from `suffix_coord_bound` at `r = 0`.
  have hZ_bound : ∀ u : Fin s, (z u).natAbs ≤ Z := by
    intro u
    have hinit_eq : blockClearedNorm sState start stop hstop (blockUnit0 start stop) =
        blockWeight sState start stop hstop ⟨0, by omega⟩ *
          (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2 := by
      have htel := rvTelFactor_pos sState hvalid hind start stop hstop
      rw [← rvTelFactor_mul_rvClearedNorm, ← rvTelFactor_mul_rvWeight, mul_assoc]
      rw [rvClearedNorm_unit0 sState hvalid hind start stop (by omega) hstop]
    have hsuf_le : suffixClearedNorm sState start stop hstop 0 z ≤
        blockWeight sState start stop hstop ⟨0, by omega⟩ *
          (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2 := by
      have h0 : suffixClearedNorm sState start stop hstop 0 z = blockClearedNorm sState start stop hstop z := by
        unfold suffixClearedNorm blockClearedNorm
        have hall : Finset.univ.filter (fun v : Fin s => 0 ≤ v.val) = Finset.univ := by ext v; simp
        rw [hall]
      rw [h0, ← hinit_eq]; exact hz_le
    have hcb := suffix_coord_bound sState hvalid hind (δ := 3 / 4) (by norm_num) (by norm_num)
      hred start stop hstart hstop 0 z hsuf_le u (Nat.zero_le _)
    have hα_eq : (((1 : Rat) / ((3 : Rat) / 4 - 1 / 4) : Rat) : ℝ) = 2 := by norm_num
    rw [hα_eq] at hcb
    have hpow_le : (3 / 2 : ℝ) ^ (s - 1 - u.val) ≤ (3 / 2 : ℝ) ^ (s - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have heq_b : (3 / 2 : ℝ) ^ (s - 1) * Real.sqrt ((2 : ℝ) ^ (s - 1)) = enumCoordBound s 2 := by
      have hsq : ∀ t : Nat, Real.sqrt ((2 : ℝ) ^ t) = (Real.sqrt 2) ^ t := fun t => by
        induction t with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
      unfold enumCoordBound; rw [mul_pow, hsq]
    have hcb' : |(z u : ℝ)| ≤ enumCoordBound s 2 :=
      hcb.trans ((mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)).trans_eq heq_b)
    have hsq_real : (((z u).natAbs : Nat) : ℝ) ^ 2 ≤ (9 / 2 : ℝ) ^ (sMax - 1) := by
      have habs_cast : (((z u).natAbs : Nat) : ℝ) = |(z u : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs_cast]
      have h1 : |(z u : ℝ)| ^ 2 ≤ (enumCoordBound s 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcb' 2
      have h2 : (enumCoordBound s 2) ^ 2 = (9 / 2 : ℝ) ^ (s - 1) := by
        unfold enumCoordBound
        rw [← pow_mul, mul_comm (s - 1) 2, pow_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h3 : (9 / 2 : ℝ) ^ (s - 1) ≤ (9 / 2 : ℝ) ^ (sMax - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact (h1.trans_eq h2).trans h3
    have hmul_real : (((z u).natAbs ^ 2 * 2 ^ (sMax - 1) : Nat) : ℝ) ≤ ((9 ^ (sMax - 1) : Nat) : ℝ) := by
      push_cast
      have hden : (0 : ℝ) < (2 : ℝ) ^ (sMax - 1) := by positivity
      have h := mul_le_mul_of_nonneg_right hsq_real hden.le
      rw [div_pow, div_mul_cancel₀ _ hden.ne'] at h; exact h
    have hmul_nat : (z u).natAbs ^ 2 * 2 ^ (sMax - 1) ≤ 9 ^ (sMax - 1) := by exact_mod_cast hmul_real
    have hdiv_nat : (z u).natAbs * (z u).natAbs ≤ 9 ^ (sMax - 1) / 2 ^ (sMax - 1) := by
      rw [← pow_two]; exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 2) _)).mpr hmul_nat
    exact Nat.le_sqrt.mpr hdiv_nat
  -- Step 2: Tour-independent row norm bound `bkzRowNorm sState.b r ≤ 2^(k-1) * A0`.
  have hind0 := bkzFromBasis_independent basis hinput.1
  let A₀ : Int := (k : Int) * ((2 : Int) ^ bits) ^ 2
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ A₀ := inputBasis_rowNorm_le basis hinput
  have hM : ∀ r : Fin k, bkzRowNorm sState.b r ≤ (2 : Int) ^ (k - 1) * A₀ := fun r =>
    lll_reduced_rowNorm_le_threeQuarters (bkzFromBasis basis) sState.b hind0 hlattice A₀ hA₀ hred r
  have hB0_all : ∀ r col : Fin k, ((sState.b.row r)[col.val]'col.isLt).natAbs ≤ B0 := by
    intro r col
    have hsq_int : ((sState.b.row r)[col.val]'col.isLt) ^ 2 ≤ (2 : Int) ^ (k - 1) * A₀ :=
      (Finset.single_le_sum (f := fun c : Fin k => ((sState.b.row r)[c.val]'c.isLt) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ col)).trans (hM r)
    have hsq_nat : ((sState.b.row r)[col.val]'col.isLt).natAbs * ((sState.b.row r)[col.val]'col.isLt).natAbs ≤
        2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by
      have hcast : ((((sState.b.row r)[col.val]'col.isLt).natAbs ^ 2 : Nat) : Int) ≤
          (((2 ^ (k - 1) * k * (2 ^ bits) ^ 2 : Nat) : Int)) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs, sq_abs, A₀, mul_assoc] using hsq_int
      have hnat : ((sState.b.row r)[col.val]'col.isLt).natAbs ^ 2 ≤ 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 :=
        Nat.cast_le.mp hcast
      rwa [pow_two] at hnat
    exact Nat.le_sqrt.mpr hsq_nat
  -- Step 3: `∑ (z u).natAbs` bounds (`1 ≤ sum ≤ s * Z ≤ sMax * Z` and `sum < 2^60`).
  have hsum_pos : 1 ≤ ∑ u : Fin s, (z u).natAbs := by
    have hex : ∃ u : Fin s, z u ≠ 0 := by by_contra hall; push Not at hall; exact hz_ne (funext hall)
    obtain ⟨u0, hu0⟩ := hex
    have h1 : 1 ≤ (z u0).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hu0)
    exact h1.trans (Finset.single_le_sum (f := fun u : Fin s => (z u).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
  have hsum_le_sZ : ∑ u : Fin s, (z u).natAbs ≤ sMax * Z := by
    have h1 : ∑ u : Fin s, (z u).natAbs ≤ ∑ _u : Fin s, Z := Finset.sum_le_sum fun u _ => hZ_bound u
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1.trans (Nat.mul_le_mul_right Z hs_le)
  have hsum_lt60 : ∑ u : Fin s, (z u).natAbs < 2 ^ 60 := by
    have h1 : ∑ u : Fin s, (z u).natAbs ≤ ∑ _u : Fin s, (2 ^ 42 - 1) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hu := hz42 u; rw [Int.abs_eq_natAbs] at hu
      have hpow : ((2 : Int) ^ 42) = ((2 ^ 42 : Nat) : Int) := by norm_num
      rw [hpow] at hu
      have hlt42 : (z u).natAbs < 2 ^ 42 := Int.ofNat_lt.mp hu
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : s * (2 ^ 42 - 1) ≤ 36 * (2 ^ 42 - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Step 4: `max 1 sum * B0 < 2^48 < 2^(32*2)`.
  have hfit : max 1 (∑ u : Fin s, (z u).natAbs) * B0 < 2 ^ (32 * 2) := by
    have hmax_le : max 1 (∑ u : Fin s, (z u).natAbs) ≤ sMax * Z := by omega
    have hmul_sq : (max 1 (∑ u : Fin s, (z u).natAbs) * B0) ^ 2 * 2 ^ (sMax - 1) < (2 ^ 48) ^ 2 * 2 ^ (sMax - 1) := by
      have hle1 : max 1 (∑ u : Fin s, (z u).natAbs) * B0 ≤ sMax * Z * B0 := Nat.mul_le_mul_right B0 hmax_le
      calc (max 1 (∑ u : Fin s, (z u).natAbs) * B0) ^ 2 * 2 ^ (sMax - 1)
          ≤ (sMax * Z * B0) ^ 2 * 2 ^ (sMax - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle1 2)
        _ = (sMax * sMax) * (Z ^ 2 * 2 ^ (sMax - 1)) * B0 ^ 2 := by ring
        _ ≤ (sMax * sMax) * 9 ^ (sMax - 1) * (2 ^ (k - 1) * k * (2 ^ bits) ^ 2) := by gcongr
        _ = sMax * sMax * 9 ^ (sMax - 1) * 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
        _ < 2 ^ (sMax - 1) * (2 ^ 48) ^ 2 := hcheck_lt
        _ = (2 ^ 48) ^ 2 * 2 ^ (sMax - 1) := by ring
    have hsq_lt : (max 1 (∑ u : Fin s, (z u).natAbs) * B0) ^ 2 < (2 ^ 48) ^ 2 :=
      Nat.lt_of_mul_lt_mul_right hmul_sq
    have h48 : max 1 (∑ u : Fin s, (z u).natAbs) * B0 < 2 ^ 48 := by
      by_contra hnot
      exact Nat.not_le_of_gt hsq_lt (Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) 2)
    exact lt_trans h48 (by norm_num)
  -- Step 5: `pairFuel c ≤ 122` for all `c ≤ sum < 2^60`.
  have hfuel122 : ∀ c ≤ ∑ u : Fin s, (z u).natAbs, pairFuel c ≤ 122 := by
    intro c hc
    unfold pairFuel
    have hclog : Nat.clog 2 (c + 2) ≤ 61 :=
      Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr (by omega)
    omega
  -- Step 6: `TargetBounds.EntryBound (euclideanInsert sState.b start stop z)`.
  have hentry : TargetBounds.EntryBound (euclideanInsert sState.b start stop z) := by
    intro i j
    have hins_norm := euclideanInsert_rowNorm_bound sState.b start stop hstart hstop
      z hz_ne Z hZ_bound ((2 : Int) ^ (k - 1) * A₀) hM i
    generalize euclideanInsert sState.b start stop z = bIns at hins_norm ⊢
    change ((bIns.row i)[j.val]'j.isLt).natAbs < 2 ^ 48
    have hentry_sq_int : ((bIns.row i)[j.val]'j.isLt) ^ 2 ≤ bkzRowNorm bIns i :=
      Finset.single_le_sum (f := fun col : Fin k => ((bIns.row i)[col.val]'col.isLt) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have he_le : ((bIns.row i)[j.val]'j.isLt) ^ 2 ≤ ((s * Z : Nat) : Int) ^ 2 * ((2 : Int) ^ (k - 1) * A₀) :=
      hentry_sq_int.trans hins_norm
    generalize (bIns.row i)[j.val]'j.isLt = e at he_le ⊢
    have hentry_le_nat : e.natAbs ^ 2 ≤ (s * Z) ^ 2 * (2 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := by
      have hcast : ((e.natAbs ^ 2 : Nat) : Int) ≤
          ((((s * Z) ^ 2 * (2 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) : Nat) : Int)) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs, sq_abs, A₀] using he_le
      exact Nat.cast_le.mp hcast
    have hmul_lt : e.natAbs ^ 2 * 2 ^ (sMax - 1) < (2 ^ 48) ^ 2 * 2 ^ (sMax - 1) := by
      have hs_sq : s * s ≤ sMax * sMax := Nat.mul_le_mul hs_le hs_le
      calc e.natAbs ^ 2 * 2 ^ (sMax - 1)
          ≤ (s * Z) ^ 2 * (2 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) * 2 ^ (sMax - 1) :=
            Nat.mul_le_mul_right _ hentry_le_nat
        _ = (s * s) * (Z ^ 2 * 2 ^ (sMax - 1)) * 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
        _ ≤ (sMax * sMax) * 9 ^ (sMax - 1) * 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by gcongr
        _ < 2 ^ (sMax - 1) * (2 ^ 48) ^ 2 := hcheck_lt
        _ = (2 ^ 48) ^ 2 * 2 ^ (sMax - 1) := by ring
    have hsq_lt : e.natAbs ^ 2 < (2 ^ 48) ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
    by_contra hnot
    exact Nat.not_le_of_gt hsq_lt (Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) 2)
  exact ⟨fun u col => hB0_all ⟨start + u.val, by omega⟩ col, hfit, hsum_lt60, hfuel122, hentry⟩

/-! ## Section 2: Parametric BKZ Space/Cycle Bounds, Layout, Access, and Base Transport -/

/-- Default total space bound in bits sufficient for `bkzImage cfg` and `totalScratchBytes cfg`. -/
def bkzSpaceBound (cfg : BkzConfig) : Nat :=
  8 * totalScratchBytes cfg + 1400000

/-- Worst-case cycle bound for a single Euclidean insertion + re-entry spill (`pairCap = 122`). -/
def bkzInsertCyclesBound (cfg : BkzConfig) : Nat :=
  cfg.beta * (cfg.maxDim * 171 + 60) + (cfg.beta - 1) * (122 * (cfg.maxDim * 1170 + 130) + 40) + 52

/-- Worst-case cycle bound for one BKZ block position (enum + insert + re-entry LLL + re-entry control). -/
def bkzStepCyclesBound (cfg : BkzConfig) : Nat :=
  enumCyclesBound cfg + bkzInsertCyclesBound cfg +
  CapacityBudget.initCap + CellOuter64.nativeBudget + 100

/-- End-to-end deterministic step and cycle bound for `bkzImage cfg`. -/
def bkzCycleBound (cfg : BkzConfig) : Nat :=
  CellRiscv64.coreBudget + cfg.tours * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) + 10100

/-- Scratch base address (`x29` heap pointer) for parametric `(p, k, a, b)`. -/
def bkzHeap (p k a b : Nat) : Nat :=
  riscvDimensionOutputBase p k + outputBytes p k a b

theorem bkzWidths (p a b : Nat) (hp : p ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b) :
    inputLimbs p = 1 ∧ 1 ≤ outputLimbs p a b ∧ outputLimbs p a b ≤ 2 := by
  have quarter : p ⌈/⌉ 4 ≤ 32 := (ceilDiv_le_iff_le_mul (by decide)).mpr (by omega)
  have width : riscvDimensionEntryBits p ≤ 48 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS; omega
  have hceil : a ⌈/⌉ b ≤ 2 ^ 32 := (ceilDiv_le_iff_le_mul hb).mpr (by rw [mul_comm]; exact hlim)
  have hlog : (a ⌈/⌉ b).log2 ≤ 32 := by
    by_cases hz : a ⌈/⌉ b = 0
    · rw [hz]; decide
    · have hlt : (a ⌈/⌉ b).log2 < 33 := (Nat.log2_lt hz).mpr (by omega)
      omega
  have pos_ceil : ∀ w : Nat, 0 < w → 1 ≤ w ⌈/⌉ WORD_BITS := fun w hw => by
    by_contra h
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mp (show w ⌈/⌉ WORD_BITS ≤ 0 by omega)
    rw [Nat.mul_zero] at this; omega
  have hin1 : 1 ≤ inputLimbs p := pos_ceil _ (by unfold riscvDimensionEntryBits SIGN_BIT_COUNT; omega)
  have hin2 : inputLimbs p ≤ 1 := (ceilDiv_le_iff_le_mul (by decide)).mpr (by unfold SIGN_BIT_COUNT WORD_BITS; omega)
  have hout1 : 1 ≤ outputLimbs p a b := pos_ceil _ (by unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT; omega)
  have hout2 : outputLimbs p a b ≤ 2 := (ceilDiv_le_iff_le_mul (by decide)).mpr
    (by unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS; omega)
  exact ⟨by omega, hout1, hout2⟩

theorem bkzImage_dataBase (cfg : BkzConfig) : dataBase (bkzImage cfg) = 2 ^ 64 := by
  have hdata : (bkzImage cfg).data = [] := rfl
  rw [dataBase, hdata]; rfl

private theorem baseRealizes_of_mem_eq {s t : State} {heap : Nat} {cells : Cell → Int}
    (h : CellHeap64.Realizes s heap cells) (hm : t.mem = s.mem) :
    CellHeap64.Realizes t heap cells :=
  let cfg0 : BkzConfig := ⟨4, 4, 1⟩
  let rl : RealizesLive cfg0 s heap (fun _ => False) (fun | .base c => cells c | .bkz _ => 0)
      (fun w => s.getMem (w.address cfg0 heap)) :=
    ⟨fun ac hp hl => by cases ac with | base c => exact h c hp | bkz _ => exact False.elim hl, fun _ _ => rfl⟩
  (rl.of_mem_eq hm).toBase

theorem bkzLayoutBounds (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    (p k S a b : Nat) (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40) :
    fixedSpaceBits p k (bkzImage cfg) a b ≤ S ∧
    totalScratchBytes cfg ≤ (dimensionRegions p k (bkzImage cfg) S a b).scratch.2 ∧
    bkzHeap p k a b + (dimensionRegions p k (bkzImage cfg) S a b).scratch.2 ≤ 2 ^ 64 ∧
    bkzHeap p k a b + totalScratchBytes cfg ≤ 2 ^ 64 ∧
    riscvDimensionOutputBase p k + 8 * k * outputLimbs p a b ≤ 2 ^ 64 := by
  obtain ⟨hi, _, ho⟩ := bkzWidths p a b hp hb hlim
  have hts := totalScratchBytes_lt cfg hβ128
  have hinputs : k * k * inputLimbs p ≤ 128 * 128 := by
    rw [hi, Nat.mul_one]; exact Nat.mul_le_mul hk hk
  have houtputs : 8 * k * outputLimbs p a b ≤ 8 * 128 * 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk) ho
  simp only [bkzSpaceBound, dimensionRegions, bkzHeap, riscvDimensionOutputBase, fixedSpaceBits,
    inputBytes, outputBytes, WORD_BITS, bkzImage_byteSize, DIMENSION_INPUT_BASE] at hS_lo ⊢
  omega

theorem bkzLayoutValid (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    (p k S a b : Nat) (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40) :
    DimensionLayoutValid p k (bkzImage cfg) S a b := by
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk hb hlim hS_lo hS_hi
  exact ⟨by rw [bkzImage_byteSize]; decide, hbnds.1, by rw [bkzImage_dataBase]; exact hbnds.2.2.1⟩

private theorem aligned_valid_8 (addr : Nat) (hroom : addr + 8 ≤ 2 ^ 64) (hal : addr % 8 = 0) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  have hlt : addr < 2 ^ 64 := by omega
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MEMORY_BYTES,
    hroom, hal, decide_true, Bool.and_self]

theorem bkzOutputBase_aligned (p k : Nat) : riscvDimensionOutputBase p k % 8 = 0 := by
  simp [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, Nat.add_mod]

theorem bkzHeap_aligned (p k a b : Nat) : bkzHeap p k a b % 8 = 0 := by
  unfold bkzHeap outputBytes
  rw [Nat.mul_assoc]
  simp [Nat.add_mod, bkzOutputBase_aligned]

theorem bkzAccess_of_layout (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    (p k S a b : Nat) (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40) :
    BkzAccess cfg (bkzImage cfg) (some (dimensionRegions p k (bkzImage cfg) S a b)) (bkzHeap p k a b) := by
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk hb hlim hS_lo hS_hi
  have hts_mod8 : totalScratchBytes cfg % 8 = 0 := by
    unfold totalScratchBytes BkzRegion.limit
    rw [Nat.add_mod, BkzRegion.base_mod8, BkzRegion.size_mod8]
  refine ⟨bkzHeap_aligned p k a b, hbnds.2.2.2.1, ?_⟩
  intro offset hoff hal
  have hoff8 : offset + 8 ≤ totalScratchBytes cfg := by omega
  have hroom : bkzHeap p k a b + offset + 8 ≤ 2 ^ 64 := by omega
  have hlt : bkzHeap p k a b + offset < 2 ^ 64 := by omega
  have hcont : regionContains (dimensionRegions p k (bkzImage cfg) S a b).scratch
      (bkzHeap p k a b + offset) 8 = true := by
    apply decide_eq_true
    change bkzHeap p k a b ≤ bkzHeap p k a b + offset ∧
      bkzHeap p k a b + offset + 8 ≤ bkzHeap p k a b + (dimensionRegions p k (bkzImage cfg) S a b).scratch.2
    omega
  have hval := aligned_valid_8 (bkzHeap p k a b + offset) hroom (by have := bkzHeap_aligned p k a b; omega)
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

theorem tightScratch_access (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    (p k S a b : Nat) (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40) :
    CellPorts64.Access CellImage64.image (some (tightRegions p k a b)) (bkzHeap p k a b) := by
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk hb hlim hS_lo hS_hi
  have hle := scratchBytes_le_total cfg
  refine ⟨bkzHeap_aligned p k a b, ?_⟩
  intro offset hoff hal
  have hroom : bkzHeap p k a b + offset + 8 ≤ 2 ^ 64 := by omega
  have hlt : bkzHeap p k a b + offset < 2 ^ 64 := by omega
  have hcont : regionContains (tightRegions p k a b).scratch (bkzHeap p k a b + offset) 8 = true := by
    apply decide_eq_true
    change bkzHeap p k a b ≤ bkzHeap p k a b + offset ∧
      bkzHeap p k a b + offset + 8 ≤ bkzHeap p k a b + scratchBytes
    omega
  have hval := aligned_valid_8 (bkzHeap p k a b + offset) hroom (by have := bkzHeap_aligned p k a b; omega)
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

theorem tightOutput_port (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    (p k S a b j : Nat) (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40) (hj : j < k * outputLimbs p a b) :
    NormalizedQuotientSafety.ReadWrite CellImage64.image (some (tightRegions p k a b))
      (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * j)) := by
  have hroom := (bkzLayoutBounds cfg hβ128 p k S a b hp hk hb hlim hS_lo hS_hi).2.2.2.2
  rw [Nat.mul_assoc] at hroom
  have hlt : riscvDimensionOutputBase p k + 8 * j < 2 ^ 64 := by omega
  have hcont : regionContains (tightRegions p k a b).output (riscvDimensionOutputBase p k + 8 * j) 8 = true := by
    apply decide_eq_true
    change riscvDimensionOutputBase p k ≤ riscvDimensionOutputBase p k + 8 * j ∧
      riscvDimensionOutputBase p k + 8 * j + 8 ≤ riscvDimensionOutputBase p k + 8 * k * outputLimbs p a b
    rw [Nat.mul_assoc]; omega
  have hval := aligned_valid_8 (riscvDimensionOutputBase p k + 8 * j) (by omega)
    (by simp [bkzOutputBase_aligned, Nat.add_mod])
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

theorem bkzTightOutsideWord (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    (p k S a b : Nat) (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40)
    (w : BkzWord) (hw : w.placed cfg) :
    OutsideRegions (tightRegions p k a b) (w.address cfg (bkzHeap p k a b)) := by
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk hb hlim hS_lo hS_hi
  obtain ⟨hge, hlt_tot⟩ := w.bounds cfg hw
  have hlt64 : bkzHeap p k a b + w.offset cfg < 2 ^ 64 := by omega
  apply tightRegions_outside_above
  unfold BkzWord.address
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  change riscvDimensionOutputBase p k + outputBytes p k a b + scratchBytes ≤
    riscvDimensionOutputBase p k + outputBytes p k a b + w.offset cfg
  omega

theorem bkzInitial_persist_zero (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    {k : Nat} (p S a b : Nat) (basis : Basis k)
    (hp : p ≤ 128) (hk : k ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40)
    (w : BkzWord) (hw : w.placed cfg) :
    (riscvDimensionInitial p (bkzImage cfg) basis S a b).getMem (w.address cfg (bkzHeap p k a b)) = 0 := by
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk hb hlim hS_lo hS_hi
  obtain ⟨hge, hlt_tot⟩ := w.bounds cfg hw
  have hlt64 : bkzHeap p k a b + w.offset cfg < 2 ^ 64 := by omega
  have hval : (w.address cfg (bkzHeap p k a b)).toNat = bkzHeap p k a b + w.offset cfg := by
    unfold BkzWord.address; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hnot1 : ¬ (DIMENSION_INPUT_BASE ≤ (w.address cfg (bkzHeap p k a b)).toNat ∧
      (w.address cfg (bkzHeap p k a b)).toNat < riscvDimensionOutputBase p k) := by
    rw [hval]; unfold bkzHeap; omega
  have hnot2 : ¬ (dataBase (bkzImage cfg) ≤ (w.address cfg (bkzHeap p k a b)).toNat) := by
    rw [hval, bkzImage_dataBase]; omega
  unfold riscvDimensionInitial MachineState.getMem MachineState.setReg
  dsimp only
  rw [ite_eq_right hnot1, ite_eq_right hnot2]

theorem not_outputTrap_2989 {s : State} (hpc : s.pc = pcAt 2989) : ¬ OutputTrap s := by
  have hval : ∀ i < 4000, pcAt 2989 = pcAt i → i = 2989 := by
    intro i hi h
    have hv := congrArg BitVec.toNat h
    simp only [pcAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4096 + 4 * 2989 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4096 + 4 * i < 2 ^ 64)] at hv
    omega
  rintro (⟨i, hi1, hi2, hi_pc⟩ | ⟨i, hi1, hi2, hi_pc⟩ | ⟨i, hi1, hi2, hi_pc, _⟩)
  · have := hval i (by omega) (hpc.symm.trans hi_pc); omega
  · have := hval i (by omega) (hpc.symm.trans hi_pc); omega
  · have := hval i (by omega) (hpc.symm.trans hi_pc); omega

/-- Transported startup + initial `Initializer64` + initial `CellOuter64.native_run_at` + patch jump `2989 → 3524`. -/
theorem bkz_startup_and_lll_at (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    {k : Nat} (p S a b : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40)
    (hinput : RiscvDimensionInput p basis) :
    let heap := bkzHeap p k a b
    let regs := dimensionRegions p k (bkzImage cfg) S a b
    let sInit := riscvDimensionInitial p (bkzImage cfg) basis S a b
    ∃ (t : State) (steps cycles : Nat) (baseCells : Cell → Int) (sState : Hex.Internal.LLLState k k),
      Cps (bkzImage cfg) (some regs) sInit t steps cycles ∧
      steps ≤ CellRiscv64.coreBudget + 1 ∧
      cycles ≤ CellRiscv64.coreBudget + 1 ∧
      t.pc = pcAt IDX_ENTRY ∧
      CellHeap64.Realizes t heap baseCells ∧
      Controller64.NativeView (CellPlan64.project baseCells) sState ∧
      sState.b = Hex.lllNative (bkzFromBasis basis) (3 / 4) (by norm_num) (by norm_num) hk0 ∧
      TargetBounds.Boundary sState ∧
      Hex.isLLLReduced sState.b (3 / 4) (1 / 2) ∧
      (∀ i j : Fin k, |(sState.b.row i)[j]| < (2 : Int) ^ 56) ∧
      baseCells ⟨.constant, 1⟩ = 1 ∧
      baseCells ⟨.constant, 3⟩ = 3 ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress heap 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = 0) := by
  intro heap regs sInit
  have hk128 : k ≤ 128 := by omega
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk128 hb hlim hS_lo hS_hi
  have hle_scr := scratchBytes_le_total cfg
  have hspace_base : heap + scratchBytes ≤ 2 ^ 64 := by omega
  have htight_acc := tightScratch_access cfg hβ128 p k S a b hp hk128 hb hlim hS_lo hS_hi
  obtain ⟨hi1, hout1, _⟩ := bkzWidths p a b hp hb hlim
  -- Build `CellStartup64.Data` under `some (tightRegions p k a b)` for `sInit`
  have hinput_word : ∀ i j : Fin k,
      sInit.getMem (CellIo64.inputAddress DIMENSION_INPUT_BASE k i.val j.val) =
        BitVec.ofInt 64 ((LLLInputBasis.fromBasis basis).row i)[j] := by
    intro i j
    have read := dimensionInitial_limb (by omega : p ≤ 1024) hkp (bkzImage cfg) basis S a b j i 0
      (by rw [hi1]; decide)
    rw [hi1, Nat.mul_one, Nat.add_zero] at read
    simpa only [sInit, CellIo64.inputAddress, LLLInputBasis.entry_fromBasis, signedLimb,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using read
  have hentry_b : ∀ i j : Fin k, |((LLLInputBasis.fromBasis basis).row i)[j]| < (2 : Int) ^ 48 :=
    CellAbi64.entry_bound p basis hp hinput
  have hdata : CellStartup64.Data (some (tightRegions p k a b)) sInit heap DIMENSION_INPUT_BASE k := by
    refine ⟨rfl, rfl, rfl, rfl, hk0, hk128, hspace_base, htight_acc, ?_, ?_, ?_⟩
    · intro i hi j hj
      have hidx : 1 + k * j + i + 1 ≤ 1 + k * k := CellAbi64.input_offset k i j hi hj
      have hlt64 : DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) < 2 ^ 64 := by
        have := Nat.mul_le_mul hk128 hk128; unfold DIMENSION_INPUT_BASE; omega
      have hcont : regionContains (tightRegions p k a b).input (DIMENSION_INPUT_BASE + 8 * (1 + k * j + i)) 8 = true := by
        apply decide_eq_true
        change DIMENSION_INPUT_BASE ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) ∧
          DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k
        rw [inputBytes, hi1, Nat.mul_one]; omega
      have hroom_in : DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) + 8 ≤ 2 ^ 64 := by
        have := Nat.mul_le_mul hk128 hk128; unfold DIMENSION_INPUT_BASE; omega
      refine ⟨?_, aligned_valid_8 _ hroom_in (by simp [DIMENSION_INPUT_BASE, Nat.add_mod])⟩
      unfold MemoryCopy.allows CellIo64.inputAddress
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, MemoryRegions.permits, hcont, Bool.true_or]
    · intro i hi j hj
      have hidx : 1 + k * j + i + 1 ≤ 1 + k * k := CellAbi64.input_offset k i j hi hj
      have hbase_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
        rw [riscvDimensionOutputBase, inputBytes, hi1, Nat.mul_one]
      have hout_pos : 0 < outputBytes p k a b := by
        unfold outputBytes; exact Nat.mul_pos (Nat.mul_pos (by decide) hk0) hout1
      have hlt_heap : DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) < heap := by
        change DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) < riscvDimensionOutputBase p k + outputBytes p k a b
        omega
      have hlt64 : DIMENSION_INPUT_BASE + 8 * (1 + k * j + i) < 2 ^ 64 := by omega
      apply Or.inl
      simpa only [CellIo64.inputAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hlt_heap
    · intro i hi j hj
      rw [hinput_word ⟨i, hi⟩ ⟨j, hj⟩]
      exact CellIo64.encoded_small _ (hentry_b ⟨i, hi⟩ ⟨j, hj⟩)
  -- Run `CellStartup64.input_at`, `CellInitExecution64.initializer_native_at`, and `CellOuter64.native_run_at` on `CellImage64.image` under `tightRegions`
  have loadedRes := CellStartup64.input_at hdata
  let hLoaded := CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k
  have hbounded := TargetBounds.fromBasis_entries hp basis hinput
  have hind := LLLInputBasis.fromBasis_independent basis hinput.1
  have hstored : Initializer64.StoresBasis (CellPlan64.project hLoaded) (LLLInputBasis.fromBasis basis) :=
    CellStartup64.loaded_stores sInit DIMENSION_INPUT_BASE (by omega) _ hinput_word hentry_b
  obtain ⟨⟨sA, initS, initC, initRes⟩, hinitView⟩ := CellInitExecution64.initializer_native_at
    (some (tightRegions p k a b)) (CellStartup64.inputState k sInit) heap hk128
    loadedRes.pc loadedRes.global loadedRes.size hLoaded loadedRes.realizes hspace_base htight_acc
    (LLLInputBasis.fromBasis basis) hbounded hind hstored
  let hInit := executeCalls ((Initializer64.plan k).map liftCall) hLoaded
  have hC1_init : hInit ⟨.constant, 1⟩ = 1 :=
    (initializer_constant_any hLoaded k ⟨.constant, 1⟩ rfl).trans
      (CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k ⟨1, by decide⟩)
  have hC3_init : hInit CellLovasz64.constantThree = 3 :=
    (initializer_constant_any hLoaded k ⟨.constant, 3⟩ rfl).trans
      (CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k ⟨3, by decide⟩)
  have hdimA := (initRes.persistent.registers .x30 (Or.inr rfl)).trans loadedRes.dimension
  have hsizeA := (initRes.persistent.controls 2 (by decide) (by decide)).trans loadedRes.size
  obtain ⟨s2989, outS, outC, outRes⟩ := CellOuter64.native_run_at (LLLInputBasis.fromBasis basis)
    (some (tightRegions p k a b)) sA heap hInit hk0 hk128 hbounded hind hinitView hC3_init
    initRes.pc ((initRes.persistent.registers .x29 (Or.inl rfl)).trans loadedRes.global)
    hdimA hsizeA initRes.realizes hspace_base htight_acc
  -- Transport combined base trace `0 → 2989` to `bkzImage cfg` and `some regs`!
  have hsub : RegionsSub (tightRegions p k a b) regs := tightRegions_sub (by omega)
  have ⟨hcps_base, hframe_out⟩ := transport_core (bkzImage_patched cfg) hsub
    ((loadedRes.execution.trans initRes.execution).trans outRes.execution)
    (not_outputTrap_2989 outRes.pc)
  -- Take patched jump `2989 → 3524` (`IDX_ENTRY`)
  obtain ⟨t, hcps_jmp, hpc_t, hm_t, hreg_t⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := some regs)
    (by unfold PATCH_IDX; omega) (by unfold BASE_CODE_LEN; omega) (bkzImage_patch_2989 cfg) s2989 outRes.pc
  -- Extract `sState` and properties from `outRes.invariant`
  obtain ⟨passes, swaps, sState, hcounted, hview, _⟩ := outRes.invariant
  let hRed := (CellController64.run hInit k 1 5023230).1
  have hb_eq : sState.b = Hex.lllNative (bkzFromBasis basis) (3 / 4) (by norm_num) (by norm_num) hk0 :=
    countedReachable_eq_lllNative hk0 hind hcounted
  have hbd_state : TargetBounds.Boundary sState :=
    TargetBounds.reachable_boundary hk128 hk128 hbounded hind hcounted.reachable
  have hred_state : Hex.isLLLReduced sState.b (3 / 4) (1 / 2) :=
    CellOuter64.native_reduced (LLLInputBasis.fromBasis basis) sState passes swaps hk128 hbounded hind hcounted
  have hrow56 : ∀ i j : Fin k, |(sState.b.row i)[j]| < (2 : Int) ^ 56 := by
    intro i j
    have h := CellOuter64.native_row_bound (LLLInputBasis.fromBasis basis) hRed k passes swaps hk128 hbounded hind
      ⟨sState, hcounted, hview, (controller_constant_any hInit k 1 5023230 ⟨.constant, 3⟩ rfl).trans hC3_init⟩ i j
    change |(sState.b.getRow i).get j| < (2 : Int) ^ 56
    rw [← hview.basis i j]; exact h
  have hS_b := (CellRiscv64.startup_bounds k hk128).1
  have hC_b := (CellRiscv64.startup_bounds k hk128).2
  have hInitS_b := initRes.steps_bound.trans (CapacityBudget.init_bounds k hk128).1
  have hInitC_b := initRes.cycles_bound.trans (CapacityBudget.init_bounds k hk128).2
  have hOutS_b := outRes.steps_bound
  have hOutC_b := outRes.cycles_bound
  refine ⟨t, _, _, hRed, sState, hcps_base.trans hcps_jmp,
    by unfold CellRiscv64.coreBudget; omega, by unfold CellRiscv64.coreBudget; omega,
    hpc_t, baseRealizes_of_mem_eq outRes.realizes hm_t,
    hview, hb_eq, hbd_state, hred_state, hrow56,
    (controller_constant_any hInit k 1 5023230 ⟨.constant, 1⟩ rfl).trans hC1_init,
    (controller_constant_any hInit k 1 5023230 ⟨.constant, 3⟩ rfl).trans hC3_init,
    (hreg_t .x29).trans outRes.global, (hreg_t .x30).trans outRes.dimension,
    (congrFun hm_t _).trans ((outRes.controls 1 (by simp)).trans
      ((initRes.persistent.controls 1 (by decide) (by decide)).trans loadedRes.destination)),
    (congrFun hm_t _).trans ((outRes.controls 2 (by simp)).trans hsizeA),
    fun w hw => (congrFun hm_t _).trans
      ((hframe_out (w.address cfg heap) (bkzTightOutsideWord cfg hβ128 p k S a b hp hk128 hb hlim hS_lo hS_hi w hw)).trans
        (bkzInitial_persist_zero cfg hβ128 p S a b basis hp hk128 hb hlim hS_lo hS_hi w hw))⟩

/-- Transported re-entry `Initializer64` + `CellOuter64.native_run_at` + patch jump (`337 → 2989 → 3524`). -/
theorem bkz_reenter_lll_at (cfg : BkzConfig) (hβ128 : cfg.beta ≤ 128)
    {k : Nat} (p S a b : Nat) (bIn : Hex.Matrix Int k k)
    (hk0 : 0 < k) (hk128 : k ≤ 128) (hp : p ≤ 128) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40)
    (hbounded : TargetBounds.EntryBound bIn) (hind : bIn.independent)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hbasis : ∀ i j : Fin k, baseCells (CellStaging64.basis i.val j.val) = (bIn.row i)[j])
    (hC1 : baseCells ⟨.constant, 1⟩ = 1) (hC3 : baseCells ⟨.constant, 3⟩ = 3)
    (s0 : State) (hpc0 : s0.pc = pcAt REENTRY_INIT_IDX)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslot1 : s0.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hslotK : s0.getMem (slotAddress (bkzHeap p k a b) SLOT_K) = BitVec.ofNat 64 k)
    (hBaseReal0 : CellHeap64.Realizes s0 (bkzHeap p k a b) baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg (bkzHeap p k a b)) = words w) :
    let heap := bkzHeap p k a b
    let regs := dimensionRegions p k (bkzImage cfg) S a b
    ∃ (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (sState : Hex.Internal.LLLState k k),
      Cps (bkzImage cfg) (some regs) s0 t steps cycles ∧
      steps ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 1 ∧
      cycles ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 1 ∧
      t.pc = pcAt IDX_ENTRY ∧
      CellHeap64.Realizes t heap baseCells' ∧
      Controller64.NativeView (CellPlan64.project baseCells') sState ∧
      sState.b = Hex.lllNative bIn (3 / 4) (by norm_num) (by norm_num) hk0 ∧
      TargetBounds.Boundary sState ∧
      Hex.isLLLReduced sState.b (3 / 4) (1 / 2) ∧
      (∀ i j : Fin k, |(sState.b.row i)[j]| < (2 : Int) ^ 56) ∧
      baseCells' ⟨.constant, 1⟩ = 1 ∧
      baseCells' ⟨.constant, 3⟩ = 3 ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress heap 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) := by
  intro heap regs
  have hbnds := bkzLayoutBounds cfg hβ128 p k S a b hp hk128 hb hlim hS_lo hS_hi
  have hle_scr := scratchBytes_le_total cfg
  have hspace_base : heap + scratchBytes ≤ 2 ^ 64 := by omega
  have htight_acc := tightScratch_access cfg hβ128 p k S a b hp hk128 hb hlim hS_lo hS_hi
  have hstored : Initializer64.StoresBasis (CellPlan64.project baseCells) bIn := fun i j => hbasis i j
  obtain ⟨⟨sA, initS, initC, initRes⟩, hinitView⟩ := CellInitExecution64.initializer_native_at
    (some (tightRegions p k a b)) s0 heap hk128 hpc0 h29 hslotK baseCells hBaseReal0 hspace_base htight_acc
    bIn hbounded hind hstored
  let hInit := executeCalls ((Initializer64.plan k).map liftCall) baseCells
  have hC1_init : hInit ⟨.constant, 1⟩ = 1 :=
    (initializer_constant_any baseCells k ⟨.constant, 1⟩ rfl).trans hC1
  have hC3_init : hInit CellLovasz64.constantThree = 3 :=
    (initializer_constant_any baseCells k ⟨.constant, 3⟩ rfl).trans hC3
  have hdimA := (initRes.persistent.registers .x30 (Or.inr rfl)).trans h30
  have hsizeA := (initRes.persistent.controls 2 (by decide) (by decide)).trans hslotK
  obtain ⟨s2989, outS, outC, outRes⟩ := CellOuter64.native_run_at bIn
    (some (tightRegions p k a b)) sA heap hInit hk0 hk128 hbounded hind hinitView hC3_init
    initRes.pc ((initRes.persistent.registers .x29 (Or.inl rfl)).trans h29)
    hdimA hsizeA initRes.realizes hspace_base htight_acc
  have hsub : RegionsSub (tightRegions p k a b) regs := tightRegions_sub (by omega)
  have ⟨hcps_base, hframe_out⟩ := transport_core (bkzImage_patched cfg) hsub
    (initRes.execution.trans outRes.execution) (not_outputTrap_2989 outRes.pc)
  obtain ⟨t, hcps_jmp, hpc_t, hm_t, hreg_t⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := some regs)
    (by unfold PATCH_IDX; omega) (by unfold BASE_CODE_LEN; omega) (bkzImage_patch_2989 cfg) s2989 outRes.pc
  obtain ⟨passes, swaps, sState, hcounted, hview, _⟩ := outRes.invariant
  let hRed := (CellController64.run hInit k 1 5023230).1
  have hb_eq : sState.b = Hex.lllNative bIn (3 / 4) (by norm_num) (by norm_num) hk0 :=
    countedReachable_eq_lllNative hk0 hind hcounted
  have hbd_state : TargetBounds.Boundary sState :=
    TargetBounds.reachable_boundary hk128 hk128 hbounded hind hcounted.reachable
  have hred_state : Hex.isLLLReduced sState.b (3 / 4) (1 / 2) :=
    CellOuter64.native_reduced bIn sState passes swaps hk128 hbounded hind hcounted
  have hrow56 : ∀ i j : Fin k, |(sState.b.row i)[j]| < (2 : Int) ^ 56 := by
    intro i j
    have h := CellOuter64.native_row_bound bIn hRed k passes swaps hk128 hbounded hind
      ⟨sState, hcounted, hview, (controller_constant_any hInit k 1 5023230 ⟨.constant, 3⟩ rfl).trans hC3_init⟩ i j
    change |(sState.b.getRow i).get j| < (2 : Int) ^ 56
    rw [← hview.basis i j]; exact h
  have hInitS_b := initRes.steps_bound.trans (CapacityBudget.init_bounds k hk128).1
  have hInitC_b := initRes.cycles_bound.trans (CapacityBudget.init_bounds k hk128).2
  have hOutS_b := outRes.steps_bound
  have hOutC_b := outRes.cycles_bound
  refine ⟨t, _, _, hRed, sState, hcps_base.trans hcps_jmp, by omega, by omega,
    hpc_t, baseRealizes_of_mem_eq outRes.realizes hm_t,
    hview, hb_eq, hbd_state, hred_state, hrow56,
    (controller_constant_any hInit k 1 5023230 ⟨.constant, 1⟩ rfl).trans hC1_init,
    (controller_constant_any hInit k 1 5023230 ⟨.constant, 3⟩ rfl).trans hC3_init,
    (hreg_t .x29).trans outRes.global, (hreg_t .x30).trans outRes.dimension,
    (congrFun hm_t _).trans ((outRes.controls 1 (by simp)).trans
      ((initRes.persistent.controls 1 (by decide) (by decide)).trans hslot1)),
    (congrFun hm_t _).trans ((outRes.controls 2 (by simp)).trans hsizeA),
    fun w hw => (congrFun hm_t _).trans
      ((hframe_out (w.address cfg heap) (bkzTightOutsideWord cfg hβ128 p k S a b hp hk128 hb hlim hS_lo hS_hi w hw)).trans
        (hWords0 w hw))⟩

/-! ## Section 3: Execution of Control Blocks `0..2` and `20..22` -/

private theorem ex_loadConst5 {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 5 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (v : Nat) (hv : v < 2 ^ 33)
    (hcode : CodeSlice whole start (loadConst5 rd v))
    (s : State) (hpc : s.pc = pcAt start) :
    ∃ t, Cps whole regions s t 5 5 ∧ t.pc = pcAt (start + 5) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 v ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadConst5_at hb rd hrd v hv hcode s hpc⟩

private theorem ex_load_persist {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (hk : k < 4)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd .x18 (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hreal : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = words ⟨.persist, k⟩ ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, load_persist_live hb rd hrd hk hcode s hpc hreal acc hptr⟩

private theorem ex_store_persist {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hk : k < 4)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hreal : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      RealizesLive cfg t heap live cells (updateMap words ⟨.persist, k⟩ (s.getReg rs)) ∧
      ControlFrame s t heap ∧ (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, store_persist_live hb rs hk hcode s hpc hreal acc hptr⟩

private theorem ex_bltu8 {whole : Image} {regions : Option MemoryRegions} {cur : Nat}
    (hc : cur + 2 < 2 ^ 18) (r1 r2 : Reg)
    (hcode : (whole.code[cur]?).bind decodeInstruction = some (.base (.BLTU r1 r2 8)))
    (s : State) (hpc : s.pc = pcAt cur) :
    ∃ t, Cps whole regions s t 1 1 ∧
      t.pc = (if (s.getReg r1).toNat < (s.getReg r2).toNat then pcAt (cur + 2) else pcAt (cur + 1)) ∧
      t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) := by
  have hb := step_at (whole := whole) (regions := regions) (by omega) (.BLTU r1 r2 8)
    hcode s hpc (by cases regions <;> rfl) rfl
  by_cases hlt : (s.getReg r1).toNat < (s.getReg r2).toNat
  · have hbt : (s.getReg r1).ult (s.getReg r2) = true := BitVec.ult_iff_toNat_lt.mpr hlt
    have hs_eq : execInstrBr s (.BLTU r1 r2 8) = s.setPC (s.pc + signExtend13 8) := by simp [execInstrBr, hbt]
    refine ⟨execInstrBr s (.BLTU r1 r2 8), hb, ?_, by rw [hs_eq]; rfl, fun _ => by rw [hs_eq]; rfl⟩
    have h8 : signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 8 := by decide
    rw [hs_eq]; simp only [hlt, ↓reduceIte, MachineState.setPC, hpc, h8, pcAt]
    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · have hbf : (s.getReg r1).ult (s.getReg r2) = false := by
      cases h : (s.getReg r1).ult (s.getReg r2)
      · rfl
      · exact absurd (BitVec.ult_iff_toNat_lt.mp h) hlt
    have hs_eq : execInstrBr s (.BLTU r1 r2 8) = s.setPC (s.pc + 4) := by simp [execInstrBr, hbf]
    refine ⟨execInstrBr s (.BLTU r1 r2 8), hb, ?_, by rw [hs_eq]; rfl, fun _ => by rw [hs_eq]; rfl⟩
    rw [hs_eq]; simp only [hlt, ↓reduceIte, MachineState.setPC, hpc, pcAt]
    rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)

private theorem blk00_guards_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k tour : Nat} (hβ2 : 2 ≤ cfg.beta) (hβ128 : cfg.beta ≤ 128) (hk128 : k ≤ 128)
    (ht33 : cfg.tours < 2 ^ 33) (htour_lt : tour < cfg.tours)
    (pG0 : CodeSlice (bkzImage cfg) 3545 [.ADDI .x21 .x0 1])
    (pG1 : CodeSlice (bkzImage cfg) 3546 (gateLtu .x21 .x30 3546 IDX_EXIT))
    (pG2 : CodeSlice (bkzImage cfg) 3548 (loadConst5 .x22 cfg.beta))
    (pG3 : CodeSlice (bkzImage cfg) 3553 (gateLtu .x21 .x22 3553 IDX_EXIT))
    (pG4 : CodeSlice (bkzImage cfg) 3555 [.LD .x21 .x29 (immediate SLOT_TOUR)])
    (pG5 : CodeSlice (bkzImage cfg) 3556 (loadConst5 .x22 cfg.tours))
    (pG6 : CodeSlice (bkzImage cfg) 3561 (gateLtu .x21 .x22 3561 IDX_EXIT))
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENTRY_GUARDS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 18 ∧
      t.pc = pcAt (if 1 < k then IDX_POS_LOOP else IDX_EXIT) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3545) (by omega)
    .x21 .x0 (by decide) 1 pG0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr1_21, getReg_x0]; decide
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, gs1, hc1, hgs1, hpc2, hm1, hr2⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x30 pG1 s1 hpc1
  have hlt1_iff : (s1.getReg .x21).toNat < (s1.getReg .x30).toNat ↔ 1 < k := by
    rw [h1_21, h1_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases hk2 : 1 < k
  · have hlt1 : (s1.getReg .x21).toNat < (s1.getReg .x30).toNat := hlt1_iff.mpr hk2
    simp only [hlt1, ↓reduceIte] at hgs1 hpc2; subst hgs1
    have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 1 := (hr2 .x21).trans h1_21
    have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
    have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30).trans h1_30
    obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 3548) (by omega)
      .x22 (by decide) cfg.beta (by omega) pG2 s2 hpc2
    have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 1 := (hr3 .x21 (by decide)).trans h2_21
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30 (by decide)).trans h2_30
    obtain ⟨s4, gs2, hc3, hgs2, hpc4, hm3, hr4⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 pG3 s3 hpc3
    have hlt2 : (s3.getReg .x21).toNat < (s3.getReg .x22).toNat := by
      rw [h3_21, hr3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hlt2, ↓reduceIte] at hgs2 hpc4; subst hgs2
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29).trans h3_29
    have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (hr4 .x30).trans h3_30
    have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
    obtain ⟨s5, hc4, hpc5, hm4, hr5_21, hr5⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3555) (by omega)
      .x21 (by decide) (by unfold SLOT_TOUR; omega) pG4.head s4 hpc4 h4_29 acc
    have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 tour := hr5_21.trans ((congrFun hm04 _).trans hTour)
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
    have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30 (by decide)).trans h4_30
    obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 3556) (by omega)
      .x22 (by decide) cfg.tours ht33 pG5 s5 hpc5
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 tour := (hr6 .x21 (by decide)).trans h5_21
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
    have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (hr6 .x30 (by decide)).trans h5_30
    obtain ⟨s7, gs3, hc6, hgs3, hpc7, hm6, hr7⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 pG6 s6 hpc6
    have hlt3 : (s6.getReg .x21).toNat < (s6.getReg .x22).toNat := by
      rw [h6_21, hr6_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact htour_lt
    simp only [hlt3, ↓reduceIte] at hgs3 hpc7; subst hgs3
    refine ⟨s7, _, (((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6,
      by omega, by simp only [hk2, ↓reduceIte]; exact hpc7,
      hm6.trans (hm5.trans (hm4.trans hm04)), (hr7 .x29).trans h6_29, (hr7 .x30).trans h6_30⟩
  · have hnotlt : ¬ (s1.getReg .x21).toNat < (s1.getReg .x30).toNat := fun h => hk2 (hlt1_iff.mp h)
    simp only [hnotlt, ↓reduceIte] at hgs1 hpc2; subst hgs1
    refine ⟨s2, _, hc0.trans hc1, by omega, by simp only [hk2, ↓reduceIte]; exact hpc2,
      hm1.trans hm0, (hr2 .x29).trans h1_29, (hr2 .x30).trans h1_30⟩

/-- Block 0 (`bkz_entry`), first entry (`persist[0] = 0`): initializes `SLOT_TOUR/POS/CHANGED := 0`,
sets `persist[0] := 1`, jumps to `IDX_EXIT` if `k = 1` else falls through to `IDX_POS_LOOP`. -/
theorem blk00_entry_first_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k : Nat} (hβ2 : 2 ≤ cfg.beta) (hβ128 : cfg.beta ≤ 128) (hk128 : k ≤ 128)
    (ht_pos : 0 < cfg.tours) (ht33 : cfg.tours < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hact0 : words ⟨.persist, PERSIST_ACTIVE⟩ = 0#64)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word), Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 39 ∧
      t.pc = pcAt (if 1 < k then IDX_POS_LOOP else IDX_EXIT) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b00
  unfold blk00_entry at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3530) (by unfold IDX_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3531) rfl
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3533) (by rw [len_gateNe])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3546) rfl
  have ⟨pG1, hslices⟩ := hslices.seq_cons_eq (next := 3548) (by rw [len_gateLtu])
  have ⟨pG2, hslices⟩ := hslices.seq_cons_eq (next := 3553) (by rw [len_loadConst5])
  have ⟨pG3, hslices⟩ := hslices.seq_cons_eq (next := 3555) (by rw [len_gateLtu])
  have ⟨pG4, hslices⟩ := hslices.seq_cons_eq (next := 3556) rfl
  have ⟨pG5, hslices⟩ := hslices.seq_cons_eq (next := 3561) (by rw [len_loadConst5])
  have ⟨pG6, _⟩ := hslices.seq_cons_eq (next := 3563) (by rw [len_gateLtu])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  have hP0_p : (BkzWord.mk .persist 0).placed cfg := by change 0 < 4; omega
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 3524) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hβ128 ⟨.persist, 0⟩ hP0_p) p0 s0 hpc h29
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3530) (by omega)
    .x21 (by decide) (by decide : 0 < 4) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_21 : s2.getReg .x21 = 0#64 := hr2_21.trans hact0
  have h2_18 : s2.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr2 .x18 (by decide)).trans hr1_18
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, gs0, hc2, hgs0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have h2_eq0 : s2.getReg .x21 = s2.getReg .x0 := by rw [h2_21, getReg_x0]
  simp only [h2_eq0, ne_eq, not_true_eq_false, ↓reduceIte] at hgs0 hpc3; subst hgs0
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr3 .x18).trans h2_18
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  -- `3540..3544`: `SLOT_TOUR := 0`, `SLOT_POS := 0`, `SLOT_CHANGED := 0`, `persist[0] := 1`
  have pFirst := p3.tail.tail.tail.tail.tail.tail.tail
  obtain ⟨s4, hc3, hpc4, hreal4, h4_t, h4_sl, hr4⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3540) (by omega)
    .x0 (by unfold SLOT_TOUR; omega) pFirst.head s3 hpc3 h3_29 (hreal0.of_mem_eq hm03) acc
  obtain ⟨s5, hc4, hpc5, hreal5, h5_p, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3541) (by omega)
    .x0 (by unfold SLOT_POS; omega) pFirst.tail.head s4 hpc4 ((hr4 .x29).trans h3_29) hreal4 acc
  obtain ⟨s6, hc5, hpc6, hreal6, h6_c, h6_sl, hr6⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3542) (by omega)
    .x0 (by unfold SLOT_CHANGED; omega) pFirst.tail.tail.head s5 hpc5 ((hr5 .x29).trans ((hr4 .x29).trans h3_29)) hreal5 acc
  obtain ⟨s7, hc6, hpc7, hm6, hr7_21, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3543) (by omega)
    .x21 .x0 (by decide) 1 pFirst.tail.tail.tail.head s6 hpc6
  have h7_18 : s7.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap :=
    (hr7 .x18 (by decide)).trans ((hr6 .x18).trans ((hr5 .x18).trans ((hr4 .x18).trans h3_18)))
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr7 .x29 (by decide)).trans ((hr6 .x29).trans ((hr5 .x29).trans ((hr4 .x29).trans h3_29)))
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
    (hr7 .x30 (by decide)).trans ((hr6 .x30).trans ((hr5 .x30).trans ((hr4 .x30).trans h3_30)))
  obtain ⟨s8, hc7, hpc8, hreal8, hcf8, hr8⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 3544) (by omega)
    .x21 (by decide : 0 < 4) pFirst.tail.tail.tail.tail.head s7 hpc7 (hreal6.of_mem_eq hm6) acc h7_18
  have h8_tour : s8.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 0 :=
    (hcf8 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans ((congrFun hm6 _).trans
      ((h6_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
        ((h5_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
          (h4_t.trans (getReg_x0 s3)))))
  have h8_pos : s8.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 :=
    (hcf8 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm6 _).trans
      ((h6_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
        (h5_p.trans (getReg_x0 s4))))
  have h8_chg : s8.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0 :=
    (hcf8 SLOT_CHANGED (by unfold SLOT_CHANGED; omega)).trans ((congrFun hm6 _).trans (h6_c.trans (getReg_x0 s5)))
  -- Guards (`3545..3562`)
  obtain ⟨s9, gsG, hcG, hgsG, hpc9, hmG, h9_29, h9_30⟩ := blk00_guards_at hβ2 hβ128 hk128 ht33 ht_pos
    pFirst.tail.tail.tail.tail.tail pG1 pG2 pG3 pG4 pG5 pG6 acc s8 hpc8 ((hr8 .x29).trans h7_29)
    ((hr8 .x30).trans h7_30) h8_tour
  have hreal9 := hreal8.of_mem_eq hmG
  have hsl48 : SlotsBelowEq heap 48 s0 s9 :=
    (((((SlotsBelowEq.of_mem_eq hm03).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h4_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h5_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h6_sl)).trans
      ((SlotsBelowEq.of_mem_eq hm6).trans (SlotsBelowEq.of_controlFrame (by omega) hcf8))).trans
      (SlotsBelowEq.of_mem_eq hmG)
  exact ⟨s9, _, _, (((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hcG,
    by omega, hpc9, hreal9.toBase, hreal9.wordVal,
    (congrFun hmG _).trans h8_tour, (congrFun hmG _).trans h8_pos, (congrFun hmG _).trans h8_chg,
    hsl48, h9_29, h9_30⟩

/-- Block 0 (`bkz_entry`), re-entry (`persist[0] = 1`): restores `SLOT_TOUR/POS/CHANGED` from `persist[1..3]`
and falls through to `IDX_POS_LOOP` when `1 < k` and `tour < cfg.tours`. -/
theorem blk00_entry_reenter_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k tour pos changed : Nat} (hβ2 : 2 ≤ cfg.beta) (hβ128 : cfg.beta ≤ 128)
    (hk2 : 1 < k) (hk128 : k ≤ 128) (ht33 : cfg.tours < 2 ^ 33) (htour_lt : tour < cfg.tours)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hact1 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1)
    (hpt : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour)
    (hpp : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 pos)
    (hpc_w : words ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 changed)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 39 ∧
      t.pc = pcAt IDX_POS_LOOP ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 changed ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b00
  unfold blk00_entry at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3530) (by unfold IDX_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3531) rfl
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3533) (by rw [len_gateNe])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3546) rfl
  have ⟨pG1, hslices⟩ := hslices.seq_cons_eq (next := 3548) (by rw [len_gateLtu])
  have ⟨pG2, hslices⟩ := hslices.seq_cons_eq (next := 3553) (by rw [len_loadConst5])
  have ⟨pG3, hslices⟩ := hslices.seq_cons_eq (next := 3555) (by rw [len_gateLtu])
  have ⟨pG4, hslices⟩ := hslices.seq_cons_eq (next := 3556) rfl
  have ⟨pG5, hslices⟩ := hslices.seq_cons_eq (next := 3561) (by rw [len_loadConst5])
  have ⟨pG6, _⟩ := hslices.seq_cons_eq (next := 3563) (by rw [len_gateLtu])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  have hP0_p : (BkzWord.mk .persist 0).placed cfg := by change 0 < 4; omega
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 3524) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hβ128 ⟨.persist, 0⟩ hP0_p) p0 s0 hpc h29
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3530) (by omega)
    .x21 (by decide) (by decide : 0 < 4) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 1 := hr2_21.trans hact1
  have h2_18 : s2.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr2 .x18 (by decide)).trans hr1_18
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, gs0, hc2, hgs0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have h2_ne0 : s2.getReg .x21 ≠ s2.getReg .x0 := by rw [h2_21, getReg_x0]; decide
  simp only [ne_eq, h2_ne0, not_false_eq_true, ↓reduceIte] at hgs0 hpc3; subst hgs0
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr3 .x18).trans h2_18
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  -- `3533..3539`: load `persist[1..3]` into `SLOT_TOUR/POS/CHANGED`, then `JAL IDX_ENTRY_GUARDS`
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3533) (by omega)
    .x21 (by decide) (by decide : 1 < 4) p3.head s3 hpc3 (hreal0.of_mem_eq hm03) acc h3_18
  obtain ⟨s5, hc4, hpc5, hreal5, h5_t, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3534) (by omega)
    .x21 (by unfold SLOT_TOUR; omega) p3.tail.head s4 hpc4 ((hr4 .x29 (by decide)).trans h3_29) ((hreal0.of_mem_eq hm03).of_mem_eq hm3) acc
  have h5_18 : s5.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr5 .x18).trans ((hr4 .x18 (by decide)).trans h3_18)
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans ((hr4 .x29 (by decide)).trans h3_29)
  have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30).trans ((hr4 .x30 (by decide)).trans h3_30)
  obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3535) (by omega)
    .x22 (by decide) (by decide : 2 < 4) p3.tail.tail.head s5 hpc5 hreal5 acc h5_18
  obtain ⟨s7, hc6, hpc7, hreal7, h7_p, h7_sl, hr7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3536) (by omega)
    .x22 (by unfold SLOT_POS; omega) p3.tail.tail.tail.head s6 hpc6 ((hr6 .x29 (by decide)).trans h5_29) (hreal5.of_mem_eq hm5) acc
  have h7_18 : s7.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr7 .x18).trans ((hr6 .x18 (by decide)).trans h5_18)
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29).trans ((hr6 .x29 (by decide)).trans h5_29)
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (hr7 .x30).trans ((hr6 .x30 (by decide)).trans h5_30)
  obtain ⟨s8, hc7, hpc8, hm7, hr8_23, hr8⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3537) (by omega)
    .x23 (by decide) (by decide : 3 < 4) p3.tail.tail.tail.tail.head s7 hpc7 hreal7 acc h7_18
  obtain ⟨s9, hc8, hpc9, hreal9, h9_c, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3538) (by omega)
    .x23 (by unfold SLOT_CHANGED; omega) p3.tail.tail.tail.tail.tail.head s8 hpc8 ((hr8 .x29 (by decide)).trans h7_29) (hreal7.of_mem_eq hm7) acc
  obtain ⟨s10, hc9, hpc10, hm9, hr10⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENTRY_GUARDS; omega) p3.tail.tail.tail.tail.tail.tail.head s9 hpc9
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29).trans ((hr9 .x29).trans ((hr8 .x29 (by decide)).trans h7_29))
  have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k := (hr10 .x30).trans ((hr9 .x30).trans ((hr8 .x30 (by decide)).trans h7_30))
  have h10_tour : s10.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour :=
    (congrFun hm9 _).trans ((h9_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
      ((congrFun hm7 _).trans ((h7_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
        ((congrFun hm5 _).trans (h5_t.trans (hr4_21.trans hpt))))))
  have h10_pos : s10.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
    (congrFun hm9 _).trans ((h9_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
      ((congrFun hm7 _).trans (h7_p.trans (hr6_22.trans hpp))))
  have h10_chg : s10.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 changed :=
    (congrFun hm9 _).trans (h9_c.trans (hr8_23.trans hpc_w))
  have pG0 := p3.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
  obtain ⟨s11, gsG, hcG, hgsG, hpc11, hmG, h11_29, h11_30⟩ := blk00_guards_at hβ2 hβ128 hk128 ht33 htour_lt
    pG0 pG1 pG2 pG3 pG4 pG5 pG6 acc s10 hpc10 h10_29 h10_30 h10_tour
  simp only [hk2, ↓reduceIte] at hpc11
  have hreal11 := (hreal9.of_mem_eq hm9).of_mem_eq hmG
  have hsl48 : SlotsBelowEq heap 48 s0 s11 :=
    ((((((SlotsBelowEq.of_mem_eq (hm3.trans hm03)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h5_sl)).trans
      ((SlotsBelowEq.of_mem_eq hm5).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h7_sl))).trans
      ((SlotsBelowEq.of_mem_eq hm7).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h9_sl))).trans
      (SlotsBelowEq.of_mem_eq hm9))).trans (SlotsBelowEq.of_mem_eq hmG)
  exact ⟨s11, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hcG,
    by omega, hpc11, hreal11.toBase, hreal11.wordVal,
    (congrFun hmG _).trans h10_tour, (congrFun hmG _).trans h10_pos, (congrFun hmG _).trans h10_chg,
    hsl48, h11_29, h11_30⟩

/-- Block 1 (`bkz_pos_loop`, `3563..3566`): compares `SLOT_POS < k - 1`. -/
theorem blk01_posLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos : Nat} (hk1 : 1 ≤ k) (hk128 : k ≤ 128) (hpos_lt : pos < 2 ^ 60)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_POS_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 4 ∧
      t.pc = pcAt (if pos < k - 1 then IDX_BLOCK_SETUP else IDX_TOUR_END) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b01
  unfold blk01_posLoop at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3565) (by unfold IDX_POS_LOOP; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 3567) (by rw [len_gateLtu])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3563) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p0.head s0 hpc h29 acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3564) (by omega)
    .x22 .x30 (by decide) (-1) p0.tail.head s1 hpc1
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 (k - 1) := by
    rw [hr2_22, h1_30]; exact bv_sub_one hk1 (by omega)
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := (hr2 .x21 (by decide)).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, gs, hc2, hgs, hpc3, hm2, hr3⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_TOUR_END; omega) .x21 .x22 p1 s2 hpc2
  have hlt_iff : (s2.getReg .x21).toNat < (s2.getReg .x22).toNat ↔ pos < k - 1 := by
    rw [h2_21, h2_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpc_eq : s3.pc = pcAt (if pos < k - 1 then IDX_BLOCK_SETUP else IDX_TOUR_END) := by
    by_cases hlt : pos < k - 1
    · have h1 := hlt_iff.mpr hlt; simp only [h1, hlt, ↓reduceIte] at hpc3 ⊢; exact hpc3
    · have h1 : ¬ (s2.getReg .x21).toNat < (s2.getReg .x22).toNat := fun h => hlt (hlt_iff.mp h)
      simp only [h1, hlt, ↓reduceIte] at hpc3 ⊢; exact hpc3
  have hgs_le : gs ≤ 2 := by rw [hgs]; split_ifs <;> omega
  exact ⟨s3, _, (hc0.trans hc1).trans hc2, by omega, hpc_eq, hm2.trans (hm1.trans hm0),
    (hr3 .x29).trans h2_29, (hr3 .x30).trans h2_30⟩

/-- Block 2 (`bkz_block_setup`, `3567..3579`): sets `SLOT_STOP = min(pos + beta, k)`, `SLOT_S = stop - pos`, `SLOT_FOUND = 0`. -/
theorem blk02_blockSetup_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos : Nat} (hβ128 : cfg.beta ≤ 128) (hk128 : k ≤ 128) (hpos : pos + 1 < k)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_BLOCK_SETUP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w) :
    let stop := min (pos + cfg.beta) k
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 13 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      (∀ slot < 64, slot ≠ SLOT_STOP → slot ≠ SLOT_S → slot ≠ SLOT_FOUND →
        t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b02
  unfold blk02_blockSetup at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3568) (by unfold IDX_BLOCK_SETUP; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3573) (by rw [len_loadConst5])
  have ⟨p2, _⟩ := hslices.seq_cons_eq (next := 3580) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3567) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p0.head s0 hpc h29 acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 3568) (by omega)
    .x22 (by decide) cfg.beta (by omega) p1 s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := (hr2 .x21 (by decide)).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 3573) (by omega)
    .x22 .x21 .x22 (by decide) p2.head s2 hpc2
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (pos + cfg.beta) := by rw [hr3_22, h2_21, hr2_22]; exact bv_add_nat
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 pos := (hr3 .x21 (by decide)).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4⟩ := ex_bltu8 (whole := bkzImage cfg) (regions := regions) (cur := 3574) (by omega)
    .x22 .x30 p2.tail.head s3 hpc3
  -- Join the `min` branch (`3574..3576`)
  let stop := min (pos + cfg.beta) k
  have hmin_branch : ∃ s5 bs5, Cps (bkzImage cfg) regions s4 s5 bs5 bs5 ∧ bs5 ≤ 1 ∧
      s5.pc = pcAt 3576 ∧ s5.mem = s0.mem ∧
      s5.getReg .x21 = BitVec.ofNat 64 pos ∧ s5.getReg .x22 = BitVec.ofNat 64 stop ∧
      s5.getReg .x29 = BitVec.ofNat 64 heap ∧ s5.getReg .x30 = BitVec.ofNat 64 k := by
    have hlt_iff : (s3.getReg .x22).toNat < (s3.getReg .x30).toNat ↔ pos + cfg.beta < k := by
      rw [h3_22, h3_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : pos + cfg.beta < k
    · have h1 := hlt_iff.mpr hlt; simp only [h1, ↓reduceIte] at hpc4
      have hstop_eq : stop = pos + cfg.beta := Nat.min_eq_left (by omega)
      refine ⟨s4, 0, Cps.refl (bkzImage cfg) regions s4, Nat.zero_le 1, hpc4, hm3.trans (hm2.trans (hm1.trans hm0)),
        (hr4 .x21).trans h3_21, ((hr4 .x22).trans h3_22).trans (by rw [hstop_eq]),
        (hr4 .x29).trans h3_29, (hr4 .x30).trans h3_30⟩
    · have h1 : ¬ (s3.getReg .x22).toNat < (s3.getReg .x30).toNat := fun h => hlt (hlt_iff.mp h)
      simp only [h1, ↓reduceIte] at hpc4
      have hstop_eq : stop = k := Nat.min_eq_right (by omega)
      obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3575) (by omega)
        .x22 .x30 (by decide) 0 p2.tail.tail.head s4 hpc4
      refine ⟨s5, 1, hc4, le_rfl, hpc5, hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))),
        (hr5 .x21 (by decide)).trans ((hr4 .x21).trans h3_21),
        by rw [hr5_22, (hr4 .x30).trans h3_30, hstop_eq]; change _ + 0#64 = _; exact BitVec.add_zero _,
        (hr5 .x29 (by decide)).trans ((hr4 .x29).trans h3_29),
        (hr5 .x30 (by decide)).trans ((hr4 .x30).trans h3_30)⟩
  obtain ⟨s5, bs5, hc_min, hbs5, hpc5, hm05, h5_21, h5_22, h5_29, h5_30⟩ := hmin_branch
  have pTail := p2.tail.tail.tail
  obtain ⟨s6, hc5, hpc6, hreal6, h6_st, h6_sl, hr6⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3576) (by omega)
    .x22 (by unfold SLOT_STOP; omega) pTail.head s5 hpc5 h5_29 (hreal0.of_mem_eq hm05) acc
  obtain ⟨s7, hc6, hpc7, hm6, hr7_23, hr7⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 3577) (by omega)
    .x23 .x22 .x21 (by decide) pTail.tail.head s6 hpc6
  have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 (stop - pos) := by
    rw [hr7_23, (hr6 .x22).trans h5_22, (hr6 .x21).trans h5_21]
    exact bv_sub_nat (by dsimp [stop]; omega) (by dsimp [stop]; omega)
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans ((hr6 .x29).trans h5_29)
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (hr7 .x30 (by decide)).trans ((hr6 .x30).trans h5_30)
  obtain ⟨s8, hc7, hpc8, hreal8, h8_s, h8_sl, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3578) (by omega)
    .x23 (by unfold SLOT_S; omega) pTail.tail.tail.head s7 hpc7 h7_29 (hreal6.of_mem_eq hm6) acc
  obtain ⟨s9, hc8, hpc9, hreal9, h9_f, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3579) (by omega)
    .x0 (by unfold SLOT_FOUND; omega) pTail.tail.tail.tail.head s8 hpc8 ((hr8 .x29).trans h7_29) hreal8 acc
  refine ⟨s9, _, (((((((hc0.trans hc1).trans hc2).trans hc3).trans hc_min).trans hc5).trans hc6).trans hc7).trans hc8,
    by omega, hpc9, hreal9.toBase, hreal9.wordVal,
    (h9_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_FOUND; omega)).trans
      ((h8_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_S; omega)).trans
        ((congrFun hm6 _).trans (h6_st.trans h5_22))),
    (h9_sl SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_FOUND; omega)).trans (h8_s.trans h7_23),
    h9_f.trans (getReg_x0 s8),
    fun slot hsl hne1 hne2 hne3 =>
      (h9_sl slot hsl hne3).trans ((h8_sl slot hsl hne2).trans
        ((congrFun hm6 _).trans ((h6_sl slot hsl hne1).trans (congrFun hm05 _)))),
    (hr9 .x29).trans ((hr8 .x29).trans h7_29), (hr9 .x30).trans ((hr8 .x30).trans h7_30)⟩

/-- Block 20 (`bkz_no_improve`, `5064..5067`): increments `SLOT_POS` and jumps to `IDX_POS_LOOP`. -/
theorem blk20_noImprove_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap pos : Nat} {baseCells : Cell → Int} {words : BkzWord → Word}
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_NO_IMPROVE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 4 4 ∧
      t.pc = pcAt IDX_POS_LOOP ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 (pos + 1) ∧
      (∀ slot < 64, slot ≠ SLOT_POS → t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b20
  unfold blk20_noImprove at hslices
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5064) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) hslices.head s0 hpc h29 acc
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5065) (by omega)
    .x21 .x21 (by decide) 1 hslices.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (pos + 1) := by rw [hr2_21, hr1_21.trans hPos]; exact bv_add_one
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))
  obtain ⟨s3, hc2, hpc3, hreal3, h3_p, h3_sl, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5066) (by omega)
    .x21 (by unfold SLOT_POS; omega) hslices.tail.tail.head s2 hpc2 h2_29 ((hreal0.of_mem_eq hm0).of_mem_eq hm1) acc
  obtain ⟨s4, hc3, hpc4, hm3, hr4⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_NO_IMPROVE; omega) (by unfold IDX_POS_LOOP; omega) hslices.tail.tail.tail.head s3 hpc3
  have hreal4 := hreal3.of_mem_eq hm3
  exact ⟨s4, ((hc0.trans hc1).trans hc2).trans hc3, hpc4, hreal4.toBase, hreal4.wordVal,
    (congrFun hm3 _).trans (h3_p.trans h2_21),
    fun slot hsl hne => (congrFun hm3 _).trans ((h3_sl slot hsl hne).trans (congrFun (hm1.trans hm0) _)),
    ((hr4 .x29).trans ((hr3 .x29).trans h2_29)).trans h29.symm,
    (hr4 .x30).trans ((hr3 .x30).trans h2_30)⟩

/-- Block 21 (`bkz_tour_end`, `5068..5083`): increments `SLOT_TOUR`, checks `SLOT_CHANGED ≠ 0` and `tour + 1 < cfg.tours`. -/
theorem blk21_tourEnd_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap tour : Nat} (changed : Bool) (ht33 : cfg.tours < 2 ^ 33) (htour_lt : tour < cfg.tours)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc : s0.pc = pcAt IDX_TOUR_END)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hChg : s0.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0))
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 ∧
      if changed ∧ tour + 1 < cfg.tours then
        t.pc = pcAt IDX_POS_LOOP ∧
        t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 (tour + 1) ∧
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0
      else
        t.pc = pcAt IDX_EXIT := by
  have hslices := (bkzBlockSlices cfg).b21
  unfold blk21_tourEnd at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 5072) (by unfold IDX_TOUR_END; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 5074) (by rw [len_gateNe])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 5079) (by rw [len_loadConst5])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 5081) (by rw [len_gateLtu])
  have ⟨p4, _⟩ := hslices.seq_cons_eq (next := 5084) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5068) (by omega)
    .x21 (by decide) (by unfold SLOT_TOUR; omega) p0.head s0 hpc h29 acc
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5069) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (tour + 1) := by rw [hr2_21, hr1_21.trans hTour]; exact bv_add_one
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))
  obtain ⟨s3, hc2, hpc3, hreal3, h3_t, h3_sl, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5070) (by omega)
    .x21 (by unfold SLOT_TOUR; omega) p0.tail.tail.head s2 hpc2 h2_29 ((hreal0.of_mem_eq hm0).of_mem_eq hm1) acc
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5071) (by omega)
    .x22 (by decide) (by unfold SLOT_CHANGED; omega) p0.tail.tail.tail.head s3 hpc3 ((hr3 .x29).trans h2_29) acc
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (hr4 .x21 (by decide)).trans ((hr3 .x21).trans h2_21)
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (if changed then 1 else 0) :=
    hr4_22.trans ((h3_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_TOUR; omega)).trans
      ((congrFun (hm1.trans hm0) _).trans hChg))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans ((hr3 .x29).trans h2_29)
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans ((hr3 .x30).trans h2_30)
  have hsl_04 : SlotsBelowEq heap 48 s0 s4 :=
    ((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h3_sl)).trans
      (SlotsBelowEq.of_mem_eq hm3)
  obtain ⟨s5, gs1, hc4, hgs1, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x22 .x0 p1 s4 hpc4
  cases changed with
  | false =>
    have h4_eq0 : s4.getReg .x22 = s4.getReg .x0 := by rw [h4_22, getReg_x0]; rfl
    simp only [h4_eq0, ne_eq, not_true_eq_false, ↓reduceIte] at hgs1 hpc5; subst hgs1
    have hreal5 := (hreal3.of_mem_eq hm3).of_mem_eq hm4
    refine ⟨s5, _, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega, hreal5.toBase, hreal5.wordVal,
      hsl_04.trans (SlotsBelowEq.of_mem_eq hm4), ((hr5 .x29).trans h4_29).trans h29.symm, (hr5 .x30).trans h4_30, ?_⟩
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]; exact hpc5
  | true =>
    have h4_ne0 : s4.getReg .x22 ≠ s4.getReg .x0 := by rw [h4_22, getReg_x0]; decide
    simp only [ne_eq, h4_ne0, not_false_eq_true, ↓reduceIte] at hgs1 hpc5; subst hgs1
    have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (hr5 .x21).trans h4_21
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
    have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
    obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 5074) (by omega)
      .x22 (by decide) cfg.tours ht33 p2 s5 hpc5
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (hr6 .x21 (by decide)).trans h5_21
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
    have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
    obtain ⟨s7, gs2, hc6, hgs2, hpc7, hm6, hr7⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p3 s6 hpc6
    have hm37 : s7.mem = s3.mem := hm6.trans (hm5.trans (hm4.trans hm3))
    have hlt_iff : (s6.getReg .x21).toNat < (s6.getReg .x22).toNat ↔ tour + 1 < cfg.tours := by
      rw [h6_21, hr6_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : tour + 1 < cfg.tours
    · have hlt2 := hlt_iff.mpr hmore
      simp only [hlt2, ↓reduceIte] at hgs2 hpc7; subst hgs2
      obtain ⟨s8, hc7, hpc8, hreal8, h8_p, h8_sl, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5081) (by omega)
        .x0 (by unfold SLOT_POS; omega) p4.head s7 hpc7 ((hr7 .x29).trans h6_29) (hreal3.of_mem_eq hm37) acc
      obtain ⟨s9, hc8, hpc9, hreal9, h9_c, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5082) (by omega)
        .x0 (by unfold SLOT_CHANGED; omega) p4.tail.head s8 hpc8 ((hr8 .x29).trans ((hr7 .x29).trans h6_29)) hreal8 acc
      obtain ⟨s10, hc9, hpc10, hm9, hr10⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by omega) (by unfold IDX_POS_LOOP; omega) p4.tail.tail.head s9 hpc9
      have hreal10 := hreal9.of_mem_eq hm9
      have hsl48 : SlotsBelowEq heap 48 s0 s10 :=
        ((((hsl_04.trans (SlotsBelowEq.of_mem_eq (hm6.trans (hm5.trans hm4)))).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h8_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h9_sl)).trans
          (SlotsBelowEq.of_mem_eq hm9))
      refine ⟨s10, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9),
        by omega, hreal10.toBase, hreal10.wordVal, hsl48,
        ((hr10 .x29).trans ((hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29).trans h6_29)))).trans h29.symm,
        (hr10 .x30).trans ((hr9 .x30).trans ((hr8 .x30).trans ((hr7 .x30).trans h6_30))), ?_⟩
      simp only [true_and, hmore, ↓reduceIte]
      exact ⟨hpc10,
        (congrFun hm9 _).trans ((h9_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
          ((h8_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
            ((congrFun hm37 _).trans (h3_t.trans h2_21)))),
        (congrFun hm9 _).trans ((h9_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
          (h8_p.trans (getReg_x0 s7))),
        (congrFun hm9 _).trans (h9_c.trans (getReg_x0 s8))⟩
    · have hnotlt : ¬ (s6.getReg .x21).toNat < (s6.getReg .x22).toNat := fun h => hmore (hlt_iff.mp h)
      simp only [hnotlt, ↓reduceIte] at hgs2 hpc7; subst hgs2
      have hreal7 := hreal3.of_mem_eq hm37
      refine ⟨s7, _, (((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6,
        by omega, hreal7.toBase, hreal7.wordVal,
        hsl_04.trans (SlotsBelowEq.of_mem_eq (hm6.trans (hm5.trans hm4))),
        ((hr7 .x29).trans h6_29).trans h29.symm, (hr7 .x30).trans h6_30, ?_⟩
      simp only [true_and, hmore, ↓reduceIte]; exact hpc7

/-- Block 22 (`bkz_exit`, `5084..5085`): sets `x21 := 0` and jumps to `RESUME_OUTPUT_IDX (2990)`. -/
theorem blk22_exit_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s0 : State) (hpc : s0.pc = pcAt IDX_EXIT) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 2 2 ∧
      t.pc = pcAt RESUME_OUTPUT_IDX ∧ t.mem = s0.mem ∧
      t.getReg .x21 = 0#64 ∧ t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b22
  unfold blk22_exit at hslices
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5084) (by omega)
    .x21 .x0 (by decide) 0 hslices.head s0 hpc
  have h1_21 : s1.getReg .x21 = 0#64 := by rw [hr1_21, getReg_x0]; decide
  obtain ⟨s2, hc1, hpc2, hm1, hr2⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_EXIT; omega) (by unfold RESUME_OUTPUT_IDX; omega) hslices.tail.head s1 hpc1
  exact ⟨s2, hc0.trans hc1, hpc2, hm1.trans hm0, (hr2 .x21).trans h1_21,
    (hr2 .x29).trans (hr1 .x29 (by decide)), (hr2 .x30).trans (hr1 .x30 (by decide))⟩

/-! ## Section 4: Coroutine Loops, Output Epilogue, and Master `RiscvPrefixCertificate` -/

/-- State invariant at `IDX_POS_LOOP (3563)` during tour `tour` at position `pos`. -/
structure PosLoopInv (cfg : BkzConfig) {k : Nat} (p S a b : Nat) (basis : Basis k)
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ cfg.beta)
    (tour pos : Nat) (hpos_le : pos ≤ k - 1) (changed : Bool)
    (bTourStart : Hex.Matrix Int k k) (sState : Hex.Internal.LLLState k k)
    (baseCells : Cell → Int) (words : BkzWord → Word) (st : State) : Prop where
  pc : st.pc = pcAt IDX_POS_LOOP
  realizes : CellHeap64.Realizes st (bkzHeap p k a b) baseCells
  wordsVal : ∀ w : BkzWord, w.placed cfg → st.getMem (w.address cfg (bkzHeap p k a b)) = words w
  view : Controller64.NativeView (CellPlan64.project baseCells) sState
  boundary : TargetBounds.Boundary sState
  reduced : Hex.isLLLReduced sState.b (3 / 4) (1 / 2)
  lattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v
  row56 : ∀ i j : Fin k, |(sState.b.row i)[j]| < (2 : Int) ^ 56
  const1 : baseCells ⟨.constant, 1⟩ = 1
  const3 : baseCells ⟨.constant, 3⟩ = 3
  prefixRel : BkzTourPrefixRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num)
    pos hpos_le bTourStart sState.b changed
  reg29 : st.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30 : st.getReg .x30 = BitVec.ofNat 64 k
  slot1 : st.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotK : st.getMem (slotAddress (bkzHeap p k a b) SLOT_K) = BitVec.ofNat 64 k
  slotTour : st.getMem (slotAddress (bkzHeap p k a b) SLOT_TOUR) = BitVec.ofNat 64 tour
  slotPos : st.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos
  slotChg : st.getMem (slotAddress (bkzHeap p k a b) SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0)

/-- Inner BKZ position loop (`pos → k - 1`), exiting at `IDX_TOUR_END (5068)` with `BkzTourRel`. -/
theorem bkz_pos_loop_at (cfg : BkzConfig) (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (ht33 : cfg.tours < 2 ^ 33)
    {k : Nat} (p S a b : Nat) (basis : Basis k)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ cfg.maxDim) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40)
    (hinput : RiscvDimensionInput p basis)
    (hpost : postInsertBoundCheck p k cfg.beta (2 ^ 48) = true)
    (hInsert : InsertSpec cfg (some (dimensionRegions p k (bkzImage cfg) S a b)) (bkzHeap p k a b) k)
    (tour : Nat) (htour_lt : tour < cfg.tours) (bTourStart : Hex.Matrix Int k k)
    (rem : Nat) :
    ∀ (pos : Nat) (hpos_eq : pos + rem = k - 1) (changed : Bool)
      (sState : Hex.Internal.LLLState k k) (baseCells : Cell → Int) (words : BkzWord → Word) (s0 : State),
      PosLoopInv cfg p S a b basis hk2 hβ2 tour pos (by omega) changed bTourStart sState baseCells words s0 →
      ∃ (t : State) (steps cycles : Nat) (changed' : Bool)
        (sState' : Hex.Internal.LLLState k k) (baseCells' : Cell → Int) (words' : BkzWord → Word),
        Cps (bkzImage cfg) (some (dimensionRegions p k (bkzImage cfg) S a b)) s0 t steps cycles ∧
        steps ≤ rem * bkzStepCyclesBound cfg + 4 ∧
        cycles ≤ rem * bkzStepCyclesBound cfg + 4 ∧
        t.pc = pcAt IDX_TOUR_END ∧
        CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
        (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words' w) ∧
        Controller64.NativeView (CellPlan64.project baseCells') sState' ∧
        TargetBounds.Boundary sState' ∧
        Hex.isLLLReduced sState'.b (3 / 4) (1 / 2) ∧
        (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState'.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
        (∀ i j : Fin k, |(sState'.b.row i)[j]| < (2 : Int) ^ 56) ∧
        baseCells' ⟨.constant, 1⟩ = 1 ∧
        baseCells' ⟨.constant, 3⟩ = 3 ∧
        BkzTourRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num) bTourStart sState'.b changed' ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) SLOT_K) = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) SLOT_TOUR) = BitVec.ofNat 64 tour ∧
        t.getMem (slotAddress (bkzHeap p k a b) SLOT_CHANGED) = BitVec.ofNat 64 (if changed' then 1 else 0) := by
  let heap := bkzHeap p k a b
  let regs := dimensionRegions p k (bkzImage cfg) S a b
  have hmax128 : cfg.maxDim ≤ 128 := hcfg.2.1
  have hβ128 : cfg.beta ≤ 128 := by omega
  have hp128 : p ≤ 128 := by omega
  have hk128 : k ≤ 128 := by omega
  have hacc := bkzAccess_of_layout cfg hβ128 p k S a b hp128 hk128 hb hlim hS_lo hS_hi
  induction rem with
  | zero =>
    intro pos hpos_eq changed sState baseCells words s0 inv
    have hpos_end : pos = k - 1 := by omega
    obtain ⟨s1, bs1, hc1, hbs1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk01_posLoop_at (by omega) hk128 (by omega) hacc s0 inv.pc inv.reg29 inv.reg30 inv.slotPos
    simp only [show ¬ (pos < k - 1) by omega, ↓reduceIte] at hpc1
    have htourRel : BkzTourRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num) bTourStart sState.b changed := by
      unfold BkzTourRel; subst hpos_end; exact inv.prefixRel
    exact ⟨s1, bs1, bs1, changed, sState, baseCells, words, hc1, by omega, by omega, hpc1,
      baseRealizes_of_mem_eq inv.realizes hm1,
      fun w hw => (congrFun hm1 _).trans (inv.wordsVal w hw),
      inv.view, inv.boundary, inv.reduced, inv.lattice, inv.row56, inv.const1, inv.const3,
      htourRel, h29_1, h30_1,
      (congrFun hm1 _).trans inv.slot1, (congrFun hm1 _).trans inv.slotK,
      (congrFun hm1 _).trans inv.slotTour, (congrFun hm1 _).trans inv.slotChg⟩
  | succ rem ih =>
    intro pos hpos_eq changed sState baseCells words s0 inv
    have hpos_lt : pos < k - 1 := by omega
    -- 1. `blk01_posLoop`: continues to `IDX_BLOCK_SETUP`
    obtain ⟨s1, bs1, hc1, hbs1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk01_posLoop_at (by omega) hk128 (by omega) hacc s0 inv.pc inv.reg29 inv.reg30 inv.slotPos
    simp only [hpos_lt, ↓reduceIte] at hpc1
    -- 2. `blk02_blockSetup`: computes `stop = min(pos + cfg.beta, k)`, `s = stop - pos`, `SLOT_FOUND = 0`
    obtain ⟨s2, bs2, hc2, hbs2, hpc2, hReal2, hWords2, hStop2, hS2, hFound2, hsl2, h29_2, h30_2⟩ :=
      blk02_blockSetup_at hβ128 hk128 (by omega) hacc s1 hpc1 h29_1 h30_1
        ((congrFun hm1 _).trans inv.slotPos)
        (baseRealizes_of_mem_eq inv.realizes hm1)
        (fun w hw => (congrFun hm1 _).trans (inv.wordsVal w hw))
    let stop := min (pos + cfg.beta) k
    have hstop_le : stop ≤ k := Nat.min_le_right _ _
    have hpos_lt2 : pos + 2 ≤ stop := by dsimp [stop]; omega
    have hs_leβ : stop - pos ≤ cfg.beta := by dsimp [stop]; omega
    have hctx : EnumCtx cfg (some regs) heap k pos stop sState :=
      ⟨hcfg, hβ36, by omega, hpos_lt2, hstop_le, hs_leβ, inv.boundary, inv.reduced, hacc⟩
    -- 3. `bkz_enum_at` (`blocks 3..15`)
    have hPos2 : s2.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
      (hsl2 SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_STOP; omega)
        (by unfold SLOT_POS SLOT_S; omega) (by unfold SLOT_POS SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotPos)
    have hTour2 : s2.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour :=
      (hsl2 SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_STOP; omega)
        (by unfold SLOT_TOUR SLOT_S; omega) (by unfold SLOT_TOUR SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotTour)
    have hChg2 : s2.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0) :=
      (hsl2 SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_STOP; omega)
        (by unfold SLOT_CHANGED SLOT_S; omega) (by unfold SLOT_CHANGED SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotChg)
    have hSlot1_2 : s2.getMem (slotAddress heap 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl2 1 (by omega) (by unfold SLOT_STOP; omega) (by unfold SLOT_S; omega) (by unfold SLOT_FOUND; omega)).trans
        ((congrFun hm1 _).trans inv.slot1)
    have hSlotK_2 : s2.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k :=
      (hsl2 SLOT_K (by unfold SLOT_K; omega) (by unfold SLOT_K SLOT_STOP; omega)
        (by unfold SLOT_K SLOT_S; omega) (by unfold SLOT_K SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotK)
    obtain ⟨found, zBest, s3, bs3, bc3, baseCells3, words3, hc3, hbs3, hbc3, hpc3, hReal3, hWords3,
        hNonWide3, _, hsl3, h29_3, h30_3, hBestZ3, hzBest_ne, hzBest42, hopt3, hlt3, heq3⟩ :=
      bkz_enum_at hctx inv.view inv.const1 s2 hpc2 h29_2 hPos2 hStop2 hS2 hFound2 hReal2 hWords2
    have hofValid : (Hex.Internal.LLLState.ofBasis sState.b).Valid := HexLLLTheory.LLLState.ofBasis_valid sState.b
    have hnorm_ofBasis : ∀ w : Fin (stop - pos) → Int,
        blockClearedNorm (Hex.Internal.LLLState.ofBasis sState.b) pos stop hstop_le w =
          blockClearedNorm sState pos stop hstop_le w := fun w =>
      blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis sState.b) sState hofValid inv.boundary.valid rfl pos stop hstop_le w
    -- Branch on `found : Bool`
    cases found with
    | false =>
      -- `no_improve` branch (`blk20_noImprove` → `IDX_POS_LOOP` at `pos + 1`)
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
      have hPos3 : s3.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
        (hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos2
      obtain ⟨s4, hc4, hpc4, hReal4, hWords4, hPos4, hsl4, h29_4, h30_4⟩ :=
        blk20_noImprove_at hacc s3 hpc3 h29_3 hPos3 hReal3 hWords3
      have hstep : BkzStepRel (by omega : 1 ≤ k) hβ2 pos (by omega) (3 / 4) (by norm_num) (by norm_num)
          sState.b sState.b false := by
        refine BkzStepRel.no_improve sState.b fun w hw => ?_
        rw [hnorm_ofBasis (blockUnit0 pos stop), hnorm_ofBasis w, ← heq3 rfl]
        exact hopt3 w hw
      have hview4 : Controller64.NativeView (CellPlan64.project baseCells3) sState :=
        ⟨fun i j => (hNonWide3 ⟨.basis, 128 * i.val + j.val⟩ (by decide : Kind.basis ≠ Kind.wide)).trans (inv.view.basis i j),
         fun i j hji => (hNonWide3 ⟨.nu, 128 * i.val + j.val⟩ (by decide : Kind.nu ≠ Kind.wide)).trans (inv.view.coefficient i j hji),
         fun i => (hNonWide3 ⟨.determinant, i.val⟩ (by decide : Kind.determinant ≠ Kind.wide)).trans (inv.view.determinant i)⟩
      have hinv4 : PosLoopInv cfg p S a b basis hk2 hβ2 tour (pos + 1) (by omega) changed bTourStart sState baseCells3 words3 s4 :=
        ⟨hpc4, hReal4, hWords4, hview4, inv.boundary, inv.reduced, inv.lattice, inv.row56,
          (hNonWide3 ⟨.constant, 1⟩ (by decide)).trans inv.const1,
          (hNonWide3 ⟨.constant, 3⟩ (by decide)).trans inv.const3,
          by simpa only [Bool.or_false] using BkzTourPrefixRel.succ (by omega) inv.prefixRel hstep,
          h29_4.trans h29_3, h30_4.trans (h30_3.trans h30_2),
          (hsl4 1 (by omega) (by unfold SLOT_POS; omega)).trans ((hsl3 1 (by omega)).trans hSlot1_2),
          (hsl4 SLOT_K (by unfold SLOT_K; omega) (by unfold SLOT_K SLOT_POS; omega)).trans ((hsl3 SLOT_K (by unfold SLOT_K; omega)).trans hSlotK_2),
          (hsl4 SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans ((hsl3 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans hTour2),
          hPos4,
          (hsl4 SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_POS; omega)).trans ((hsl3 SLOT_CHANGED (by unfold SLOT_CHANGED; omega)).trans hChg2)⟩
      obtain ⟨sEnd, rS, rC, ch', sState', bCells', w', hcR, hrS, hrC, hpcEnd, hR1, hW1, hV1, hBd1, hRd1, hLat1, hRow1,
          hC1', hC3', hTour1, h29E, h30E, hS1E, hSKE, hSTE, hSCE⟩ :=
        ih (pos + 1) (by omega) changed sState baseCells3 words3 s4 hinv4
      have hstep_head : bs1 + bs2 + bs3 + 4 ≤ bkzStepCyclesBound cfg ∧ bs1 + bs2 + bc3 + 4 ≤ bkzStepCyclesBound cfg := by
        unfold bkzStepCyclesBound; omega
      have hmul_step : bkzStepCyclesBound cfg + (rem * bkzStepCyclesBound cfg + 4) =
          (rem + 1) * bkzStepCyclesBound cfg + 4 := by ring
      exact ⟨sEnd, _, _, ch', sState', bCells', w', (((hc1.trans hc2).trans hc3).trans hc4).trans hcR,
        by omega, by omega, hpcEnd, hR1, hW1, hV1, hBd1, hRd1, hLat1, hRow1,
        hC1', hC3', hTour1, h29E, h30E, hS1E, hSKE, hSTE, hSCE⟩
    | true =>
      -- `improve` branch (`InsertSpec` → `bkz_reenter_lll_at` → `blk00_entry_reenter_at` → `IDX_POS_LOOP`)
      simp only [↓reduceIte] at hpc3
      have hbasis3 : ∀ i j : Fin k, baseCells3 (CellStaging64.basis i.val j.val) = (sState.b.row i)[j.val]'j.isLt :=
        fun i j => (hNonWide3 ⟨.basis, 128 * i.val + j.val⟩ (by decide : Kind.basis ≠ Kind.wide)).trans (inv.view.basis i j)
      obtain ⟨hB0_ok, hFit_ok, hSum_ok, hFuel_ok, hEntry_ok⟩ := postInsert_bounds_of_short
        basis hinput sState inv.boundary.valid inv.boundary.independent inv.lattice inv.reduced
        pos stop (by omega) hstop_le hs_leβ hβ36 zBest hzBest_ne (le_of_lt (hlt3 rfl)) hzBest42 hpost
      have hSlotK_3 : s3.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k := (hsl3 SLOT_K (by unfold SLOT_K; omega)).trans hSlotK_2
      have hTour3 : s3.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour := (hsl3 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans hTour2
      have hPos3 : s3.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos := (hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos2
      have hS3 : s3.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos) := (hsl3 SLOT_S (by unfold SLOT_S; omega)).trans hS2
      have hSlot1_3 : s3.getMem (slotAddress heap 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) := (hsl3 1 (by omega)).trans hSlot1_2
      -- 4a. `InsertSpec.run` (`4637 → 337`)
      have hpos_add_s : pos + (stop - pos) = stop := by omega
      obtain ⟨s4, insS, insC, baseCells4, words4, hc4, hinsS, hinsC, hpc4, hReal4, hWords4, hbasis4, hConst4,
          hP0_4, hP1_4, hP2_4, hP3_4, hSlots012_4, h29_4, h30_4⟩ :=
        hInsert.run (tour := tour) (pos := pos) (s := stop - pos)
          (B0 := Nat.sqrt (2 ^ (k - 1) * k * (2 ^ riscvDimensionEntryBits p) ^ 2)) (pairCap := 122)
          (by omega) hs_leβ (by omega) sState.b zBest hB0_ok hFit_ok hSum_ok hFuel_ok
          hbasis3 hBestZ3 s3 hpc3 h29_3 (h30_3.trans h30_2) hSlotK_3 hTour3 hPos3 hS3 hReal3 hWords3
      -- Rewrite `bOut` to `euclideanInsert sState.b pos stop zBest`
      let bIns := euclideanInsert sState.b pos stop zBest
      have hbOut_eq : euclideanInsert sState.b pos (pos + (stop - pos)) (fun u => zBest ⟨u.val, by omega⟩) = bIns := by
        have haux : ∀ (stop' : Nat) (_ : stop' = stop) (hpf : ∀ u : Fin (stop' - pos), u.val < stop - pos),
            euclideanInsert sState.b pos stop' (fun u => zBest ⟨u.val, hpf u⟩) =
              euclideanInsert sState.b pos stop zBest := by
          rintro _ rfl _; rfl
        exact haux (pos + (stop - pos)) hpos_add_s _
      rw [hbOut_eq] at hbasis4
      have hins_ind : bIns.independent := euclideanInsert_independent sState.b pos stop zBest inv.boundary.independent
      -- 4b. `bkz_reenter_lll_at` (`337 → 2989 → 3524`)
      obtain ⟨s5, lllS, lllC, baseCells5, sState5, hc5, hlllS, hlllC, hpc5, hReal5, hView5, hb5_eq,
          hBd5, hRed5, hRow5, hC1_5, hC3_5, h29_5, h30_5, hSlot1_5, hSlotK_5, hWords5⟩ :=
        bkz_reenter_lll_at cfg hβ128 p S a b bIns (by omega) hk128 hp128 hb hlim hS_lo hS_hi
          hEntry_ok hins_ind hbasis4
          ((hConst4 ⟨.constant, 1⟩ rfl).trans ((hNonWide3 ⟨.constant, 1⟩ (by decide)).trans inv.const1))
          ((hConst4 ⟨.constant, 3⟩ rfl).trans ((hNonWide3 ⟨.constant, 3⟩ (by decide)).trans inv.const3))
          s4 hpc4 h29_4 h30_4
          ((hSlots012_4 1 (by simp)).trans hSlot1_3) ((hSlots012_4 SLOT_K (by simp [SLOT_K])).trans hSlotK_3)
          hReal4 hWords4
      -- 4c. `blk00_entry_reenter_at` (`3524 → 3563`)
      obtain ⟨s6, bs6, hc6, hbs6, hpc6, hReal6, hWords6, hTour6, hPos6, hChg6, hsl6, h29_6, h30_6⟩ :=
        blk00_entry_reenter_at hβ2 hβ128 (by omega) hk128 ht33 htour_lt hP0_4 hP1_4 hP2_4 hP3_4 hacc
          s5 hpc5 h29_5 h30_5 hReal5 hWords5
      -- Build `BkzStepRel.improve` and `PosLoopInv` at `pos + 1`!
      have hstep : BkzStepRel (by omega : 1 ≤ k) hβ2 pos (by omega) (3 / 4) (by norm_num) (by norm_num)
          sState.b sState5.b true := by
        rw [hb5_eq]
        refine BkzStepRel.improve sState.b zBest hzBest_ne ?_ ?_
        · rw [hnorm_ofBasis zBest, hnorm_ofBasis (blockUnit0 pos stop)]; exact hlt3 rfl
        · intro w hw; rw [hnorm_ofBasis zBest, hnorm_ofBasis w]; exact hopt3 w hw
      have hlat5 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState5.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
        fun v => (bkzStepRel_memLattice_iff hstep v).trans (inv.lattice v)
      have hinv6 : PosLoopInv cfg p S a b basis hk2 hβ2 tour (pos + 1) (by omega) true bTourStart sState5 baseCells5 words4 s6 :=
        ⟨hpc6, hReal6, hWords6, hView5, hBd5, hRed5, hlat5, hRow5, hC1_5, hC3_5,
          by simpa only [Bool.or_true] using BkzTourPrefixRel.succ (by omega) inv.prefixRel hstep,
          h29_6, h30_6, (hsl6 1 (by omega)).trans hSlot1_5, (hsl6 SLOT_K (by unfold SLOT_K; omega)).trans hSlotK_5,
          hTour6, hPos6, hChg6⟩
      obtain ⟨sEnd, rS, rC, ch', sState', bCells', w', hcR, hrS, hrC, hpcEnd, hR1, hW1, hV1, hBd1, hRd1, hLat1, hRow1,
          hC1', hC3', hTour1, h29E, h30E, hS1E, hSKE, hSTE, hSCE⟩ :=
        ih (pos + 1) (by omega) true sState5 baseCells5 words4 s6 hinv6
      -- Bound insertion cycles by `bkzInsertCyclesBound cfg`
      have hins_le : insS ≤ bkzInsertCyclesBound cfg ∧ insC ≤ bkzInsertCyclesBound cfg := by
        unfold bkzInsertCyclesBound
        have hk_le : k ≤ cfg.maxDim := le_trans hkp hp
        have h1 : (stop - pos) * (k * 171 + 60) ≤ cfg.beta * (cfg.maxDim * 171 + 60) :=
          Nat.mul_le_mul hs_leβ (by omega)
        have h2 : (stop - pos - 1) * (122 * (k * 1170 + 130) + 40) ≤
            (cfg.beta - 1) * (122 * (cfg.maxDim * 1170 + 130) + 40) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : (stop - pos) * (k * 167 + 60) ≤ (stop - pos) * (k * 171 + 60) :=
          Nat.mul_le_mul_left _ (by omega)
        have h4 : (stop - pos - 1) * (122 * (k * 1160 + 120) + 40) ≤
            (stop - pos - 1) * (122 * (k * 1170 + 130) + 40) :=
          Nat.mul_le_mul_left _ (by omega)
        exact ⟨by omega, by omega⟩
      have hstep_head : bs1 + bs2 + bs3 + insS + lllS + bs6 ≤ bkzStepCyclesBound cfg ∧
          bs1 + bs2 + bc3 + insC + lllC + bs6 ≤ bkzStepCyclesBound cfg := by
        unfold bkzStepCyclesBound; omega
      have hmul_step : bkzStepCyclesBound cfg + (rem * bkzStepCyclesBound cfg + 4) =
          (rem + 1) * bkzStepCyclesBound cfg + 4 := by ring
      exact ⟨sEnd, _, _, ch', sState', bCells', w',
        (((((hc1.trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hcR,
        by omega, by omega, hpcEnd, hR1, hW1, hV1, hBd1, hRd1, hLat1, hRow1,
        hC1', hC3', hTour1, h29E, h30E, hS1E, hSKE, hSTE, hSCE⟩

/-- Outer BKZ tour loop (`tour → cfg.tours` or early exit at `changed = false`), exiting at `IDX_EXIT (5084)`
with a full `BkzRunRel ... cfg.tours` certificate. -/
theorem bkz_tour_loop_at (cfg : BkzConfig) (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (ht33 : cfg.tours < 2 ^ 33)
    {k : Nat} (p S a b : Nat) (basis : Basis k)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ cfg.maxDim) (hb : 0 < b) (hlim : a ≤ 2 ^ 32 * b)
    (hS_lo : bkzSpaceBound cfg ≤ S) (hS_hi : S < 2 ^ 40)
    (hinput : RiscvDimensionInput p basis)
    (hpost : postInsertBoundCheck p k cfg.beta (2 ^ 48) = true)
    (hInsert : InsertSpec cfg (some (dimensionRegions p k (bkzImage cfg) S a b)) (bkzHeap p k a b) k)
    (remTours : Nat) :
    ∀ (tour : Nat) (ht_eq : tour + remTours = cfg.tours) (hrem1 : 1 ≤ remTours)
      (sState : Hex.Internal.LLLState k k) (baseCells : Cell → Int) (words : BkzWord → Word) (s0 : State),
      BkzRunRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num) (bkzFromBasis basis) sState.b tour →
      PosLoopInv cfg p S a b basis hk2 hβ2 tour 0 (Nat.zero_le _) false sState.b sState baseCells words s0 →
      ∃ (t : State) (steps cycles : Nat) (bOut : Hex.Matrix Int k k) (baseCells' : Cell → Int),
        Cps (bkzImage cfg) (some (dimensionRegions p k (bkzImage cfg) S a b)) s0 t steps cycles ∧
        steps ≤ remTours * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) ∧
        cycles ≤ remTours * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) ∧
        t.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
        (∀ i j : Fin k, baseCells' (CellStaging64.basis i.val j.val) = (bOut.row i)[j]) ∧
        (∀ i j : Fin k, |(bOut.row i)[j]| < (2 : Int) ^ 56) ∧
        BkzRunRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) SLOT_K) = BitVec.ofNat 64 k := by
  let heap := bkzHeap p k a b
  let regs := dimensionRegions p k (bkzImage cfg) S a b
  have hmax128 : cfg.maxDim ≤ 128 := hcfg.2.1
  have hβ128 : cfg.beta ≤ 128 := by omega
  have hp128 : p ≤ 128 := by omega
  have hk128 : k ≤ 128 := by omega
  have hacc := bkzAccess_of_layout cfg hβ128 p k S a b hp128 hk128 hb hlim hS_lo hS_hi
  induction remTours with
  | zero => intro _ _ hrem1; omega
  | succ rem ih =>
    intro tour ht_eq _ sState baseCells words s0 hrunPrev inv0
    have htour_lt : tour < cfg.tours := by omega
    obtain ⟨s1, psS, psC, ch, sState1, bCells1, w1, hcP, hpsS, hpsC, hpc1, hR1, hW1, hV1, hBd1, hRd1, hLat1, hRow1,
        hC1_1, hC3_1, hTour1, h29_1, h30_1, hS1_1, hSK_1, hST_1, hSC_1⟩ :=
      bkz_pos_loop_at cfg hcfg hβ2 hβ36 ht33 p S a b basis hk2 hkp hp hb hlim hS_lo hS_hi hinput hpost hInsert
        tour htour_lt sState.b (k - 1) 0 (Nat.zero_add _) false sState baseCells words s0 inv0
    obtain ⟨s2, bs2, hc2, hbs2, hR2, hW2, hsl2, h29_2, h30_2, hbr2⟩ :=
      blk21_tourEnd_at ch ht33 htour_lt hacc s1 hpc1 h29_1 hST_1 hSC_1 hR1 hW1
    have htourC_le : (k - 1) * bkzStepCyclesBound cfg + 4 + 16 ≤ (cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30 := by
      have : (k - 1) * bkzStepCyclesBound cfg ≤ (cfg.maxDim - 1) * bkzStepCyclesBound cfg :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hcont : ch ∧ tour + 1 < cfg.tours
    · -- Continue to next tour `tour + 1` (`ch = true ∧ rem ≥ 1`)
      simp only [hcont] at hbr2
      obtain ⟨hpc2, hST2, hSP2, hSC2⟩ := hbr2
      have hrunNext : BkzRunRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num)
          (bkzFromBasis basis) sState1.b (tour + 1) := BkzRunRel.step hrunPrev hTour1
      have hinv2 : PosLoopInv cfg p S a b basis hk2 hβ2 (tour + 1) 0 (Nat.zero_le _) false sState1.b sState1 bCells1 w1 s2 :=
        ⟨hpc2, hR2, hW2, hV1, hBd1, hRd1, hLat1, hRow1, hC1_1, hC3_1, BkzTourPrefixRel.zero _,
          h29_2.trans h29_1, h30_2.trans h30_1, (hsl2 1 (by omega)).trans hS1_1,
          (hsl2 SLOT_K (by unfold SLOT_K; omega)).trans hSK_1, hST2, hSP2, hSC2⟩
      obtain ⟨sEnd, tS, tC, bOut, bCellsE, hcT, htS, htC, hpcE, hRE, hbasE, hrowE, hrunE, h29E, h30E, hS1E, hSKE⟩ :=
        ih (tour + 1) (by omega) (by omega) sState1 bCells1 w1 s2 hrunNext hinv2
      have hmul_eq : ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) +
          rem * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) =
          (rem + 1) * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) := by ring
      exact ⟨sEnd, _, _, bOut, bCellsE, (hcP.trans hc2).trans hcT,
        by omega, by omega, hpcE, hRE, hbasE, hrowE, hrunE, h29E, h30E, hS1E, hSKE⟩
    · -- Exit at `IDX_EXIT` (either `ch = false` early fixed point, or `tour + 1 = cfg.tours`)
      simp only [hcont, ↓reduceIte] at hbr2
      have hrunFinal : BkzRunRel (by omega : 1 ≤ k) hβ2 (3 / 4) (by norm_num) (by norm_num)
          (bkzFromBasis basis) sState1.b cfg.tours := by
        cases ch with
        | false =>
          have heq := bkzTourRel_eq_of_false hTour1
          rw [heq] at hTour1 ⊢
          exact BkzRunRel.earlyExit hrunPrev htour_lt hTour1
        | true =>
          have hnotlt : ¬ (tour + 1 < cfg.tours) := fun h => hcont ⟨rfl, h⟩
          have ht_end : tour + 1 = cfg.tours := by omega
          rw [← ht_end]; exact BkzRunRel.step hrunPrev hTour1
      have h1_le_rem : 1 * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) ≤
          (rem + 1) * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨s2, _, _, sState1.b, bCells1, hcP.trans hc2, by omega, by omega, hbr2, hR2,
        fun i j => hV1.basis i j, hRow1, hrunFinal,
        h29_2.trans h29_1, h30_2.trans h30_1,
        (hsl2 1 (by omega)).trans hS1_1, (hsl2 SLOT_K (by unfold SLOT_K; omega)).trans hSK_1⟩

/-- Full deterministic execution of `bkzImage cfg` on any admitted `(p, k, basis)` instance,
parameterized by a general quality bridge `hQual` on `BkzRunRel`. -/
theorem bkz_run_at_gen
    (cfg : BkzConfig) (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours33 : cfg.tours < 2 ^ 33)
    (W S gammaNum gammaDen : Nat)
    (hW_room : bkzCycleBound cfg ≤ W)
    (hS_room : bkzSpaceBound cfg ≤ S) (hS_max : S < 2 ^ 40)
    (hgamma_pos : 0 < gammaNum ∧ 0 < gammaDen)
    (hgamma_lim : gammaNum ≤ 2 ^ 32 * gammaDen)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ cfg.maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      BkzRunRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ cfg.maxDim)
    (hpost : 2 ≤ k → postInsertBoundCheck p k cfg.beta (2 ^ 48) = true)
    (hInsert : 2 ≤ k → InsertSpec cfg (some (dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen))
      (bkzHeap p k gammaNum gammaDen) k)
    (hinput : RiscvDimensionInput p basis) :
    let result := execute (bkzImage cfg) W
      (riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen)
      (some (dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen result.state) ∧
    result.cycles ≤ W := by
  let heap := bkzHeap p k gammaNum gammaDen
  let regs := dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen
  let sInit := riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen
  have hmax128 : cfg.maxDim ≤ 128 := hcfg.2.1
  have hβ128 : cfg.beta ≤ 128 := by omega
  have hp128 : p ≤ 128 := by omega
  have hk128 : k ≤ 128 := by omega
  have hacc := bkzAccess_of_layout cfg hβ128 p k S gammaNum gammaDen hp128 hk128 hgamma_pos.2 hgamma_lim hS_room hS_max
  -- 1. Startup + Initial LLL (`0 → 2989 → 3524`)
  obtain ⟨sEntry, stS, stC, baseCells0, sState0, hcStart, hstS, hstC, hpcEntry, hReal0, hView0,
      hb0_eq, hBd0, hRed0, hRow0, hC1_0, hC3_0, h29_0, h30_0, hSlot1_0, hSlotK_0, hWords0⟩ :=
    bkz_startup_and_lll_at cfg hβ128 p S gammaNum gammaDen basis hk0 hkp hp128 hgamma_pos.2 hgamma_lim hS_room hS_max hinput
  -- 2. Block 0 first entry (`3524 → IDX_EXIT` if `k = 1` else `IDX_POS_LOOP`)
  obtain ⟨sAfter0, bs0, words1, hc0, hbs0, hpc0, hReal1, hWords1, hTour1, hPos1, hChg1, hsl0, h29_1, h30_1⟩ :=
    blk00_entry_first_at hβ2 hβ128 hk128 (by omega) htours33 (words := fun _ => 0#64) rfl hacc sEntry hpcEntry h29_0 h30_0 hReal0 hWords0
  -- 3. Reach `IDX_EXIT (5084)` with `BkzRunRel ... cfg.tours` in both `k = 1` and `2 ≤ k` cases
  have hreachExit : ∃ (sExit : State) (runS runC : Nat) (bOut : Hex.Matrix Int k k) (baseCellsE : Cell → Int),
      Cps (bkzImage cfg) (some regs) sInit sExit runS runC ∧
      runS ≤ CellRiscv64.coreBudget + cfg.tours * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) + 50 ∧
      runC ≤ CellRiscv64.coreBudget + cfg.tours * ((cfg.maxDim - 1) * bkzStepCyclesBound cfg + 30) + 50 ∧
      sExit.pc = pcAt IDX_EXIT ∧
      CellHeap64.Realizes sExit heap baseCellsE ∧
      (∀ i j : Fin k, baseCellsE (CellStaging64.basis i.val j.val) = (bOut.row i)[j]) ∧
      (∀ i j : Fin k, |(bOut.row i)[j]| < (2 : Int) ^ 56) ∧
      BkzRunRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours ∧
      sExit.getReg .x29 = BitVec.ofNat 64 heap ∧
      sExit.getReg .x30 = BitVec.ofNat 64 k ∧
      sExit.getMem (slotAddress heap 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      sExit.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k := by
    by_cases hk2 : 2 ≤ k
    · have h1k : 1 < k := by omega
      simp only [h1k, ↓reduceIte] at hpc0
      have hrun0 : BkzRunRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num)
          (bkzFromBasis basis) sState0.b 0 := by rw [hb0_eq]; exact BkzRunRel.zero _
      have hlat0 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState0.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
        fun v => bkzRunRel_memLattice_iff hrun0 v
      have hinv0 : PosLoopInv cfg p S gammaNum gammaDen basis hk2 hβ2 0 0 (Nat.zero_le _) false sState0.b sState0 baseCells0 words1 sAfter0 :=
        ⟨hpc0, hReal1, hWords1, hView0, hBd0, hRed0, hlat0, hRow0, hC1_0, hC3_0, BkzTourPrefixRel.zero _,
          h29_1, h30_1, (hsl0 1 (by omega)).trans hSlot1_0, (hsl0 SLOT_K (by unfold SLOT_K; omega)).trans hSlotK_0,
          hTour1, hPos1, hChg1⟩
      obtain ⟨sExit, tS, tC, bOut, bCellsE, hcT, htS, htC, hpcE, hRE, hbasE, hrowE, hrunE, h29E, h30E, hS1E, hSKE⟩ :=
        bkz_tour_loop_at cfg hcfg hβ2 hβ36 htours33 p S gammaNum gammaDen basis hk2 hkp hp hgamma_pos.2 hgamma_lim
          hS_room hS_max hinput (hpost hk2) (hInsert hk2) cfg.tours 0 (Nat.zero_add _) htours1
          sState0 baseCells0 words1 sAfter0 hrun0 hinv0
      exact ⟨sExit, _, _, bOut, bCellsE, (hcStart.trans hc0).trans hcT, by omega, by omega,
        hpcE, hRE, hbasE, hrowE, hrunE, h29E, h30E, hS1E, hSKE⟩
    · have hk1 : k = 1 := by omega
      have hnot1 : ¬ (1 < k) := by omega
      simp only [hnot1, ↓reduceIte] at hpc0
      have hrun0 : BkzRunRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num)
          (bkzFromBasis basis) sState0.b 0 := by rw [hb0_eq]; exact BkzRunRel.zero _
      have hfix1 : BkzTourRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num) sState0.b sState0.b false := by
        have hzero : ∀ m (hm : m ≤ k - 1), m = 0 →
            BkzTourPrefixRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num) m hm sState0.b sState0.b false := by
          rintro _ _ rfl; exact BkzTourPrefixRel.zero sState0.b
        exact hzero (k - 1) le_rfl (by omega)
      have hrunT : BkzRunRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num)
          (bkzFromBasis basis) sState0.b cfg.tours :=
        BkzRunRel.earlyExit hrun0 htours1 hfix1
      exact ⟨sAfter0, _, _, sState0.b, baseCells0, hcStart.trans hc0, by omega, by omega,
        hpc0, hReal1, fun i j => hView0.basis i j, hRow0, hrunT, h29_1, h30_1,
        (hsl0 1 (by omega)).trans hSlot1_0, (hsl0 SLOT_K (by unfold SLOT_K; omega)).trans hSlotK_0⟩
  obtain ⟨sExit, runS, runC, bOut, baseCellsE, hcRun, hrunS, hrunC, hpcExit, hRealE, hbasE, hrowE, hrunE,
      h29E, h30E, hSlot1E, hSlotKE⟩ := hreachExit
  -- 4. Block 22 (`blk22_exit`: `5084 → 2990`, `x21 := 0`) + Transported `CellOuter64.output_wide_at`!
  obtain ⟨s2990, hcExit, hpc2990, hmExit, hx21_0, h29_2990, h30_2990⟩ :=
    blk22_exit_at (cfg := cfg) (regions := some regs) sExit hpcExit
  have hReal2990 : CellHeap64.Realizes (s2990.setPC (pcAt 2989)) heap baseCellsE :=
    baseRealizes_of_mem_eq hRealE hmExit
  have hbnds := bkzLayoutBounds cfg hβ128 p k S gammaNum gammaDen hp128 hk128 hgamma_pos.2 hgamma_lim hS_room hS_max
  have hle_scr := scratchBytes_le_total cfg
  obtain ⟨_, hout1, hout2⟩ := bkzWidths p gammaNum gammaDen hp128 hgamma_pos.2 hgamma_lim
  have hwide : outputLimbs p gammaNum gammaDen = 1 ∨ outputLimbs p gammaNum gammaDen = 2 := by omega
  have houtData : CellIo64.Loops.OutputData CellImage64.image (some (tightRegions p k gammaNum gammaDen))
      (s2990.setPC (pcAt 2989)) heap (riscvDimensionOutputBase p k) k := by
    have hout_mul : k ≤ k * outputLimbs p gammaNum gammaDen := Nat.le_mul_of_pos_right k hout1
    have hout_room : riscvDimensionOutputBase p k + 8 * k ≤ 2 ^ 64 := by
      have h1 := hbnds.2.2.2.2; have h2 : 8 * k * 1 ≤ 8 * k * outputLimbs p gammaNum gammaDen := Nat.mul_le_mul_left _ hout1; omega
    refine ⟨hk128, h29_2990.trans h29E, h30_2990.trans h30E, (congrFun hmExit _).trans hSlot1E,
      (congrFun hmExit _).trans hSlotKE, by omega, hout_room,
      tightScratch_access cfg hβ128 p k S gammaNum gammaDen hp128 hk128 hgamma_pos.2 hgamma_lim hS_room hS_max,
      fun j hj => (tightOutput_port cfg hβ128 p k S gammaNum gammaDen j hp128 hk128 hgamma_pos.2 hgamma_lim hS_room hS_max (by omega)).2,
      fun j hj => by
        apply Or.inl
        have hlt_h : riscvDimensionOutputBase p k + 8 * j < heap := by
          change riscvDimensionOutputBase p k + 8 * j < riscvDimensionOutputBase p k + 8 * k * outputLimbs p gammaNum gammaDen
          rw [Nat.mul_assoc]; omega
        have hlt64 : riscvDimensionOutputBase p k + 8 * j < 2 ^ 64 := by omega
        simpa only [CellIo64.outputAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hlt_h⟩
  have hbound63 : ∀ i : Fin k, |baseCellsE (CellStaging64.basis 0 i.val)| < (2 : Int) ^ 63 := fun i => by
    rw [hbasE ⟨0, hk0⟩ i]; exact lt_of_lt_of_le (hrowE ⟨0, hk0⟩ i) (by norm_num)
  obtain ⟨last, tailS, tailC, hfinal_base, htailS, htailC, hdecoded⟩ :=
    CellOuter64.output_wide_at houtData baseCellsE hReal2990 rfl hk0
      (outputLimbs p gammaNum gammaDen) hwide rfl
      (fun j hj => tightOutput_port cfg hβ128 p k S gammaNum gammaDen j hp128 hk128 hgamma_pos.2 hgamma_lim hS_room hS_max hj)
      hbound63
  have hsub : RegionsSub (tightRegions p k gammaNum gammaDen) regs := tightRegions_sub (by omega)
  obtain ⟨htailS_ge1, htailC_ge1, hfinal_ext⟩ :=
    transport_output (bkzImage_patched cfg) hsub hpc2990 hx21_0 hfinal_base
  -- 5. Combine `sInit → s2990 → last` into `execute (bkzImage cfg) W sInit (some regs)`!
  have htotS_le : runS + 2 + (tailS - 1) ≤ W := by
    have : bkzCycleBound cfg ≤ W := hW_room
    unfold bkzCycleBound at this; omega
  have htotC_le : runC + 2 + (tailC - 1) ≤ W := by
    have : bkzCycleBound cfg ≤ W := hW_room
    unfold bkzCycleBound at this; omega
  let extra := W - (runS + 2 + (tailS - 1))
  have hfuel : W = (runS + 2) + ((tailS - 1) + extra) := by omega
  have hexec : execute (bkzImage cfg) W sInit (some regs) =
      { exit := .success, state := last, cycles := (runC + 2) + (tailC - 1) } := by
    rw [hfuel, (hcRun.trans hcExit), hfinal_ext extra]; rfl
  have hout_eq : riscvDimensionOutput p k gammaNum gammaDen last = fun i => (bOut.row ⟨0, hk0⟩)[i] := by
    funext i; rw [← hbasE ⟨0, hk0⟩ i]; exact hdecoded i
  -- 6. Discharge `HermiteShortVector` via supplied `hQual`!
  have hqual : HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]) :=
    hQual hk0 (hkp.trans hp) basis hinput.1 bOut hrunE
  dsimp only
  rw [hexec]
  exact ⟨rfl, by rw [hout_eq]; exact hqual, htotC_le⟩

/-- Full deterministic execution of `bkzImage cfg` on any admitted `(p, k, basis)` instance. -/
theorem bkz_run_at
    (cfg : BkzConfig) (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours33 : cfg.tours < 2 ^ 33)
    (W S gammaNum gammaDen : Nat)
    (hW_room : bkzCycleBound cfg ≤ W)
    (hS_room : bkzSpaceBound cfg ≤ S) (hS_max : S < 2 ^ 40)
    (hgamma_pos : 0 < gammaNum ∧ 0 < gammaDen)
    (hgamma_lim : gammaNum ≤ 2 ^ 32 * gammaDen)
    (hgamma : ∀ j, 1 ≤ j → j ≤ cfg.maxDim →
      bkzHermiteBound gammaBarRatFine (3 / 4) j cfg.beta cfg.tours ≤
        (gammaNum : ℝ) / (gammaDen : ℝ))
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ cfg.maxDim)
    (hpost : 2 ≤ k → postInsertBoundCheck p k cfg.beta (2 ^ 48) = true)
    (hInsert : 2 ≤ k → InsertSpec cfg (some (dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen))
      (bkzHeap p k gammaNum gammaDen) k)
    (hinput : RiscvDimensionInput p basis) :
    let result := execute (bkzImage cfg) W
      (riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen)
      (some (dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen result.state) ∧
    result.cycles ≤ W :=
  bkz_run_at_gen cfg hcfg hβ2 hβ36 htours1 htours33 W S gammaNum gammaDen hW_room hS_room hS_max
    hgamma_pos hgamma_lim
    (fun hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector (n := cfg.maxDim) gammaBarRatFine hkn htours1
        (fun s hs2 hsβ => gammaBar_le_ratFine s (by omega) (by omega))
        (fun s hs2 hsβ => gammaBarRatFine_pos_real s (by omega) (by omega))
        (gammaBarRatFine_ge_one_real cfg.beta (by omega) hβ36)
        gammaNum gammaDen hgamma bas hdet bOut hrun)
    p basis hk0 hkp hp hpost hInsert hinput

/-- **Master Theorem (General Quality Bridge)**: End-to-end `RiscvPrefixCertificate` for `bkzImage cfg`,
parameterized by `InsertSpec` and `hQual`. -/
theorem bkz_certificate_of_insertSpec_gen
    (cfg : BkzConfig) (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours33 : cfg.tours < 2 ^ 33)
    (W S gammaNum gammaDen : Nat)
    (hW_room : bkzCycleBound cfg ≤ W) (hW_max : W ≤ MAX_CYCLES)
    (hS_room : bkzSpaceBound cfg ≤ S) (hS_max : S < 2 ^ 40)
    (hgamma_pos : 0 < gammaNum ∧ 0 < gammaDen)
    (hgamma_lim : gammaNum ≤ 2 ^ 32 * gammaDen)
    (hpost : ∀ p k, 2 ≤ k → k ≤ p → p ≤ cfg.maxDim →
      postInsertBoundCheck p k cfg.beta (2 ^ 48) = true)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ cfg.maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      BkzRunRel hk0 hβ2 (3 / 4) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (hInsert : ∀ p k, 2 ≤ k → k ≤ p → p ≤ cfg.maxDim →
      InsertSpec cfg (some (dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen))
        (bkzHeap p k gammaNum gammaDen) k) :
    RiscvPrefixCertificate cfg.maxDim (bkzImage cfg) W S gammaNum gammaDen := by
  have hW_pos : 0 < W := by
    have : 0 < bkzCycleBound cfg := by unfold bkzCycleBound; omega
    omega
  refine ⟨⟨hcfg.1, by have := hcfg.2.1; omega⟩, by rw [bkzImage_length]; decide, ⟨hW_pos, hW_max⟩, hgamma_pos, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨bkzLayoutValid cfg (by omega) p k S gammaNum gammaDen (by have := hcfg.2.1; omega) (by have := hcfg.2.1; omega) hgamma_pos.2 hgamma_lim hS_room hS_max, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  exact bkz_run_at_gen cfg hcfg hβ2 hβ36 htours1 htours33 W S gammaNum gammaDen hW_room hS_room hS_max
    hgamma_pos hgamma_lim hQual p basis hk0 hkp hp
    (fun hk2 => hpost p k hk2 hkp hp) (fun hk2 => hInsert p k hk2 hkp hp) hinput

/-- **Master Theorem**: End-to-end `RiscvPrefixCertificate` for `bkzImage cfg`, parameterized by `InsertSpec`. -/
theorem bkz_certificate_of_insertSpec
    (cfg : BkzConfig) (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours33 : cfg.tours < 2 ^ 33)
    (W S gammaNum gammaDen : Nat)
    (hW_room : bkzCycleBound cfg ≤ W) (hW_max : W ≤ MAX_CYCLES)
    (hS_room : bkzSpaceBound cfg ≤ S) (hS_max : S < 2 ^ 40)
    (hgamma_pos : 0 < gammaNum ∧ 0 < gammaDen)
    (hgamma_lim : gammaNum ≤ 2 ^ 32 * gammaDen)
    (hpost : ∀ p k, 2 ≤ k → k ≤ p → p ≤ cfg.maxDim →
      postInsertBoundCheck p k cfg.beta (2 ^ 48) = true)
    (hgamma : ∀ j, 1 ≤ j → j ≤ cfg.maxDim →
      bkzHermiteBound gammaBarRatFine (3 / 4) j cfg.beta cfg.tours ≤
        (gammaNum : ℝ) / (gammaDen : ℝ))
    (hInsert : ∀ p k, 2 ≤ k → k ≤ p → p ≤ cfg.maxDim →
      InsertSpec cfg (some (dimensionRegions p k (bkzImage cfg) S gammaNum gammaDen))
        (bkzHeap p k gammaNum gammaDen) k) :
    RiscvPrefixCertificate cfg.maxDim (bkzImage cfg) W S gammaNum gammaDen := by
  have hW_pos : 0 < W := by
    have : 0 < bkzCycleBound cfg := by unfold bkzCycleBound; omega
    omega
  refine ⟨⟨hcfg.1, by have := hcfg.2.1; omega⟩, by rw [bkzImage_length]; decide, ⟨hW_pos, hW_max⟩, hgamma_pos, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨bkzLayoutValid cfg (by omega) p k S gammaNum gammaDen (by have := hcfg.2.1; omega) (by have := hcfg.2.1; omega) hgamma_pos.2 hgamma_lim hS_room hS_max, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  exact bkz_run_at cfg hcfg hβ2 hβ36 htours1 htours33 W S gammaNum gammaDen hW_room hS_room hS_max
    hgamma_pos hgamma_lim hgamma p basis hk0 hkp hp
    (fun hk2 => hpost p k hk2 hkp hp) (fun hk2 => hInsert p k hk2 hkp hp) hinput

#print axioms bkz_run_at_gen
#print axioms bkz_certificate_of_insertSpec_gen

#print axioms bkz_startup_and_lll_at
#print axioms bkz_reenter_lll_at
#print axioms bkz_pos_loop_at
#print axioms bkz_tour_loop_at
#print axioms bkz_run_at
#print axioms bkz_certificate_of_insertSpec

end HermiteSVP.Bkz.CoroutineExecution
