import InputLayout
import RiscvArtifact
import RiscvCandidate.Execution
import Submission.FirstColumn

namespace HermiteSVP.LoopCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 RiscvChallenge

abbrev image : Image := RiscvArtifact.image
private abbrev word := BitVec.ofNat 64

/-- A block runs for `steps` ordinary instructions and charges `cycles` cycles. -/
def GuardedRuns (regions : MemoryRegions) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (s : State) : GuardedRuns regions s s 0 0 := by
  intro fuel; simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {s m t : State} {s1 c1 s2 c2 : Nat}
    (h1 : GuardedRuns regions s m s1 c1) (h2 : GuardedRuns regions m t s2 c2) :
    GuardedRuns regions s t (s1 + s2) (c1 + c2) := by
  intro fuel; rw [Nat.add_assoc, h1, h2, charge_add]

private theorem execute_allowed_step (regions : MemoryRegions) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {instruction : Instruction} {s next : State}
    (fetched : fetch image s = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image s instruction = true)
    (stepped : ordinaryStep s instruction = some next) :
    GuardedRuns regions s next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions instruction s next fuel fetched allowed stepped

theorem GuardedRuns.halt_success {regions : MemoryRegions} {s finish : State} {steps cycles : Nat}
    (run : GuardedRuns regions s finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0) (extra : Nat) :
    execute image (steps + (extra + 1)) s (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run]
  simp [execute, fetched, halt, status]
  rfl

private def source (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * row

private theorem inputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp8 : p ≤ 8) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp8 : p ≤ 8) :
    outputLimbs p gammaNum gammaDen = 1 := by
  interval_cases p <;> decide

private theorem address_bounds {k i j : Nat} (hk : k ≤ 8) (hi : i < k) (hj : j < k) :
    source k i + 8 ≤ destination k j ∧ destination k j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
  have hsq := Nat.mul_le_mul hk hk
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES) (align : address % 8 = 0) :
    accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {k i j : Nat} (hk : k ≤ 8) (hi : i < k) (hj : j < k) :
    word (source k i) ≠ word (destination k j) := by
  obtain ⟨hsep, h64⟩ := address_bounds hk hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem execInstrBr_bne (st : State) (rs1 rs2 : Reg) (off : BitVec 13) :
    execInstrBr st (.BNE rs1 rs2 off) =
      st.setPC (if st.getReg rs1 != st.getReg rs2 then st.pc + signExtend13 off else st.pc + 4#64) := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem getReg_setPC (st : State) (pc' : Word) (r : Reg) :
    (st.setPC pc').getReg r = st.getReg r := rfl

private theorem getMem_setPC (st : State) (pc' a : Word) :
    (st.setPC pc').getMem a = st.getMem a := rfl

private theorem pc_setPC (st : State) (pc' : Word) :
    (st.setPC pc').pc = pc' := rfl

private structure CopyAccess (k : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits image (word (source k i)).toNat 8 false = true
  store : ∀ i < k, regions.permits image (word (destination k i)).toNat 8 true = true

private theorem mkCopyAccess {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (S : Nat) :
    CopyAccess k (dimensionRegions p k image S gammaNum gammaDen) := by
  have iw := inputLimbs_eq_one (by omega) hp
  have ow := outputLimbs_eq_one (by omega) hp
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi hk0
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k gammaNum gammaDen)
        (destination k i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem initial_firstColumn {p k : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (S : Nat) (i : Fin k) :
    (riscvDimensionInitial p image basis S gammaNum gammaDen).getMem (word (source k i.val)) =
      BitVec.ofInt 64 (basis i ⟨0, hk0⟩) := by
  have iw := inputLimbs_eq_one (by omega) hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis S gammaNum gammaDen i
    ⟨0, hk0⟩ 0 (by omega)
  simpa only [iw, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb, source] using limb

/-- Loop invariant at `pc = 0x1004` (index 1) after copying rows `0 ..< i`. -/
private structure LoopInv (k i : Nat) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * 1)
  x6 : s.getReg .x6 = word (8 * k)
  x10 : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * k * i)
  x11 : s.getReg .x11 = word (destination k i)
  x15 : s.getReg .x15 = word (destination k k)
  inputs : ∀ j : Fin k, s.getMem (word (source k j.val)) = input j
  outputs : ∀ j : Fin k, j.val < i → s.getMem (word (destination k j.val)) = input j

/-- One iteration of the 5-instruction loop body (`pc = 0x1004 .. 0x1014`), copying row `i < k`. -/
private theorem loop_step {k i : Nat} {input : Fin k → Word} {s : State} {regions : MemoryRegions}
    (access : CopyAccess k regions) (hk8 : k ≤ 8) (hi : i < k)
    (inv : LoopInv k i input s) :
    ∃ next, GuardedRuns regions s next 5 5 ∧
      next.pc = (if i + 1 < k then word (4096 + 4 * 1) else word (4096 + 4 * 6)) ∧
      next.getReg .x6 = word (8 * k) ∧
      next.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * k * (i + 1)) ∧
      next.getReg .x11 = word (destination k (i + 1)) ∧
      next.getReg .x15 = word (destination k k) ∧
      (∀ j : Fin k, next.getMem (word (source k j.val)) = input j) ∧
      (∀ j : Fin k, j.val < i + 1 → next.getMem (word (destination k j.val)) = input j) := by
  let s1 := execInstrBr s (.LD .x5 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x5 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let s5 := execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))
  have hpc1 : s1.pc = word (4096 + 4 * 2) := by
    change s.pc + 4#64 = _; rw [inv.pc]; rfl
  have hpc2 : s2.pc = word (4096 + 4 * 3) := by
    change s1.pc + 4#64 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = word (4096 + 4 * 4) := by
    change s2.pc + 4#64 = _; rw [hpc2]; rfl
  have hpc4 : s4.pc = word (4096 + 4 * 5) := by
    change s3.pc + 4#64 = _; rw [hpc3]; rfl
  have hsrcAddr : s.getReg .x10 + signExtend12 (8 : BitVec 12) = word (source k i) := by
    rw [inv.x10]
    change word (DIMENSION_INPUT_BASE + 8 * k * i) + word 8 = word (source k i)
    rw [← BitVec.ofNat_add]; congr 1; unfold source; ring
  have hdstAddr1 : s1.getReg .x11 + signExtend12 (0 : BitVec 12) = word (destination k i) := by
    change s.getReg .x11 + 0#64 = _
    rw [inv.x11, BitVec.add_zero]
  obtain ⟨hsep, hmem⟩ := address_bounds hk8 hi hi
  have hldValid : accessValid (s.getReg .x10 + signExtend12 (8 : BitVec 12)) 8 = true := by
    rw [hsrcAddr]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have hsdValid : accessValid (s1.getReg .x11 + signExtend12 (0 : BitVec 12)) 8 = true := by
    rw [hdstAddr1]; apply access_word hmem; unfold destination DIMENSION_INPUT_BASE; omega
  have r1 : GuardedRuns regions s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x5 .x10 8)) (by decide) inv.pc rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 (8 : BitVec 12)).toNat 8 false = true
      rw [hsrcAddr]; exact access.load i hi
    change (if accessValid (s.getReg .x10 + signExtend12 (8 : BitVec 12)) 8 then some s1 else none) = _
    rw [hldValid]; rfl
  have r2 : GuardedRuns regions s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 2 (.base (.SD .x11 .x5 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + signExtend12 (0 : BitVec 12)).toNat 8 true = true
      rw [hdstAddr1]; exact access.store i hi
    change (if accessValid (s1.getReg .x11 + signExtend12 (0 : BitVec 12)) 8 then some s2 else none) = _
    rw [hsdValid]; rfl
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 3 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.ADDI .x11 .x11 8)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 5 (.base (.BNE .x11 .x15 (-16 : BitVec 13))) (by decide) hpc4 rfl) rfl rfl
  have hx6_4 : s4.getReg .x6 = word (8 * k) := inv.x6
  have hx10_4 : s4.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * k * (i + 1)) := by
    change s.getReg .x10 + s.getReg .x6 = _
    rw [inv.x10, inv.x6, ← BitVec.ofNat_add]; congr 1; ring
  have hx11_4 : s4.getReg .x11 = word (destination k (i + 1)) := by
    change s.getReg .x11 + signExtend12 (8 : BitVec 12) = _
    rw [inv.x11]
    change word (destination k i) + word 8 = word (destination k (i + 1))
    rw [← BitVec.ofNat_add]; congr 1
  have hx15_4 : s4.getReg .x15 = word (destination k k) := inv.x15
  have hmem_s4 : ∀ a, s4.getMem a =
      if a = word (destination k i) then input ⟨i, hi⟩ else s.getMem a := by
    intro a
    change (s.setMem (s1.getReg .x11 + signExtend12 (0 : BitVec 12))
      (s.getMem (s.getReg .x10 + signExtend12 (8 : BitVec 12)))).getMem a = _
    rw [readMem_writeMem, hdstAddr1, hsrcAddr, inv.inputs ⟨i, hi⟩]
  have hs5_eq := execInstrBr_bne s4 .x11 .x15 (-16 : BitVec 13)
  have hx6_5 : s5.getReg .x6 = word (8 * k) := by
    change (execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))).getReg .x6 = _
    rw [hs5_eq, getReg_setPC, hx6_4]
  have hx10_5 : s5.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * k * (i + 1)) := by
    change (execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))).getReg .x10 = _
    rw [hs5_eq, getReg_setPC, hx10_4]
  have hx11_5 : s5.getReg .x11 = word (destination k (i + 1)) := by
    change (execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))).getReg .x11 = _
    rw [hs5_eq, getReg_setPC, hx11_4]
  have hx15_5 : s5.getReg .x15 = word (destination k k) := by
    change (execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))).getReg .x15 = _
    rw [hs5_eq, getReg_setPC, hx15_4]
  have hpc5 : s5.pc = if i + 1 < k then word (4096 + 4 * 1) else word (4096 + 4 * 6) := by
    change (execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))).pc = _
    rw [hs5_eq, pc_setPC, hx11_4, hx15_4, hpc4]
    by_cases hlt : i + 1 < k
    · have hne : word (destination k (i + 1)) ≠ word (destination k k) := by
        have hsq := Nat.mul_le_mul hk8 hk8
        apply encoded_ne
        · unfold destination DIMENSION_INPUT_BASE; omega
        · unfold destination DIMENSION_INPUT_BASE; omega
        · unfold destination; omega
      simp [hne, hlt]; rfl
    · have heq : i + 1 = k := by omega
      simp [heq, hlt]; rfl
  have hmem_s5 : ∀ a, s5.getMem a =
      if a = word (destination k i) then input ⟨i, hi⟩ else s.getMem a := by
    intro a
    change (execInstrBr s4 (.BNE .x11 .x15 (-16 : BitVec 13))).getMem a = _
    rw [hs5_eq, getMem_setPC, hmem_s4 a]
  refine ⟨s5, (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5,
    hpc5, hx6_5, hx10_5, hx11_5, hx15_5, ?_, ?_⟩
  · intro j
    rw [hmem_s5, if_neg (read_write_separate hk8 j.isLt hi), inv.inputs j]
  · intro j hj
    rw [hmem_s5]
    by_cases hji : j.val = i
    · have hfin : j = ⟨i, hi⟩ := Fin.ext hji
      subst hfin; simp
    · have hmemJ := (address_bounds hk8 hi j.isLt).2
      unfold MEMORY_BYTES at hmem hmemJ
      have hne : word (destination k j.val) ≠ word (destination k i) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [if_neg hne, inv.outputs j (by omega)]

/-- Execute all remaining iterations from `i` to `k`. -/
private theorem loop_run {k : Nat} {input : Fin k → Word} {regions : MemoryRegions}
    (access : CopyAccess k regions) (hk8 : k ≤ 8) :
    ∀ (rem i : Nat) (s : State), i + rem = k → 0 < rem → LoopInv k i input s →
      ∃ finish, GuardedRuns regions s finish (5 * rem) (5 * rem) ∧
        finish.pc = word (4096 + 4 * 6) ∧
        (∀ j : Fin k, finish.getMem (word (destination k j.val)) = input j) := by
  intro rem
  induction rem with
  | zero => intro i s _ hpos; omega
  | succ rem' ih =>
    intro i s hsum _ inv
    obtain ⟨s', rstep, hpc', hx6', hx10', hx11', hx15', hin', hout'⟩ :=
      loop_step access hk8 (by omega) inv
    cases rem' with
    | zero =>
      have hnotlt : ¬ (i + 1 < k) := by omega
      rw [if_neg hnotlt] at hpc'
      refine ⟨s', by simpa using rstep, hpc', fun j => hout' j (by omega)⟩
    | succ rem'' =>
      have hlt : i + 1 < k := by omega
      rw [if_pos hlt] at hpc'
      have inv' : LoopInv k (i + 1) input s' :=
        ⟨hpc', hx6', hx10', hx11', hx15', hin', hout'⟩
      obtain ⟨finish, rrest, hpcFin, houtFin⟩ := ih (i + 1) s' (by omega) (by omega) inv'
      refine ⟨finish, ?_, hpcFin, houtFin⟩
      have htot := rstep.thenDo rrest
      rwa [show 5 + 5 * (rem'' + 1) = 5 * (rem'' + 1 + 1) by omega] at htot

/-- Main deterministic execution theorem for the 9-instruction zero-scratch loop (`W = 44, S = 7072`). -/
theorem run {p k W : Nat} (basis : Basis k) (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8)
    (S : Nat) (hW : 44 ≤ W) (input : RiscvDimensionInput p basis) :
    let res := execute image W (riscvDimensionInitial p image basis S gammaNum gammaDen)
      (some (dimensionRegions p k image S gammaNum gammaDen))
    res.exit = .success ∧
      riscvDimensionOutput p k gammaNum gammaDen res.state = (fun i : Fin k => basis i ⟨0, hk0⟩) ∧
      res.cycles ≤ W := by
  let initial := riscvDimensionInitial p image basis S gammaNum gammaDen
  let regions := dimensionRegions p k image S gammaNum gammaDen
  let col : Fin k → Word := fun i => BitVec.ofInt 64 (basis i ⟨0, hk0⟩)
  have iw := inputLimbs_eq_one (by omega) hp
  have ow := outputLimbs_eq_one (by omega) hp
  have hbase : riscvDimensionOutputBase p k = destination k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have hend : regions.scratch.1 = destination k k := by
    simp [regions, dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destination]
  -- Step 0: SLLI x6, x12, 3
  let s1 := execInstrBr initial (.SLLI .x6 .x12 (3 : BitVec 6))
  have r0 : GuardedRuns regions initial s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image initial 0 (.base (.SLLI .x6 .x12 3)) (by decide) rfl rfl) rfl rfl
  have hx6_1 : s1.getReg .x6 = word (8 * k) := by
    change (word k) <<< (3 : BitVec 6).toNat = word (8 * k)
    have hk8 : k ≤ 8 := by omega
    interval_cases k <;> decide
  have inv0 : LoopInv k 0 col s1 := by
    refine ⟨rfl, hx6_1, ?_, ?_, ?_, ?_, ?_⟩
    · change word DIMENSION_INPUT_BASE = word (DIMENSION_INPUT_BASE + 8 * k * 0); simp
    · change word (riscvDimensionOutputBase p k) = word (destination k 0); rw [hbase]
    · change word regions.scratch.1 = word (destination k k); rw [hend]
    · intro j; exact initial_firstColumn basis hk0 hkp hp S j
    · intro j hj; omega
  -- Loop: k iterations (5 * k cycles)
  obtain ⟨sLoop, rLoop, hpcLoop, houtLoop⟩ :=
    loop_run (mkCopyAccess hk0 hkp hp S) (by omega) k 0 s1 (by omega) hk0 inv0
  -- Epilogue: ADDI x5, x0, 1; ADDI x10, x0, 0; ECALL (3 cycles)
  let sE1 := execInstrBr sLoop (.ADDI .x5 .x0 1)
  let sE2 := execInstrBr sE1 (.ADDI .x10 .x0 0)
  have hpcE1 : sE1.pc = word (4096 + 4 * 7) := by
    change sLoop.pc + 4#64 = _; rw [hpcLoop]; rfl
  have hpcE2 : sE2.pc = word (4096 + 4 * 8) := by
    change sE1.pc + 4#64 = _; rw [hpcE1]; rfl
  have rE1 : GuardedRuns regions sLoop sE1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image sLoop 6 (.base (.ADDI .x5 .x0 1)) (by decide) hpcLoop rfl) rfl rfl
  have rE2 : GuardedRuns regions sE1 sE2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image sE1 7 (.base (.ADDI .x10 .x0 0)) (by decide) hpcE1 rfl) rfl rfl
  have rTot := ((r0.thenDo rLoop).thenDo rE1).thenDo rE2
  have hsteps : 1 + 5 * k + 1 + 1 + 1 ≤ W := by omega
  have hhalt := rTot.halt_success
    (fetch_of_code image sE2 8 (.base .ECALL) (by decide) hpcE2 rfl)
    (by change (0#64 : Word) + signExtend12 1 = 1#64; rfl)
    (by change (0#64 : Word) + signExtend12 0 = 0#64; rfl)
    (W - (1 + 5 * k + 1 + 1 + 1))
  dsimp only
  rw [show W = (1 + 5 * k + 1 + 1) + ((W - (1 + 5 * k + 1 + 1 + 1)) + 1) by omega, hhalt]
  refine ⟨rfl, ?_, by dsimp; omega⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
  refine (congrArg BitVec.toInt (houtLoop i)).trans ?_
  have hentry := input.2 i ⟨0, hk0⟩
  have hbits : riscvDimensionEntryBits p ≤ 18 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hbits
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.LoopCopy
