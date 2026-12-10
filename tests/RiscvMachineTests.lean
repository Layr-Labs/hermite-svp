import RandomizedExecution
import MemoryAccessTests

/-! Kernel-checked regressions for the reused RV64IM executor. -/

namespace HermiteSVP.Riscv.Tests

open RiscvZkvm.Rv64

private def haltImage : Image := { code := [0x00000073], data := [] }

private def haltReady : State :=
  initialMachine.setReg .x5 1

/-! HALT consumes one cycle. A nonzero exit code faults. The deterministic
executor also faults on a RAND64 request. -/

example : (execute haltImage 1 haltReady).exit = .success ∧
    (execute haltImage 1 haltReady).cycles = 1 := by
  decide

example : (execute haltImage 0 haltReady).exit = .unfinished := by
  decide

example : (execute haltImage 1 (haltReady.setReg .x10 1)).exit = .failure := by
  decide

example : (execute haltImage 1 initialMachine).exit = .failure := by
  decide

example : (execute haltImage 1 (initialMachine.setReg .x5 2)).exit = .failure := by
  decide

/-! Two RAND64 calls separated by `mv t1,a0` can yield two different values.
The program saves both words before clearing `a0` and calling HALT. -/
private def twoDraws : Image :=
  { code := [0x00000073, 0x00050313, 0x00000073, 0x00050393, 0x00000513, 0x00100293, 0x00000073]
    data := [] }
set_option maxRecDepth 4096 in
example : ∃ r ∈ support (executeRandomized twoDraws 7 (initialMachine.setReg .x5 2)),
    r.exit = .success ∧ r.cycles = 7 ∧ r.state.getReg .x6 = 42 ∧ r.state.getReg .x7 = 123 := by
  let s0 := initialMachine.setReg .x5 2
  let s1 := (s0.setReg .x10 42).setPC (s0.pc + 4)
  let s2 := execInstrBr s1 (.ADDI .x6 .x10 0)
  let s3 := (s2.setReg .x10 123).setPC (s2.pc + 4)
  let done := execute twoDraws 4 s3
  refine ⟨((done.charge 1).charge 1).charge 1, ?_, by decide⟩
  change _ ∈ support (($ᵗ BitVec 64) >>= _)
  refine (mem_support_bind_iff _ _ _).mpr ⟨42, by simp, ?_⟩
  refine (mem_support_bind_iff _ _ _).mpr ⟨(done.charge 1).charge 1, ?_, by simp⟩
  have move : executeRandomized twoDraws 6 s1 =
      (fun r : Execution => r.charge 1) <$> executeRandomized twoDraws 5 s2 := by
    have pc : s1.pc = 0x1004 := by decide
    have fetched : fetch twoDraws s1 = some (.base (.ADDI .x6 .x10 0)) := by
      simp only [fetch, pc]
      rfl
    rw [executeRandomized, fetched]
    rfl
  rw [move, support_map]
  refine ⟨done.charge 1, ?_, rfl⟩
  have f2 : fetch twoDraws s2 = some (.base .ECALL) := by
    have pc : s2.pc = 0x1008 := by decide
    simp only [fetch, pc]
    rfl
  have sel2 : s2.getReg .x5 = 2 := by decide
  rw [executeRandomized, f2, ite_eq_left sel2]
  change _ ∈ support (($ᵗ BitVec 64) >>= _)
  refine (mem_support_bind_iff _ _ _).mpr ⟨123, by simp, ?_⟩
  refine (mem_support_bind_iff _ _ _).mpr ⟨done, ?_, by simp⟩
  rw [executeRandomized_eq_pure_of_success _ _ _ (by decide)]
  exact (mem_support_pure_iff _ _).mpr rfl

example : ∀ r ∈ support (executeRandomized haltImage 1 (initialMachine.setReg .x5 2)),
    r.exit = .unfinished ∧ r.cycles = 1 := by
  intro r hr
  change r ∈ support (($ᵗ BitVec 64) >>= _) at hr
  obtain ⟨word, _, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  simp only [executeRandomized, pure_bind, mem_support_pure_iff] at hr
  subst r
  exact ⟨rfl, rfl⟩

example : executeRandomized haltImage 1 (initialMachine.setReg .x5 3) =
    pure ({ exit := .failure, state := initialMachine.setReg .x5 3, cycles := 1 } : Execution) := by rfl

-- Reject CSR instructions and ECALL/EBREAK encodings with a nonzero register field.
example : [0x00101073, 0x00102073, 0x000000f3, 0x00008073, 0x001000f3].all
    (fun word => (decodeInstruction word).isNone) = true := by decide

example : (execute { code := [0x00100073], data := [] } 1 haltReady).exit = .failure := by
  decide

example : (execute { code := [], data := [] } 1 haltReady).exit = .failure := by
  decide

/-! x0 is fixed at zero even if a program tries to write it. Data accesses must
be naturally aligned and fit in the RV64 byte address space. -/

example (state : State) : state.setReg .x0 999 = state := by
  rfl

example (state : State) : (state.setReg .x0 999).getReg .x0 = 0 := by
  rfl

example : ordinaryStep (initialMachine.setReg .x11 1)
    (.base (.LD .x10 .x11 0)) = none := by
  rfl

example : accessValid (BitVec.ofNat 64 (2 ^ 36)) 8 = true ∧
    accessValid (BitVec.ofNat 64 (MEMORY_BYTES - 8)) 8 = true ∧
    rangeValid (BitVec.allOnes 64) 1 = true ∧
    rangeValid (BitVec.allOnes 64) 2 = false := by
  decide

/-! Multiplication costs two cycles. The successful HALT adds one. -/

private def multiplyThenHalt : Image :=
  { code := [0x02838333, 0x00000073], data := [] }

private def multiplyInput : State :=
  (haltReady.setReg .x7 7).setReg .x8 9

example : (execute multiplyThenHalt 2 multiplyInput).exit = .success ∧
    (execute multiplyThenHalt 2 multiplyInput).cycles = 3 ∧
    (execute multiplyThenHalt 2 multiplyInput).state.getReg .x6 = 63 := by
  decide

example : (execute multiplyThenHalt 1 multiplyInput).exit = .unfinished ∧
    (execute multiplyThenHalt 1 multiplyInput).cycles = 2 := by
  decide

-- MUL, MULH, MULHSU, MULHU, MULW
example : [0x02000033, 0x02001033, 0x02002033, 0x02003033, 0x0200003b].all
    (fun word => (decodeInstruction word).map instructionCycles == some 2) = true := by decide

-- DIV, DIVU, REM, REMU and their word variants
example : [0x02004033, 0x02005033, 0x02006033, 0x02007033,
           0x0200403b, 0x0200503b, 0x0200603b, 0x0200703b].all
    (fun word => (decodeInstruction word).map instructionCycles == some 4) = true := by decide

-- Native word instructions also carry the same prices when used directly in proofs.
example (rd rs1 rs2 : Reg) : instructionCycles (.base (.MULW rd rs1 rs2)) = 2 ∧
    instructionCycles (.base (.DIVW rd rs1 rs2)) = 4 ∧
    instructionCycles (.base (.DIVUW rd rs1 rs2)) = 4 ∧
    instructionCycles (.base (.REMW rd rs1 rs2)) = 4 ∧
    instructionCycles (.base (.REMUW rd rs1 rs2)) = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! The reference's word-operation division-by-zero corrections are retained. -/

example : wordResult .div 7 0 = BitVec.allOnes 32 ∧
    wordResult .rem 7 0 = 7 := by
  decide

private def regions : MemoryRegions :=
  { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 5) }

private def withData : Image := { code := [0x00000073], data := [17, 18, 19] }

example : regions.permits withData 0x200008 8 true = true ∧
    regions.permits withData 0x200010 8 false = true ∧
    regions.permits withData 0x200018 4 true = true ∧
    regions.permits withData 0x200018 8 true = false ∧
    regions.permits withData 0x1000 1 false = false := by decide

example : regions.permits withData (dataBase withData) 2 false = true ∧
    regions.permits withData (dataBase withData) 1 true = false ∧
    regions.permits withData (dataBase withData + 2) 2 false = false := by decide

/-- Store and load at the last byte of scratch, then halt. Removing that byte
causes a space violation as soon as the program tries the store. -/
example :
    let image : Image := { code := [0x00758023, 0x0005c303, 0x00000073], data := [] }
    let state := (haltReady.setReg .x11 (BitVec.allOnes 64)).setReg .x7 42
    let allowed := { regions with scratch := (MEMORY_BYTES - 1, 1) }
    let result := execute image 3 state (some allowed)
    result.exit = .success ∧ result.state.getReg .x6 = 42 ∧
      (execute image 3 state (some regions)).exit = .spaceViolation := by decide

example : (execute haltImage 1 (haltReady.setPC 0x1004) (some regions)).exit = .spaceViolation ∧
    (execute { code := [0], data := [] } 1 haltReady (some regions)).exit = .failure := by decide

/-- The ordinary branch halts in five cycles. Exactly one of the 2^64 possible
RAND64 values branches to a load at address zero, outside all charged regions. -/
private def rareRead : Image :=
  { code := [0x00000073, 0x00050863, 0x00100293, 0x00000513, 0x00000073, 0x00003303],
    data := [] }

private def randomReady : State := initialMachine.setReg .x5 2

set_option maxRecDepth 4096 in
example : ¬ ∀ r ∈ support (executeRandomized rareRead 6 randomReady (some regions)),
    r.withinResources 6 := by
  intro allPaths
  let afterDraw := (randomReady.setReg .x10 0).setPC 0x1004
  let bad := execute rareRead 5 afterDraw (some regions)
  have inSupport : bad.charge 1 ∈
      support (executeRandomized rareRead 6 randomReady (some regions)) := by
    change _ ∈ support (($ᵗ BitVec 64) >>= _)
    refine (mem_support_bind_iff _ _ _).mpr ⟨0, by simp, ?_⟩
    refine (mem_support_bind_iff _ _ _).mpr ⟨bad, ?_, by simp⟩
    let branch := execInstrBr afterDraw (.BEQ .x10 .x0 16)
    let fault : Execution := { exit := .spaceViolation, state := branch, cycles := 1 }
    change bad ∈ support ((fun r : Execution => r.charge 1) <$> (pure fault : ProbComp Execution))
    simp [bad, fault, branch, afterDraw]
    rfl
  have denied : ¬ (bad.charge 1).withinResources 6 := by unfold Execution.withinResources; decide
  exact denied (allPaths _ inSupport)

/-- Both paths halt in five instructions. Only the rare path multiplies,
so it costs six cycles and exceeds the five-cycle budget. -/
private def rareMultiply : Image :=
  { code := [0x00000073, 0x00050863, 0x00100293, 0x00000513, 0x00000073,
      0x02838333, 0x00100293, 0x00000073], data := [] }

set_option maxRecDepth 4096 in
example : ¬ ∀ r ∈ support (executeRandomized rareMultiply 5 randomReady (some regions)),
    r.withinResources 5 := by
  intro allPaths
  let afterDraw := (randomReady.setReg .x10 0).setPC (randomReady.pc + 4)
  let bad := execute rareMultiply 4 afterDraw (some regions)
  have inSupport : bad.charge 1 ∈
      support (executeRandomized rareMultiply 5 randomReady (some regions)) := by
    change _ ∈ support (($ᵗ BitVec 64) >>= _)
    refine (mem_support_bind_iff _ _ _).mpr ⟨0, by simp, ?_⟩
    refine (mem_support_bind_iff _ _ _).mpr ⟨bad, ?_, by simp⟩
    rw [executeRandomized_eq_pure_of_success _ _ _ (by decide)]
    exact (mem_support_pure_iff _ _).mpr rfl
  have denied : ¬ (bad.charge 1).withinResources 5 := by unfold Execution.withinResources; decide
  exact denied (allPaths _ inSupport)

end HermiteSVP.Riscv.Tests
