import RandomizedExecution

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
  let s1 := (s0.setReg .x10 42).setPC 0x1004
  let s2 := execInstrBr s1 (.ADDI .x6 .x10 0)
  let s3 := (s2.setReg .x10 123).setPC 0x100c
  let done := execute twoDraws 4 s3
  refine ⟨((done.charge 1).charge 1).charge 1, ?_, by decide⟩
  change _ ∈ support (($ᵗ BitVec 64) >>= _)
  refine (mem_support_bind_iff _ _ _).mpr ⟨42, by simp, ?_⟩
  refine (mem_support_bind_iff _ _ _).mpr ⟨(done.charge 1).charge 1, ?_, by simp⟩
  change _ ∈ support ((fun r : Execution => r.charge 1) <$> executeRandomized twoDraws 5 s2)
  rw [support_map]
  refine ⟨done.charge 1, ?_, rfl⟩
  have f2 : fetch twoDraws s2 = some (.base .ECALL) := by
    have pc : s2.pc = 0x1008 := by decide
    simp only [fetch, pc]
    rfl
  have sel2 : s2.getReg .x5 = 2 := by decide
  rw [executeRandomized, f2, if_pos sel2]
  change _ ∈ support (($ᵗ BitVec 64) >>= _)
  refine (mem_support_bind_iff _ _ _).mpr ⟨123, by simp, ?_⟩
  refine (mem_support_bind_iff _ _ _).mpr ⟨done, ?_, by simp⟩
  change done ∈ support (executeRandomized twoDraws 4 s3)
  rw [executeRandomized_eq_pure_of_success _ _ _ (by decide)]
  simp [done]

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

example : decodeInstruction 0x00101073 = none := by
  rfl

example : (execute { code := [0x00100073], data := [] } 1 haltReady).exit = .failure := by
  decide

example : (execute { code := [], data := [] } 1 haltReady).exit = .failure := by
  decide

/-! x0 is fixed at zero even if a program tries to write it. Data accesses must
be naturally aligned and lie entirely below the 64-GiB memory ceiling. -/

example (state : State) : state.setReg .x0 999 = state := by
  rfl

example (state : State) : (state.setReg .x0 999).getReg .x0 = 0 := by
  rfl

example : ordinaryStep (initialMachine.setReg .x11 1)
    (.base (.LD .x10 .x11 0)) = none := by
  rfl

example : ordinaryStep (initialMachine.setReg .x11 (BitVec.ofNat 64 MEMORY_BYTES))
    (.base (.LD .x10 .x11 0)) = none := by
  rfl

example : accessValid (BitVec.ofNat 64 (MEMORY_BYTES - 8)) 8 = true ∧
    accessValid (BitVec.ofNat 64 (MEMORY_BYTES - 4)) 8 = false := by
  decide

/-! `mul t1,t2,s0; ecall`: multiplication changes the register and charges four
cycles; the successful HALT adds one. One instruction of fuel cannot finish. -/

private def multiplyThenHalt : Image :=
  { code := [0x02838333, 0x00000073], data := [] }

private def multiplyInput : State :=
  (haltReady.setReg .x7 7).setReg .x8 9

example : (execute multiplyThenHalt 2 multiplyInput).exit = .success ∧
    (execute multiplyThenHalt 2 multiplyInput).cycles = 5 ∧
    (execute multiplyThenHalt 2 multiplyInput).state.getReg .x6 = 63 := by
  decide

example : (execute multiplyThenHalt 1 multiplyInput).exit = .unfinished ∧
    (execute multiplyThenHalt 1 multiplyInput).cycles = 4 := by
  decide

/-! The reference's word-operation division-by-zero corrections are retained. -/

example : wordResult .div 7 0 = BitVec.allOnes 32 ∧
    wordResult .rem 7 0 = 7 := by
  decide

end HermiteSVP.Riscv.Tests
