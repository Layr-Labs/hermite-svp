import Submission.WideInputCode
import Submission.Digit32MemorySplice

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution ControlLoop64
open Digit32FloorEntry (load_ok store_ok Read Write)

theorem step_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read : Read whole regions (s.getReg .x4)) (lo : Write whole regions (s.getReg .x9))
    (hi : Write whole regions (s.getReg .x9+8)) : Safe whole regions body s := by
  have h0 := load_ok whole regions s .x12 .x4 0
    (by rw [show signExtend12 0=0#64 from rfl,BitVec.add_zero];exact read)
  let s1 := execInstrBr s (.LD .x12 .x4 0)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.XOR .x12 .x12 .x8) rfl
  let s2 := execInstrBr s1 (.XOR .x12 .x12 .x8)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADD .x13 .x12 .x7) rfl
  let s3 := execInstrBr s2 (.ADD .x13 .x12 .x7)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.SLTU .x7 .x13 .x12) rfl
  let s4 := execInstrBr s3 (.SLTU .x7 .x13 .x12)
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.SLLI .x14 .x13 32) rfl
  let s5 := execInstrBr s4 (.SLLI .x14 .x13 32)
  have h5 := FixedMemorySafety.pure_ok whole regions s5 (.SRLI .x14 .x14 32) rfl
  let s6 := execInstrBr s5 (.SRLI .x14 .x14 32)
  have h6 := store_ok whole regions s6 .x9 .x14 0
    (by rw [show signExtend12 0=0#64 from rfl,BitVec.add_zero];exact lo)
  let s7 := execInstrBr s6 (.SD .x9 .x14 0)
  have h7 := FixedMemorySafety.pure_ok whole regions s7 (.SLTU .x14 .x0 .x13) rfl
  let s8 := execInstrBr s7 (.SLTU .x14 .x0 .x13)
  have h8 := FixedMemorySafety.pure_ok whole regions s8 (.SRLI .x13 .x13 32) rfl
  let s9 := execInstrBr s8 (.SRLI .x13 .x13 32)
  have h9 := store_ok whole regions s9 .x9 .x13 8 hi
  let s10 := execInstrBr s9 (.SD .x9 .x13 8)
  have rest := FixedMemorySafety.pure_safe whole regions s10
    [.SLTU .x13 .x0 .x13,.ADD .x13 .x10 .x13,.SUB .x13 .x13 .x11,.MUL .x13 .x13 .x14,
      .ADD .x11 .x11 .x13,.ADDI .x10 .x10 2,.ADDI .x9 .x9 16,.ADDI .x4 .x4 8] rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,
    h8.1,h8.2,h9.1,h9.2,rest⟩

theorem body_pc (s : State) (start : Nat) (pc : s.pc=pcAt (start+18)) :
    (executed s).pc=pcAt (start+36) := by
  rw [executed,block_pc body (SignedControl.advances_of_all _ (by rfl)),pc]
  exact pc_add (start+18) 18

theorem step_at (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (small : start+38<2^40) (code : Placed whole start) (s : State) (pc : s.pc=pcAt (start+18))
    (read : Read whole regions (s.getReg .x4)) (lo : Write whole regions (s.getReg .x9))
    (hi : Write whole regions (s.getReg .x9+8)) : Cps whole regions s (advance s) 19 20 := by
  have before : Cps whole regions s (executed s) 18 19 := by
    intro fuel
    exact block_at body (SignedControl.advances_of_all _ (by rfl)) whole (start+18)
      (by change start+18+18<2^40;omega) code.loop s pc fuel regions (step_safe whole regions s read lo hi)
  exact before.trans (instruction_at whole regions (start+36) (by omega) branch code.test rfl _
    (body_pc s start pc) (by cases regions <;> rfl) rfl)

theorem step_pc (s : State) (start : Nat) (pc : s.pc=pcAt (start+18)) :
    (advance s).pc=if s.getReg .x4+8=s.getReg .x5 then pcAt (start+37) else pcAt (start+18) := by
  have updated : (executed s).getReg .x4=s.getReg .x4+8 := rfl
  have same : (executed s).getReg .x5=s.getReg .x5 := rfl
  simp only [advance,branch,execInstrBr,updated,same,bne_iff_ne,MachineState.setPC,body_pc s start pc]
  split_ifs with h
  · have add := pc_add (start+18) 18
    change pcAt (start+18)+72=pcAt (start+36) at add
    rw [←add,BitVec.add_assoc,show (72:Word)+signExtend13 (-72)=0#64 from rfl,BitVec.add_zero]
  · exact pc_add (start+36) 1
  · contradiction

end HermiteSVP.Lll.WideInput
