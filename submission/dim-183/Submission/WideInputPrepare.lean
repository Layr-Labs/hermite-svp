import Submission.WideInputAddress

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
set_option Elab.async false
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellControl64 CellIo64
open Digit32MemorySplice (atOffset)
open Digit32FloorEntry (load_ok store_ok Read Write)
open StraightExecution ControlLoop64

def first11 : List Instr := prepare.take 11
def prepared (s : State) : State := runBlock first11 s

theorem prepared_source (s : State) : (prepared s).getReg .x4=source s := by
  simp [prepared,first11,prepare,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,source,stride]
theorem prepared_limit (s : State) : (prepared s).getReg .x5=limit s := by
  simp [prepared,first11,prepare,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,limit,source,stride]
theorem prepared_top (s : State) :
    (prepared s).getMem ((prepared s).getReg .x5+signExtend12 (-8))=top s := by
  rw [prepared_limit]
  rfl
theorem ready_sign (s : State) : (ready s).getReg .x7=flag (top s).msb := by
  change NativeInput.signBit ((prepared s).getMem ((prepared s).getReg .x5+signExtend12 (-8)))=_
  rw [prepared_top,NativeInput.signBit_eq];rfl
theorem ready_mask (s : State) : (ready s).getReg .x8=mask (top s).msb := by
  change 0#64-(ready s).getReg .x7=_
  rw [ready_sign];rfl
theorem ready_ptr (s : State) : (ready s).getReg .x9=s.getReg .x20 := by
  change s.getReg .x20+0#64=_
  rw [BitVec.add_zero]
theorem ready_mem (s : State) :
    (ready s).mem=(s.setMem (s.getReg .x20-8) (flag (top s).msb)).mem := by
  have eq : s.getReg .x20+signExtend12 (-8)=s.getReg .x20-8 := by rw [BitVec.sub_eq_add_neg];rfl
  rw [←ready_sign,←eq]
  rfl
theorem ready_read (s : State) (a : Word) (outside : a≠s.getReg .x20-8) :
    (ready s).getMem a=s.getMem a := by
  simp only [MachineState.getMem,ready_mem,MachineState.setMem,beq_iff_eq,outside,ite_false]
theorem ready_stored (s : State) : (ready s).getMem (s.getReg .x20-8)=flag (top s).msb := by
  simp only [MachineState.getMem,ready_mem,MachineState.setMem,beq_iff_eq,ite_true]

theorem prepare_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read0 : Read whole regions (s.getReg .x29)) (read1 : Read whole regions (s.getReg .x29+8))
    (readTop : Read whole regions (limit s+signExtend12 (-8)))
    (sign : Write whole regions (s.getReg .x20-8)) : Safe whole regions prepare s := by
  have h0 := load_ok whole regions s .x2 .x29 0
    (by rw [show signExtend12 0=0#64 from rfl,BitVec.add_zero];exact read0)
  let s1 := execInstrBr s (.LD .x2 .x29 0)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x2 .x2 8) rfl
  let s2 := execInstrBr s1 (.ADDI .x2 .x2 8)
  have h2 := load_ok whole regions s2 .x3 .x29 8 read1
  let s3 := execInstrBr s2 (.LD .x3 .x29 8)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.SUB .x3 .x3 .x2) rfl
  let s4 := execInstrBr s3 (.SUB .x3 .x3 .x2)
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.MUL .x4 .x30 .x30) rfl
  let s5 := execInstrBr s4 (.MUL .x4 .x30 .x30)
  have h5 : instructionMemoryAllowed regions whole s5 (.base (.DIVU .x3 .x3 .x4))=true ∧
      ordinaryStep s5 (.base (.DIVU .x3 .x3 .x4))=some (execInstrBr s5 (.DIVU .x3 .x3 .x4)) :=
    ⟨by cases regions <;> rfl,rfl⟩
  let s6 := execInstrBr s5 (.DIVU .x3 .x3 .x4)
  have h6 := FixedMemorySafety.pure_ok whole regions s6 (.SUB .x4 .x18 .x2) rfl
  let s7 := execInstrBr s6 (.SUB .x4 .x18 .x2)
  have h7 := FixedMemorySafety.pure_ok whole regions s7 (.SRLI .x4 .x4 3) rfl
  let s8 := execInstrBr s7 (.SRLI .x4 .x4 3)
  have h8 := FixedMemorySafety.pure_ok whole regions s8 (.MUL .x4 .x4 .x3) rfl
  let s9 := execInstrBr s8 (.MUL .x4 .x4 .x3)
  have h9 := FixedMemorySafety.pure_ok whole regions s9 (.ADD .x4 .x4 .x2) rfl
  let s10 := execInstrBr s9 (.ADD .x4 .x4 .x2)
  have h10 := FixedMemorySafety.pure_ok whole regions s10 (.ADD .x5 .x4 .x3) rfl
  have h11 := load_ok whole regions (prepared s) .x6 .x5 (-8) (by rw [prepared_limit];exact readTop)
  let s12 := execInstrBr (prepared s) (.LD .x6 .x5 (-8))
  have h12 := FixedMemorySafety.pure_ok whole regions s12 (.SRLI .x7 .x6 63) rfl
  let s13 := execInstrBr s12 (.SRLI .x7 .x6 63)
  have h13 := store_ok whole regions s13 .x20 .x7 (-8) (by rw [BitVec.sub_eq_add_neg] at sign;exact sign)
  let s14 := execInstrBr s13 (.SD .x20 .x7 (-8))
  have rest := FixedMemorySafety.pure_safe whole regions s14
    [.SUB .x8 .x0 .x7,.ADDI .x9 .x20 0,.ADDI .x10 .x0 1,.ADDI .x11 .x0 1] rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,
    h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2,h12.1,h12.2,h13.1,h13.2,rest⟩

theorem prepare_at (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+38<2^40) (code : Placed whole start) (s : State) (pc : s.pc=pcAt start)
    (safe : Safe whole regions prepare s) :
    Cps whole regions s (ready s) 18 23 ∧ (ready s).pc=pcAt (start+18) := by
  constructor
  · intro fuel
    exact block_at prepare advance_prepare whole start (by change start+18<2^40;omega) code.front s pc fuel regions safe
  · rw [ready,block_pc prepare advance_prepare,pc]
    exact pc_add start 18

end HermiteSVP.Lll.WideInput
