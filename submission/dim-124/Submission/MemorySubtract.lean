import Submission.LimbMemory
import Submission.WordPlacement
import Submission.MemoryCopy

/-! Four/eight-word subtraction kernels. Every source limb is loaded before any
store, so arbitrary source/destination overlap is safe. Incoming borrow is x12;
outgoing borrow is in x12 and x14. Pointers x18/x19/x20 and count x21 survive.
Internal temporaries include x2; these fragments do not use a host stack. -/
namespace HermiteSVP.Lll.MemorySubtract
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def sub4Block : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x18 8,
  .LD .x4 .x18 16,
  .LD .x5 .x18 24,
  .LD .x17 .x19 0,
  .LD .x22 .x19 8,
  .LD .x23 .x19 16,
  .LD .x24 .x19 24,
  .ADDI .x10 .x2 0,
  .ADDI .x11 .x17 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 0,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x3 0,
  .ADDI .x11 .x22 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 8,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x4 0,
  .ADDI .x11 .x23 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 16,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x5 0,
  .ADDI .x11 .x24 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 24,
  .ADDI .x12 .x14 0]
def sub4Image : Image := {code := [0x93103, 0x893183, 0x1093203, 0x1893283, 0x9b883, 0x89bb03, 0x109bb83, 0x189bc03, 0x10513, 0x88593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3023, 0x70613, 0x18513, 0xb0593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3423, 0x70613, 0x20513, 0xb8593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3823, 0x70613, 0x28513, 0xc0593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3c23, 0x70613], data := []}

theorem sub4_pointers (s : State) :
    (runBlock sub4Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock sub4Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock sub4Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock sub4Block s).getReg .x21=s.getReg .x21 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sub4_memory (s : State) :
    (runBlock sub4Block s).mem=
      (s.writeWords (s.getReg .x20)
        (subWords (s.readWords (s.getReg .x18) 4)
          (s.readWords (s.getReg .x19) 4) (s.getReg .x12)).1).mem := by
  simp [runBlock, sub4Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    subWords, sbcBorrow, borrow]

theorem sub4_borrow (s : State) :
    (runBlock sub4Block s).getReg .x12=
      (subWords (s.readWords (s.getReg .x18) 4)
        (s.readWords (s.getReg .x19) 4) (s.getReg .x12)).2 := by
  simp [runBlock, sub4Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    subWords, sbcBorrow, borrow]

def sub8Block : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x18 8,
  .LD .x4 .x18 16,
  .LD .x5 .x18 24,
  .LD .x6 .x18 32,
  .LD .x7 .x18 40,
  .LD .x8 .x18 48,
  .LD .x9 .x18 56,
  .LD .x17 .x19 0,
  .LD .x22 .x19 8,
  .LD .x23 .x19 16,
  .LD .x24 .x19 24,
  .LD .x25 .x19 32,
  .LD .x26 .x19 40,
  .LD .x27 .x19 48,
  .LD .x28 .x19 56,
  .ADDI .x10 .x2 0,
  .ADDI .x11 .x17 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 0,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x3 0,
  .ADDI .x11 .x22 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 8,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x4 0,
  .ADDI .x11 .x23 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 16,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x5 0,
  .ADDI .x11 .x24 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 24,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x6 0,
  .ADDI .x11 .x25 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 32,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x7 0,
  .ADDI .x11 .x26 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 40,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x8 0,
  .ADDI .x11 .x27 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 48,
  .ADDI .x12 .x14 0,
  .ADDI .x10 .x9 0,
  .ADDI .x11 .x28 0,
  .SUB .x13 .x10 .x11,
  .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12,
  .SLTU .x16 .x13 .x12,
  .ADD .x14 .x14 .x16,
  .SD .x20 .x15 56,
  .ADDI .x12 .x14 0]
def sub8Image : Image := {code := [0x93103, 0x893183, 0x1093203, 0x1893283, 0x2093303, 0x2893383, 0x3093403, 0x3893483, 0x9b883, 0x89bb03, 0x109bb83, 0x189bc03, 0x209bc83, 0x289bd03, 0x309bd83, 0x389be03, 0x10513, 0x88593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3023, 0x70613, 0x18513, 0xb0593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3423, 0x70613, 0x20513, 0xb8593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3823, 0x70613, 0x28513, 0xc0593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0xfa3c23, 0x70613, 0x30513, 0xc8593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0x2fa3023, 0x70613, 0x38513, 0xd0593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0x2fa3423, 0x70613, 0x40513, 0xd8593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0x2fa3823, 0x70613, 0x48513, 0xe0593, 0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733, 0x2fa3c23, 0x70613], data := []}

theorem sub8_pointers (s : State) :
    (runBlock sub8Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock sub8Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock sub8Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock sub8Block s).getReg .x21=s.getReg .x21 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sub8_memory (s : State) :
    (runBlock sub8Block s).mem=
      (s.writeWords (s.getReg .x20)
        (subWords (s.readWords (s.getReg .x18) 8)
          (s.readWords (s.getReg .x19) 8) (s.getReg .x12)).1).mem := by
  simp [runBlock, sub8Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    subWords, sbcBorrow, borrow]

theorem sub8_borrow (s : State) :
    (runBlock sub8Block s).getReg .x12=
      (subWords (s.readWords (s.getReg .x18) 8)
        (s.readWords (s.getReg .x19) 8) (s.getReg .x12)).2 := by
  simp [runBlock, sub8Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    subWords, sbcBorrow, borrow]

private theorem load_step (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rd rs : Reg) (offset : BitVec 12)
    (found : fetch image s=some (.base (.LD rd rs offset)))
    (allowed : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (aligned : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.LD rd rs offset)) regions).charge 1 := by
  have ha : instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true := by
    cases regions <;> exact allowed
  have hs : ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
    change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl
  rw [execute, found]
  simp only [ha, hs, instructionCycles]

private theorem store_step (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rs rt : Reg) (offset : BitVec 12)
    (found : fetch image s=some (.base (.SD rs rt offset)))
    (allowed : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (aligned : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.SD rs rt offset)) regions).charge 1 := by
  have ha : instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true := by
    cases regions <;> exact allowed
  have hs : ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
    change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl
  rw [execute, found]
  simp only [ha, hs, instructionCycles]

theorem sub4_at (image : Image) (start : Nat) (bounded : start+44<2^40)
    (codeAt : ∀ i<44, image.code[start+i]?=sub4Image.code[i]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAAllowed : ∀ i<4, MemoryCopy.allows regions image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (loadBAllowed : ∀ i<4, MemoryCopy.allows regions image (s.getReg .x19+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i<4, MemoryCopy.allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAAligned : ∀ i<4, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (loadBAligned : ∀ i<4, accessValid (s.getReg .x19+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i<4, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute image (44+fuel) s regions =
      (execute image fuel (runBlock sub4Block s) regions).charge 44 := by
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have pc1 : s1.pc=BitVec.ofNat 64 (4096+4*(start+1)) := by
    change s.pc+4=_
    rw [hpc]
    have he : 4096+4*(start+0)+4=4096+4*(start+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f0 : fetch image s=some (.base (.LD .x2 .x18 0)) :=
    fetch_of_code image s (start+0) _ (by omega) hpc
      (by rw [codeAt 0 (by decide)]; rfl)
  have a0 : MemoryCopy.allows regions image (s.getReg .x18+signExtend12 (0 : BitVec 12)) false=true :=
    loadAAllowed 0 (by decide)
  have v0 : accessValid (s.getReg .x18+signExtend12 (0 : BitVec 12)) 8=true :=
    loadAAligned 0 (by decide)
  let s2 := execInstrBr s1 (.LD .x3 .x18 8)
  have pc2 : s2.pc=BitVec.ofNat 64 (4096+4*(start+2)) := by
    change s1.pc+4=_
    rw [pc1]
    have he : 4096+4*(start+1)+4=4096+4*(start+2) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f1 : fetch image s1=some (.base (.LD .x3 .x18 8)) :=
    fetch_of_code image s1 (start+1) _ (by omega) pc1
      (by rw [codeAt 1 (by decide)]; rfl)
  have a1 : MemoryCopy.allows regions image (s1.getReg .x18+signExtend12 (8 : BitVec 12)) false=true :=
    loadAAllowed 1 (by decide)
  have v1 : accessValid (s1.getReg .x18+signExtend12 (8 : BitVec 12)) 8=true :=
    loadAAligned 1 (by decide)
  let s3 := execInstrBr s2 (.LD .x4 .x18 16)
  have pc3 : s3.pc=BitVec.ofNat 64 (4096+4*(start+3)) := by
    change s2.pc+4=_
    rw [pc2]
    have he : 4096+4*(start+2)+4=4096+4*(start+3) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f2 : fetch image s2=some (.base (.LD .x4 .x18 16)) :=
    fetch_of_code image s2 (start+2) _ (by omega) pc2
      (by rw [codeAt 2 (by decide)]; rfl)
  have a2 : MemoryCopy.allows regions image (s2.getReg .x18+signExtend12 (16 : BitVec 12)) false=true :=
    loadAAllowed 2 (by decide)
  have v2 : accessValid (s2.getReg .x18+signExtend12 (16 : BitVec 12)) 8=true :=
    loadAAligned 2 (by decide)
  let s4 := execInstrBr s3 (.LD .x5 .x18 24)
  have pc4 : s4.pc=BitVec.ofNat 64 (4096+4*(start+4)) := by
    change s3.pc+4=_
    rw [pc3]
    have he : 4096+4*(start+3)+4=4096+4*(start+4) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f3 : fetch image s3=some (.base (.LD .x5 .x18 24)) :=
    fetch_of_code image s3 (start+3) _ (by omega) pc3
      (by rw [codeAt 3 (by decide)]; rfl)
  have a3 : MemoryCopy.allows regions image (s3.getReg .x18+signExtend12 (24 : BitVec 12)) false=true :=
    loadAAllowed 3 (by decide)
  have v3 : accessValid (s3.getReg .x18+signExtend12 (24 : BitVec 12)) 8=true :=
    loadAAligned 3 (by decide)
  let s5 := execInstrBr s4 (.LD .x17 .x19 0)
  have pc5 : s5.pc=BitVec.ofNat 64 (4096+4*(start+5)) := by
    change s4.pc+4=_
    rw [pc4]
    have he : 4096+4*(start+4)+4=4096+4*(start+5) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f4 : fetch image s4=some (.base (.LD .x17 .x19 0)) :=
    fetch_of_code image s4 (start+4) _ (by omega) pc4
      (by rw [codeAt 4 (by decide)]; rfl)
  have a4 : MemoryCopy.allows regions image (s4.getReg .x19+signExtend12 (0 : BitVec 12)) false=true :=
    loadBAllowed 0 (by decide)
  have v4 : accessValid (s4.getReg .x19+signExtend12 (0 : BitVec 12)) 8=true :=
    loadBAligned 0 (by decide)
  let s6 := execInstrBr s5 (.LD .x22 .x19 8)
  have pc6 : s6.pc=BitVec.ofNat 64 (4096+4*(start+6)) := by
    change s5.pc+4=_
    rw [pc5]
    have he : 4096+4*(start+5)+4=4096+4*(start+6) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f5 : fetch image s5=some (.base (.LD .x22 .x19 8)) :=
    fetch_of_code image s5 (start+5) _ (by omega) pc5
      (by rw [codeAt 5 (by decide)]; rfl)
  have a5 : MemoryCopy.allows regions image (s5.getReg .x19+signExtend12 (8 : BitVec 12)) false=true :=
    loadBAllowed 1 (by decide)
  have v5 : accessValid (s5.getReg .x19+signExtend12 (8 : BitVec 12)) 8=true :=
    loadBAligned 1 (by decide)
  let s7 := execInstrBr s6 (.LD .x23 .x19 16)
  have pc7 : s7.pc=BitVec.ofNat 64 (4096+4*(start+7)) := by
    change s6.pc+4=_
    rw [pc6]
    have he : 4096+4*(start+6)+4=4096+4*(start+7) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f6 : fetch image s6=some (.base (.LD .x23 .x19 16)) :=
    fetch_of_code image s6 (start+6) _ (by omega) pc6
      (by rw [codeAt 6 (by decide)]; rfl)
  have a6 : MemoryCopy.allows regions image (s6.getReg .x19+signExtend12 (16 : BitVec 12)) false=true :=
    loadBAllowed 2 (by decide)
  have v6 : accessValid (s6.getReg .x19+signExtend12 (16 : BitVec 12)) 8=true :=
    loadBAligned 2 (by decide)
  let s8 := execInstrBr s7 (.LD .x24 .x19 24)
  have pc8 : s8.pc=BitVec.ofNat 64 (4096+4*(start+8)) := by
    change s7.pc+4=_
    rw [pc7]
    have he : 4096+4*(start+7)+4=4096+4*(start+8) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f7 : fetch image s7=some (.base (.LD .x24 .x19 24)) :=
    fetch_of_code image s7 (start+7) _ (by omega) pc7
      (by rw [codeAt 7 (by decide)]; rfl)
  have a7 : MemoryCopy.allows regions image (s7.getReg .x19+signExtend12 (24 : BitVec 12)) false=true :=
    loadBAllowed 3 (by decide)
  have v7 : accessValid (s7.getReg .x19+signExtend12 (24 : BitVec 12)) 8=true :=
    loadBAligned 3 (by decide)
  let s9 := execInstrBr s8 (.ADDI .x10 .x2 0)
  have pc9 : s9.pc=BitVec.ofNat 64 (4096+4*(start+9)) := by
    change s8.pc+4=_
    rw [pc8]
    have he : 4096+4*(start+8)+4=4096+4*(start+9) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f8 : fetch image s8=some (.base (.ADDI .x10 .x2 0)) :=
    fetch_of_code image s8 (start+8) _ (by omega) pc8
      (by rw [codeAt 8 (by decide)]; rfl)
  let s10 := execInstrBr s9 (.ADDI .x11 .x17 0)
  have pc10 : s10.pc=BitVec.ofNat 64 (4096+4*(start+10)) := by
    change s9.pc+4=_
    rw [pc9]
    have he : 4096+4*(start+9)+4=4096+4*(start+10) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f9 : fetch image s9=some (.base (.ADDI .x11 .x17 0)) :=
    fetch_of_code image s9 (start+9) _ (by omega) pc9
      (by rw [codeAt 9 (by decide)]; rfl)
  let s11 := execInstrBr s10 (.SUB .x13 .x10 .x11)
  have pc11 : s11.pc=BitVec.ofNat 64 (4096+4*(start+11)) := by
    change s10.pc+4=_
    rw [pc10]
    have he : 4096+4*(start+10)+4=4096+4*(start+11) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f10 : fetch image s10=some (.base (.SUB .x13 .x10 .x11)) :=
    fetch_of_code image s10 (start+10) _ (by omega) pc10
      (by rw [codeAt 10 (by decide)]; rfl)
  let s12 := execInstrBr s11 (.SLTU .x14 .x10 .x11)
  have pc12 : s12.pc=BitVec.ofNat 64 (4096+4*(start+12)) := by
    change s11.pc+4=_
    rw [pc11]
    have he : 4096+4*(start+11)+4=4096+4*(start+12) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f11 : fetch image s11=some (.base (.SLTU .x14 .x10 .x11)) :=
    fetch_of_code image s11 (start+11) _ (by omega) pc11
      (by rw [codeAt 11 (by decide)]; rfl)
  let s13 := execInstrBr s12 (.SUB .x15 .x13 .x12)
  have pc13 : s13.pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
    change s12.pc+4=_
    rw [pc12]
    have he : 4096+4*(start+12)+4=4096+4*(start+13) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f12 : fetch image s12=some (.base (.SUB .x15 .x13 .x12)) :=
    fetch_of_code image s12 (start+12) _ (by omega) pc12
      (by rw [codeAt 12 (by decide)]; rfl)
  let s14 := execInstrBr s13 (.SLTU .x16 .x13 .x12)
  have pc14 : s14.pc=BitVec.ofNat 64 (4096+4*(start+14)) := by
    change s13.pc+4=_
    rw [pc13]
    have he : 4096+4*(start+13)+4=4096+4*(start+14) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f13 : fetch image s13=some (.base (.SLTU .x16 .x13 .x12)) :=
    fetch_of_code image s13 (start+13) _ (by omega) pc13
      (by rw [codeAt 13 (by decide)]; rfl)
  let s15 := execInstrBr s14 (.ADD .x14 .x14 .x16)
  have pc15 : s15.pc=BitVec.ofNat 64 (4096+4*(start+15)) := by
    change s14.pc+4=_
    rw [pc14]
    have he : 4096+4*(start+14)+4=4096+4*(start+15) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f14 : fetch image s14=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s14 (start+14) _ (by omega) pc14
      (by rw [codeAt 14 (by decide)]; rfl)
  let s16 := execInstrBr s15 (.SD .x20 .x15 0)
  have pc16 : s16.pc=BitVec.ofNat 64 (4096+4*(start+16)) := by
    change s15.pc+4=_
    rw [pc15]
    have he : 4096+4*(start+15)+4=4096+4*(start+16) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f15 : fetch image s15=some (.base (.SD .x20 .x15 0)) :=
    fetch_of_code image s15 (start+15) _ (by omega) pc15
      (by rw [codeAt 15 (by decide)]; rfl)
  have a15 : MemoryCopy.allows regions image (s15.getReg .x20+signExtend12 (0 : BitVec 12)) true=true :=
    storeAllowed 0 (by decide)
  have v15 : accessValid (s15.getReg .x20+signExtend12 (0 : BitVec 12)) 8=true :=
    storeAligned 0 (by decide)
  let s17 := execInstrBr s16 (.ADDI .x12 .x14 0)
  have pc17 : s17.pc=BitVec.ofNat 64 (4096+4*(start+17)) := by
    change s16.pc+4=_
    rw [pc16]
    have he : 4096+4*(start+16)+4=4096+4*(start+17) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f16 : fetch image s16=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s16 (start+16) _ (by omega) pc16
      (by rw [codeAt 16 (by decide)]; rfl)
  let s18 := execInstrBr s17 (.ADDI .x10 .x3 0)
  have pc18 : s18.pc=BitVec.ofNat 64 (4096+4*(start+18)) := by
    change s17.pc+4=_
    rw [pc17]
    have he : 4096+4*(start+17)+4=4096+4*(start+18) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f17 : fetch image s17=some (.base (.ADDI .x10 .x3 0)) :=
    fetch_of_code image s17 (start+17) _ (by omega) pc17
      (by rw [codeAt 17 (by decide)]; rfl)
  let s19 := execInstrBr s18 (.ADDI .x11 .x22 0)
  have pc19 : s19.pc=BitVec.ofNat 64 (4096+4*(start+19)) := by
    change s18.pc+4=_
    rw [pc18]
    have he : 4096+4*(start+18)+4=4096+4*(start+19) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f18 : fetch image s18=some (.base (.ADDI .x11 .x22 0)) :=
    fetch_of_code image s18 (start+18) _ (by omega) pc18
      (by rw [codeAt 18 (by decide)]; rfl)
  let s20 := execInstrBr s19 (.SUB .x13 .x10 .x11)
  have pc20 : s20.pc=BitVec.ofNat 64 (4096+4*(start+20)) := by
    change s19.pc+4=_
    rw [pc19]
    have he : 4096+4*(start+19)+4=4096+4*(start+20) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f19 : fetch image s19=some (.base (.SUB .x13 .x10 .x11)) :=
    fetch_of_code image s19 (start+19) _ (by omega) pc19
      (by rw [codeAt 19 (by decide)]; rfl)
  let s21 := execInstrBr s20 (.SLTU .x14 .x10 .x11)
  have pc21 : s21.pc=BitVec.ofNat 64 (4096+4*(start+21)) := by
    change s20.pc+4=_
    rw [pc20]
    have he : 4096+4*(start+20)+4=4096+4*(start+21) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f20 : fetch image s20=some (.base (.SLTU .x14 .x10 .x11)) :=
    fetch_of_code image s20 (start+20) _ (by omega) pc20
      (by rw [codeAt 20 (by decide)]; rfl)
  let s22 := execInstrBr s21 (.SUB .x15 .x13 .x12)
  have pc22 : s22.pc=BitVec.ofNat 64 (4096+4*(start+22)) := by
    change s21.pc+4=_
    rw [pc21]
    have he : 4096+4*(start+21)+4=4096+4*(start+22) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f21 : fetch image s21=some (.base (.SUB .x15 .x13 .x12)) :=
    fetch_of_code image s21 (start+21) _ (by omega) pc21
      (by rw [codeAt 21 (by decide)]; rfl)
  let s23 := execInstrBr s22 (.SLTU .x16 .x13 .x12)
  have pc23 : s23.pc=BitVec.ofNat 64 (4096+4*(start+23)) := by
    change s22.pc+4=_
    rw [pc22]
    have he : 4096+4*(start+22)+4=4096+4*(start+23) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f22 : fetch image s22=some (.base (.SLTU .x16 .x13 .x12)) :=
    fetch_of_code image s22 (start+22) _ (by omega) pc22
      (by rw [codeAt 22 (by decide)]; rfl)
  let s24 := execInstrBr s23 (.ADD .x14 .x14 .x16)
  have pc24 : s24.pc=BitVec.ofNat 64 (4096+4*(start+24)) := by
    change s23.pc+4=_
    rw [pc23]
    have he : 4096+4*(start+23)+4=4096+4*(start+24) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f23 : fetch image s23=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s23 (start+23) _ (by omega) pc23
      (by rw [codeAt 23 (by decide)]; rfl)
  let s25 := execInstrBr s24 (.SD .x20 .x15 8)
  have pc25 : s25.pc=BitVec.ofNat 64 (4096+4*(start+25)) := by
    change s24.pc+4=_
    rw [pc24]
    have he : 4096+4*(start+24)+4=4096+4*(start+25) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f24 : fetch image s24=some (.base (.SD .x20 .x15 8)) :=
    fetch_of_code image s24 (start+24) _ (by omega) pc24
      (by rw [codeAt 24 (by decide)]; rfl)
  have a24 : MemoryCopy.allows regions image (s24.getReg .x20+signExtend12 (8 : BitVec 12)) true=true :=
    storeAllowed 1 (by decide)
  have v24 : accessValid (s24.getReg .x20+signExtend12 (8 : BitVec 12)) 8=true :=
    storeAligned 1 (by decide)
  let s26 := execInstrBr s25 (.ADDI .x12 .x14 0)
  have pc26 : s26.pc=BitVec.ofNat 64 (4096+4*(start+26)) := by
    change s25.pc+4=_
    rw [pc25]
    have he : 4096+4*(start+25)+4=4096+4*(start+26) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f25 : fetch image s25=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s25 (start+25) _ (by omega) pc25
      (by rw [codeAt 25 (by decide)]; rfl)
  let s27 := execInstrBr s26 (.ADDI .x10 .x4 0)
  have pc27 : s27.pc=BitVec.ofNat 64 (4096+4*(start+27)) := by
    change s26.pc+4=_
    rw [pc26]
    have he : 4096+4*(start+26)+4=4096+4*(start+27) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f26 : fetch image s26=some (.base (.ADDI .x10 .x4 0)) :=
    fetch_of_code image s26 (start+26) _ (by omega) pc26
      (by rw [codeAt 26 (by decide)]; rfl)
  let s28 := execInstrBr s27 (.ADDI .x11 .x23 0)
  have pc28 : s28.pc=BitVec.ofNat 64 (4096+4*(start+28)) := by
    change s27.pc+4=_
    rw [pc27]
    have he : 4096+4*(start+27)+4=4096+4*(start+28) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f27 : fetch image s27=some (.base (.ADDI .x11 .x23 0)) :=
    fetch_of_code image s27 (start+27) _ (by omega) pc27
      (by rw [codeAt 27 (by decide)]; rfl)
  let s29 := execInstrBr s28 (.SUB .x13 .x10 .x11)
  have pc29 : s29.pc=BitVec.ofNat 64 (4096+4*(start+29)) := by
    change s28.pc+4=_
    rw [pc28]
    have he : 4096+4*(start+28)+4=4096+4*(start+29) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f28 : fetch image s28=some (.base (.SUB .x13 .x10 .x11)) :=
    fetch_of_code image s28 (start+28) _ (by omega) pc28
      (by rw [codeAt 28 (by decide)]; rfl)
  let s30 := execInstrBr s29 (.SLTU .x14 .x10 .x11)
  have pc30 : s30.pc=BitVec.ofNat 64 (4096+4*(start+30)) := by
    change s29.pc+4=_
    rw [pc29]
    have he : 4096+4*(start+29)+4=4096+4*(start+30) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f29 : fetch image s29=some (.base (.SLTU .x14 .x10 .x11)) :=
    fetch_of_code image s29 (start+29) _ (by omega) pc29
      (by rw [codeAt 29 (by decide)]; rfl)
  let s31 := execInstrBr s30 (.SUB .x15 .x13 .x12)
  have pc31 : s31.pc=BitVec.ofNat 64 (4096+4*(start+31)) := by
    change s30.pc+4=_
    rw [pc30]
    have he : 4096+4*(start+30)+4=4096+4*(start+31) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f30 : fetch image s30=some (.base (.SUB .x15 .x13 .x12)) :=
    fetch_of_code image s30 (start+30) _ (by omega) pc30
      (by rw [codeAt 30 (by decide)]; rfl)
  let s32 := execInstrBr s31 (.SLTU .x16 .x13 .x12)
  have pc32 : s32.pc=BitVec.ofNat 64 (4096+4*(start+32)) := by
    change s31.pc+4=_
    rw [pc31]
    have he : 4096+4*(start+31)+4=4096+4*(start+32) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f31 : fetch image s31=some (.base (.SLTU .x16 .x13 .x12)) :=
    fetch_of_code image s31 (start+31) _ (by omega) pc31
      (by rw [codeAt 31 (by decide)]; rfl)
  let s33 := execInstrBr s32 (.ADD .x14 .x14 .x16)
  have pc33 : s33.pc=BitVec.ofNat 64 (4096+4*(start+33)) := by
    change s32.pc+4=_
    rw [pc32]
    have he : 4096+4*(start+32)+4=4096+4*(start+33) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f32 : fetch image s32=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s32 (start+32) _ (by omega) pc32
      (by rw [codeAt 32 (by decide)]; rfl)
  let s34 := execInstrBr s33 (.SD .x20 .x15 16)
  have pc34 : s34.pc=BitVec.ofNat 64 (4096+4*(start+34)) := by
    change s33.pc+4=_
    rw [pc33]
    have he : 4096+4*(start+33)+4=4096+4*(start+34) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f33 : fetch image s33=some (.base (.SD .x20 .x15 16)) :=
    fetch_of_code image s33 (start+33) _ (by omega) pc33
      (by rw [codeAt 33 (by decide)]; rfl)
  have a33 : MemoryCopy.allows regions image (s33.getReg .x20+signExtend12 (16 : BitVec 12)) true=true :=
    storeAllowed 2 (by decide)
  have v33 : accessValid (s33.getReg .x20+signExtend12 (16 : BitVec 12)) 8=true :=
    storeAligned 2 (by decide)
  let s35 := execInstrBr s34 (.ADDI .x12 .x14 0)
  have pc35 : s35.pc=BitVec.ofNat 64 (4096+4*(start+35)) := by
    change s34.pc+4=_
    rw [pc34]
    have he : 4096+4*(start+34)+4=4096+4*(start+35) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f34 : fetch image s34=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s34 (start+34) _ (by omega) pc34
      (by rw [codeAt 34 (by decide)]; rfl)
  let s36 := execInstrBr s35 (.ADDI .x10 .x5 0)
  have pc36 : s36.pc=BitVec.ofNat 64 (4096+4*(start+36)) := by
    change s35.pc+4=_
    rw [pc35]
    have he : 4096+4*(start+35)+4=4096+4*(start+36) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f35 : fetch image s35=some (.base (.ADDI .x10 .x5 0)) :=
    fetch_of_code image s35 (start+35) _ (by omega) pc35
      (by rw [codeAt 35 (by decide)]; rfl)
  let s37 := execInstrBr s36 (.ADDI .x11 .x24 0)
  have pc37 : s37.pc=BitVec.ofNat 64 (4096+4*(start+37)) := by
    change s36.pc+4=_
    rw [pc36]
    have he : 4096+4*(start+36)+4=4096+4*(start+37) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f36 : fetch image s36=some (.base (.ADDI .x11 .x24 0)) :=
    fetch_of_code image s36 (start+36) _ (by omega) pc36
      (by rw [codeAt 36 (by decide)]; rfl)
  let s38 := execInstrBr s37 (.SUB .x13 .x10 .x11)
  have pc38 : s38.pc=BitVec.ofNat 64 (4096+4*(start+38)) := by
    change s37.pc+4=_
    rw [pc37]
    have he : 4096+4*(start+37)+4=4096+4*(start+38) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f37 : fetch image s37=some (.base (.SUB .x13 .x10 .x11)) :=
    fetch_of_code image s37 (start+37) _ (by omega) pc37
      (by rw [codeAt 37 (by decide)]; rfl)
  let s39 := execInstrBr s38 (.SLTU .x14 .x10 .x11)
  have pc39 : s39.pc=BitVec.ofNat 64 (4096+4*(start+39)) := by
    change s38.pc+4=_
    rw [pc38]
    have he : 4096+4*(start+38)+4=4096+4*(start+39) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f38 : fetch image s38=some (.base (.SLTU .x14 .x10 .x11)) :=
    fetch_of_code image s38 (start+38) _ (by omega) pc38
      (by rw [codeAt 38 (by decide)]; rfl)
  let s40 := execInstrBr s39 (.SUB .x15 .x13 .x12)
  have pc40 : s40.pc=BitVec.ofNat 64 (4096+4*(start+40)) := by
    change s39.pc+4=_
    rw [pc39]
    have he : 4096+4*(start+39)+4=4096+4*(start+40) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f39 : fetch image s39=some (.base (.SUB .x15 .x13 .x12)) :=
    fetch_of_code image s39 (start+39) _ (by omega) pc39
      (by rw [codeAt 39 (by decide)]; rfl)
  let s41 := execInstrBr s40 (.SLTU .x16 .x13 .x12)
  have pc41 : s41.pc=BitVec.ofNat 64 (4096+4*(start+41)) := by
    change s40.pc+4=_
    rw [pc40]
    have he : 4096+4*(start+40)+4=4096+4*(start+41) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f40 : fetch image s40=some (.base (.SLTU .x16 .x13 .x12)) :=
    fetch_of_code image s40 (start+40) _ (by omega) pc40
      (by rw [codeAt 40 (by decide)]; rfl)
  let s42 := execInstrBr s41 (.ADD .x14 .x14 .x16)
  have pc42 : s42.pc=BitVec.ofNat 64 (4096+4*(start+42)) := by
    change s41.pc+4=_
    rw [pc41]
    have he : 4096+4*(start+41)+4=4096+4*(start+42) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f41 : fetch image s41=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s41 (start+41) _ (by omega) pc41
      (by rw [codeAt 41 (by decide)]; rfl)
  let s43 := execInstrBr s42 (.SD .x20 .x15 24)
  have pc43 : s43.pc=BitVec.ofNat 64 (4096+4*(start+43)) := by
    change s42.pc+4=_
    rw [pc42]
    have he : 4096+4*(start+42)+4=4096+4*(start+43) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f42 : fetch image s42=some (.base (.SD .x20 .x15 24)) :=
    fetch_of_code image s42 (start+42) _ (by omega) pc42
      (by rw [codeAt 42 (by decide)]; rfl)
  have a42 : MemoryCopy.allows regions image (s42.getReg .x20+signExtend12 (24 : BitVec 12)) true=true :=
    storeAllowed 3 (by decide)
  have v42 : accessValid (s42.getReg .x20+signExtend12 (24 : BitVec 12)) 8=true :=
    storeAligned 3 (by decide)
  let s44 := execInstrBr s43 (.ADDI .x12 .x14 0)
  have pc44 : s44.pc=BitVec.ofNat 64 (4096+4*(start+44)) := by
    change s43.pc+4=_
    rw [pc43]
    have he : 4096+4*(start+43)+4=4096+4*(start+44) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f43 : fetch image s43=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s43 (start+43) _ (by omega) pc43
      (by rw [codeAt 43 (by decide)]; rfl)
  calc
    execute image (44+fuel) s regions = (execute image (fuel+43) s1 regions).charge 1 := by
      rw [show 44+fuel=(fuel+43)+1 by omega, load_step _ _ _ _ .x2 .x18 0 f0 a0 v0]
    _ = (execute image (fuel+42) s2 regions).charge 2 := by
      rw [show fuel+43=(fuel+42)+1 by omega, load_step _ _ _ _ .x3 .x18 8 f1 a1 v1, charge_add]
    _ = (execute image (fuel+41) s3 regions).charge 3 := by
      rw [show fuel+42=(fuel+41)+1 by omega, load_step _ _ _ _ .x4 .x18 16 f2 a2 v2, charge_add]
    _ = (execute image (fuel+40) s4 regions).charge 4 := by
      rw [show fuel+41=(fuel+40)+1 by omega, load_step _ _ _ _ .x5 .x18 24 f3 a3 v3, charge_add]
    _ = (execute image (fuel+39) s5 regions).charge 5 := by
      rw [show fuel+40=(fuel+39)+1 by omega, load_step _ _ _ _ .x17 .x19 0 f4 a4 v4, charge_add]
    _ = (execute image (fuel+38) s6 regions).charge 6 := by
      rw [show fuel+39=(fuel+38)+1 by omega, load_step _ _ _ _ .x22 .x19 8 f5 a5 v5, charge_add]
    _ = (execute image (fuel+37) s7 regions).charge 7 := by
      rw [show fuel+38=(fuel+37)+1 by omega, load_step _ _ _ _ .x23 .x19 16 f6 a6 v6, charge_add]
    _ = (execute image (fuel+36) s8 regions).charge 8 := by
      rw [show fuel+37=(fuel+36)+1 by omega, load_step _ _ _ _ .x24 .x19 24 f7 a7 v7, charge_add]
    _ = (execute image (fuel+35) s9 regions).charge 9 := by
      rw [show fuel+36=(fuel+35)+1 by omega, register_step image s8 _ regions (.ADDI .x10 .x2 0) (by rfl) f8, charge_add]
      rfl
    _ = (execute image (fuel+34) s10 regions).charge 10 := by
      rw [show fuel+35=(fuel+34)+1 by omega, register_step image s9 _ regions (.ADDI .x11 .x17 0) (by rfl) f9, charge_add]
      rfl
    _ = (execute image (fuel+33) s11 regions).charge 11 := by
      rw [show fuel+34=(fuel+33)+1 by omega, register_step image s10 _ regions (.SUB .x13 .x10 .x11) (by rfl) f10, charge_add]
      rfl
    _ = (execute image (fuel+32) s12 regions).charge 12 := by
      rw [show fuel+33=(fuel+32)+1 by omega, register_step image s11 _ regions (.SLTU .x14 .x10 .x11) (by rfl) f11, charge_add]
      rfl
    _ = (execute image (fuel+31) s13 regions).charge 13 := by
      rw [show fuel+32=(fuel+31)+1 by omega, register_step image s12 _ regions (.SUB .x15 .x13 .x12) (by rfl) f12, charge_add]
      rfl
    _ = (execute image (fuel+30) s14 regions).charge 14 := by
      rw [show fuel+31=(fuel+30)+1 by omega, register_step image s13 _ regions (.SLTU .x16 .x13 .x12) (by rfl) f13, charge_add]
      rfl
    _ = (execute image (fuel+29) s15 regions).charge 15 := by
      rw [show fuel+30=(fuel+29)+1 by omega, register_step image s14 _ regions (.ADD .x14 .x14 .x16) (by rfl) f14, charge_add]
      rfl
    _ = (execute image (fuel+28) s16 regions).charge 16 := by
      rw [show fuel+29=(fuel+28)+1 by omega, store_step _ _ _ _ .x20 .x15 0 f15 a15 v15, charge_add]
    _ = (execute image (fuel+27) s17 regions).charge 17 := by
      rw [show fuel+28=(fuel+27)+1 by omega, register_step image s16 _ regions (.ADDI .x12 .x14 0) (by rfl) f16, charge_add]
      rfl
    _ = (execute image (fuel+26) s18 regions).charge 18 := by
      rw [show fuel+27=(fuel+26)+1 by omega, register_step image s17 _ regions (.ADDI .x10 .x3 0) (by rfl) f17, charge_add]
      rfl
    _ = (execute image (fuel+25) s19 regions).charge 19 := by
      rw [show fuel+26=(fuel+25)+1 by omega, register_step image s18 _ regions (.ADDI .x11 .x22 0) (by rfl) f18, charge_add]
      rfl
    _ = (execute image (fuel+24) s20 regions).charge 20 := by
      rw [show fuel+25=(fuel+24)+1 by omega, register_step image s19 _ regions (.SUB .x13 .x10 .x11) (by rfl) f19, charge_add]
      rfl
    _ = (execute image (fuel+23) s21 regions).charge 21 := by
      rw [show fuel+24=(fuel+23)+1 by omega, register_step image s20 _ regions (.SLTU .x14 .x10 .x11) (by rfl) f20, charge_add]
      rfl
    _ = (execute image (fuel+22) s22 regions).charge 22 := by
      rw [show fuel+23=(fuel+22)+1 by omega, register_step image s21 _ regions (.SUB .x15 .x13 .x12) (by rfl) f21, charge_add]
      rfl
    _ = (execute image (fuel+21) s23 regions).charge 23 := by
      rw [show fuel+22=(fuel+21)+1 by omega, register_step image s22 _ regions (.SLTU .x16 .x13 .x12) (by rfl) f22, charge_add]
      rfl
    _ = (execute image (fuel+20) s24 regions).charge 24 := by
      rw [show fuel+21=(fuel+20)+1 by omega, register_step image s23 _ regions (.ADD .x14 .x14 .x16) (by rfl) f23, charge_add]
      rfl
    _ = (execute image (fuel+19) s25 regions).charge 25 := by
      rw [show fuel+20=(fuel+19)+1 by omega, store_step _ _ _ _ .x20 .x15 8 f24 a24 v24, charge_add]
    _ = (execute image (fuel+18) s26 regions).charge 26 := by
      rw [show fuel+19=(fuel+18)+1 by omega, register_step image s25 _ regions (.ADDI .x12 .x14 0) (by rfl) f25, charge_add]
      rfl
    _ = (execute image (fuel+17) s27 regions).charge 27 := by
      rw [show fuel+18=(fuel+17)+1 by omega, register_step image s26 _ regions (.ADDI .x10 .x4 0) (by rfl) f26, charge_add]
      rfl
    _ = (execute image (fuel+16) s28 regions).charge 28 := by
      rw [show fuel+17=(fuel+16)+1 by omega, register_step image s27 _ regions (.ADDI .x11 .x23 0) (by rfl) f27, charge_add]
      rfl
    _ = (execute image (fuel+15) s29 regions).charge 29 := by
      rw [show fuel+16=(fuel+15)+1 by omega, register_step image s28 _ regions (.SUB .x13 .x10 .x11) (by rfl) f28, charge_add]
      rfl
    _ = (execute image (fuel+14) s30 regions).charge 30 := by
      rw [show fuel+15=(fuel+14)+1 by omega, register_step image s29 _ regions (.SLTU .x14 .x10 .x11) (by rfl) f29, charge_add]
      rfl
    _ = (execute image (fuel+13) s31 regions).charge 31 := by
      rw [show fuel+14=(fuel+13)+1 by omega, register_step image s30 _ regions (.SUB .x15 .x13 .x12) (by rfl) f30, charge_add]
      rfl
    _ = (execute image (fuel+12) s32 regions).charge 32 := by
      rw [show fuel+13=(fuel+12)+1 by omega, register_step image s31 _ regions (.SLTU .x16 .x13 .x12) (by rfl) f31, charge_add]
      rfl
    _ = (execute image (fuel+11) s33 regions).charge 33 := by
      rw [show fuel+12=(fuel+11)+1 by omega, register_step image s32 _ regions (.ADD .x14 .x14 .x16) (by rfl) f32, charge_add]
      rfl
    _ = (execute image (fuel+10) s34 regions).charge 34 := by
      rw [show fuel+11=(fuel+10)+1 by omega, store_step _ _ _ _ .x20 .x15 16 f33 a33 v33, charge_add]
    _ = (execute image (fuel+9) s35 regions).charge 35 := by
      rw [show fuel+10=(fuel+9)+1 by omega, register_step image s34 _ regions (.ADDI .x12 .x14 0) (by rfl) f34, charge_add]
      rfl
    _ = (execute image (fuel+8) s36 regions).charge 36 := by
      rw [show fuel+9=(fuel+8)+1 by omega, register_step image s35 _ regions (.ADDI .x10 .x5 0) (by rfl) f35, charge_add]
      rfl
    _ = (execute image (fuel+7) s37 regions).charge 37 := by
      rw [show fuel+8=(fuel+7)+1 by omega, register_step image s36 _ regions (.ADDI .x11 .x24 0) (by rfl) f36, charge_add]
      rfl
    _ = (execute image (fuel+6) s38 regions).charge 38 := by
      rw [show fuel+7=(fuel+6)+1 by omega, register_step image s37 _ regions (.SUB .x13 .x10 .x11) (by rfl) f37, charge_add]
      rfl
    _ = (execute image (fuel+5) s39 regions).charge 39 := by
      rw [show fuel+6=(fuel+5)+1 by omega, register_step image s38 _ regions (.SLTU .x14 .x10 .x11) (by rfl) f38, charge_add]
      rfl
    _ = (execute image (fuel+4) s40 regions).charge 40 := by
      rw [show fuel+5=(fuel+4)+1 by omega, register_step image s39 _ regions (.SUB .x15 .x13 .x12) (by rfl) f39, charge_add]
      rfl
    _ = (execute image (fuel+3) s41 reg