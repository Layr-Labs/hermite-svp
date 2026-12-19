import Submission.LimbMemory
import Submission.WordPlacement
import Submission.MemoryCopy

/-! Internal LLL memory addition kernels, loading both operands before stores.
The pointers x18/x19/x20 and counter x21 are preserved. x1 is preserved for
returns. x2..x9,x10..x17,x22..x28 are temporaries; no host stack ABI is assumed.
The incoming low carry is x12; the final carry is returned in x12 and x14. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.MemoryAdd
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic

def add4Block : List Instr := [(.LD .x2 .x18 0), (.LD .x3 .x18 8), (.LD .x4 .x18 16), (.LD .x5 .x18 24), (.LD .x17 .x19 0), (.LD .x22 .x19 8), (.LD .x23 .x19 16), (.LD .x24 .x19 24), (.ADDI .x10 .x2 0), (.ADDI .x11 .x17 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 0), (.ADDI .x12 .x14 0), (.ADDI .x10 .x3 0), (.ADDI .x11 .x22 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 8), (.ADDI .x12 .x14 0), (.ADDI .x10 .x4 0), (.ADDI .x11 .x23 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 16), (.ADDI .x12 .x14 0), (.ADDI .x10 .x5 0), (.ADDI .x11 .x24 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 24), (.ADDI .x12 .x14 0)]
def add4Image : Image := {code := [0x93103, 0x893183, 0x1093203, 0x1893283, 0x9b883, 0x89bb03, 0x109bb83, 0x189bc03, 0x10513, 0x88593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3023, 0x70613, 0x18513, 0xb0593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3423, 0x70613, 0x20513, 0xb8593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3823, 0x70613, 0x28513, 0xc0593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3c23, 0x70613], data := []}

theorem add4_decode : add4Image.code.map decodeInstruction =
    add4Block.map (fun op => some (.base op)) := by rfl

 theorem add4_pointers (s : State) :
    (runBlock add4Block s).getReg .x1=s.getReg .x1 ∧
    (runBlock add4Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock add4Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock add4Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock add4Block s).getReg .x21=s.getReg .x21 := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩

 theorem add4_memory (s : State) :
    (runBlock add4Block s).mem =
      (s.writeWords (s.getReg .x20)
        (addWords (s.readWords (s.getReg .x18) 4)
          (s.readWords (s.getReg .x19) 4) (s.getReg .x12)).1).mem := by
  simp [runBlock, add4Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    addWords, adcCarry, carry]

 theorem add4_carry (s : State) :
    (runBlock add4Block s).getReg .x12 =
      (addWords (s.readWords (s.getReg .x18) 4)
        (s.readWords (s.getReg .x19) 4) (s.getReg .x12)).2 := by
  simp [runBlock, add4Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    addWords, adcCarry, carry]

#print axioms add4_memory
#print axioms add4_carry

def add8Block : List Instr := [(.LD .x2 .x18 0), (.LD .x3 .x18 8), (.LD .x4 .x18 16), (.LD .x5 .x18 24), (.LD .x6 .x18 32), (.LD .x7 .x18 40), (.LD .x8 .x18 48), (.LD .x9 .x18 56), (.LD .x17 .x19 0), (.LD .x22 .x19 8), (.LD .x23 .x19 16), (.LD .x24 .x19 24), (.LD .x25 .x19 32), (.LD .x26 .x19 40), (.LD .x27 .x19 48), (.LD .x28 .x19 56), (.ADDI .x10 .x2 0), (.ADDI .x11 .x17 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 0), (.ADDI .x12 .x14 0), (.ADDI .x10 .x3 0), (.ADDI .x11 .x22 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 8), (.ADDI .x12 .x14 0), (.ADDI .x10 .x4 0), (.ADDI .x11 .x23 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 16), (.ADDI .x12 .x14 0), (.ADDI .x10 .x5 0), (.ADDI .x11 .x24 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 24), (.ADDI .x12 .x14 0), (.ADDI .x10 .x6 0), (.ADDI .x11 .x25 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 32), (.ADDI .x12 .x14 0), (.ADDI .x10 .x7 0), (.ADDI .x11 .x26 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 40), (.ADDI .x12 .x14 0), (.ADDI .x10 .x8 0), (.ADDI .x11 .x27 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 48), (.ADDI .x12 .x14 0), (.ADDI .x10 .x9 0), (.ADDI .x11 .x28 0), (.ADD .x13 .x10 .x11), (.SLTU .x14 .x13 .x10), (.ADD .x15 .x13 .x12), (.SLTU .x16 .x15 .x13), (.ADD .x14 .x14 .x16), (.SD .x20 .x15 56), (.ADDI .x12 .x14 0)]
def add8Image : Image := {code := [0x93103, 0x893183, 0x1093203, 0x1893283, 0x2093303, 0x2893383, 0x3093403, 0x3893483, 0x9b883, 0x89bb03, 0x109bb83, 0x189bc03, 0x209bc83, 0x289bd03, 0x309bd83, 0x389be03, 0x10513, 0x88593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3023, 0x70613, 0x18513, 0xb0593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3423, 0x70613, 0x20513, 0xb8593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3823, 0x70613, 0x28513, 0xc0593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0xfa3c23, 0x70613, 0x30513, 0xc8593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0x2fa3023, 0x70613, 0x38513, 0xd0593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0x2fa3423, 0x70613, 0x40513, 0xd8593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0x2fa3823, 0x70613, 0x48513, 0xe0593, 0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733, 0x2fa3c23, 0x70613], data := []}

theorem add8_decode : add8Image.code.map decodeInstruction =
    add8Block.map (fun op => some (.base op)) := by rfl

 theorem add8_pointers (s : State) :
    (runBlock add8Block s).getReg .x1=s.getReg .x1 ∧
    (runBlock add8Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock add8Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock add8Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock add8Block s).getReg .x21=s.getReg .x21 := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩

 theorem add8_memory (s : State) :
    (runBlock add8Block s).mem =
      (s.writeWords (s.getReg .x20)
        (addWords (s.readWords (s.getReg .x18) 8)
          (s.readWords (s.getReg .x19) 8) (s.getReg .x12)).1).mem := by
  simp [runBlock, add8Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    addWords, adcCarry, carry]

 theorem add8_carry (s : State) :
    (runBlock add8Block s).getReg .x12 =
      (addWords (s.readWords (s.getReg .x18) 8)
        (s.readWords (s.getReg .x19) 8) (s.getReg .x12)).2 := by
  simp [runBlock, add8Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    addWords, adcCarry, carry]

#print axioms add8_memory
#print axioms add8_carry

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

theorem add4_at (image : Image) (start : Nat) (bounded : start+44<2^40)
    (codeAt : ∀ i<44, image.code[start+i]?=add4Image.code[i]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAAllowed : ∀ i<4, MemoryCopy.allows regions image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (loadBAllowed : ∀ i<4, MemoryCopy.allows regions image (s.getReg .x19+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i<4, MemoryCopy.allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAAligned : ∀ i<4, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (loadBAligned : ∀ i<4, accessValid (s.getReg .x19+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i<4, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute image (44+fuel) s regions =
      (execute image fuel (runBlock add4Block s) regions).charge 44 := by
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
  let s11 := execInstrBr s10 (.ADD .x13 .x10 .x11)
  have pc11 : s11.pc=BitVec.ofNat 64 (4096+4*(start+11)) := by
    change s10.pc+4=_
    rw [pc10]
    have he : 4096+4*(start+10)+4=4096+4*(start+11) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f10 : fetch image s10=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s10 (start+10) _ (by omega) pc10
      (by rw [codeAt 10 (by decide)]; rfl)
  let s12 := execInstrBr s11 (.SLTU .x14 .x13 .x10)
  have pc12 : s12.pc=BitVec.ofNat 64 (4096+4*(start+12)) := by
    change s11.pc+4=_
    rw [pc11]
    have he : 4096+4*(start+11)+4=4096+4*(start+12) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f11 : fetch image s11=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s11 (start+11) _ (by omega) pc11
      (by rw [codeAt 11 (by decide)]; rfl)
  let s13 := execInstrBr s12 (.ADD .x15 .x13 .x12)
  have pc13 : s13.pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
    change s12.pc+4=_
    rw [pc12]
    have he : 4096+4*(start+12)+4=4096+4*(start+13) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f12 : fetch image s12=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s12 (start+12) _ (by omega) pc12
      (by rw [codeAt 12 (by decide)]; rfl)
  let s14 := execInstrBr s13 (.SLTU .x16 .x15 .x13)
  have pc14 : s14.pc=BitVec.ofNat 64 (4096+4*(start+14)) := by
    change s13.pc+4=_
    rw [pc13]
    have he : 4096+4*(start+13)+4=4096+4*(start+14) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f13 : fetch image s13=some (.base (.SLTU .x16 .x15 .x13)) :=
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
  let s20 := execInstrBr s19 (.ADD .x13 .x10 .x11)
  have pc20 : s20.pc=BitVec.ofNat 64 (4096+4*(start+20)) := by
    change s19.pc+4=_
    rw [pc19]
    have he : 4096+4*(start+19)+4=4096+4*(start+20) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f19 : fetch image s19=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s19 (start+19) _ (by omega) pc19
      (by rw [codeAt 19 (by decide)]; rfl)
  let s21 := execInstrBr s20 (.SLTU .x14 .x13 .x10)
  have pc21 : s21.pc=BitVec.ofNat 64 (4096+4*(start+21)) := by
    change s20.pc+4=_
    rw [pc20]
    have he : 4096+4*(start+20)+4=4096+4*(start+21) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f20 : fetch image s20=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s20 (start+20) _ (by omega) pc20
      (by rw [codeAt 20 (by decide)]; rfl)
  let s22 := execInstrBr s21 (.ADD .x15 .x13 .x12)
  have pc22 : s22.pc=BitVec.ofNat 64 (4096+4*(start+22)) := by
    change s21.pc+4=_
    rw [pc21]
    have he : 4096+4*(start+21)+4=4096+4*(start+22) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f21 : fetch image s21=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s21 (start+21) _ (by omega) pc21
      (by rw [codeAt 21 (by decide)]; rfl)
  let s23 := execInstrBr s22 (.SLTU .x16 .x15 .x13)
  have pc23 : s23.pc=BitVec.ofNat 64 (4096+4*(start+23)) := by
    change s22.pc+4=_
    rw [pc22]
    have he : 4096+4*(start+22)+4=4096+4*(start+23) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f22 : fetch image s22=some (.base (.SLTU .x16 .x15 .x13)) :=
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
  let s29 := execInstrBr s28 (.ADD .x13 .x10 .x11)
  have pc29 : s29.pc=BitVec.ofNat 64 (4096+4*(start+29)) := by
    change s28.pc+4=_
    rw [pc28]
    have he : 4096+4*(start+28)+4=4096+4*(start+29) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f28 : fetch image s28=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s28 (start+28) _ (by omega) pc28
      (by rw [codeAt 28 (by decide)]; rfl)
  let s30 := execInstrBr s29 (.SLTU .x14 .x13 .x10)
  have pc30 : s30.pc=BitVec.ofNat 64 (4096+4*(start+30)) := by
    change s29.pc+4=_
    rw [pc29]
    have he : 4096+4*(start+29)+4=4096+4*(start+30) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f29 : fetch image s29=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s29 (start+29) _ (by omega) pc29
      (by rw [codeAt 29 (by decide)]; rfl)
  let s31 := execInstrBr s30 (.ADD .x15 .x13 .x12)
  have pc31 : s31.pc=BitVec.ofNat 64 (4096+4*(start+31)) := by
    change s30.pc+4=_
    rw [pc30]
    have he : 4096+4*(start+30)+4=4096+4*(start+31) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f30 : fetch image s30=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s30 (start+30) _ (by omega) pc30
      (by rw [codeAt 30 (by decide)]; rfl)
  let s32 := execInstrBr s31 (.SLTU .x16 .x15 .x13)
  have pc32 : s32.pc=BitVec.ofNat 64 (4096+4*(start+32)) := by
    change s31.pc+4=_
    rw [pc31]
    have he : 4096+4*(start+31)+4=4096+4*(start+32) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f31 : fetch image s31=some (.base (.SLTU .x16 .x15 .x13)) :=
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
  let s38 := execInstrBr s37 (.ADD .x13 .x10 .x11)
  have pc38 : s38.pc=BitVec.ofNat 64 (4096+4*(start+38)) := by
    change s37.pc+4=_
    rw [pc37]
    have he : 4096+4*(start+37)+4=4096+4*(start+38) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f37 : fetch image s37=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s37 (start+37) _ (by omega) pc37
      (by rw [codeAt 37 (by decide)]; rfl)
  let s39 := execInstrBr s38 (.SLTU .x14 .x13 .x10)
  have pc39 : s39.pc=BitVec.ofNat 64 (4096+4*(start+39)) := by
    change s38.pc+4=_
    rw [pc38]
    have he : 4096+4*(start+38)+4=4096+4*(start+39) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f38 : fetch image s38=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s38 (start+38) _ (by omega) pc38
      (by rw [codeAt 38 (by decide)]; rfl)
  let s40 := execInstrBr s39 (.ADD .x15 .x13 .x12)
  have pc40 : s40.pc=BitVec.ofNat 64 (4096+4*(start+40)) := by
    change s39.pc+4=_
    rw [pc39]
    have he : 4096+4*(start+39)+4=4096+4*(start+40) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f39 : fetch image s39=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s39 (start+39) _ (by omega) pc39
      (by rw [codeAt 39 (by decide)]; rfl)
  let s41 := execInstrBr s40 (.SLTU .x16 .x15 .x13)
  have pc41 : s41.pc=BitVec.ofNat 64 (4096+4*(start+41)) := by
    change s40.pc+4=_
    rw [pc40]
    have he : 4096+4*(start+40)+4=4096+4*(start+41) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f40 : fetch image s40=some (.base (.SLTU .x16 .x15 .x13)) :=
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
      rw [show fuel+34=(fuel+33)+1 by omega, register_step image s10 _ regions (.ADD .x13 .x10 .x11) (by rfl) f10, charge_add]
      rfl
    _ = (execute image (fuel+32) s12 regions).charge 12 := by
      rw [show fuel+33=(fuel+32)+1 by omega, register_step image s11 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f11, charge_add]
      rfl
    _ = (execute image (fuel+31) s13 regions).charge 13 := by
      rw [show fuel+32=(fuel+31)+1 by omega, register_step image s12 _ regions (.ADD .x15 .x13 .x12) (by rfl) f12, charge_add]
      rfl
    _ = (execute image (fuel+30) s14 regions).charge 14 := by
      rw [show fuel+31=(fuel+30)+1 by omega, register_step image s13 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f13, charge_add]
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
      rw [show fuel+25=(fuel+24)+1 by omega, register_step image s19 _ regions (.ADD .x13 .x10 .x11) (by rfl) f19, charge_add]
      rfl
    _ = (execute image (fuel+23) s21 regions).charge 21 := by
      rw [show fuel+24=(fuel+23)+1 by omega, register_step image s20 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f20, charge_add]
      rfl
    _ = (execute image (fuel+22) s22 regions).charge 22 := by
      rw [show fuel+23=(fuel+22)+1 by omega, register_step image s21 _ regions (.ADD .x15 .x13 .x12) (by rfl) f21, charge_add]
      rfl
    _ = (execute image (fuel+21) s23 regions).charge 23 := by
      rw [show fuel+22=(fuel+21)+1 by omega, register_step image s22 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f22, charge_add]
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
      rw [show fuel+16=(fuel+15)+1 by omega, register_step image s28 _ regions (.ADD .x13 .x10 .x11) (by rfl) f28, charge_add]
      rfl
    _ = (execute image (fuel+14) s30 regions).charge 30 := by
      rw [show fuel+15=(fuel+14)+1 by omega, register_step image s29 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f29, charge_add]
      rfl
    _ = (execute image (fuel+13) s31 regions).charge 31 := by
      rw [show fuel+14=(fuel+13)+1 by omega, register_step image s30 _ regions (.ADD .x15 .x13 .x12) (by rfl) f30, charge_add]
      rfl
    _ = (execute image (fuel+12) s32 regions).charge 32 := by
      rw [show fuel+13=(fuel+12)+1 by omega, register_step image s31 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f31, charge_add]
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
      rw [show fuel+7=(fuel+6)+1 by omega, register_step image s37 _ regions (.ADD .x13 .x10 .x11) (by rfl) f37, charge_add]
      rfl
    _ = (execute image (fuel+5) s39 regions).charge 39 := by
      rw [show fuel+6=(fuel+5)+1 by omega, register_step image s38 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f38, charge_add]
      rfl
    _ = (execute image (fuel+4) s40 regions).charge 40 := by
      rw [show fuel+5=(fuel+4)+1 by omega, register_step image s39 _ regions (.ADD .x15 .x13 .x12) (by rfl) f39, charge_add]
      rfl
    _ = (execute image (fuel+3) s41 regions).charge 41 := by
      rw [show fuel+4=(fuel+3)+1 by omega, register_step image s40 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f40, charge_add]
      rfl
    _ = (execute image (fuel+2) s42 regions).charge 42 := by
      rw [show fuel+3=(fuel+2)+1 by omega, register_step image s41 _ regions (.ADD .x14 .x14 .x16) (by rfl) f41, charge_add]
      rfl
    _ = (execute image (fuel+1) s43 regions).charge 43 := by
      rw [show fuel+2=(fuel+1)+1 by omega, store_step _ _ _ _ .x20 .x15 24 f42 a42 v42, charge_add]
    _ = (execute image (fuel+0) s44 regions).charge 44 := by
      rw [show fuel+1=(fuel+0)+1 by omega, register_step image s43 _ regions (.ADDI .x12 .x14 0) (by rfl) f43, charge_add]
      rfl
    _ = (execute image fuel (runBlock add4Block s) regions).charge 44 := by rfl

theorem add8_at (image : Image) (start : Nat) (bounded : start+88<2^40)
    (codeAt : ∀ i<88, image.code[start+i]?=add8Image.code[i]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAAllowed : ∀ i<8, MemoryCopy.allows regions image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (loadBAllowed : ∀ i<8, MemoryCopy.allows regions image (s.getReg .x19+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i<8, MemoryCopy.allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAAligned : ∀ i<8, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (loadBAligned : ∀ i<8, accessValid (s.getReg .x19+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i<8, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute image (88+fuel) s regions =
      (execute image fuel (runBlock add8Block s) regions).charge 88 := by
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
  let s5 := execInstrBr s4 (.LD .x6 .x18 32)
  have pc5 : s5.pc=BitVec.ofNat 64 (4096+4*(start+5)) := by
    change s4.pc+4=_
    rw [pc4]
    have he : 4096+4*(start+4)+4=4096+4*(start+5) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f4 : fetch image s4=some (.base (.LD .x6 .x18 32)) :=
    fetch_of_code image s4 (start+4) _ (by omega) pc4
      (by rw [codeAt 4 (by decide)]; rfl)
  have a4 : MemoryCopy.allows regions image (s4.getReg .x18+signExtend12 (32 : BitVec 12)) false=true :=
    loadAAllowed 4 (by decide)
  have v4 : accessValid (s4.getReg .x18+signExtend12 (32 : BitVec 12)) 8=true :=
    loadAAligned 4 (by decide)
  let s6 := execInstrBr s5 (.LD .x7 .x18 40)
  have pc6 : s6.pc=BitVec.ofNat 64 (4096+4*(start+6)) := by
    change s5.pc+4=_
    rw [pc5]
    have he : 4096+4*(start+5)+4=4096+4*(start+6) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f5 : fetch image s5=some (.base (.LD .x7 .x18 40)) :=
    fetch_of_code image s5 (start+5) _ (by omega) pc5
      (by rw [codeAt 5 (by decide)]; rfl)
  have a5 : MemoryCopy.allows regions image (s5.getReg .x18+signExtend12 (40 : BitVec 12)) false=true :=
    loadAAllowed 5 (by decide)
  have v5 : accessValid (s5.getReg .x18+signExtend12 (40 : BitVec 12)) 8=true :=
    loadAAligned 5 (by decide)
  let s7 := execInstrBr s6 (.LD .x8 .x18 48)
  have pc7 : s7.pc=BitVec.ofNat 64 (4096+4*(start+7)) := by
    change s6.pc+4=_
    rw [pc6]
    have he : 4096+4*(start+6)+4=4096+4*(start+7) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f6 : fetch image s6=some (.base (.LD .x8 .x18 48)) :=
    fetch_of_code image s6 (start+6) _ (by omega) pc6
      (by rw [codeAt 6 (by decide)]; rfl)
  have a6 : MemoryCopy.allows regions image (s6.getReg .x18+signExtend12 (48 : BitVec 12)) false=true :=
    loadAAllowed 6 (by decide)
  have v6 : accessValid (s6.getReg .x18+signExtend12 (48 : BitVec 12)) 8=true :=
    loadAAligned 6 (by decide)
  let s8 := execInstrBr s7 (.LD .x9 .x18 56)
  have pc8 : s8.pc=BitVec.ofNat 64 (4096+4*(start+8)) := by
    change s7.pc+4=_
    rw [pc7]
    have he : 4096+4*(start+7)+4=4096+4*(start+8) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f7 : fetch image s7=some (.base (.LD .x9 .x18 56)) :=
    fetch_of_code image s7 (start+7) _ (by omega) pc7
      (by rw [codeAt 7 (by decide)]; rfl)
  have a7 : MemoryCopy.allows regions image (s7.getReg .x18+signExtend12 (56 : BitVec 12)) false=true :=
    loadAAllowed 7 (by decide)
  have v7 : accessValid (s7.getReg .x18+signExtend12 (56 : BitVec 12)) 8=true :=
    loadAAligned 7 (by decide)
  let s9 := execInstrBr s8 (.LD .x17 .x19 0)
  have pc9 : s9.pc=BitVec.ofNat 64 (4096+4*(start+9)) := by
    change s8.pc+4=_
    rw [pc8]
    have he : 4096+4*(start+8)+4=4096+4*(start+9) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f8 : fetch image s8=some (.base (.LD .x17 .x19 0)) :=
    fetch_of_code image s8 (start+8) _ (by omega) pc8
      (by rw [codeAt 8 (by decide)]; rfl)
  have a8 : MemoryCopy.allows regions image (s8.getReg .x19+signExtend12 (0 : BitVec 12)) false=true :=
    loadBAllowed 0 (by decide)
  have v8 : accessValid (s8.getReg .x19+signExtend12 (0 : BitVec 12)) 8=true :=
    loadBAligned 0 (by decide)
  let s10 := execInstrBr s9 (.LD .x22 .x19 8)
  have pc10 : s10.pc=BitVec.ofNat 64 (4096+4*(start+10)) := by
    change s9.pc+4=_
    rw [pc9]
    have he : 4096+4*(start+9)+4=4096+4*(start+10) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f9 : fetch image s9=some (.base (.LD .x22 .x19 8)) :=
    fetch_of_code image s9 (start+9) _ (by omega) pc9
      (by rw [codeAt 9 (by decide)]; rfl)
  have a9 : MemoryCopy.allows regions image (s9.getReg .x19+signExtend12 (8 : BitVec 12)) false=true :=
    loadBAllowed 1 (by decide)
  have v9 : accessValid (s9.getReg .x19+signExtend12 (8 : BitVec 12)) 8=true :=
    loadBAligned 1 (by decide)
  let s11 := execInstrBr s10 (.LD .x23 .x19 16)
  have pc11 : s11.pc=BitVec.ofNat 64 (4096+4*(start+11)) := by
    change s10.pc+4=_
    rw [pc10]
    have he : 4096+4*(start+10)+4=4096+4*(start+11) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f10 : fetch image s10=some (.base (.LD .x23 .x19 16)) :=
    fetch_of_code image s10 (start+10) _ (by omega) pc10
      (by rw [codeAt 10 (by decide)]; rfl)
  have a10 : MemoryCopy.allows regions image (s10.getReg .x19+signExtend12 (16 : BitVec 12)) false=true :=
    loadBAllowed 2 (by decide)
  have v10 : accessValid (s10.getReg .x19+signExtend12 (16 : BitVec 12)) 8=true :=
    loadBAligned 2 (by decide)
  let s12 := execInstrBr s11 (.LD .x24 .x19 24)
  have pc12 : s12.pc=BitVec.ofNat 64 (4096+4*(start+12)) := by
    change s11.pc+4=_
    rw [pc11]
    have he : 4096+4*(start+11)+4=4096+4*(start+12) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f11 : fetch image s11=some (.base (.LD .x24 .x19 24)) :=
    fetch_of_code image s11 (start+11) _ (by omega) pc11
      (by rw [codeAt 11 (by decide)]; rfl)
  have a11 : MemoryCopy.allows regions image (s11.getReg .x19+signExtend12 (24 : BitVec 12)) false=true :=
    loadBAllowed 3 (by decide)
  have v11 : accessValid (s11.getReg .x19+signExtend12 (24 : BitVec 12)) 8=true :=
    loadBAligned 3 (by decide)
  let s13 := execInstrBr s12 (.LD .x25 .x19 32)
  have pc13 : s13.pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
    change s12.pc+4=_
    rw [pc12]
    have he : 4096+4*(start+12)+4=4096+4*(start+13) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f12 : fetch image s12=some (.base (.LD .x25 .x19 32)) :=
    fetch_of_code image s12 (start+12) _ (by omega) pc12
      (by rw [codeAt 12 (by decide)]; rfl)
  have a12 : MemoryCopy.allows regions image (s12.getReg .x19+signExtend12 (32 : BitVec 12)) false=true :=
    loadBAllowed 4 (by decide)
  have v12 : accessValid (s12.getReg .x19+signExtend12 (32 : BitVec 12)) 8=true :=
    loadBAligned 4 (by decide)
  let s14 := execInstrBr s13 (.LD .x26 .x19 40)
  have pc14 : s14.pc=BitVec.ofNat 64 (4096+4*(start+14)) := by
    change s13.pc+4=_
    rw [pc13]
    have he : 4096+4*(start+13)+4=4096+4*(start+14) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f13 : fetch image s13=some (.base (.LD .x26 .x19 40)) :=
    fetch_of_code image s13 (start+13) _ (by omega) pc13
      (by rw [codeAt 13 (by decide)]; rfl)
  have a13 : MemoryCopy.allows regions image (s13.getReg .x19+signExtend12 (40 : BitVec 12)) false=true :=
    loadBAllowed 5 (by decide)
  have v13 : accessValid (s13.getReg .x19+signExtend12 (40 : BitVec 12)) 8=true :=
    loadBAligned 5 (by decide)
  let s15 := execInstrBr s14 (.LD .x27 .x19 48)
  have pc15 : s15.pc=BitVec.ofNat 64 (4096+4*(start+15)) := by
    change s14.pc+4=_
    rw [pc14]
    have he : 4096+4*(start+14)+4=4096+4*(start+15) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f14 : fetch image s14=some (.base (.LD .x27 .x19 48)) :=
    fetch_of_code image s14 (start+14) _ (by omega) pc14
      (by rw [codeAt 14 (by decide)]; rfl)
  have a14 : MemoryCopy.allows regions image (s14.getReg .x19+signExtend12 (48 : BitVec 12)) false=true :=
    loadBAllowed 6 (by decide)
  have v14 : accessValid (s14.getReg .x19+signExtend12 (48 : BitVec 12)) 8=true :=
    loadBAligned 6 (by decide)
  let s16 := execInstrBr s15 (.LD .x28 .x19 56)
  have pc16 : s16.pc=BitVec.ofNat 64 (4096+4*(start+16)) := by
    change s15.pc+4=_
    rw [pc15]
    have he : 4096+4*(start+15)+4=4096+4*(start+16) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f15 : fetch image s15=some (.base (.LD .x28 .x19 56)) :=
    fetch_of_code image s15 (start+15) _ (by omega) pc15
      (by rw [codeAt 15 (by decide)]; rfl)
  have a15 : MemoryCopy.allows regions image (s15.getReg .x19+signExtend12 (56 : BitVec 12)) false=true :=
    loadBAllowed 7 (by decide)
  have v15 : accessValid (s15.getReg .x19+signExtend12 (56 : BitVec 12)) 8=true :=
    loadBAligned 7 (by decide)
  let s17 := execInstrBr s16 (.ADDI .x10 .x2 0)
  have pc17 : s17.pc=BitVec.ofNat 64 (4096+4*(start+17)) := by
    change s16.pc+4=_
    rw [pc16]
    have he : 4096+4*(start+16)+4=4096+4*(start+17) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f16 : fetch image s16=some (.base (.ADDI .x10 .x2 0)) :=
    fetch_of_code image s16 (start+16) _ (by omega) pc16
      (by rw [codeAt 16 (by decide)]; rfl)
  let s18 := execInstrBr s17 (.ADDI .x11 .x17 0)
  have pc18 : s18.pc=BitVec.ofNat 64 (4096+4*(start+18)) := by
    change s17.pc+4=_
    rw [pc17]
    have he : 4096+4*(start+17)+4=4096+4*(start+18) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f17 : fetch image s17=some (.base (.ADDI .x11 .x17 0)) :=
    fetch_of_code image s17 (start+17) _ (by omega) pc17
      (by rw [codeAt 17 (by decide)]; rfl)
  let s19 := execInstrBr s18 (.ADD .x13 .x10 .x11)
  have pc19 : s19.pc=BitVec.ofNat 64 (4096+4*(start+19)) := by
    change s18.pc+4=_
    rw [pc18]
    have he : 4096+4*(start+18)+4=4096+4*(start+19) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f18 : fetch image s18=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s18 (start+18) _ (by omega) pc18
      (by rw [codeAt 18 (by decide)]; rfl)
  let s20 := execInstrBr s19 (.SLTU .x14 .x13 .x10)
  have pc20 : s20.pc=BitVec.ofNat 64 (4096+4*(start+20)) := by
    change s19.pc+4=_
    rw [pc19]
    have he : 4096+4*(start+19)+4=4096+4*(start+20) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f19 : fetch image s19=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s19 (start+19) _ (by omega) pc19
      (by rw [codeAt 19 (by decide)]; rfl)
  let s21 := execInstrBr s20 (.ADD .x15 .x13 .x12)
  have pc21 : s21.pc=BitVec.ofNat 64 (4096+4*(start+21)) := by
    change s20.pc+4=_
    rw [pc20]
    have he : 4096+4*(start+20)+4=4096+4*(start+21) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f20 : fetch image s20=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s20 (start+20) _ (by omega) pc20
      (by rw [codeAt 20 (by decide)]; rfl)
  let s22 := execInstrBr s21 (.SLTU .x16 .x15 .x13)
  have pc22 : s22.pc=BitVec.ofNat 64 (4096+4*(start+22)) := by
    change s21.pc+4=_
    rw [pc21]
    have he : 4096+4*(start+21)+4=4096+4*(start+22) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f21 : fetch image s21=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s21 (start+21) _ (by omega) pc21
      (by rw [codeAt 21 (by decide)]; rfl)
  let s23 := execInstrBr s22 (.ADD .x14 .x14 .x16)
  have pc23 : s23.pc=BitVec.ofNat 64 (4096+4*(start+23)) := by
    change s22.pc+4=_
    rw [pc22]
    have he : 4096+4*(start+22)+4=4096+4*(start+23) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f22 : fetch image s22=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s22 (start+22) _ (by omega) pc22
      (by rw [codeAt 22 (by decide)]; rfl)
  let s24 := execInstrBr s23 (.SD .x20 .x15 0)
  have pc24 : s24.pc=BitVec.ofNat 64 (4096+4*(start+24)) := by
    change s23.pc+4=_
    rw [pc23]
    have he : 4096+4*(start+23)+4=4096+4*(start+24) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f23 : fetch image s23=some (.base (.SD .x20 .x15 0)) :=
    fetch_of_code image s23 (start+23) _ (by omega) pc23
      (by rw [codeAt 23 (by decide)]; rfl)
  have a23 : MemoryCopy.allows regions image (s23.getReg .x20+signExtend12 (0 : BitVec 12)) true=true :=
    storeAllowed 0 (by decide)
  have v23 : accessValid (s23.getReg .x20+signExtend12 (0 : BitVec 12)) 8=true :=
    storeAligned 0 (by decide)
  let s25 := execInstrBr s24 (.ADDI .x12 .x14 0)
  have pc25 : s25.pc=BitVec.ofNat 64 (4096+4*(start+25)) := by
    change s24.pc+4=_
    rw [pc24]
    have he : 4096+4*(start+24)+4=4096+4*(start+25) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f24 : fetch image s24=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s24 (start+24) _ (by omega) pc24
      (by rw [codeAt 24 (by decide)]; rfl)
  let s26 := execInstrBr s25 (.ADDI .x10 .x3 0)
  have pc26 : s26.pc=BitVec.ofNat 64 (4096+4*(start+26)) := by
    change s25.pc+4=_
    rw [pc25]
    have he : 4096+4*(start+25)+4=4096+4*(start+26) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f25 : fetch image s25=some (.base (.ADDI .x10 .x3 0)) :=
    fetch_of_code image s25 (start+25) _ (by omega) pc25
      (by rw [codeAt 25 (by decide)]; rfl)
  let s27 := execInstrBr s26 (.ADDI .x11 .x22 0)
  have pc27 : s27.pc=BitVec.ofNat 64 (4096+4*(start+27)) := by
    change s26.pc+4=_
    rw [pc26]
    have he : 4096+4*(start+26)+4=4096+4*(start+27) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f26 : fetch image s26=some (.base (.ADDI .x11 .x22 0)) :=
    fetch_of_code image s26 (start+26) _ (by omega) pc26
      (by rw [codeAt 26 (by decide)]; rfl)
  let s28 := execInstrBr s27 (.ADD .x13 .x10 .x11)
  have pc28 : s28.pc=BitVec.ofNat 64 (4096+4*(start+28)) := by
    change s27.pc+4=_
    rw [pc27]
    have he : 4096+4*(start+27)+4=4096+4*(start+28) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f27 : fetch image s27=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s27 (start+27) _ (by omega) pc27
      (by rw [codeAt 27 (by decide)]; rfl)
  let s29 := execInstrBr s28 (.SLTU .x14 .x13 .x10)
  have pc29 : s29.pc=BitVec.ofNat 64 (4096+4*(start+29)) := by
    change s28.pc+4=_
    rw [pc28]
    have he : 4096+4*(start+28)+4=4096+4*(start+29) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f28 : fetch image s28=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s28 (start+28) _ (by omega) pc28
      (by rw [codeAt 28 (by decide)]; rfl)
  let s30 := execInstrBr s29 (.ADD .x15 .x13 .x12)
  have pc30 : s30.pc=BitVec.ofNat 64 (4096+4*(start+30)) := by
    change s29.pc+4=_
    rw [pc29]
    have he : 4096+4*(start+29)+4=4096+4*(start+30) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f29 : fetch image s29=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s29 (start+29) _ (by omega) pc29
      (by rw [codeAt 29 (by decide)]; rfl)
  let s31 := execInstrBr s30 (.SLTU .x16 .x15 .x13)
  have pc31 : s31.pc=BitVec.ofNat 64 (4096+4*(start+31)) := by
    change s30.pc+4=_
    rw [pc30]
    have he : 4096+4*(start+30)+4=4096+4*(start+31) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f30 : fetch image s30=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s30 (start+30) _ (by omega) pc30
      (by rw [codeAt 30 (by decide)]; rfl)
  let s32 := execInstrBr s31 (.ADD .x14 .x14 .x16)
  have pc32 : s32.pc=BitVec.ofNat 64 (4096+4*(start+32)) := by
    change s31.pc+4=_
    rw [pc31]
    have he : 4096+4*(start+31)+4=4096+4*(start+32) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f31 : fetch image s31=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s31 (start+31) _ (by omega) pc31
      (by rw [codeAt 31 (by decide)]; rfl)
  let s33 := execInstrBr s32 (.SD .x20 .x15 8)
  have pc33 : s33.pc=BitVec.ofNat 64 (4096+4*(start+33)) := by
    change s32.pc+4=_
    rw [pc32]
    have he : 4096+4*(start+32)+4=4096+4*(start+33) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f32 : fetch image s32=some (.base (.SD .x20 .x15 8)) :=
    fetch_of_code image s32 (start+32) _ (by omega) pc32
      (by rw [codeAt 32 (by decide)]; rfl)
  have a32 : MemoryCopy.allows regions image (s32.getReg .x20+signExtend12 (8 : BitVec 12)) true=true :=
    storeAllowed 1 (by decide)
  have v32 : accessValid (s32.getReg .x20+signExtend12 (8 : BitVec 12)) 8=true :=
    storeAligned 1 (by decide)
  let s34 := execInstrBr s33 (.ADDI .x12 .x14 0)
  have pc34 : s34.pc=BitVec.ofNat 64 (4096+4*(start+34)) := by
    change s33.pc+4=_
    rw [pc33]
    have he : 4096+4*(start+33)+4=4096+4*(start+34) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f33 : fetch image s33=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s33 (start+33) _ (by omega) pc33
      (by rw [codeAt 33 (by decide)]; rfl)
  let s35 := execInstrBr s34 (.ADDI .x10 .x4 0)
  have pc35 : s35.pc=BitVec.ofNat 64 (4096+4*(start+35)) := by
    change s34.pc+4=_
    rw [pc34]
    have he : 4096+4*(start+34)+4=4096+4*(start+35) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f34 : fetch image s34=some (.base (.ADDI .x10 .x4 0)) :=
    fetch_of_code image s34 (start+34) _ (by omega) pc34
      (by rw [codeAt 34 (by decide)]; rfl)
  let s36 := execInstrBr s35 (.ADDI .x11 .x23 0)
  have pc36 : s36.pc=BitVec.ofNat 64 (4096+4*(start+36)) := by
    change s35.pc+4=_
    rw [pc35]
    have he : 4096+4*(start+35)+4=4096+4*(start+36) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f35 : fetch image s35=some (.base (.ADDI .x11 .x23 0)) :=
    fetch_of_code image s35 (start+35) _ (by omega) pc35
      (by rw [codeAt 35 (by decide)]; rfl)
  let s37 := execInstrBr s36 (.ADD .x13 .x10 .x11)
  have pc37 : s37.pc=BitVec.ofNat 64 (4096+4*(start+37)) := by
    change s36.pc+4=_
    rw [pc36]
    have he : 4096+4*(start+36)+4=4096+4*(start+37) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f36 : fetch image s36=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s36 (start+36) _ (by omega) pc36
      (by rw [codeAt 36 (by decide)]; rfl)
  let s38 := execInstrBr s37 (.SLTU .x14 .x13 .x10)
  have pc38 : s38.pc=BitVec.ofNat 64 (4096+4*(start+38)) := by
    change s37.pc+4=_
    rw [pc37]
    have he : 4096+4*(start+37)+4=4096+4*(start+38) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f37 : fetch image s37=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s37 (start+37) _ (by omega) pc37
      (by rw [codeAt 37 (by decide)]; rfl)
  let s39 := execInstrBr s38 (.ADD .x15 .x13 .x12)
  have pc39 : s39.pc=BitVec.ofNat 64 (4096+4*(start+39)) := by
    change s38.pc+4=_
    rw [pc38]
    have he : 4096+4*(start+38)+4=4096+4*(start+39) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f38 : fetch image s38=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s38 (start+38) _ (by omega) pc38
      (by rw [codeAt 38 (by decide)]; rfl)
  let s40 := execInstrBr s39 (.SLTU .x16 .x15 .x13)
  have pc40 : s40.pc=BitVec.ofNat 64 (4096+4*(start+40)) := by
    change s39.pc+4=_
    rw [pc39]
    have he : 4096+4*(start+39)+4=4096+4*(start+40) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f39 : fetch image s39=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s39 (start+39) _ (by omega) pc39
      (by rw [codeAt 39 (by decide)]; rfl)
  let s41 := execInstrBr s40 (.ADD .x14 .x14 .x16)
  have pc41 : s41.pc=BitVec.ofNat 64 (4096+4*(start+41)) := by
    change s40.pc+4=_
    rw [pc40]
    have he : 4096+4*(start+40)+4=4096+4*(start+41) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f40 : fetch image s40=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s40 (start+40) _ (by omega) pc40
      (by rw [codeAt 40 (by decide)]; rfl)
  let s42 := execInstrBr s41 (.SD .x20 .x15 16)
  have pc42 : s42.pc=BitVec.ofNat 64 (4096+4*(start+42)) := by
    change s41.pc+4=_
    rw [pc41]
    have he : 4096+4*(start+41)+4=4096+4*(start+42) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f41 : fetch image s41=some (.base (.SD .x20 .x15 16)) :=
    fetch_of_code image s41 (start+41) _ (by omega) pc41
      (by rw [codeAt 41 (by decide)]; rfl)
  have a41 : MemoryCopy.allows regions image (s41.getReg .x20+signExtend12 (16 : BitVec 12)) true=true :=
    storeAllowed 2 (by decide)
  have v41 : accessValid (s41.getReg .x20+signExtend12 (16 : BitVec 12)) 8=true :=
    storeAligned 2 (by decide)
  let s43 := execInstrBr s42 (.ADDI .x12 .x14 0)
  have pc43 : s43.pc=BitVec.ofNat 64 (4096+4*(start+43)) := by
    change s42.pc+4=_
    rw [pc42]
    have he : 4096+4*(start+42)+4=4096+4*(start+43) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f42 : fetch image s42=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s42 (start+42) _ (by omega) pc42
      (by rw [codeAt 42 (by decide)]; rfl)
  let s44 := execInstrBr s43 (.ADDI .x10 .x5 0)
  have pc44 : s44.pc=BitVec.ofNat 64 (4096+4*(start+44)) := by
    change s43.pc+4=_
    rw [pc43]
    have he : 4096+4*(start+43)+4=4096+4*(start+44) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f43 : fetch image s43=some (.base (.ADDI .x10 .x5 0)) :=
    fetch_of_code image s43 (start+43) _ (by omega) pc43
      (by rw [codeAt 43 (by decide)]; rfl)
  let s45 := execInstrBr s44 (.ADDI .x11 .x24 0)
  have pc45 : s45.pc=BitVec.ofNat 64 (4096+4*(start+45)) := by
    change s44.pc+4=_
    rw [pc44]
    have he : 4096+4*(start+44)+4=4096+4*(start+45) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f44 : fetch image s44=some (.base (.ADDI .x11 .x24 0)) :=
    fetch_of_code image s44 (start+44) _ (by omega) pc44
      (by rw [codeAt 44 (by decide)]; rfl)
  let s46 := execInstrBr s45 (.ADD .x13 .x10 .x11)
  have pc46 : s46.pc=BitVec.ofNat 64 (4096+4*(start+46)) := by
    change s45.pc+4=_
    rw [pc45]
    have he : 4096+4*(start+45)+4=4096+4*(start+46) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f45 : fetch image s45=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s45 (start+45) _ (by omega) pc45
      (by rw [codeAt 45 (by decide)]; rfl)
  let s47 := execInstrBr s46 (.SLTU .x14 .x13 .x10)
  have pc47 : s47.pc=BitVec.ofNat 64 (4096+4*(start+47)) := by
    change s46.pc+4=_
    rw [pc46]
    have he : 4096+4*(start+46)+4=4096+4*(start+47) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f46 : fetch image s46=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s46 (start+46) _ (by omega) pc46
      (by rw [codeAt 46 (by decide)]; rfl)
  let s48 := execInstrBr s47 (.ADD .x15 .x13 .x12)
  have pc48 : s48.pc=BitVec.ofNat 64 (4096+4*(start+48)) := by
    change s47.pc+4=_
    rw [pc47]
    have he : 4096+4*(start+47)+4=4096+4*(start+48) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f47 : fetch image s47=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s47 (start+47) _ (by omega) pc47
      (by rw [codeAt 47 (by decide)]; rfl)
  let s49 := execInstrBr s48 (.SLTU .x16 .x15 .x13)
  have pc49 : s49.pc=BitVec.ofNat 64 (4096+4*(start+49)) := by
    change s48.pc+4=_
    rw [pc48]
    have he : 4096+4*(start+48)+4=4096+4*(start+49) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f48 : fetch image s48=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s48 (start+48) _ (by omega) pc48
      (by rw [codeAt 48 (by decide)]; rfl)
  let s50 := execInstrBr s49 (.ADD .x14 .x14 .x16)
  have pc50 : s50.pc=BitVec.ofNat 64 (4096+4*(start+50)) := by
    change s49.pc+4=_
    rw [pc49]
    have he : 4096+4*(start+49)+4=4096+4*(start+50) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f49 : fetch image s49=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s49 (start+49) _ (by omega) pc49
      (by rw [codeAt 49 (by decide)]; rfl)
  let s51 := execInstrBr s50 (.SD .x20 .x15 24)
  have pc51 : s51.pc=BitVec.ofNat 64 (4096+4*(start+51)) := by
    change s50.pc+4=_
    rw [pc50]
    have he : 4096+4*(start+50)+4=4096+4*(start+51) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f50 : fetch image s50=some (.base (.SD .x20 .x15 24)) :=
    fetch_of_code image s50 (start+50) _ (by omega) pc50
      (by rw [codeAt 50 (by decide)]; rfl)
  have a50 : MemoryCopy.allows regions image (s50.getReg .x20+signExtend12 (24 : BitVec 12)) true=true :=
    storeAllowed 3 (by decide)
  have v50 : accessValid (s50.getReg .x20+signExtend12 (24 : BitVec 12)) 8=true :=
    storeAligned 3 (by decide)
  let s52 := execInstrBr s51 (.ADDI .x12 .x14 0)
  have pc52 : s52.pc=BitVec.ofNat 64 (4096+4*(start+52)) := by
    change s51.pc+4=_
    rw [pc51]
    have he : 4096+4*(start+51)+4=4096+4*(start+52) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f51 : fetch image s51=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s51 (start+51) _ (by omega) pc51
      (by rw [codeAt 51 (by decide)]; rfl)
  let s53 := execInstrBr s52 (.ADDI .x10 .x6 0)
  have pc53 : s53.pc=BitVec.ofNat 64 (4096+4*(start+53)) := by
    change s52.pc+4=_
    rw [pc52]
    have he : 4096+4*(start+52)+4=4096+4*(start+53) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f52 : fetch image s52=some (.base (.ADDI .x10 .x6 0)) :=
    fetch_of_code image s52 (start+52) _ (by omega) pc52
      (by rw [codeAt 52 (by decide)]; rfl)
  let s54 := execInstrBr s53 (.ADDI .x11 .x25 0)
  have pc54 : s54.pc=BitVec.ofNat 64 (4096+4*(start+54)) := by
    change s53.pc+4=_
    rw [pc53]
    have he : 4096+4*(start+53)+4=4096+4*(start+54) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f53 : fetch image s53=some (.base (.ADDI .x11 .x25 0)) :=
    fetch_of_code image s53 (start+53) _ (by omega) pc53
      (by rw [codeAt 53 (by decide)]; rfl)
  let s55 := execInstrBr s54 (.ADD .x13 .x10 .x11)
  have pc55 : s55.pc=BitVec.ofNat 64 (4096+4*(start+55)) := by
    change s54.pc+4=_
    rw [pc54]
    have he : 4096+4*(start+54)+4=4096+4*(start+55) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f54 : fetch image s54=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s54 (start+54) _ (by omega) pc54
      (by rw [codeAt 54 (by decide)]; rfl)
  let s56 := execInstrBr s55 (.SLTU .x14 .x13 .x10)
  have pc56 : s56.pc=BitVec.ofNat 64 (4096+4*(start+56)) := by
    change s55.pc+4=_
    rw [pc55]
    have he : 4096+4*(start+55)+4=4096+4*(start+56) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f55 : fetch image s55=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s55 (start+55) _ (by omega) pc55
      (by rw [codeAt 55 (by decide)]; rfl)
  let s57 := execInstrBr s56 (.ADD .x15 .x13 .x12)
  have pc57 : s57.pc=BitVec.ofNat 64 (4096+4*(start+57)) := by
    change s56.pc+4=_
    rw [pc56]
    have he : 4096+4*(start+56)+4=4096+4*(start+57) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f56 : fetch image s56=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s56 (start+56) _ (by omega) pc56
      (by rw [codeAt 56 (by decide)]; rfl)
  let s58 := execInstrBr s57 (.SLTU .x16 .x15 .x13)
  have pc58 : s58.pc=BitVec.ofNat 64 (4096+4*(start+58)) := by
    change s57.pc+4=_
    rw [pc57]
    have he : 4096+4*(start+57)+4=4096+4*(start+58) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f57 : fetch image s57=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s57 (start+57) _ (by omega) pc57
      (by rw [codeAt 57 (by decide)]; rfl)
  let s59 := execInstrBr s58 (.ADD .x14 .x14 .x16)
  have pc59 : s59.pc=BitVec.ofNat 64 (4096+4*(start+59)) := by
    change s58.pc+4=_
    rw [pc58]
    have he : 4096+4*(start+58)+4=4096+4*(start+59) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f58 : fetch image s58=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s58 (start+58) _ (by omega) pc58
      (by rw [codeAt 58 (by decide)]; rfl)
  let s60 := execInstrBr s59 (.SD .x20 .x15 32)
  have pc60 : s60.pc=BitVec.ofNat 64 (4096+4*(start+60)) := by
    change s59.pc+4=_
    rw [pc59]
    have he : 4096+4*(start+59)+4=4096+4*(start+60) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f59 : fetch image s59=some (.base (.SD .x20 .x15 32)) :=
    fetch_of_code image s59 (start+59) _ (by omega) pc59
      (by rw [codeAt 59 (by decide)]; rfl)
  have a59 : MemoryCopy.allows regions image (s59.getReg .x20+signExtend12 (32 : BitVec 12)) true=true :=
    storeAllowed 4 (by decide)
  have v59 : accessValid (s59.getReg .x20+signExtend12 (32 : BitVec 12)) 8=true :=
    storeAligned 4 (by decide)
  let s61 := execInstrBr s60 (.ADDI .x12 .x14 0)
  have pc61 : s61.pc=BitVec.ofNat 64 (4096+4*(start+61)) := by
    change s60.pc+4=_
    rw [pc60]
    have he : 4096+4*(start+60)+4=4096+4*(start+61) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f60 : fetch image s60=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s60 (start+60) _ (by omega) pc60
      (by rw [codeAt 60 (by decide)]; rfl)
  let s62 := execInstrBr s61 (.ADDI .x10 .x7 0)
  have pc62 : s62.pc=BitVec.ofNat 64 (4096+4*(start+62)) := by
    change s61.pc+4=_
    rw [pc61]
    have he : 4096+4*(start+61)+4=4096+4*(start+62) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f61 : fetch image s61=some (.base (.ADDI .x10 .x7 0)) :=
    fetch_of_code image s61 (start+61) _ (by omega) pc61
      (by rw [codeAt 61 (by decide)]; rfl)
  let s63 := execInstrBr s62 (.ADDI .x11 .x26 0)
  have pc63 : s63.pc=BitVec.ofNat 64 (4096+4*(start+63)) := by
    change s62.pc+4=_
    rw [pc62]
    have he : 4096+4*(start+62)+4=4096+4*(start+63) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f62 : fetch image s62=some (.base (.ADDI .x11 .x26 0)) :=
    fetch_of_code image s62 (start+62) _ (by omega) pc62
      (by rw [codeAt 62 (by decide)]; rfl)
  let s64 := execInstrBr s63 (.ADD .x13 .x10 .x11)
  have pc64 : s64.pc=BitVec.ofNat 64 (4096+4*(start+64)) := by
    change s63.pc+4=_
    rw [pc63]
    have he : 4096+4*(start+63)+4=4096+4*(start+64) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f63 : fetch image s63=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s63 (start+63) _ (by omega) pc63
      (by rw [codeAt 63 (by decide)]; rfl)
  let s65 := execInstrBr s64 (.SLTU .x14 .x13 .x10)
  have pc65 : s65.pc=BitVec.ofNat 64 (4096+4*(start+65)) := by
    change s64.pc+4=_
    rw [pc64]
    have he : 4096+4*(start+64)+4=4096+4*(start+65) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f64 : fetch image s64=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s64 (start+64) _ (by omega) pc64
      (by rw [codeAt 64 (by decide)]; rfl)
  let s66 := execInstrBr s65 (.ADD .x15 .x13 .x12)
  have pc66 : s66.pc=BitVec.ofNat 64 (4096+4*(start+66)) := by
    change s65.pc+4=_
    rw [pc65]
    have he : 4096+4*(start+65)+4=4096+4*(start+66) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f65 : fetch image s65=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s65 (start+65) _ (by omega) pc65
      (by rw [codeAt 65 (by decide)]; rfl)
  let s67 := execInstrBr s66 (.SLTU .x16 .x15 .x13)
  have pc67 : s67.pc=BitVec.ofNat 64 (4096+4*(start+67)) := by
    change s66.pc+4=_
    rw [pc66]
    have he : 4096+4*(start+66)+4=4096+4*(start+67) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f66 : fetch image s66=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s66 (start+66) _ (by omega) pc66
      (by rw [codeAt 66 (by decide)]; rfl)
  let s68 := execInstrBr s67 (.ADD .x14 .x14 .x16)
  have pc68 : s68.pc=BitVec.ofNat 64 (4096+4*(start+68)) := by
    change s67.pc+4=_
    rw [pc67]
    have he : 4096+4*(start+67)+4=4096+4*(start+68) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f67 : fetch image s67=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s67 (start+67) _ (by omega) pc67
      (by rw [codeAt 67 (by decide)]; rfl)
  let s69 := execInstrBr s68 (.SD .x20 .x15 40)
  have pc69 : s69.pc=BitVec.ofNat 64 (4096+4*(start+69)) := by
    change s68.pc+4=_
    rw [pc68]
    have he : 4096+4*(start+68)+4=4096+4*(start+69) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f68 : fetch image s68=some (.base (.SD .x20 .x15 40)) :=
    fetch_of_code image s68 (start+68) _ (by omega) pc68
      (by rw [codeAt 68 (by decide)]; rfl)
  have a68 : MemoryCopy.allows regions image (s68.getReg .x20+signExtend12 (40 : BitVec 12)) true=true :=
    storeAllowed 5 (by decide)
  have v68 : accessValid (s68.getReg .x20+signExtend12 (40 : BitVec 12)) 8=true :=
    storeAligned 5 (by decide)
  let s70 := execInstrBr s69 (.ADDI .x12 .x14 0)
  have pc70 : s70.pc=BitVec.ofNat 64 (4096+4*(start+70)) := by
    change s69.pc+4=_
    rw [pc69]
    have he : 4096+4*(start+69)+4=4096+4*(start+70) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f69 : fetch image s69=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s69 (start+69) _ (by omega) pc69
      (by rw [codeAt 69 (by decide)]; rfl)
  let s71 := execInstrBr s70 (.ADDI .x10 .x8 0)
  have pc71 : s71.pc=BitVec.ofNat 64 (4096+4*(start+71)) := by
    change s70.pc+4=_
    rw [pc70]
    have he : 4096+4*(start+70)+4=4096+4*(start+71) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f70 : fetch image s70=some (.base (.ADDI .x10 .x8 0)) :=
    fetch_of_code image s70 (start+70) _ (by omega) pc70
      (by rw [codeAt 70 (by decide)]; rfl)
  let s72 := execInstrBr s71 (.ADDI .x11 .x27 0)
  have pc72 : s72.pc=BitVec.ofNat 64 (4096+4*(start+72)) := by
    change s71.pc+4=_
    rw [pc71]
    have he : 4096+4*(start+71)+4=4096+4*(start+72) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f71 : fetch image s71=some (.base (.ADDI .x11 .x27 0)) :=
    fetch_of_code image s71 (start+71) _ (by omega) pc71
      (by rw [codeAt 71 (by decide)]; rfl)
  let s73 := execInstrBr s72 (.ADD .x13 .x10 .x11)
  have pc73 : s73.pc=BitVec.ofNat 64 (4096+4*(start+73)) := by
    change s72.pc+4=_
    rw [pc72]
    have he : 4096+4*(start+72)+4=4096+4*(start+73) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f72 : fetch image s72=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s72 (start+72) _ (by omega) pc72
      (by rw [codeAt 72 (by decide)]; rfl)
  let s74 := execInstrBr s73 (.SLTU .x14 .x13 .x10)
  have pc74 : s74.pc=BitVec.ofNat 64 (4096+4*(start+74)) := by
    change s73.pc+4=_
    rw [pc73]
    have he : 4096+4*(start+73)+4=4096+4*(start+74) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f73 : fetch image s73=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s73 (start+73) _ (by omega) pc73
      (by rw [codeAt 73 (by decide)]; rfl)
  let s75 := execInstrBr s74 (.ADD .x15 .x13 .x12)
  have pc75 : s75.pc=BitVec.ofNat 64 (4096+4*(start+75)) := by
    change s74.pc+4=_
    rw [pc74]
    have he : 4096+4*(start+74)+4=4096+4*(start+75) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f74 : fetch image s74=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s74 (start+74) _ (by omega) pc74
      (by rw [codeAt 74 (by decide)]; rfl)
  let s76 := execInstrBr s75 (.SLTU .x16 .x15 .x13)
  have pc76 : s76.pc=BitVec.ofNat 64 (4096+4*(start+76)) := by
    change s75.pc+4=_
    rw [pc75]
    have he : 4096+4*(start+75)+4=4096+4*(start+76) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f75 : fetch image s75=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s75 (start+75) _ (by omega) pc75
      (by rw [codeAt 75 (by decide)]; rfl)
  let s77 := execInstrBr s76 (.ADD .x14 .x14 .x16)
  have pc77 : s77.pc=BitVec.ofNat 64 (4096+4*(start+77)) := by
    change s76.pc+4=_
    rw [pc76]
    have he : 4096+4*(start+76)+4=4096+4*(start+77) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f76 : fetch image s76=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s76 (start+76) _ (by omega) pc76
      (by rw [codeAt 76 (by decide)]; rfl)
  let s78 := execInstrBr s77 (.SD .x20 .x15 48)
  have pc78 : s78.pc=BitVec.ofNat 64 (4096+4*(start+78)) := by
    change s77.pc+4=_
    rw [pc77]
    have he : 4096+4*(start+77)+4=4096+4*(start+78) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f77 : fetch image s77=some (.base (.SD .x20 .x15 48)) :=
    fetch_of_code image s77 (start+77) _ (by omega) pc77
      (by rw [codeAt 77 (by decide)]; rfl)
  have a77 : MemoryCopy.allows regions image (s77.getReg .x20+signExtend12 (48 : BitVec 12)) true=true :=
    storeAllowed 6 (by decide)
  have v77 : accessValid (s77.getReg .x20+signExtend12 (48 : BitVec 12)) 8=true :=
    storeAligned 6 (by decide)
  let s79 := execInstrBr s78 (.ADDI .x12 .x14 0)
  have pc79 : s79.pc=BitVec.ofNat 64 (4096+4*(start+79)) := by
    change s78.pc+4=_
    rw [pc78]
    have he : 4096+4*(start+78)+4=4096+4*(start+79) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f78 : fetch image s78=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s78 (start+78) _ (by omega) pc78
      (by rw [codeAt 78 (by decide)]; rfl)
  let s80 := execInstrBr s79 (.ADDI .x10 .x9 0)
  have pc80 : s80.pc=BitVec.ofNat 64 (4096+4*(start+80)) := by
    change s79.pc+4=_
    rw [pc79]
    have he : 4096+4*(start+79)+4=4096+4*(start+80) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f79 : fetch image s79=some (.base (.ADDI .x10 .x9 0)) :=
    fetch_of_code image s79 (start+79) _ (by omega) pc79
      (by rw [codeAt 79 (by decide)]; rfl)
  let s81 := execInstrBr s80 (.ADDI .x11 .x28 0)
  have pc81 : s81.pc=BitVec.ofNat 64 (4096+4*(start+81)) := by
    change s80.pc+4=_
    rw [pc80]
    have he : 4096+4*(start+80)+4=4096+4*(start+81) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f80 : fetch image s80=some (.base (.ADDI .x11 .x28 0)) :=
    fetch_of_code image s80 (start+80) _ (by omega) pc80
      (by rw [codeAt 80 (by decide)]; rfl)
  let s82 := execInstrBr s81 (.ADD .x13 .x10 .x11)
  have pc82 : s82.pc=BitVec.ofNat 64 (4096+4*(start+82)) := by
    change s81.pc+4=_
    rw [pc81]
    have he : 4096+4*(start+81)+4=4096+4*(start+82) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f81 : fetch image s81=some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code image s81 (start+81) _ (by omega) pc81
      (by rw [codeAt 81 (by decide)]; rfl)
  let s83 := execInstrBr s82 (.SLTU .x14 .x13 .x10)
  have pc83 : s83.pc=BitVec.ofNat 64 (4096+4*(start+83)) := by
    change s82.pc+4=_
    rw [pc82]
    have he : 4096+4*(start+82)+4=4096+4*(start+83) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f82 : fetch image s82=some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code image s82 (start+82) _ (by omega) pc82
      (by rw [codeAt 82 (by decide)]; rfl)
  let s84 := execInstrBr s83 (.ADD .x15 .x13 .x12)
  have pc84 : s84.pc=BitVec.ofNat 64 (4096+4*(start+84)) := by
    change s83.pc+4=_
    rw [pc83]
    have he : 4096+4*(start+83)+4=4096+4*(start+84) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f83 : fetch image s83=some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code image s83 (start+83) _ (by omega) pc83
      (by rw [codeAt 83 (by decide)]; rfl)
  let s85 := execInstrBr s84 (.SLTU .x16 .x15 .x13)
  have pc85 : s85.pc=BitVec.ofNat 64 (4096+4*(start+85)) := by
    change s84.pc+4=_
    rw [pc84]
    have he : 4096+4*(start+84)+4=4096+4*(start+85) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f84 : fetch image s84=some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code image s84 (start+84) _ (by omega) pc84
      (by rw [codeAt 84 (by decide)]; rfl)
  let s86 := execInstrBr s85 (.ADD .x14 .x14 .x16)
  have pc86 : s86.pc=BitVec.ofNat 64 (4096+4*(start+86)) := by
    change s85.pc+4=_
    rw [pc85]
    have he : 4096+4*(start+85)+4=4096+4*(start+86) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f85 : fetch image s85=some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code image s85 (start+85) _ (by omega) pc85
      (by rw [codeAt 85 (by decide)]; rfl)
  let s87 := execInstrBr s86 (.SD .x20 .x15 56)
  have pc87 : s87.pc=BitVec.ofNat 64 (4096+4*(start+87)) := by
    change s86.pc+4=_
    rw [pc86]
    have he : 4096+4*(start+86)+4=4096+4*(start+87) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f86 : fetch image s86=some (.base (.SD .x20 .x15 56)) :=
    fetch_of_code image s86 (start+86) _ (by omega) pc86
      (by rw [codeAt 86 (by decide)]; rfl)
  have a86 : MemoryCopy.allows regions image (s86.getReg .x20+signExtend12 (56 : BitVec 12)) true=true :=
    storeAllowed 7 (by decide)
  have v86 : accessValid (s86.getReg .x20+signExtend12 (56 : BitVec 12)) 8=true :=
    storeAligned 7 (by decide)
  let s88 := execInstrBr s87 (.ADDI .x12 .x14 0)
  have pc88 : s88.pc=BitVec.ofNat 64 (4096+4*(start+88)) := by
    change s87.pc+4=_
    rw [pc87]
    have he : 4096+4*(start+87)+4=4096+4*(start+88) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f87 : fetch image s87=some (.base (.ADDI .x12 .x14 0)) :=
    fetch_of_code image s87 (start+87) _ (by omega) pc87
      (by rw [codeAt 87 (by decide)]; rfl)
  calc
    execute image (88+fuel) s regions = (execute image (fuel+87) s1 regions).charge 1 := by
      rw [show 88+fuel=(fuel+87)+1 by omega, load_step _ _ _ _ .x2 .x18 0 f0 a0 v0]
    _ = (execute image (fuel+86) s2 regions).charge 2 := by
      rw [show fuel+87=(fuel+86)+1 by omega, load_step _ _ _ _ .x3 .x18 8 f1 a1 v1, charge_add]
    _ = (execute image (fuel+85) s3 regions).charge 3 := by
      rw [show fuel+86=(fuel+85)+1 by omega, load_step _ _ _ _ .x4 .x18 16 f2 a2 v2, charge_add]
    _ = (execute image (fuel+84) s4 regions).charge 4 := by
      rw [show fuel+85=(fuel+84)+1 by omega, load_step _ _ _ _ .x5 .x18 24 f3 a3 v3, charge_add]
    _ = (execute image (fuel+83) s5 regions).charge 5 := by
      rw [show fuel+84=(fuel+83)+1 by omega, load_step _ _ _ _ .x6 .x18 32 f4 a4 v4, charge_add]
    _ = (execute image (fuel+82) s6 regions).charge 6 := by
      rw [show fuel+83=(fuel+82)+1 by omega, load_step _ _ _ _ .x7 .x18 40 f5 a5 v5, charge_add]
    _ = (execute image (fuel+81) s7 regions).charge 7 := by
      rw [show fuel+82=(fuel+81)+1 by omega, load_step _ _ _ _ .x8 .x18 48 f6 a6 v6, charge_add]
    _ = (execute image (fuel+80) s8 regions).charge 8 := by
      rw [show fuel+81=(fuel+80)+1 by omega, load_step _ _ _ _ .x9 .x18 56 f7 a7 v7, charge_add]
    _ = (execute image (fuel+79) s9 regions).charge 9 := by
      rw [show fuel+80=(fuel+79)+1 by omega, load_step _ _ _ _ .x17 .x19 0 f8 a8 v8, charge_add]
    _ = (execute image (fuel+78) s10 regions).charge 10 := by
      rw [show fuel+79=(fuel+78)+1 by omega, load_step _ _ _ _ .x22 .x19 8 f9 a9 v9, charge_add]
    _ = (execute image (fuel+77) s11 regions).charge 11 := by
      rw [show fuel+78=(fuel+77)+1 by omega, load_step _ _ _ _ .x23 .x19 16 f10 a10 v10, charge_add]
    _ = (execute image (fuel+76) s12 regions).charge 12 := by
      rw [show fuel+77=(fuel+76)+1 by omega, load_step _ _ _ _ .x24 .x19 24 f11 a11 v11, charge_add]
    _ = (execute image (fuel+75) s13 regions).charge 13 := by
      rw [show fuel+76=(fuel+75)+1 by omega, load_step _ _ _ _ .x25 .x19 32 f12 a12 v12, charge_add]
    _ = (execute image (fuel+74) s14 regions).charge 14 := by
      rw [show fuel+75=(fuel+74)+1 by omega, load_step _ _ _ _ .x26 .x19 40 f13 a13 v13, charge_add]
    _ = (execute image (fuel+73) s15 regions).charge 15 := by
      rw [show fuel+74=(fuel+73)+1 by omega, load_step _ _ _ _ .x27 .x19 48 f14 a14 v14, charge_add]
    _ = (execute image (fuel+72) s16 regions).charge 16 := by
      rw [show fuel+73=(fuel+72)+1 by omega, load_step _ _ _ _ .x28 .x19 56 f15 a15 v15, charge_add]
    _ = (execute image (fuel+71) s17 regions).charge 17 := by
      rw [show fuel+72=(fuel+71)+1 by omega, register_step image s16 _ regions (.ADDI .x10 .x2 0) (by rfl) f16, charge_add]
      rfl
    _ = (execute image (fuel+70) s18 regions).charge 18 := by
      rw [show fuel+71=(fuel+70)+1 by omega, register_step image s17 _ regions (.ADDI .x11 .x17 0) (by rfl) f17, charge_add]
      rfl
    _ = (execute image (fuel+69) s19 regions).charge 19 := by
      rw [show fuel+70=(fuel+69)+1 by omega, register_step image s18 _ regions (.ADD .x13 .x10 .x11) (by rfl) f18, charge_add]
      rfl
    _ = (execute image (fuel+68) s20 regions).charge 20 := by
      rw [show fuel+69=(fuel+68)+1 by omega, register_step image s19 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f19, charge_add]
      rfl
    _ = (execute image (fuel+67) s21 regions).charge 21 := by
      rw [show fuel+68=(fuel+67)+1 by omega, register_step image s20 _ regions (.ADD .x15 .x13 .x12) (by rfl) f20, charge_add]
      rfl
    _ = (execute image (fuel+66) s22 regions).charge 22 := by
      rw [show fuel+67=(fuel+66)+1 by omega, register_step image s21 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f21, charge_add]
      rfl
    _ = (execute image (fuel+65) s23 regions).charge 23 := by
      rw [show fuel+66=(fuel+65)+1 by omega, register_step image s22 _ regions (.ADD .x14 .x14 .x16) (by rfl) f22, charge_add]
      rfl
    _ = (execute image (fuel+64) s24 regions).charge 24 := by
      rw [show fuel+65=(fuel+64)+1 by omega, store_step _ _ _ _ .x20 .x15 0 f23 a23 v23, charge_add]
    _ = (execute image (fuel+63) s25 regions).charge 25 := by
      rw [show fuel+64=(fuel+63)+1 by omega, register_step image s24 _ regions (.ADDI .x12 .x14 0) (by rfl) f24, charge_add]
      rfl
    _ = (execute image (fuel+62) s26 regions).charge 26 := by
      rw [show fuel+63=(fuel+62)+1 by omega, register_step image s25 _ regions (.ADDI .x10 .x3 0) (by rfl) f25, charge_add]
      rfl
    _ = (execute image (fuel+61) s27 regions).charge 27 := by
      rw [show fuel+62=(fuel+61)+1 by omega, register_step image s26 _ regions (.ADDI .x11 .x22 0) (by rfl) f26, charge_add]
      rfl
    _ = (execute image (fuel+60) s28 regions).charge 28 := by
      rw [show fuel+61=(fuel+60)+1 by omega, register_step image s27 _ regions (.ADD .x13 .x10 .x11) (by rfl) f27, charge_add]
      rfl
    _ = (execute image (fuel+59) s29 regions).charge 29 := by
      rw [show fuel+60=(fuel+59)+1 by omega, register_step image s28 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f28, charge_add]
      rfl
    _ = (execute image (fuel+58) s30 regions).charge 30 := by
      rw [show fuel+59=(fuel+58)+1 by omega, register_step image s29 _ regions (.ADD .x15 .x13 .x12) (by rfl) f29, charge_add]
      rfl
    _ = (execute image (fuel+57) s31 regions).charge 31 := by
      rw [show fuel+58=(fuel+57)+1 by omega, register_step image s30 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f30, charge_add]
      rfl
    _ = (execute image (fuel+56) s32 regions).charge 32 := by
      rw [show fuel+57=(fuel+56)+1 by omega, register_step image s31 _ regions (.ADD .x14 .x14 .x16) (by rfl) f31, charge_add]
      rfl
    _ = (execute image (fuel+55) s33 regions).charge 33 := by
      rw [show fuel+56=(fuel+55)+1 by omega, store_step _ _ _ _ .x20 .x15 8 f32 a32 v32, charge_add]
    _ = (execute image (fuel+54) s34 regions).charge 34 := by
      rw [show fuel+55=(fuel+54)+1 by omega, register_step image s33 _ regions (.ADDI .x12 .x14 0) (by rfl) f33, charge_add]
      rfl
    _ = (execute image (fuel+53) s35 regions).charge 35 := by
      rw [show fuel+54=(fuel+53)+1 by omega, register_step image s34 _ regions (.ADDI .x10 .x4 0) (by rfl) f34, charge_add]
      rfl
    _ = (execute image (fuel+52) s36 regions).charge 36 := by
      rw [show fuel+53=(fuel+52)+1 by omega, register_step image s35 _ regions (.ADDI .x11 .x23 0) (by rfl) f35, charge_add]
      rfl
    _ = (execute image (fuel+51) s37 regions).charge 37 := by
      rw [show fuel+52=(fuel+51)+1 by omega, register_step image s36 _ regions (.ADD .x13 .x10 .x11) (by rfl) f36, charge_add]
      rfl
    _ = (execute image (fuel+50) s38 regions).charge 38 := by
      rw [show fuel+51=(fuel+50)+1 by omega, register_step image s37 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f37, charge_add]
      rfl
    _ = (execute image (fuel+49) s39 regions).charge 39 := by
      rw [show fuel+50=(fuel+49)+1 by omega, register_step image s38 _ regions (.ADD .x15 .x13 .x12) (by rfl) f38, charge_add]
      rfl
    _ = (execute image (fuel+48) s40 regions).charge 40 := by
      rw [show fuel+49=(fuel+48)+1 by omega, register_step image s39 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f39, charge_add]
      rfl
    _ = (execute image (fuel+47) s41 regions).charge 41 := by
      rw [show fuel+48=(fuel+47)+1 by omega, register_step image s40 _ regions (.ADD .x14 .x14 .x16) (by rfl) f40, charge_add]
      rfl
    _ = (execute image (fuel+46) s42 regions).charge 42 := by
      rw [show fuel+47=(fuel+46)+1 by omega, store_step _ _ _ _ .x20 .x15 16 f41 a41 v41, charge_add]
    _ = (execute image (fuel+45) s43 regions).charge 43 := by
      rw [show fuel+46=(fuel+45)+1 by omega, register_step image s42 _ regions (.ADDI .x12 .x14 0) (by rfl) f42, charge_add]
      rfl
    _ = (execute image (fuel+44) s44 regions).charge 44 := by
      rw [show fuel+45=(fuel+44)+1 by omega, register_step image s43 _ regions (.ADDI .x10 .x5 0) (by rfl) f43, charge_add]
      rfl
    _ = (execute image (fuel+43) s45 regions).charge 45 := by
      rw [show fuel+44=(fuel+43)+1 by omega, register_step image s44 _ regions (.ADDI .x11 .x24 0) (by rfl) f44, charge_add]
      rfl
    _ = (execute image (fuel+42) s46 regions).charge 46 := by
      rw [show fuel+43=(fuel+42)+1 by omega, register_step image s45 _ regions (.ADD .x13 .x10 .x11) (by rfl) f45, charge_add]
      rfl
    _ = (execute image (fuel+41) s47 regions).charge 47 := by
      rw [show fuel+42=(fuel+41)+1 by omega, register_step image s46 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f46, charge_add]
      rfl
    _ = (execute image (fuel+40) s48 regions).charge 48 := by
      rw [show fuel+41=(fuel+40)+1 by omega, register_step image s47 _ regions (.ADD .x15 .x13 .x12) (by rfl) f47, charge_add]
      rfl
    _ = (execute image (fuel+39) s49 regions).charge 49 := by
      rw [show fuel+40=(fuel+39)+1 by omega, register_step image s48 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f48, charge_add]
      rfl
    _ = (execute image (fuel+38) s50 regions).charge 50 := by
      rw [show fuel+39=(fuel+38)+1 by omega, register_step image s49 _ regions (.ADD .x14 .x14 .x16) (by rfl) f49, charge_add]
      rfl
    _ = (execute image (fuel+37) s51 regions).charge 51 := by
      rw [show fuel+38=(fuel+37)+1 by omega, store_step _ _ _ _ .x20 .x15 24 f50 a50 v50, charge_add]
    _ = (execute image (fuel+36) s52 regions).charge 52 := by
      rw [show fuel+37=(fuel+36)+1 by omega, register_step image s51 _ regions (.ADDI .x12 .x14 0) (by rfl) f51, charge_add]
      rfl
    _ = (execute image (fuel+35) s53 regions).charge 53 := by
      rw [show fuel+36=(fuel+35)+1 by omega, register_step image s52 _ regions (.ADDI .x10 .x6 0) (by rfl) f52, charge_add]
      rfl
    _ = (execute image (fuel+34) s54 regions).charge 54 := by
      rw [show fuel+35=(fuel+34)+1 by omega, register_step image s53 _ regions (.ADDI .x11 .x25 0) (by rfl) f53, charge_add]
      rfl
    _ = (execute image (fuel+33) s55 regions).charge 55 := by
      rw [show fuel+34=(fuel+33)+1 by omega, register_step image s54 _ regions (.ADD .x13 .x10 .x11) (by rfl) f54, charge_add]
      rfl
    _ = (execute image (fuel+32) s56 regions).charge 56 := by
      rw [show fuel+33=(fuel+32)+1 by omega, register_step image s55 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f55, charge_add]
      rfl
    _ = (execute image (fuel+31) s57 regions).charge 57 := by
      rw [show fuel+32=(fuel+31)+1 by omega, register_step image s56 _ regions (.ADD .x15 .x13 .x12) (by rfl) f56, charge_add]
      rfl
    _ = (execute image (fuel+30) s58 regions).charge 58 := by
      rw [show fuel+31=(fuel+30)+1 by omega, register_step image s57 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f57, charge_add]
      rfl
    _ = (execute image (fuel+29) s59 regions).charge 59 := by
      rw [show fuel+30=(fuel+29)+1 by omega, register_step image s58 _ regions (.ADD .x14 .x14 .x16) (by rfl) f58, charge_add]
      rfl
    _ = (execute image (fuel+28) s60 regions).charge 60 := by
      rw [show fuel+29=(fuel+28)+1 by omega, store_step _ _ _ _ .x20 .x15 32 f59 a59 v59, charge_add]
    _ = (execute image (fuel+27) s61 regions).charge 61 := by
      rw [show fuel+28=(fuel+27)+1 by omega, register_step image s60 _ regions (.ADDI .x12 .x14 0) (by rfl) f60, charge_add]
      rfl
    _ = (execute image (fuel+26) s62 regions).charge 62 := by
      rw [show fuel+27=(fuel+26)+1 by omega, register_step image s61 _ regions (.ADDI .x10 .x7 0) (by rfl) f61, charge_add]
      rfl
    _ = (execute image (fuel+25) s63 regions).charge 63 := by
      rw [show fuel+26=(fuel+25)+1 by omega, register_step image s62 _ regions (.ADDI .x11 .x26 0) (by rfl) f62, charge_add]
      rfl
    _ = (execute image (fuel+24) s64 regions).charge 64 := by
      rw [show fuel+25=(fuel+24)+1 by omega, register_step image s63 _ regions (.ADD .x13 .x10 .x11) (by rfl) f63, charge_add]
      rfl
    _ = (execute image (fuel+23) s65 regions).charge 65 := by
      rw [show fuel+24=(fuel+23)+1 by omega, register_step image s64 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f64, charge_add]
      rfl
    _ = (execute image (fuel+22) s66 regions).charge 66 := by
      rw [show fuel+23=(fuel+22)+1 by omega, register_step image s65 _ regions (.ADD .x15 .x13 .x12) (by rfl) f65, charge_add]
      rfl
    _ = (execute image (fuel+21) s67 regions).charge 67 := by
      rw [show fuel+22=(fuel+21)+1 by omega, register_step image s66 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f66, charge_add]
      rfl
    _ = (execute image (fuel+20) s68 regions).charge 68 := by
      rw [show fuel+21=(fuel+20)+1 by omega, register_step image s67 _ regions (.ADD .x14 .x14 .x16) (by rfl) f67, charge_add]
      rfl
    _ = (execute image (fuel+19) s69 regions).charge 69 := by
      rw [show fuel+20=(fuel+19)+1 by omega, store_step _ _ _ _ .x20 .x15 40 f68 a68 v68, charge_add]
    _ = (execute image (fuel+18) s70 regions).charge 70 := by
      rw [show fuel+19=(fuel+18)+1 by omega, register_step image s69 _ regions (.ADDI .x12 .x14 0) (by rfl) f69, charge_add]
      rfl
    _ = (execute image (fuel+17) s71 regions).charge 71 := by
      rw [show fuel+18=(fuel+17)+1 by omega, register_step image s70 _ regions (.ADDI .x10 .x8 0) (by rfl) f70, charge_add]
      rfl
    _ = (execute image (fuel+16) s72 regions).charge 72 := by
      rw [show fuel+17=(fuel+16)+1 by omega, register_step image s71 _ regions (.ADDI .x11 .x27 0) (by rfl) f71, charge_add]
      rfl
    _ = (execute image (fuel+15) s73 regions).charge 73 := by
      rw [show fuel+16=(fuel+15)+1 by omega, register_step image s72 _ regions (.ADD .x13 .x10 .x11) (by rfl) f72, charge_add]
      rfl
    _ = (execute image (fuel+14) s74 regions).charge 74 := by
      rw [show fuel+15=(fuel+14)+1 by omega, register_step image s73 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f73, charge_add]
      rfl
    _ = (execute image (fuel+13) s75 regions).charge 75 := by
      rw [show fuel+14=(fuel+13)+1 by omega, register_step image s74 _ regions (.ADD .x15 .x13 .x12) (by rfl) f74, charge_add]
      rfl
    _ = (execute image (fuel+12) s76 regions).charge 76 := by
      rw [show fuel+13=(fuel+12)+1 by omega, register_step image s75 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f75, charge_add]
      rfl
    _ = (execute image (fuel+11) s77 regions).charge 77 := by
      rw [show fuel+12=(fuel+11)+1 by omega, register_step image s76 _ regions (.ADD .x14 .x14 .x16) (by rfl) f76, charge_add]
      rfl
    _ = (execute image (fuel+10) s78 regions).charge 78 := by
      rw [show fuel+11=(fuel+10)+1 by omega, store_step _ _ _ _ .x20 .x15 48 f77 a77 v77, charge_add]
    _ = (execute image (fuel+9) s79 regions).charge 79 := by
      rw [show fuel+10=(fuel+9)+1 by omega, register_step image s78 _ regions (.ADDI .x12 .x14 0) (by rfl) f78, charge_add]
      rfl
    _ = (execute image (fuel+8) s80 regions).charge 80 := by
      rw [show fuel+9=(fuel+8)+1 by omega, register_step image s79 _ regions (.ADDI .x10 .x9 0) (by rfl) f79, charge_add]
      rfl
    _ = (execute image (fuel+7) s81 regions).charge 81 := by
      rw [show fuel+8=(fuel+7)+1 by omega, register_step image s80 _ regions (.ADDI .x11 .x28 0) (by rfl) f80, charge_add]
      rfl
    _ = (execute image (fuel+6) s82 regions).charge 82 := by
      rw [show fuel+7=(fuel+6)+1 by omega, register_step image s81 _ regions (.ADD .x13 .x10 .x11) (by rfl) f81, charge_add]
      rfl
    _ = (execute image (fuel+5) s83 regions).charge 83 := by
      rw [show fuel+6=(fuel+5)+1 by omega, register_step image s82 _ regions (.SLTU .x14 .x13 .x10) (by rfl) f82, charge_add]
      rfl
    _ = (execute image (fuel+4) s84 regions).charge 84 := by
      rw [show fuel+5=(fuel+4)+1 by omega, register_step image s83 _ regions (.ADD .x15 .x13 .x12) (by rfl) f83, charge_add]
      rfl
    _ = (execute image (fuel+3) s85 regions).charge 85 := by
      rw [show fuel+4=(fuel+3)+1 by omega, register_step image s84 _ regions (.SLTU .x16 .x15 .x13) (by rfl) f84, charge_add]
      rfl
    _ = (execute image (fuel+2) s86 regions).charge 86 := by
      rw [show fuel+3=(fuel+2)+1 by omega, register_step image s85 _ regions (.ADD .x14 .x14 .x16) (by rfl) f85, charge_add]
      rfl
    _ = (execute image (fuel+1) s87 regions).charge 87 := by
      rw [show fuel+2=(fuel+1)+1 by omega, store_step _ _ _ _ .x20 .x15 56 f86 a86 v86, charge_add]
    _ = (execute image (fuel+0) s88 regions).charge 88 := by
      rw [show fuel+1=(fuel+0)+1 by omega, register_step image s87 _ regions (.ADDI .x12 .x14 0) (by rfl) f87, charge_add]
      rfl
    _ = (execute image fuel (runBlock add8Block s) regions).charge 88 := by rfl

end HermiteSVP.Lll.MemoryAdd

#print axioms HermiteSVP.Lll.MemoryAdd.add4_memory
#print axioms HermiteSVP.Lll.MemoryAdd.add4_carry
#print axioms HermiteSVP.Lll.MemoryAdd.add4_at
#print axioms HermiteSVP.Lll.MemoryAdd.add8_memory
#print axioms HermiteSVP.Lll.MemoryAdd.add8_carry
#print axioms HermiteSVP.Lll.MemoryAdd.add8_at
