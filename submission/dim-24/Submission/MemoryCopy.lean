import Submission.LimbMemory

/-! Actual unrolled four/eight-limb copy kernels for LLL scratch buffers.
All words are loaded before any write, so source/destination overlap is safe.
Pointers x18/x19/x20 and count x21 are preserved; x10 through x17 are temporary.
These kernels fall through to the caller's next instruction. -/
namespace HermiteSVP.Lll.MemoryCopy
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic

def allows (regions : Option MemoryRegions) (image : Image) (address : Word) (store : Bool) : Bool :=
  match regions with
  | none => true
  | some r => r.permits image address.toNat 8 store

private theorem load_run (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rd rs : Reg) (offset : BitVec 12)
    (found : fetch image s=some (.base (.LD rd rs offset)))
    (allowed : allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (aligned : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.LD rd rs offset)) regions).charge 1 := by
  have a : instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true := by cases regions <;> exact allowed
  have step : ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
    change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl
  rw [execute, found]
  simp only [a, step, instructionCycles]

private theorem store_run (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rs rt : Reg) (offset : BitVec 12)
    (found : fetch image s=some (.base (.SD rs rt offset)))
    (allowed : allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (aligned : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.SD rs rt offset)) regions).charge 1 := by
  have a : instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true := by cases regions <;> exact allowed
  have step : ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
    change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl
  rw [execute, found]
  simp only [a, step, instructionCycles]

def copy4Block : List Instr := [(.LD .x10 .x18 0), (.LD .x11 .x18 8), (.LD .x12 .x18 16), (.LD .x13 .x18 24), (.SD .x20 .x10 0), (.SD .x20 .x11 8), (.SD .x20 .x12 16), (.SD .x20 .x13 24)]
def copy4Image : Image := {code := [0x93503, 0x893583, 0x1093603, 0x1893683, 0xaa3023, 0xba3423, 0xca3823, 0xda3c23], data := []}

theorem copy4_pointers (s : State) :
    (runBlock copy4Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock copy4Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock copy4Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock copy4Block s).getReg .x21=s.getReg .x21 := by exact ⟨rfl,rfl,rfl,rfl⟩

 theorem copy4_memory (s : State) :
    (runBlock copy4Block s).mem =
      (s.writeWords (s.getReg .x20) (s.readWords (s.getReg .x18) 4)).mem := by
  simp [runBlock, copy4Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc]

 theorem copy4_at (image : Image) (start : Nat)
    (bounded : start+8<2^40)
    (codeAt : ∀ i < 8, image.code[start+i]?=copy4Image.code[i]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : ∀ i < 4, allows regions image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i < 4, allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAligned : ∀ i < 4, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i < 4, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute image (8+fuel) s regions =
      (execute image fuel (runBlock copy4Block s) regions).charge 8 := by
  let s1 := execInstrBr s (.LD .x10 .x18 0)
  have pc1 : s1.pc=BitVec.ofNat 64 (4096+4*(start+1)) := by
    change s.pc+4=_
    rw [hpc]
    have h : 4096+4*start+4=4096+4*(start+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f0 : fetch image s=some (.base (.LD .x10 .x18 0)) :=
    fetch_of_code image s (start+0) _ (by omega) hpc (by rw [codeAt 0 (by decide)]; rfl)
  have a0 : allows regions image (s.getReg .x18+signExtend12 (0 : BitVec 12)) false=true := loadAllowed 0 (by decide)
  have v0 : accessValid (s.getReg .x18+signExtend12 (0 : BitVec 12)) 8=true := loadAligned 0 (by decide)
  let s2 := execInstrBr s1 (.LD .x11 .x18 8)
  have pc2 : s2.pc=BitVec.ofNat 64 (4096+4*(start+2)) := by
    change s1.pc+4=_
    rw [pc1]
    have h : 4096+4*(start+1)+4=4096+4*(start+2) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f1 : fetch image s1=some (.base (.LD .x11 .x18 8)) :=
    fetch_of_code image s1 (start+1) _ (by omega) pc1 (by rw [codeAt 1 (by decide)]; rfl)
  have a1 : allows regions image (s1.getReg .x18+signExtend12 (8 : BitVec 12)) false=true := loadAllowed 1 (by decide)
  have v1 : accessValid (s1.getReg .x18+signExtend12 (8 : BitVec 12)) 8=true := loadAligned 1 (by decide)
  let s3 := execInstrBr s2 (.LD .x12 .x18 16)
  have pc3 : s3.pc=BitVec.ofNat 64 (4096+4*(start+3)) := by
    change s2.pc+4=_
    rw [pc2]
    have h : 4096+4*(start+2)+4=4096+4*(start+3) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f2 : fetch image s2=some (.base (.LD .x12 .x18 16)) :=
    fetch_of_code image s2 (start+2) _ (by omega) pc2 (by rw [codeAt 2 (by decide)]; rfl)
  have a2 : allows regions image (s2.getReg .x18+signExtend12 (16 : BitVec 12)) false=true := loadAllowed 2 (by decide)
  have v2 : accessValid (s2.getReg .x18+signExtend12 (16 : BitVec 12)) 8=true := loadAligned 2 (by decide)
  let s4 := execInstrBr s3 (.LD .x13 .x18 24)
  have pc4 : s4.pc=BitVec.ofNat 64 (4096+4*(start+4)) := by
    change s3.pc+4=_
    rw [pc3]
    have h : 4096+4*(start+3)+4=4096+4*(start+4) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f3 : fetch image s3=some (.base (.LD .x13 .x18 24)) :=
    fetch_of_code image s3 (start+3) _ (by omega) pc3 (by rw [codeAt 3 (by decide)]; rfl)
  have a3 : allows regions image (s3.getReg .x18+signExtend12 (24 : BitVec 12)) false=true := loadAllowed 3 (by decide)
  have v3 : accessValid (s3.getReg .x18+signExtend12 (24 : BitVec 12)) 8=true := loadAligned 3 (by decide)
  let s5 := execInstrBr s4 (.SD .x20 .x10 0)
  have pc5 : s5.pc=BitVec.ofNat 64 (4096+4*(start+5)) := by
    change s4.pc+4=_
    rw [pc4]
    have h : 4096+4*(start+4)+4=4096+4*(start+5) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f4 : fetch image s4=some (.base (.SD .x20 .x10 0)) :=
    fetch_of_code image s4 (start+4) _ (by omega) pc4 (by rw [codeAt 4 (by decide)]; rfl)
  have a4 : allows regions image (s4.getReg .x20+signExtend12 (0 : BitVec 12)) true=true := storeAllowed 0 (by decide)
  have v4 : accessValid (s4.getReg .x20+signExtend12 (0 : BitVec 12)) 8=true := storeAligned 0 (by decide)
  let s6 := execInstrBr s5 (.SD .x20 .x11 8)
  have pc6 : s6.pc=BitVec.ofNat 64 (4096+4*(start+6)) := by
    change s5.pc+4=_
    rw [pc5]
    have h : 4096+4*(start+5)+4=4096+4*(start+6) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f5 : fetch image s5=some (.base (.SD .x20 .x11 8)) :=
    fetch_of_code image s5 (start+5) _ (by omega) pc5 (by rw [codeAt 5 (by decide)]; rfl)
  have a5 : allows regions image (s5.getReg .x20+signExtend12 (8 : BitVec 12)) true=true := storeAllowed 1 (by decide)
  have v5 : accessValid (s5.getReg .x20+signExtend12 (8 : BitVec 12)) 8=true := storeAligned 1 (by decide)
  let s7 := execInstrBr s6 (.SD .x20 .x12 16)
  have pc7 : s7.pc=BitVec.ofNat 64 (4096+4*(start+7)) := by
    change s6.pc+4=_
    rw [pc6]
    have h : 4096+4*(start+6)+4=4096+4*(start+7) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f6 : fetch image s6=some (.base (.SD .x20 .x12 16)) :=
    fetch_of_code image s6 (start+6) _ (by omega) pc6 (by rw [codeAt 6 (by decide)]; rfl)
  have a6 : allows regions image (s6.getReg .x20+signExtend12 (16 : BitVec 12)) true=true := storeAllowed 2 (by decide)
  have v6 : accessValid (s6.getReg .x20+signExtend12 (16 : BitVec 12)) 8=true := storeAligned 2 (by decide)
  let s8 := execInstrBr s7 (.SD .x20 .x13 24)
  have pc8 : s8.pc=BitVec.ofNat 64 (4096+4*(start+8)) := by
    change s7.pc+4=_
    rw [pc7]
    have h : 4096+4*(start+7)+4=4096+4*(start+8) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f7 : fetch image s7=some (.base (.SD .x20 .x13 24)) :=
    fetch_of_code image s7 (start+7) _ (by omega) pc7 (by rw [codeAt 7 (by decide)]; rfl)
  have a7 : allows regions image (s7.getReg .x20+signExtend12 (24 : BitVec 12)) true=true := storeAllowed 3 (by decide)
  have v7 : accessValid (s7.getReg .x20+signExtend12 (24 : BitVec 12)) 8=true := storeAligned 3 (by decide)
  calc
    execute image (8+fuel) s regions = (execute image (fuel+7) s1 regions).charge 1 := by
      rw [show 8+fuel=(fuel+7)+1 by omega, load_run _ _ _ _ .x10 .x18 0 f0 a0 v0]
    _ = (execute image (fuel+6) s2 regions).charge 2 := by
      rw [show fuel+7=(fuel+6)+1 by omega, load_run _ _ _ _ .x11 .x18 8 f1 a1 v1, charge_add]
    _ = (execute image (fuel+5) s3 regions).charge 3 := by
      rw [show fuel+6=(fuel+5)+1 by omega, load_run _ _ _ _ .x12 .x18 16 f2 a2 v2, charge_add]
    _ = (execute image (fuel+4) s4 regions).charge 4 := by
      rw [show fuel+5=(fuel+4)+1 by omega, load_run _ _ _ _ .x13 .x18 24 f3 a3 v3, charge_add]
    _ = (execute image (fuel+3) s5 regions).charge 5 := by
      rw [show fuel+4=(fuel+3)+1 by omega, store_run _ _ _ _ .x20 .x10 0 f4 a4 v4, charge_add]
    _ = (execute image (fuel+2) s6 regions).charge 6 := by
      rw [show fuel+3=(fuel+2)+1 by omega, store_run _ _ _ _ .x20 .x11 8 f5 a5 v5, charge_add]
    _ = (execute image (fuel+1) s7 regions).charge 7 := by
      rw [show fuel+2=(fuel+1)+1 by omega, store_run _ _ _ _ .x20 .x12 16 f6 a6 v6, charge_add]
    _ = (execute image fuel s8 regions).charge 8 := by
      rw [show fuel+1=(fuel+0)+1 by omega, store_run _ _ _ _ .x20 .x13 24 f7 a7 v7, charge_add]
    _ = (execute image fuel (runBlock copy4Block s) regions).charge 8 := by rfl

 theorem copy4_run (s : State) (hpc : s.pc=4096) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : ∀ i < 4, allows regions copy4Image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i < 4, allows regions copy4Image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAligned : ∀ i < 4, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i < 4, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute copy4Image (8+fuel) s regions =
      (execute copy4Image fuel (runBlock copy4Block s) regions).charge 8 := by
  exact copy4_at copy4Image 0 (by decide) (by intro i hi; simp) s hpc fuel regions
    loadAllowed storeAllowed loadAligned storeAligned

#print axioms copy4_run
#print axioms copy4_memory

def copy8Block : List Instr := [(.LD .x10 .x18 0), (.LD .x11 .x18 8), (.LD .x12 .x18 16), (.LD .x13 .x18 24), (.LD .x14 .x18 32), (.LD .x15 .x18 40), (.LD .x16 .x18 48), (.LD .x17 .x18 56), (.SD .x20 .x10 0), (.SD .x20 .x11 8), (.SD .x20 .x12 16), (.SD .x20 .x13 24), (.SD .x20 .x14 32), (.SD .x20 .x15 40), (.SD .x20 .x16 48), (.SD .x20 .x17 56)]
def copy8Image : Image := {code := [0x93503, 0x893583, 0x1093603, 0x1893683, 0x2093703, 0x2893783, 0x3093803, 0x3893883, 0xaa3023, 0xba3423, 0xca3823, 0xda3c23, 0x2ea3023, 0x2fa3423, 0x30a3823, 0x31a3c23], data := []}

theorem copy8_pointers (s : State) :
    (runBlock copy8Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock copy8Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock copy8Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock copy8Block s).getReg .x21=s.getReg .x21 := by exact ⟨rfl,rfl,rfl,rfl⟩

 theorem copy8_memory (s : State) :
    (runBlock copy8Block s).mem =
      (s.writeWords (s.getReg .x20) (s.readWords (s.getReg .x18) 8)).mem := by
  simp [runBlock, copy8Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc]

 theorem copy8_at (image : Image) (start : Nat)
    (bounded : start+16<2^40)
    (codeAt : ∀ i < 16, image.code[start+i]?=copy8Image.code[i]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : ∀ i < 8, allows regions image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i < 8, allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAligned : ∀ i < 8, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i < 8, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute image (16+fuel) s regions =
      (execute image fuel (runBlock copy8Block s) regions).charge 16 := by
  let s1 := execInstrBr s (.LD .x10 .x18 0)
  have pc1 : s1.pc=BitVec.ofNat 64 (4096+4*(start+1)) := by
    change s.pc+4=_
    rw [hpc]
    have h : 4096+4*start+4=4096+4*(start+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f0 : fetch image s=some (.base (.LD .x10 .x18 0)) :=
    fetch_of_code image s (start+0) _ (by omega) hpc (by rw [codeAt 0 (by decide)]; rfl)
  have a0 : allows regions image (s.getReg .x18+signExtend12 (0 : BitVec 12)) false=true := loadAllowed 0 (by decide)
  have v0 : accessValid (s.getReg .x18+signExtend12 (0 : BitVec 12)) 8=true := loadAligned 0 (by decide)
  let s2 := execInstrBr s1 (.LD .x11 .x18 8)
  have pc2 : s2.pc=BitVec.ofNat 64 (4096+4*(start+2)) := by
    change s1.pc+4=_
    rw [pc1]
    have h : 4096+4*(start+1)+4=4096+4*(start+2) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f1 : fetch image s1=some (.base (.LD .x11 .x18 8)) :=
    fetch_of_code image s1 (start+1) _ (by omega) pc1 (by rw [codeAt 1 (by decide)]; rfl)
  have a1 : allows regions image (s1.getReg .x18+signExtend12 (8 : BitVec 12)) false=true := loadAllowed 1 (by decide)
  have v1 : accessValid (s1.getReg .x18+signExtend12 (8 : BitVec 12)) 8=true := loadAligned 1 (by decide)
  let s3 := execInstrBr s2 (.LD .x12 .x18 16)
  have pc3 : s3.pc=BitVec.ofNat 64 (4096+4*(start+3)) := by
    change s2.pc+4=_
    rw [pc2]
    have h : 4096+4*(start+2)+4=4096+4*(start+3) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f2 : fetch image s2=some (.base (.LD .x12 .x18 16)) :=
    fetch_of_code image s2 (start+2) _ (by omega) pc2 (by rw [codeAt 2 (by decide)]; rfl)
  have a2 : allows regions image (s2.getReg .x18+signExtend12 (16 : BitVec 12)) false=true := loadAllowed 2 (by decide)
  have v2 : accessValid (s2.getReg .x18+signExtend12 (16 : BitVec 12)) 8=true := loadAligned 2 (by decide)
  let s4 := execInstrBr s3 (.LD .x13 .x18 24)
  have pc4 : s4.pc=BitVec.ofNat 64 (4096+4*(start+4)) := by
    change s3.pc+4=_
    rw [pc3]
    have h : 4096+4*(start+3)+4=4096+4*(start+4) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f3 : fetch image s3=some (.base (.LD .x13 .x18 24)) :=
    fetch_of_code image s3 (start+3) _ (by omega) pc3 (by rw [codeAt 3 (by decide)]; rfl)
  have a3 : allows regions image (s3.getReg .x18+signExtend12 (24 : BitVec 12)) false=true := loadAllowed 3 (by decide)
  have v3 : accessValid (s3.getReg .x18+signExtend12 (24 : BitVec 12)) 8=true := loadAligned 3 (by decide)
  let s5 := execInstrBr s4 (.LD .x14 .x18 32)
  have pc5 : s5.pc=BitVec.ofNat 64 (4096+4*(start+5)) := by
    change s4.pc+4=_
    rw [pc4]
    have h : 4096+4*(start+4)+4=4096+4*(start+5) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f4 : fetch image s4=some (.base (.LD .x14 .x18 32)) :=
    fetch_of_code image s4 (start+4) _ (by omega) pc4 (by rw [codeAt 4 (by decide)]; rfl)
  have a4 : allows regions image (s4.getReg .x18+signExtend12 (32 : BitVec 12)) false=true := loadAllowed 4 (by decide)
  have v4 : accessValid (s4.getReg .x18+signExtend12 (32 : BitVec 12)) 8=true := loadAligned 4 (by decide)
  let s6 := execInstrBr s5 (.LD .x15 .x18 40)
  have pc6 : s6.pc=BitVec.ofNat 64 (4096+4*(start+6)) := by
    change s5.pc+4=_
    rw [pc5]
    have h : 4096+4*(start+5)+4=4096+4*(start+6) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f5 : fetch image s5=some (.base (.LD .x15 .x18 40)) :=
    fetch_of_code image s5 (start+5) _ (by omega) pc5 (by rw [codeAt 5 (by decide)]; rfl)
  have a5 : allows regions image (s5.getReg .x18+signExtend12 (40 : BitVec 12)) false=true := loadAllowed 5 (by decide)
  have v5 : accessValid (s5.getReg .x18+signExtend12 (40 : BitVec 12)) 8=true := loadAligned 5 (by decide)
  let s7 := execInstrBr s6 (.LD .x16 .x18 48)
  have pc7 : s7.pc=BitVec.ofNat 64 (4096+4*(start+7)) := by
    change s6.pc+4=_
    rw [pc6]
    have h : 4096+4*(start+6)+4=4096+4*(start+7) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f6 : fetch image s6=some (.base (.LD .x16 .x18 48)) :=
    fetch_of_code image s6 (start+6) _ (by omega) pc6 (by rw [codeAt 6 (by decide)]; rfl)
  have a6 : allows regions image (s6.getReg .x18+signExtend12 (48 : BitVec 12)) false=true := loadAllowed 6 (by decide)
  have v6 : accessValid (s6.getReg .x18+signExtend12 (48 : BitVec 12)) 8=true := loadAligned 6 (by decide)
  let s8 := execInstrBr s7 (.LD .x17 .x18 56)
  have pc8 : s8.pc=BitVec.ofNat 64 (4096+4*(start+8)) := by
    change s7.pc+4=_
    rw [pc7]
    have h : 4096+4*(start+7)+4=4096+4*(start+8) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f7 : fetch image s7=some (.base (.LD .x17 .x18 56)) :=
    fetch_of_code image s7 (start+7) _ (by omega) pc7 (by rw [codeAt 7 (by decide)]; rfl)
  have a7 : allows regions image (s7.getReg .x18+signExtend12 (56 : BitVec 12)) false=true := loadAllowed 7 (by decide)
  have v7 : accessValid (s7.getReg .x18+signExtend12 (56 : BitVec 12)) 8=true := loadAligned 7 (by decide)
  let s9 := execInstrBr s8 (.SD .x20 .x10 0)
  have pc9 : s9.pc=BitVec.ofNat 64 (4096+4*(start+9)) := by
    change s8.pc+4=_
    rw [pc8]
    have h : 4096+4*(start+8)+4=4096+4*(start+9) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f8 : fetch image s8=some (.base (.SD .x20 .x10 0)) :=
    fetch_of_code image s8 (start+8) _ (by omega) pc8 (by rw [codeAt 8 (by decide)]; rfl)
  have a8 : allows regions image (s8.getReg .x20+signExtend12 (0 : BitVec 12)) true=true := storeAllowed 0 (by decide)
  have v8 : accessValid (s8.getReg .x20+signExtend12 (0 : BitVec 12)) 8=true := storeAligned 0 (by decide)
  let s10 := execInstrBr s9 (.SD .x20 .x11 8)
  have pc10 : s10.pc=BitVec.ofNat 64 (4096+4*(start+10)) := by
    change s9.pc+4=_
    rw [pc9]
    have h : 4096+4*(start+9)+4=4096+4*(start+10) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f9 : fetch image s9=some (.base (.SD .x20 .x11 8)) :=
    fetch_of_code image s9 (start+9) _ (by omega) pc9 (by rw [codeAt 9 (by decide)]; rfl)
  have a9 : allows regions image (s9.getReg .x20+signExtend12 (8 : BitVec 12)) true=true := storeAllowed 1 (by decide)
  have v9 : accessValid (s9.getReg .x20+signExtend12 (8 : BitVec 12)) 8=true := storeAligned 1 (by decide)
  let s11 := execInstrBr s10 (.SD .x20 .x12 16)
  have pc11 : s11.pc=BitVec.ofNat 64 (4096+4*(start+11)) := by
    change s10.pc+4=_
    rw [pc10]
    have h : 4096+4*(start+10)+4=4096+4*(start+11) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f10 : fetch image s10=some (.base (.SD .x20 .x12 16)) :=
    fetch_of_code image s10 (start+10) _ (by omega) pc10 (by rw [codeAt 10 (by decide)]; rfl)
  have a10 : allows regions image (s10.getReg .x20+signExtend12 (16 : BitVec 12)) true=true := storeAllowed 2 (by decide)
  have v10 : accessValid (s10.getReg .x20+signExtend12 (16 : BitVec 12)) 8=true := storeAligned 2 (by decide)
  let s12 := execInstrBr s11 (.SD .x20 .x13 24)
  have pc12 : s12.pc=BitVec.ofNat 64 (4096+4*(start+12)) := by
    change s11.pc+4=_
    rw [pc11]
    have h : 4096+4*(start+11)+4=4096+4*(start+12) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f11 : fetch image s11=some (.base (.SD .x20 .x13 24)) :=
    fetch_of_code image s11 (start+11) _ (by omega) pc11 (by rw [codeAt 11 (by decide)]; rfl)
  have a11 : allows regions image (s11.getReg .x20+signExtend12 (24 : BitVec 12)) true=true := storeAllowed 3 (by decide)
  have v11 : accessValid (s11.getReg .x20+signExtend12 (24 : BitVec 12)) 8=true := storeAligned 3 (by decide)
  let s13 := execInstrBr s12 (.SD .x20 .x14 32)
  have pc13 : s13.pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
    change s12.pc+4=_
    rw [pc12]
    have h : 4096+4*(start+12)+4=4096+4*(start+13) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f12 : fetch image s12=some (.base (.SD .x20 .x14 32)) :=
    fetch_of_code image s12 (start+12) _ (by omega) pc12 (by rw [codeAt 12 (by decide)]; rfl)
  have a12 : allows regions image (s12.getReg .x20+signExtend12 (32 : BitVec 12)) true=true := storeAllowed 4 (by decide)
  have v12 : accessValid (s12.getReg .x20+signExtend12 (32 : BitVec 12)) 8=true := storeAligned 4 (by decide)
  let s14 := execInstrBr s13 (.SD .x20 .x15 40)
  have pc14 : s14.pc=BitVec.ofNat 64 (4096+4*(start+14)) := by
    change s13.pc+4=_
    rw [pc13]
    have h : 4096+4*(start+13)+4=4096+4*(start+14) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f13 : fetch image s13=some (.base (.SD .x20 .x15 40)) :=
    fetch_of_code image s13 (start+13) _ (by omega) pc13 (by rw [codeAt 13 (by decide)]; rfl)
  have a13 : allows regions image (s13.getReg .x20+signExtend12 (40 : BitVec 12)) true=true := storeAllowed 5 (by decide)
  have v13 : accessValid (s13.getReg .x20+signExtend12 (40 : BitVec 12)) 8=true := storeAligned 5 (by decide)
  let s15 := execInstrBr s14 (.SD .x20 .x16 48)
  have pc15 : s15.pc=BitVec.ofNat 64 (4096+4*(start+15)) := by
    change s14.pc+4=_
    rw [pc14]
    have h : 4096+4*(start+14)+4=4096+4*(start+15) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f14 : fetch image s14=some (.base (.SD .x20 .x16 48)) :=
    fetch_of_code image s14 (start+14) _ (by omega) pc14 (by rw [codeAt 14 (by decide)]; rfl)
  have a14 : allows regions image (s14.getReg .x20+signExtend12 (48 : BitVec 12)) true=true := storeAllowed 6 (by decide)
  have v14 : accessValid (s14.getReg .x20+signExtend12 (48 : BitVec 12)) 8=true := storeAligned 6 (by decide)
  let s16 := execInstrBr s15 (.SD .x20 .x17 56)
  have pc16 : s16.pc=BitVec.ofNat 64 (4096+4*(start+16)) := by
    change s15.pc+4=_
    rw [pc15]
    have h : 4096+4*(start+15)+4=4096+4*(start+16) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) h
  have f15 : fetch image s15=some (.base (.SD .x20 .x17 56)) :=
    fetch_of_code image s15 (start+15) _ (by omega) pc15 (by rw [codeAt 15 (by decide)]; rfl)
  have a15 : allows regions image (s15.getReg .x20+signExtend12 (56 : BitVec 12)) true=true := storeAllowed 7 (by decide)
  have v15 : accessValid (s15.getReg .x20+signExtend12 (56 : BitVec 12)) 8=true := storeAligned 7 (by decide)
  calc
    execute image (16+fuel) s regions = (execute image (fuel+15) s1 regions).charge 1 := by
      rw [show 16+fuel=(fuel+15)+1 by omega, load_run _ _ _ _ .x10 .x18 0 f0 a0 v0]
    _ = (execute image (fuel+14) s2 regions).charge 2 := by
      rw [show fuel+15=(fuel+14)+1 by omega, load_run _ _ _ _ .x11 .x18 8 f1 a1 v1, charge_add]
    _ = (execute image (fuel+13) s3 regions).charge 3 := by
      rw [show fuel+14=(fuel+13)+1 by omega, load_run _ _ _ _ .x12 .x18 16 f2 a2 v2, charge_add]
    _ = (execute image (fuel+12) s4 regions).charge 4 := by
      rw [show fuel+13=(fuel+12)+1 by omega, load_run _ _ _ _ .x13 .x18 24 f3 a3 v3, charge_add]
    _ = (execute image (fuel+11) s5 regions).charge 5 := by
      rw [show fuel+12=(fuel+11)+1 by omega, load_run _ _ _ _ .x14 .x18 32 f4 a4 v4, charge_add]
    _ = (execute image (fuel+10) s6 regions).charge 6 := by
      rw [show fuel+11=(fuel+10)+1 by omega, load_run _ _ _ _ .x15 .x18 40 f5 a5 v5, charge_add]
    _ = (execute image (fuel+9) s7 regions).charge 7 := by
      rw [show fuel+10=(fuel+9)+1 by omega, load_run _ _ _ _ .x16 .x18 48 f6 a6 v6, charge_add]
    _ = (execute image (fuel+8) s8 regions).charge 8 := by
      rw [show fuel+9=(fuel+8)+1 by omega, load_run _ _ _ _ .x17 .x18 56 f7 a7 v7, charge_add]
    _ = (execute image (fuel+7) s9 regions).charge 9 := by
      rw [show fuel+8=(fuel+7)+1 by omega, store_run _ _ _ _ .x20 .x10 0 f8 a8 v8, charge_add]
    _ = (execute image (fuel+6) s10 regions).charge 10 := by
      rw [show fuel+7=(fuel+6)+1 by omega, store_run _ _ _ _ .x20 .x11 8 f9 a9 v9, charge_add]
    _ = (execute image (fuel+5) s11 regions).charge 11 := by
      rw [show fuel+6=(fuel+5)+1 by omega, store_run _ _ _ _ .x20 .x12 16 f10 a10 v10, charge_add]
    _ = (execute image (fuel+4) s12 regions).charge 12 := by
      rw [show fuel+5=(fuel+4)+1 by omega, store_run _ _ _ _ .x20 .x13 24 f11 a11 v11, charge_add]
    _ = (execute image (fuel+3) s13 regions).charge 13 := by
      rw [show fuel+4=(fuel+3)+1 by omega, store_run _ _ _ _ .x20 .x14 32 f12 a12 v12, charge_add]
    _ = (execute image (fuel+2) s14 regions).charge 14 := by
      rw [show fuel+3=(fuel+2)+1 by omega, store_run _ _ _ _ .x20 .x15 40 f13 a13 v13, charge_add]
    _ = (execute image (fuel+1) s15 regions).charge 15 := by
      rw [show fuel+2=(fuel+1)+1 by omega, store_run _ _ _ _ .x20 .x16 48 f14 a14 v14, charge_add]
    _ = (execute image fuel s16 regions).charge 16 := by
      rw [show fuel+1=(fuel+0)+1 by omega, store_run _ _ _ _ .x20 .x17 56 f15 a15 v15, charge_add]
    _ = (execute image fuel (runBlock copy8Block s) regions).charge 16 := by rfl

 theorem copy8_run (s : State) (hpc : s.pc=4096) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : ∀ i < 8, allows regions copy8Image (s.getReg .x18+BitVec.ofNat 64 (8*i)) false=true)
    (storeAllowed : ∀ i < 8, allows regions copy8Image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAligned : ∀ i < 8, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*i)) 8=true)
    (storeAligned : ∀ i < 8, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute copy8Image (16+fuel) s regions =
      (execute copy8Image fuel (runBlock copy8Block s) regions).charge 16 := by
  exact copy8_at copy8Image 0 (by decide) (by intro i hi; simp) s hpc fuel regions
    loadAllowed storeAllowed loadAligned storeAligned

#print axioms copy8_run
#print axioms copy8_memory

end HermiteSVP.Lll.MemoryCopy
