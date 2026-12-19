import Submission.CellImage64Decoded
import Submission.CellBody64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.CellSizeIndex64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellLayout64

def firstBlock : List Instr := [.LD .x21 .x29 24,.LD .x31 .x29 32,.SUB .x21 .x21 .x31,
  .ADDI .x21 .x21 (-1),.SD .x29 .x21 40]
def lastBlock : List Instr := [.ADDI .x21 .x21 1,.SD .x29 .x21 96]
def first (s : State) : State := runBlock firstBlock s
def state (s : State) : State := runBlock lastBlock (first s)
def difference (s : State) : Word := s.getMem (s.getReg .x29+24)-s.getMem (s.getReg .x29+32)

theorem first_register (s : State) (r : Reg) (apart : r∉[.x21,.x31]) :
    (first s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem state_register (s : State) (r : Reg) (apart : r∉[.x21,.x31]) :
    (state s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl

theorem first_result (s : State) : (first s).getReg .x21=difference s-1 := by
  change difference s+signExtend12 (-1 : BitVec 12)=difference s-1
  exact (BitVec.sub_eq_add_neg (difference s) (1#64)).symm

theorem first_memory (s : State) : (first s).mem=(s.setMem (s.getReg .x29+40) (difference s-1)).mem := by
  unfold first firstBlock runBlock
  change (s.setMem (s.getReg .x29+40) (difference s+signExtend12 (-1 : BitVec 12))).mem=_
  have negative : difference s+signExtend12 (-1 : BitVec 12)=difference s-1 :=
    (BitVec.sub_eq_add_neg (difference s) (1#64)).symm
  rw [negative]

theorem last_memory (s : State) : (runBlock lastBlock s).mem=(s.setMem (s.getReg .x29+96) (s.getReg .x21+1)).mem := rfl

theorem state_memory (s : State) : (state s).mem=((first s).setMem (s.getReg .x29+96) (difference s)).mem := by
  rw [state,last_memory]
  rw [first_register s .x29 (by decide),first_result,BitVec.sub_add_cancel]

theorem difference_value (s : State) (heap k u : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kValue : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (uValue : s.getMem (slotAddress heap 4)=BitVec.ofNat 64 u) (inside : u<k) :
    difference s=BitVec.ofNat 64 (k-u) := by
  have kAddress : s.getReg .x29+24=slotAddress heap 3 := control_relative s heap 3 base
  have uAddress : s.getReg .x29+32=slotAddress heap 4 := control_relative s heap 4 base
  rw [difference,kAddress,uAddress,kValue,uValue]
  have split : BitVec.ofNat 64 k=BitVec.ofNat 64 (k-u)+BitVec.ofNat 64 u := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  rw [split,BitVec.add_sub_cancel]

theorem first_pc (s : State) : (first s).pc=s.pc+20 :=
  block_pc firstBlock (SignedControl.advances_of_all _ (by rfl)) s

theorem state_pc (s : State) : (state s).pc=s.pc+28 := by
  have h := block_pc lastBlock (SignedControl.advances_of_all _ (by rfl)) (first s)
  rw [first_pc] at h
  change (state s).pc=s.pc+20+8 at h
  rw [h]
  bv_omega

private theorem load (whole : Image) (regions : Option MemoryRegions) (heap : Nat)
    (ports : CellPorts64.Access whole regions heap) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (reg : Reg) (slot : Nat) (small : slot < 64) :
    instructionMemoryAllowed regions whole s (.base (.LD reg .x29 (immediate slot)))=true ∧
    ordinaryStep s (.base (.LD reg .x29 (immediate slot)))=some (execInstrBr s (.LD reg .x29 (immediate slot))) := by
  apply Digit32FloorEntry.load_ok
  rw [slot_address s heap slot base small]
  exact CellIo64.control_read ports slot small

private theorem storeWord (whole : Image) (regions : Option MemoryRegions) (heap : Nat)
    (ports : CellPorts64.Access whole regions heap) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (reg : Reg) (slot : Nat) (small : slot < 64) :
    instructionMemoryAllowed regions whole s (.base (.SD .x29 reg (immediate slot)))=true ∧
    ordinaryStep s (.base (.SD .x29 reg (immediate slot)))=some (execInstrBr s (.SD .x29 reg (immediate slot))) := by
  apply Digit32FloorEntry.store_ok
  rw [slot_address s heap slot base small]
  exact (ports.words (8*slot) (by unfold scratchBytes;omega) (by omega)).2

theorem first_safe (whole : Image) (regions : Option MemoryRegions) (heap : Nat)
    (ports : CellPorts64.Access whole regions heap) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    Safe whole regions firstBlock s := by
  have h0 := load whole regions heap ports s base .x21 3 (by decide)
  let t1 := execInstrBr s (.LD .x21 .x29 24)
  have h1 := load whole regions heap ports t1 base .x31 4 (by decide)
  let t2 := execInstrBr t1 (.LD .x31 .x29 32)
  have h2 := FixedMemorySafety.pure_ok whole regions t2 (.SUB .x21 .x21 .x31) rfl
  let t3 := execInstrBr t2 (.SUB .x21 .x21 .x31)
  have h3 := FixedMemorySafety.pure_ok whole regions t3 (.ADDI .x21 .x21 (-1)) rfl
  let t4 := execInstrBr t3 (.ADDI .x21 .x21 (-1))
  have h4 := storeWord whole regions heap ports t4 base .x21 5 (by decide)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩

theorem last_safe (whole : Image) (regions : Option MemoryRegions) (heap : Nat)
    (ports : CellPorts64.Access whole regions heap) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    Safe whole regions lastBlock s := by
  have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x21 .x21 1) rfl
  let t1 := execInstrBr s (.ADDI .x21 .x21 1)
  have h1 := storeWord whole regions heap ports t1 base .x21 12 (by decide)
  exact ⟨h0.1,h0.2,h1.1,h1.2,True.intro⟩

theorem run_at (regions : Option MemoryRegions) (heap : Nat) (ports : CellPorts64.Access CellImage64.image regions heap)
    (s : State) (pc : s.pc=pcAt 1084) (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    Cps CellImage64.image regions s (state s) 7 7 := by
  have firstRun : Cps CellImage64.image regions s (first s) 5 5 := by
    intro fuel
    exact block_at firstBlock (SignedControl.advances_of_all _ (by rfl)) CellImage64.image 1084 (by decide)
      (CellImage64.decoded_slice _ _ firstBlock (by rfl)) s pc fuel regions (first_safe _ _ heap ports s base)
  have nextPC : (first s).pc=pcAt 1089 := by rw [first_pc,pc];rfl
  have lastRun : Cps CellImage64.image regions (first s) (state s) 2 2 := by
    intro fuel
    exact block_at lastBlock (SignedControl.advances_of_all _ (by rfl)) CellImage64.image 1089 (by decide)
      (CellImage64.decoded_slice _ _ lastBlock (by rfl)) (first s) nextPC fuel regions
      (last_safe _ _ heap ports (first s) ((first_register s .x29 (by decide)).trans base))
  exact firstRun.trans lastRun

theorem last_register (s : State) (r : Reg) (apart : r≠.x21) :
    (runBlock lastBlock s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl

theorem complete_at (regions : Option MemoryRegions) (heap k u : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1084) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kValue : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (uValue : s.getMem (slotAddress heap 4)=BitVec.ofNat 64 u) (inside : u<k)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellBody64.Result CellImage64.image regions 1091 heap s (state s) values 7 7 ∧
      (state s).getMem (slotAddress heap 5)=BitVec.ofNat 64 (k-u-1) ∧
      (state s).getMem (slotAddress heap 12)=BitVec.ofNat 64 (k-u) := by
  have firstStored : (first s).mem=(s.setMem (slotAddress heap 5) (difference s-1)).mem := by
    rw [first_memory,show s.getReg .x29+40=slotAddress heap 5 from control_relative s heap 5 base]
  have lastStored : (state s).mem=((first s).setMem (slotAddress heap 12) (difference s)).mem := by
    rw [state_memory,show s.getReg .x29+96=slotAddress heap 12 from control_relative s heap 12 base]
  have firstRealizes := stored_realizes firstStored space (by decide) realizes
  have finalRealizes := stored_realizes lastStored space (by decide) firstRealizes
  have firstControls := stored_controls firstStored space (by decide) [5,12] (by simp)
  have lastControls := stored_controls lastStored space (by decide) [5,12] (by simp)
  have controls := firstControls.trans lastControls
  have value := difference_value s heap k u base kValue uValue inside
  have minusOne : BitVec.ofNat 64 (k-u)-(1#64)=BitVec.ofNat 64 (k-u-1) := by
    have split : BitVec.ofNat 64 (k-u)=BitVec.ofNat 64 (k-u-1)+(1#64) := by
      change _=BitVec.ofNat 64 (k-u-1)+BitVec.ofNat 64 1
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    rw [split,BitVec.add_sub_cancel]
  have firstValue : (first s).getMem (slotAddress heap 5)=difference s-1 := by
    rw [read_memory firstStored]
    exact MachineState.getMem_setMem_eq
  have lowerValue : (state s).getMem (slotAddress heap 5)=BitVec.ofNat 64 (k-u-1) := by
    rw [stored_frame lastStored _ (slots_apart heap 5 12 space (by decide) (by decide) (by decide)),firstValue,value]
    exact minusOne
  have upperValue : (state s).getMem (slotAddress heap 12)=BitVec.ofNat 64 (k-u) := by
    rw [read_memory lastStored,MachineState.getMem_setMem_eq,value]
  refine ⟨⟨run_at regions heap ports s pc base,?_,finalRealizes,?_,?_⟩,lowerValue,upperValue⟩
  · rw [state_pc,pc];rfl
  · intro slot member
    have small : slot<64 := by simp only [CellBody64.slots,List.mem_cons,List.not_mem_nil,or_false] at member;omega
    have kept : slot∉[5,12] := by simp only [CellBody64.slots,List.mem_cons,List.not_mem_nil,or_false] at member;simp only [List.mem_cons,List.not_mem_nil,or_false];omega
    exact controls slot small kept
  · intro r kept
    exact state_register s r (by rcases kept with rfl|rfl <;> decide)

theorem persistent (heap : Nat) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (space : heap+scratchBytes ≤ 2^64) : Persistent s (state s) heap [5,12] := by
  have firstStored : (first s).mem=(s.setMem (slotAddress heap 5) (difference s-1)).mem := by
    rw [first_memory,show s.getReg .x29+40=slotAddress heap 5 from control_relative s heap 5 base]
  have lastStored : (state s).mem=((first s).setMem (slotAddress heap 12) (difference s)).mem := by
    rw [state_memory,show s.getReg .x29+96=slotAddress heap 12 from control_relative s heap 12 base]
  have firstControls := stored_controls firstStored space (by decide) [5,12] (by simp)
  have lastControls := stored_controls lastStored space (by decide) [5,12] (by simp)
  exact ⟨fun r kept => state_register s r (by rcases kept with rfl|rfl <;> decide),firstControls.trans lastControls⟩

end HermiteSVP.Lll.CellSizeIndex64
