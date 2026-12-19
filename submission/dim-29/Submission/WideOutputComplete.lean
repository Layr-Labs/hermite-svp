import Submission.WideOutputLoop

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice CellLayout64 CellIo64 CellHeap64 CellControl64

theorem inv_initial (s : State) (heap base limbs j : Nat) (source : Cell)
    (sourcePtr : s.getReg .x18=source.pointer heap) (valid : Digit32Cell.Valid s (source.pointer heap) source.kind.capacity)
    (pitch : stride s=BitVec.ofNat 64 (8*limbs)) (addr : firstAddr s=outputAddress base (j*limbs)) :
    Inv s (prep s) heap base limbs j source 0 := by
  obtain ⟨current,stop,used,_,_,digits,index⟩ := prep_fields s
  obtain ⟨carry,maskEq⟩ := prep_sign s (by rw [sourcePtr];exact valid.signBit)
  rw [sourcePtr] at carry maskEq
  constructor
  · exact current.trans addr
  · rw [stop,addr,pitch,outputAddress,outputAddress,← BitVec.ofNat_add]
    congr 1
    omega
  · rw [used,sourcePtr]
    rfl
  · rw [carry]
    cases Digit32Cell.sign s (source.pointer heap) <;> decide
  · rw [carry,Nat.mul_zero,List.drop_zero,remaining_zero,shifted_zero]
    rfl
  · exact maskEq
  · rw [digits,sourcePtr]
    exact (BitVec.add_zero (source.pointer heap)).symm
  · exact index
  · intro r keep
    exact prep_reg s r (by rcases keep with rfl|rfl|rfl <;> decide)
  · intro i hi
    omega
  · intro address _
    exact congrArg (fun mem => mem address) (prep_mem s)

theorem callable (whole : Image) (regions : Option MemoryRegions) (leaf heap base n limbs j : Nat)
    (bounded : leaf+29<2^40) (placed : Placed whole leaf) (s : State)
    (pc : s.pc=pcAt leaf) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (pointer : s.getReg .x20=outputAddress base j)
    (small : n≤1024) (inside : j<n) (positive : 0<limbs) (width : limbs≤9) (geometry : heap=base+8*(n*limbs))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap)
    (source : Cell) (allocated : source.placed) (sourcePtr : s.getReg .x18=source.pointer heap)
    (write : ∀k<limbs, Digit32OutputWord.Write whole regions (outputAddress base (j*limbs+k)))
    (external : ∀k<limbs, External heap (outputAddress base (j*limbs+k))) :
    ∃ t steps cycles, Cps whole regions s t steps cycles ∧ t.pc=pcAt (leaf+29) ∧
    Realizes t heap values ∧ ControlFrame s t heap ∧
    (∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) ∧
    steps≤13+16*limbs ∧ cycles≤17+16*limbs ∧
    (∀k<limbs, t.getMem (outputAddress base (j*limbs+k))=signedLimb (values source) k) ∧
    (∀ address, (∀k<limbs, address≠outputAddress base (j*limbs+k)) → t.getMem address=s.getMem address) := by
  have pitch := stride_eq s heap base n limbs global destination dimension small (by omega) width geometry space
  have addr := firstAddr_eq s base limbs j destination pointer (by omega) pitch
  have initial := inv_initial s heap base limbs j source sourcePtr (realizes source allocated).1 pitch addr
  have readBase : Digit32FloorEntry.Read whole regions (s.getReg .x29+8) := by
    have port := ports.words 8 (by unfold scratchBytes;decide) (by decide)
    rw [global,show (8 : Word)=BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
    exact ⟨port.1,port.2.2⟩
  have readLength : Digit32FloorEntry.Read whole regions (s.getReg .x18-16) := by
    rw [sourcePtr]
    have port := ports.length source allocated
    exact ⟨port.1,port.2.2⟩
  have readSign : Digit32FloorEntry.Read whole regions (s.getReg .x18-8) := by
    rw [sourcePtr]
    have port := ports.sign source allocated
    exact ⟨port.1,port.2.2⟩
  have front := prep_at bounded placed s pc readBase readLength readSign
  have loopPC : (prep s).pc=if 0=limbs then pcAt (leaf+29) else pcAt (leaf+13) := by
    rw [ite_eq_right (by omega : ¬0=limbs),prep_pc,pc]
    exact pc_add leaf 13
  have room : base+8*(j*limbs+limbs)<2^64 := by
    have fits := Nat.mul_le_mul_right limbs (show j+1≤n from inside)
    rw [Nat.succ_mul] at fits
    unfold scratchBytes at space
    omega
  obtain ⟨t,cost,run,finish,after,controls,regs,limit,written,frame⟩ :=
    loop whole regions leaf heap base limbs j bounded placed s width room values realizes space ports
      source allocated write external limbs 0 (by omega) (prep s) loopPC initial
  exact ⟨t,13+cost,17+cost,front.trans run,finish,after,controls,regs,by omega,by omega,written,frame⟩

end HermiteSVP.Lll.WideOutput
