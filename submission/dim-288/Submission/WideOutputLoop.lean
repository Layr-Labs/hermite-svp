import Submission.WideOutputRound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice CellLayout64 CellIo64 CellHeap64 CellControl64

theorem loop (whole : Image) (regions : Option MemoryRegions) (leaf heap base limbs j : Nat)
    (bounded : leaf+29<2^40) (placed : Placed whole leaf) (s : State)
    (width : limbs≤9) (room : base+8*(j*limbs+limbs)<2^64)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap)
    (source : Cell) (allocated : source.placed)
    (write : ∀k<limbs, Digit32OutputWord.Write whole regions (outputAddress base (j*limbs+k)))
    (external : ∀k<limbs, External heap (outputAddress base (j*limbs+k)))
    (count k : Nat) (total : k+count=limbs) (t : State)
    (pc : t.pc=if k=limbs then pcAt (leaf+29) else pcAt (leaf+13))
    (initial : Inv s t heap base limbs j source k) :
    ∃ u cost, Cps whole regions t u cost cost ∧ u.pc=pcAt (leaf+29) ∧
    Realizes u heap values ∧ ControlFrame s u heap ∧
    (∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → u.getReg r=s.getReg r) ∧ cost≤16*count ∧
    (∀i<limbs, u.getMem (outputAddress base (j*limbs+i))=signedLimb (values source) i) ∧
    (∀ address, (∀i<limbs, address≠outputAddress base (j*limbs+i)) → u.getMem address=s.getMem address) := by
  have valid := (realizes source allocated).1
  have value : Digit32Cell.value s (source.pointer heap)=values source := (realizes source allocated).2
  induction count generalizing k t with
  | zero =>
    have done : k=limbs := by omega
    subst k
    rw [ite_eq_left rfl] at pc
    refine ⟨t,0,?_,pc,?_,initial.controls space le_rfl external,
      initial.retained,by omega,?_,initial.frame⟩
    · intro fuel
      simp only [Nat.zero_add,charge_zero]
    · intro cell placedCell
      have unchanged := initial.internal space le_rfl external cell placedCell
      have old := realizes cell placedCell
      exact ⟨unchanged.valid old.1,(unchanged.value old.1).trans old.2⟩
    · intro i hi
      rw [←value]
      exact initial.written i hi
  | succ count ih =>
    have inside : k<limbs := by omega
    rw [ite_eq_right (by omega : k≠limbs)] at pc
    have internal := initial.internal space (by omega) external source allocated
    obtain ⟨u,steps,packRun,stepBound,packPC,kept,packed⟩ :=
      pack_at bounded placed (regions:=regions) t pc (source.pointer heap) (2*k)
        (Digit32Cell.usedLength s (source.pointer heap)) (by omega) initial.digits initial.index initial.used
        (ports.read source allocated _ valid.fits)
    rw [internal.read _ valid.fits] at packed
    have prepared := initial.keep kept
    have advance := prepared.advance inside room valid packed
    have finishRun := jump_at bounded placed (regions:=regions) u packPC
      (by rw [prepared.current];exact write k inside)
    have branch := prepared.branch inside room leaf packPC
    obtain ⟨final,cost,execution,exitPC,heapReal,controls,regs,limit,written,frame⟩ :=
      ih (k+1) (by omega) (jump u) branch advance
    exact ⟨final,(steps+8)+cost,(packRun.trans finishRun).trans execution,exitPC,
      heapReal,controls,regs,by omega,written,frame⟩

end HermiteSVP.Lll.WideOutput
