import RiscvCandidate.ProgramDivSeed
import RiscvCandidate.ProgramDivCallExit
import RiscvCandidate.ProgramDivEntry

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem CallLayout.entryLayout (state : State) (layout : CallLayout state) :
    LoopLayout (divisionEntryEnd state) := by
  have frame := nestedFrame_of_sp state (divisionEntryEnd state) (divisionEntryEnd_sp state)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [divisionEntryEnd_q]; exact layout.safe .quotient
  · exact layout.safe .remainder
  · exact layout.safe .scratch
  · rw [divisionEntryEnd_d]; exact layout.safe .divisor
  · rw [divisionEntryEnd_q]; exact layout.separate .quotient .remainder trivial (by decide)
  · rw [divisionEntryEnd_q]; exact layout.separate .quotient .scratch trivial (by decide)
  · rw [divisionEntryEnd_q, divisionEntryEnd_d]
    exact layout.separate .quotient .divisor trivial (by decide)
  · exact layout.separate .remainder .scratch trivial (by decide)
  · rw [divisionEntryEnd_d]; exact (layout.separate .remainder .divisor trivial (by decide)).symm
  · rw [divisionEntryEnd_d]; exact (layout.separate .scratch .divisor trivial (by decide)).symm
  · rw [frame]; exact layout.innerSafe state
  · rw [divisionEntryEnd_q, frame]; exact layout.innerSeparate state .quotient
  · rw [frame]; exact layout.innerSeparate state .remainder
  · rw [frame]; exact layout.innerSeparate state .scratch
  · rw [divisionEntryEnd_d, frame]; exact layout.innerSeparate state .divisor
  · rw [divisionEntryEnd_n]; exact layout.safe .numerator
  · rw [divisionEntryEnd_n, divisionEntryEnd_q]
    exact (layout.separate .quotient .numerator trivial (by decide)).symm
  · rw [divisionEntryEnd_n]; exact (layout.separate .remainder .numerator trivial (by decide)).symm
  · rw [divisionEntryEnd_n]; exact (layout.separate .scratch .numerator trivial (by decide)).symm
  · rw [divisionEntryEnd_n, frame]; exact layout.innerSeparate state .numerator

structure PrefixResult (start finish : State) (negative : Bool)
    (numerator divisor outputQ outputR : List Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 896)
  quotientStored : Stores finish (start.getReg .x10) false outputQ
  remainderStored : Stores finish remainderAddress false outputR
  numeratorStored : Stores finish (start.getReg .x11) negative numerator
  divisorStored : Stores finish (start.getReg .x12) false divisor
  oneStored : Stores finish oneAddress false [1]
  quotientValue : limbValue outputQ = limbValue numerator / limbValue divisor
  remainderValue : limbValue outputR = limbValue numerator % limbValue divisor
  sp : finish.getReg .x2 = ProgramFrame144.frameBase start
  q : finish.getReg .x16 = start.getReg .x10
  n : finish.getReg .x17 = start.getReg .x11
  d : finish.getReg .x18 = start.getReg .x12
  sign : finish.getReg .x19 = if negative then 1 else 0
  intact : ProgramFrame144.Intact start finish
  memory : ∀ address, OutsideSlot address (start.getReg .x10) →
    OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
    OutsideCallStack start address → finish.getMem address = start.getMem address

theorem run_prefix (state : State) (negative : Bool) (numerator divisor : List Nat)
    (numeratorBits divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836))
    (numeratorStored : Stores state (state.getReg .x11) negative numerator)
    (divisorStored : Stores state (state.getReg .x12) false divisor)
    (oneStored : Stores state oneAddress false [1])
    (numeratorBound : limbValue numerator ≤ 2 ^ numeratorBits)
    (divisorBound : limbValue divisor ≤ 2 ^ divisorBits)
    (quotientBound : limbValue numerator / limbValue divisor ≤ 2 ^ quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506) (positive : 0 < limbValue divisor)
    (layout : CallLayout state) :
    ∃ finish steps outputQ outputR, Runs Program.image state finish steps steps ∧
      steps ≤ divisionLoopBudget numeratorBits divisorBits quotientBits + 50 + 6*(divisorBits / 32 + 1) ∧ PrefixResult state finish negative numerator divisor outputQ outputR := by
  have frame := layout.outerSafe state
  have entryRun := run_entry state divisor pc divisorStored positive
    (layout.safe .quotient) (layout.safe .numerator) (layout.safe .divisor)
    frame (layout.outerSeparate state .divisor)
  have entryPC := divisionEntryEnd_pc state divisor pc divisorStored positive
    (layout.safe .divisor) frame (layout.outerSeparate state .divisor)
  have entryN : Stores (divisionEntryEnd state)
      ((divisionEntryEnd state).getReg .x17) negative numerator := by
    rw [divisionEntryEnd_n]
    exact divisionEntryEnd_source state _ negative numerator numeratorStored
      (layout.safe .numerator) (layout.safe .quotient) (layout.safe .remainder) frame
      (layout.separate .quotient .numerator trivial (by decide)).symm
      (layout.separate .remainder .numerator trivial (by decide)).symm
      (layout.outerSeparate state .numerator)
  have entryD : Stores (divisionEntryEnd state)
      ((divisionEntryEnd state).getReg .x18) false divisor := by
    rw [divisionEntryEnd_d]
    exact divisionEntryEnd_source state _ false divisor divisorStored
      (layout.safe .divisor) (layout.safe .quotient) (layout.safe .remainder) frame
      (layout.separate .quotient .divisor trivial (by decide)).symm
      (layout.separate .remainder .divisor trivial (by decide)).symm
      (layout.outerSeparate state .divisor)
  have entryQ : Stores (divisionEntryEnd state)
      ((divisionEntryEnd state).getReg .x16) false [] := by
    rw [divisionEntryEnd_q]
    exact divisionEntryEnd_quotient state
  let entry := divisionEntryEnd state
  have entryDestination : entry.getReg .x10 = remainderAddress := divisionEntryEnd_destination state
  have entryReturn := divisionEntryEnd_return state divisor pc divisorStored positive
    (layout.safe .divisor) frame (layout.outerSeparate state .divisor)
  have entryCounter := divisionEntryEnd_counter state negative numerator numeratorStored
    (layout.safe .numerator) frame (layout.outerSeparate state .numerator)
  have divisorHasLimb : 0 < divisor.length := by
    apply List.length_pos_of_ne_nil
    intro empty
    simp [empty, limbValue] at positive
  obtain ⟨seeded, seedSteps, seedRun, seedCost, seed⟩ :=
    ProgramDivSeed.run_seed entry numerator divisor negative entryPC entryReturn entryCounter entryN entryD
      divisorHasLimb
      (by change SlotSafe ((divisionEntryEnd state).getReg .x17); rw [divisionEntryEnd_n]; exact layout.safe .numerator)
      (by change SlotSafe ((divisionEntryEnd state).getReg .x18); rw [divisionEntryEnd_d]; exact layout.safe .divisor)
      (by rw [entryDestination]; exact layout.safe .remainder)
      (by
        change SlotsDisjoint ((divisionEntryEnd state).getReg .x17) _
        rw [divisionEntryEnd_n,entryDestination]
        exact (layout.separate .remainder .numerator (by simp [CallSlot.written]) (by decide)).symm)
      (by
        change SlotsDisjoint ((divisionEntryEnd state).getReg .x18) _
        rw [divisionEntryEnd_d,entryDestination]
        exact (layout.separate .remainder .divisor (by simp [CallSlot.written]) (by decide)).symm)
  have seedRegs : LoopPreserved entry seeded := by
    intro reg member
    apply seed.stable
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  have seededSp := (seedRegs .x2 (by simp)).trans (divisionEntryEnd_sp state)
  have seededQ := (seedRegs .x16 (by simp)).trans (divisionEntryEnd_q state)
  have seededN := (seedRegs .x17 (by simp)).trans (divisionEntryEnd_n state)
  have seededD := (seedRegs .x18 (by simp)).trans (divisionEntryEnd_d state)
  have seedMemory (address : Word) (outside : OutsideSlot address remainderAddress) :
      seeded.getMem address = entry.getMem address :=
    seed.memory address (by rwa [entryDestination])
  have kept (base : Word) (sign : Bool) (digits : List Nat)
      (stored : Stores entry base sign digits) (safe : SlotSafe base)
      (apart : SlotsDisjoint base remainderAddress) : Stores seeded base sign digits := by
    apply stores_of_slot_memory entry seeded _ sign digits stored
    intro offset inside
    exact seedMemory _ (outside_of_disjoint safe (layout.safe .remainder) apart offset inside)
  have seedN : Stores seeded (seeded.getReg .x17) negative numerator := by
    rw [seedRegs .x17 (by simp)]
    apply kept _ _ _ entryN
    · change SlotSafe ((divisionEntryEnd state).getReg .x17)
      rw [divisionEntryEnd_n]
      exact layout.safe .numerator
    · change SlotsDisjoint ((divisionEntryEnd state).getReg .x17) _
      rw [divisionEntryEnd_n]
      exact (layout.separate .remainder .numerator (by simp [CallSlot.written]) (by decide)).symm
  have seedD : Stores seeded (seeded.getReg .x18) false divisor := by
    rw [seedRegs .x18 (by simp)]
    apply kept _ _ _ entryD
    · change SlotSafe ((divisionEntryEnd state).getReg .x18)
      rw [divisionEntryEnd_d]
      exact layout.safe .divisor
    · change SlotsDisjoint ((divisionEntryEnd state).getReg .x18) _
      rw [divisionEntryEnd_d]
      exact (layout.separate .remainder .divisor (by simp [CallSlot.written]) (by decide)).symm
  have seedQ : Stores seeded (seeded.getReg .x16) false [] := by
    rw [seedRegs .x16 (by simp)]
    apply kept _ _ _ entryQ
    · change SlotSafe ((divisionEntryEnd state).getReg .x16)
      rw [divisionEntryEnd_q]
      exact layout.safe .quotient
    · change SlotsDisjoint ((divisionEntryEnd state).getReg .x16) _
      rw [divisionEntryEnd_q]
      exact layout.separate .quotient .remainder (by simp [CallSlot.written]) (by decide)
  have seedR : Stores seeded remainderAddress false (seedDigits numerator divisor) := by
    simpa only [entryDestination] using seed.stored
  obtain ⟨looped, loopSteps, outputQ, outputR, loopRun, loopCost, result⟩ :=
    run_divisionLoop seeded negative numerator divisor numeratorBits divisorBits quotientBits seed.pc seedN seedQ
      seedR seedD seed.counter numeratorBound divisorBound quotientBound numRoom denRoom positive
      ((layout.entryLayout state).of_registers seedRegs)
  have loopFrame : ProgramFrame144.frameBase seeded = callFrameBase state :=
    nestedFrame_of_sp state _ seededSp
  have seedCap : seedCount numerator divisor ≤ divisorBits/32+1 := by
    have len := LimbCapacity.length_le_of_le_pow divisor divisorBits divisorStored.2.2.2.2.2.1 divisorBound
    exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans len)
  have registers (reg : Reg) (member : reg ∈ [Reg.x2, .x16, .x17, .x18, .x19]) :
      (exitEnd looped).getReg reg = seeded.getReg reg :=
    (exitEnd_registers looped reg).trans (result.registers reg member)
  have memory (address : Word) (outsideQ : OutsideSlot address (state.getReg .x10))
      (outsideR : OutsideSlot address remainderAddress)
      (outsideS : OutsideSlot address scratchAddress) (outsideFrame : OutsideCallStack state address) :
      (exitEnd looped).getMem address = state.getMem address := by
    have loopOutsideQ : OutsideSlot address (seeded.getReg .x16) := by
      rw [seededQ]
      exact outsideQ
    have loopOutsideStack : OutsideStack seeded address := by
      change Outside address (ProgramFrame144.frameBase seeded) 144
      rw [loopFrame]
      exact fun offset inside => outsideFrame offset (by omega)
    have entryOutside : ∀ i < 17,
        address ≠ wordAddress (ProgramFrame144.frameBase state) (8 * i) := by
      intro i hi
      rw [outerFrame_address]
      exact outsideFrame (144 + 8 * i) (by omega)
    rw [exitEnd_memory, result.memory address loopOutsideQ outsideR outsideS loopOutsideStack,
      seedMemory address outsideR, divisionEntryEnd_memory state address outsideQ outsideR entryOutside]
  have entryIntact := divisionEntryEnd_intact state (layout.safe .quotient)
    frame (layout.outerSeparate state .quotient)
  have intact : ProgramFrame144.Intact state (exitEnd looped) := by
    refine ⟨(registers .x2 (by simp)).trans seededSp, ?_⟩
    intro i
    rw [exitEnd_memory, result.memory _ ?_ ?_ ?_ ?_]
    · rw [seedMemory _ (layout.savedOutsideSlot state .remainder i)]
      exact entryIntact.2 i
    · rw [seededQ]
      exact layout.savedOutsideSlot state .quotient i
    · exact layout.savedOutsideSlot state .remainder i
    · exact layout.savedOutsideSlot state .scratch i
    · change Outside _ (ProgramFrame144.frameBase seeded) 144
      rw [loopFrame]
      exact layout.savedOutsideInner state i
  refine ⟨exitEnd looped, 35 + seedSteps + loopSteps + 1, outputQ, outputR,
    ((entryRun.thenDo seedRun).thenDo loopRun).thenDo (run_exit looped result.pc), by omega, ?_⟩
  refine ⟨exitEnd_pc looped result.pc result.counter, ?_,
    exitEnd_stores looped _ false outputR result.remainderStored, ?_, ?_, ?_,
    result.quotientValue, result.remainderValue,
    (registers .x2 (by simp)).trans seededSp,
    (registers .x16 (by simp)).trans seededQ,
    (registers .x17 (by simp)).trans seededN,
    (registers .x18 (by simp)).trans seededD, ?_, intact, memory⟩
  · rw [← seededQ]
    exact exitEnd_stores looped _ false outputQ result.quotientStored
  · exact layout.sourceStored state _ .numerator (by simp [CallSlot.written])
      negative numerator numeratorStored memory
  · exact layout.sourceStored state _ .divisor (by simp [CallSlot.written])
      false divisor divisorStored memory
  · exact layout.sourceStored state _ .one (by simp [CallSlot.written])
      false [1] oneStored memory
  · exact (registers .x19 (by simp)).trans ((seedRegs .x19 (by simp)).trans (divisionEntryEnd_sign state negative numerator
      numeratorStored (layout.safe .numerator) frame (layout.outerSeparate state .numerator)))

end HermiteSVP.RiscvCandidate.ProgramDiv
