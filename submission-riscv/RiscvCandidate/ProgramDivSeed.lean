import RiscvCandidate.ProgramDivSeedHead
import RiscvCandidate.ProgramDivSeedMath
import RiscvCandidate.ProgramDivBodyCommon

/-! The divider loads the leading limbs that are strictly shorter than its divisor. -/
namespace HermiteSVP.RiscvCandidate.ProgramDivSeed
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
open ProgramDiv (seedCount seedSkip seedDigits seedDigits_length seedDigits_valid seedDigits_canonical)
open ProgramDivBody (Outside stores_of_slot_memory outside_of_disjoint)

set_option maxRecDepth 4000
set_option maxHeartbeats 400000

private theorem limbAt (base : Word) (i : Nat) :
    wordAddress base (8*i) + 16 = limbAddress base i := by
  unfold wordAddress limbAddress
  rw [BitVec.add_assoc]
  change base + (BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 16) = _
  rw [← BitVec.ofNat_add, Nat.add_comm]

private theorem nextWord (base : Word) (i : Nat) :
    wordAddress base (8*i) + 8 = wordAddress base (8*(i+1)) := by
  unfold wordAddress
  rw [BitVec.add_assoc]
  change base + (BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 8) = _
  rw [← BitVec.ofNat_add, Nat.mul_succ]

private theorem source_access {base : Word} (safe : SlotSafe base) {i : Nat} (small : i < 256) :
    accessValid (limbAddress base i) 8 = true :=
  slotLimb_access safe i small

private theorem limb_distinct {base : Word} (safe : SlotSafe base) {i j : Nat}
    (hi : i < 256) (hj : j < 256) (ne : i ≠ j) :
    limbAddress base i ≠ limbAddress base j := by
  intro equal
  have eq := (wordAddress_injective (bytes := 4096) safe (16+8*i) (16+8*j) (by omega) (by omega)).mp equal
  omega

private theorem header_distinct {base : Word} (safe : SlotSafe base) {i offset : Nat}
    (inside : i < 256) (header : offset ≤ 8) :
    wordAddress base offset ≠ limbAddress base i := by
  intro equal
  have eq := (wordAddress_injective (bytes := 4096) safe offset (16+8*i) (by omega) (by omega)).mp equal
  omega

def Copied (state : State) (numerator : List Nat) (skip count : Nat) : Prop :=
  ∀ i, i < count →
    state.getMem (limbAddress (state.getReg .x10) i) = BitVec.ofNat 64 (numerator[skip+i]?.getD 0)

private structure CopyPosition (state : State) (numerator : List Nat)
    (negative : Bool) (skip count remaining : Nat) : Prop where
  total : skip+count+remaining = numerator.length
  pc : state.pc = BitVec.ofNat 64 (4096+4*(if remaining=0 then 949 else 943))
  counter : state.getReg .x5 = BitVec.ofNat 64 remaining
  source : state.getReg .x7 = wordAddress (state.getReg .x17) (8*(skip+count))
  dest : state.getReg .x8 = wordAddress (state.getReg .x10) (8*count)
  stored : Stores state (state.getReg .x17) negative numerator
  sourceSafe : SlotSafe (state.getReg .x17)
  destSafe : SlotSafe (state.getReg .x10)
  apart : SlotsDisjoint (state.getReg .x17) (state.getReg .x10)
  copied : Copied state numerator skip count

private structure CopyAdvance (state : State) (numerator : List Nat)
    (negative : Bool) (skip count remaining : Nat) : Prop where
  run : Runs Program.image state (copyEnd state) 6 6
  next : CopyPosition (copyEnd state) numerator negative skip (count+1) remaining
  stable : Stable state (copyEnd state)
  counter : (copyEnd state).getReg .x20 = state.getReg .x20
  memory : ∀ address, address ≠ limbAddress (state.getReg .x10) count →
    (copyEnd state).getMem address = state.getMem address

private theorem copy_advance {state : State} {numerator : List Nat} {negative : Bool}
    {skip count remaining : Nat}
    (position : CopyPosition state numerator negative skip count (remaining+1)) :
    CopyAdvance state numerator negative skip count remaining := by
  obtain ⟨total,pc,rem,source,dest,stored,sourceSafe,destSafe,apart,before⟩ := position
  have room : numerator.length ≤ 256 := stored.2.2.1
  have sourceAddress : state.getReg .x7 + 16 = limbAddress (state.getReg .x17) (skip+count) := by
    exact (congrArg (· + 16) source).trans (limbAt _ _)
  have destAddress : state.getReg .x8 + 16 = limbAddress (state.getReg .x10) count := by
    exact (congrArg (· + 16) dest).trans (limbAt _ _)
  have startPc : state.pc = BitVec.ofNat 64 (4096+4*943) := by simpa using pc
  have step := run_copy_step state startPc
    (by rw [sourceAddress]; exact source_access sourceSafe (by omega))
    (by rw [destAddress]; exact source_access destSafe (by omega))
  let next := copyEnd state
  have fields := copy_fields state remaining startPc rem (by omega)
  have src := fields.2.2.2.2.2.1 .x17 (by simp)
  have dst := fields.2.2.2.2.2.1 .x10 (by simp)
  have mem := fields.2.2.2.2.2.2
  rw [sourceAddress,destAddress] at mem
  have nextStored : Stores next (next.getReg .x17) negative numerator := by
    rw [src]
    apply stores_of_slot_memory state next _ negative numerator stored
    intro offset inside
    have different : wordAddress (state.getReg .x17) offset ≠ limbAddress (state.getReg .x10) count :=
      wordAddress_separate (firstBytes := 4096) (secondBytes := 4096) sourceSafe destSafe apart
        offset (16+8*count) inside (by omega)
    rw [mem, if_neg different]
  have nextCopied : Copied next numerator skip (count+1) := by
    intro i hi
    rw [dst,mem]
    by_cases same : i=count
    · subst i
      have reflexive : limbAddress (state.getReg .x10) count =
          limbAddress (state.getReg .x10) count := rfl
      rw [if_pos reflexive]
      have value := stored.2.2.2.2.2.2 ⟨skip+count,by omega⟩
      simpa only [List.getElem?_eq_getElem (by omega : skip+count < numerator.length),
        Option.getD_some] using value
    · rw [if_neg (limb_distinct destSafe (by omega) (by omega) same)]
      exact before i (by omega)
  have sourceNext : next.getReg .x7 = wordAddress (next.getReg .x17) (8*(skip+(count+1))) := by
    rw [src,fields.2.2.1,source,nextWord,Nat.add_assoc]
  have destNext : next.getReg .x8 = wordAddress (next.getReg .x10) (8*(count+1)) := by
    rw [dst,fields.2.2.2.1,dest,nextWord]
  have nextTotal : skip+(count+1)+remaining = numerator.length := by omega
  have nextSourceSafe : SlotSafe (next.getReg .x17) := by rw [src]; exact sourceSafe
  have nextDestSafe : SlotSafe (next.getReg .x10) := by rw [dst]; exact destSafe
  have nextApart : SlotsDisjoint (next.getReg .x17) (next.getReg .x10) := by rw [src,dst]; exact apart
  refine ⟨step, ⟨nextTotal,fields.1,fields.2.1,sourceNext,destNext,nextStored,
      nextSourceSafe,nextDestSafe,nextApart,nextCopied⟩, fields.2.2.2.2.2.1,
      fields.2.2.2.2.1, ?_⟩
  intro address outside
  rw [mem,if_neg outside]

private theorem run_copies (numerator : List Nat) (negative : Bool) (skip remaining : Nat) :
    ∀ (state : State) (count : Nat), CopyPosition state numerator negative skip count remaining →
      ∃ finish, Runs Program.image state finish (6*remaining) (6*remaining) ∧
        finish.pc = BitVec.ofNat 64 (4096+4*949) ∧
        Copied finish numerator skip (count+remaining) ∧ Stable state finish ∧
        finish.getReg .x20 = state.getReg .x20 ∧
        (∀ address, (∀ i, i < numerator.length → address ≠ limbAddress (state.getReg .x10) i) →
          finish.getMem address = state.getMem address) := by
  induction remaining with
  | zero =>
    intro state count position
    exact ⟨state, Runs.zero _ _, by simpa using position.pc, by simpa using position.copied,
      fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | succ remaining ih =>
    intro state count position
    have step := copy_advance position
    let next := copyEnd state
    obtain ⟨finish,run,done,allCopied,kept,counter,other⟩ := ih next (count+1) step.next
    refine ⟨finish,?_,done,?_,step.stable.trans kept,counter.trans step.counter,?_⟩
    · have steps : 6*(remaining+1) = 6 + 6*remaining := by omega
      rw [steps]
      exact step.run.thenDo run
    · have cells : count+1+remaining = count+(remaining+1) := by omega
      rw [← cells]
      exact allCopied
    · intro address outside
      have framed : ∀ i, i < numerator.length →
          address ≠ limbAddress (next.getReg .x10) i := by
        intro i inside
        rw [step.stable .x10 (by simp)]
        exact outside i inside
      exact (other address framed).trans (step.memory address
        (outside count (by have total := position.total; omega)))

structure SeedResult (start finish : State) (numerator divisor : List Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*868)
  stored : Stores finish (start.getReg .x10) false (seedDigits numerator divisor)
  counter : finish.getReg .x20 = BitVec.ofNat 64 (32 * seedSkip numerator divisor)
  stable : Stable start finish
  memory : ∀ address, Outside address (start.getReg .x10) 4096 →
    finish.getMem address = start.getMem address

theorem run_seed (state : State) (numerator divisor : List Nat) (negative : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*930))
    (returnAddress : state.getReg .x1 = BitVec.ofNat 64 (4096+4*868))
    (counter : state.getReg .x20 = BitVec.ofNat 64 (32 * numerator.length))
    (num : Stores state (state.getReg .x17) negative numerator)
    (den : Stores state (state.getReg .x18) false divisor)
    (denNonempty : 0 < divisor.length)
    (numSafe : SlotSafe (state.getReg .x17)) (denSafe : SlotSafe (state.getReg .x18))
    (destSafe : SlotSafe (state.getReg .x10))
    (numApart : SlotsDisjoint (state.getReg .x17) (state.getReg .x10))
    (denApart : SlotsDisjoint (state.getReg .x18) (state.getReg .x10)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 14 + 6*seedCount numerator divisor ∧ SeedResult state finish numerator divisor := by
  have numLen : numerator.length ≤ 256 := num.2.2.1
  have denLen : divisor.length ≤ 256 := den.2.2.1
  let smaller := decide (divisor.length-1 < numerator.length)
  have countAddress' : state.getReg .x18 + 8#64 ≠ state.getReg .x10 := by
    simpa only [wordAddress,BitVec.add_zero] using
      wordAddress_separate (firstBytes := 4096) (secondBytes := 4096) denSafe destSafe denApart 8 0 (by decide) (by decide)
  have countAddress : state.getReg .x18 + 8 ≠ state.getReg .x10 := by
    rw [show (8 : Word) = 8#64 by decide]
    exact countAddress'
  have shifted : state.getReg .x20 >>> 5 = BitVec.ofNat 64 numerator.length := by
    rw [counter,wordReadCount numLen]
  have denMinus : state.getMem (state.getReg .x18+8) - 1 = BitVec.ofNat 64 (divisor.length-1) := by
    rw [den.2.1]
    rw [show (1 : Word) = BitVec.ofNat 64 1 by decide]
    exact wordSub (a := divisor.length) (b := 1) (by omega) (by omega)
  have comparison : ((state.getMem (state.getReg .x18 + 8))-1).ult (state.getReg .x20 >>> 5) = smaller := by
    rw [denMinus,shifted,wordLess (by omega) numLen]
  have selected := run_select state smaller pc comparison countAddress denSafe destSafe
  obtain ⟨nextPc,nextCount,nextWhole,sign,nextStable,nextMem⟩ :=
    select_fields state smaller pc comparison countAddress
  let next := selectEnd state smaller
  let count := seedCount numerator divisor
  let skip := seedSkip numerator divisor
  have countWithin : count ≤ numerator.length := min_le_left _ _
  have total : skip + count = numerator.length := Nat.sub_add_cancel countWithin
  have countReg : next.getReg .x5 = BitVec.ofNat 64 count := by
    rw [nextCount,denMinus,shifted]
    by_cases small : divisor.length-1 < numerator.length
    · simp [smaller,count,seedCount,small,Nat.min_eq_right small.le]
    · simp [smaller,count,seedCount,small,Nat.min_eq_left (by omega : numerator.length ≤ divisor.length-1)]
  have nextDest : next.getReg .x10 = state.getReg .x10 := nextStable .x10 (by simp)
  have beginRun := run_begin next nextPc (by rwa [nextDest])
  obtain ⟨readyPc,readyCounter,readyCount,readySource,readyDest,readyStable,readyMem⟩ :=
    begin_fields next numerator.length count nextPc (nextWhole.trans shifted) countReg numLen countWithin
  let ready := beginEnd next
  have prepStable := nextStable.trans readyStable
  have destReady : ready.getReg .x10 = state.getReg .x10 := prepStable .x10 (by simp)
  have numReady : ready.getReg .x17 = state.getReg .x17 := prepStable .x17 (by simp)
  have prepMem (address : Word) (outside : Outside address (state.getReg .x10) 4096) :
      ready.getMem address = state.getMem address := by
    have signApart : address ≠ state.getReg .x10 := by
      simpa only [wordAddress,BitVec.add_zero] using outside 0 (by decide)
    have countApart : address ≠ state.getReg .x10+8 := outside 8 (by decide)
    rw [readyMem,nextDest,if_neg countApart,nextMem _ signApart]
  have sourceStored : Stores ready (ready.getReg .x17) negative numerator := by
    rw [numReady]
    apply stores_of_slot_memory state ready _ negative numerator num
    intro offset inside
    exact prepMem _ (outside_of_disjoint numSafe destSafe numApart offset inside)
  obtain ⟨copied,copyRun,copiedPc,copiedDigits,copiedStable,copiedCounter,copiedMem⟩ :=
    run_copies numerator negative skip count ready 0
      ⟨by simpa using total, readyPc, readyCount,
        by rw [readyStable .x17 (by simp),Nat.add_zero]; exact readySource,
        by simpa only [wordAddress,Nat.mul_zero,BitVec.add_zero] using
          readyDest.trans (readyStable .x10 (by simp)).symm,
        sourceStored, by rwa [numReady], by rwa [destReady], by rwa [numReady,destReady],
        by intro i hi; omega⟩
  have allStable := prepStable.trans copiedStable
  have returnFields := return_fields copied
    ((allStable .x1 (by simp)).trans returnAddress)
  have shape := seedDigits_length numerator divisor
  have selectedCost : (selectInstructions smaller).length ≤ 6 := by
    cases smaller <;> decide
  refine ⟨returnEnd copied, (selectInstructions smaller).length + 7 + 6*count + 1,
    ((selected.thenDo beginRun).thenDo copyRun).thenDo (run_return copied copiedPc),
    by change _ ≤ 14 + 6*count; omega, returnFields.1, ?_, ?_, ?_, ?_⟩
  · have countWord : (returnEnd copied).getMem (state.getReg .x10+8) = BitVec.ofNat 64 count := by
      rw [returnFields.2.2,copiedMem _ ?_,readyMem,nextDest,if_pos rfl]
      intro i hi
      rw [destReady]
      exact header_distinct destSafe (offset := 8) (by omega) (by decide)
    have signWord : (returnEnd copied).getMem (state.getReg .x10) = 0 := by
      rw [returnFields.2.2,copiedMem _ ?_,readyMem,nextDest,if_neg]
      · exact sign
      · intro equal
        have converted : wordAddress (state.getReg .x10) 0 = wordAddress (state.getReg .x10) 8 := by
          rw [show (8 : Word) = 8#64 by decide] at equal
          simpa only [wordAddress, BitVec.add_zero] using equal
        exact (by decide : (0 : Nat) ≠ 8)
          ((wordAddress_injective (bytes := 4096) destSafe 0 8 (by decide) (by decide)).mp converted)
      · intro i hi
        rw [destReady]
        simpa only [wordAddress,BitVec.add_zero] using
          header_distinct destSafe (by omega : i < 256) (by decide : 0 ≤ 8)
    refine ⟨signWord, by rwa [shape], by rw [shape]; exact countWithin.trans numLen,
      seedDigits_valid numerator divisor num.2.2.2.1, fun _ => rfl,
      seedDigits_canonical numerator divisor num.2.2.2.2.2.1, ?_⟩
    intro i
    have within : i.val < count := Nat.lt_of_lt_of_le i.isLt shape.le
    have actual := copiedDigits i.val (by omega)
    rw [allStable .x10 (by simp)] at actual
    rw [returnFields.2.2,actual]
    apply congrArg (BitVec.ofNat 64)
    have h : skip+i.val < numerator.length := by omega
    rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact (List.getElem_drop (xs := numerator) (i := skip) (j := i.val) (h := i.isLt)).symm
  · rw [returnFields.2.1,copiedCounter,readyCounter]
    rfl
  · intro reg member
    exact (returnFields.2.1 reg).trans (allStable reg member)
  · intro location outside
    rw [returnFields.2.2,copiedMem _ ?_,prepMem _ outside]
    intro i hi
    rw [destReady]
    exact outside (16+8*i) (by omega)

end HermiteSVP.RiscvCandidate.ProgramDivSeed
