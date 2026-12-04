import RiscvCandidate.ProgramRadixHigh

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub regSetReg regSetMem memSetMem regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def DigitStable (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x2,.x6,.x10,.x11,.x12,.x13,.x16,.x17,.x18,.x19,.x20,.x23,.x24,.x27],
    t.getReg reg=s.getReg reg

theorem DigitStable.trans {s t u : State} (a : DigitStable s t) (b : DigitStable t u) :
    DigitStable s u := fun reg member => (b reg member).trans (a reg member)

def OutsideWindow (addr base : Word) (start width : Nat) : Prop :=
  ∀ j < width, addr≠limbAddress base (start+j)

structure RepairOnce (s t : State) (start quotient raw high : Nat)
    (low divisor : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if raw=0 then 1281 else 1303))
  estimate : t.getReg .x21=BitVec.ofNat 64 (quotient-1)
  lower : DigitsFrom t (s.getReg .x10) start low
  upper : t.getMem (limbAddress (s.getReg .x10) (start+low.length))=BitVec.ofNat 64 high
  stable : DigitStable s t
  memory : ∀ addr, OutsideWindow addr (s.getReg .x10) start (divisor.length+1) → t.getMem addr=s.getMem addr

theorem run_addbackOnce (s : State) (start quotient high : Nat) (low divisor : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1281))
    (quotientReg : s.getReg .x21=BitVec.ofNat 64 quotient) (quotientFits : quotient<limbBase)
    (quotientPositive : 0<quotient)
    (divisorLength : s.getReg .x23=BitVec.ofNat 64 divisor.length)
    (divisorPositive : 0<divisor.length) (capacity : start+divisor.length<256)
    (same : low.length=divisor.length) (lowValid : ValidLimbs low) (divisorValid : ValidLimbs divisor)
    (highValid : high<limbBase) (mask : s.getReg .x24=4294967295#64)
    (window : s.getReg .x27=wordAddress (s.getReg .x10) (8*start))
    (lo : DigitsFrom s (s.getReg .x10) start low)
    (hi : s.getMem (limbAddress (s.getReg .x10) (start+low.length))=BitVec.ofNat 64 high)
    (den : DigitsFrom s (s.getReg .x18) 0 divisor)
    (denSafe : SlotSafe (s.getReg .x18)) (rSafe : SlotSafe (s.getReg .x10))
    (apart : SlotsDisjoint (s.getReg .x18) (s.getReg .x10)) :
    let added := addLimbs low divisor 0
    let top := high+added.2
    ∃ t, Runs Program.image s t (11*divisor.length+11) (11*divisor.length+11) ∧
      RepairOnce s t start quotient (top/limbBase) (top%limbBase) added.1 divisor := by
  dsimp only
  let added := addLimbs low divisor 0
  let total := high+added.2
  obtain ⟨ready,setupRun,setup⟩ := run_correctionSetup s pc
  have position : CorrectionPosition ready (s.getReg .x18) (s.getReg .x10) divisor low start 0 0 := by
    refine ⟨?_,?_,?_,?_,setup.carry,(setup.stable _ (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans mask,?_,?_⟩
    · have nonempty : low.length≠0 := by omega
      simpa [nonempty] using setup.pc
    · simpa [wordAddress] using setup.divisor
    · exact setup.output.trans window
    · rw [setup.remaining,divisorLength,same]
    · intro j inside; rw [setup.memory,lo j inside]
    · intro j inside; rw [setup.memory,den j inside]
  obtain ⟨scanned,scanRun,scan⟩ := run_correctionScan ready _ _ low divisor start 0 0 same
    (by omega) (by omega) lowValid divisorValid (by decide) denSafe rSafe apart position
  have highAddress : scanned.getReg .x30+16=limbAddress (s.getReg .x10) (start+low.length) := by
    rw [scan.output,pointer_limb]
  have doesNotHit (j : Nat) (inside : j<low.length) :
      limbAddress (s.getReg .x10) (start+low.length)≠limbAddress (s.getReg .x10) (start+j) :=
    slotLimb_distinct rSafe _ _ (by unfold Program.limbCapacity; omega)
      (by unfold Program.limbCapacity; omega) (by omega)
  have highWord : scanned.getMem (scanned.getReg .x30+16)=BitVec.ofNat 64 high := by
    rw [highAddress,scan.memory _ doesNotHit,setup.memory,hi]
  have corrected := addLimbs_correct low divisor 0 same lowValid divisorValid (by decide)
  have safe : accessValid (scanned.getReg .x30+16) 8=true := by
    rw [highAddress]
    exact slotLimb_access rSafe _ (by unfold Program.limbCapacity; omega)
  have maskAfter := (scan.stable .x24 (by decide)).trans
    ((setup.stable .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans mask)
  obtain ⟨finish,highRun,after⟩ := run_highCorrection scanned high added.2 scan.pc highWord
    scan.carryReg maskAfter highValid corrected.2.2.1 safe
  refine ⟨finish,?_,after.pc,?_,?_,?_,?_,?_⟩
  · simpa only [same,Nat.add_assoc,Nat.add_comm 5 (11*divisor.length),show 5+6=11 by decide] using
      (setupRun.thenDo scanRun).thenDo highRun
  · rw [after.stable .x21 (by decide) (by decide),scan.stable .x21 (by decide),setup.estimate,quotientReg]
    exact wordSub (Nat.succ_le_of_lt quotientPositive) (quotientFits.trans (by decide))
  · intro j inside
    have index : j<low.length := inside.trans_eq corrected.2.1
    rw [after.memory,highAddress,if_neg (doesNotHit j index).symm]
    exact scan.written j inside
  · rw [corrected.2.1,after.memory,highAddress,if_pos rfl]
  · intro reg member
    have inScan : reg∈[Reg.x2,.x6,.x10,.x11,.x12,.x13,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27] := by
      fin_cases member <;> decide
    have different : ∀ other ∈ [Reg.x7,.x8,.x21,.x29,.x30,.x31,.x25], reg≠other := by
      intro other otherMember
      fin_cases member <;> fin_cases otherMember <;> decide
    exact (after.stable reg (different _ (by decide)) (different _ (by decide))).trans
      ((scan.stable reg inScan).trans (setup.stable reg (different _ (by decide)) (different _ (by decide))
        (different _ (by decide)) (different _ (by decide)) (different _ (by decide))))
  · intro addr outside
    have lowFrame (j : Nat) (inside : j<low.length) : addr≠limbAddress (s.getReg .x10) (start+j) :=
      outside j (by omega)
    have highFrame : addr≠limbAddress (s.getReg .x10) (start+low.length) := outside low.length (by omega)
    rw [after.memory,highAddress,if_neg highFrame,scan.memory addr lowFrame,setup.memory]

structure RepairState (s : State) (start value guess high borrow : Nat)
    (low divisor : List Nat) : Prop where
  pc : s.pc=BitVec.ofNat 64 (4096+4*(if borrow=0 then 1303 else 1281))
  quotient : s.getReg .x21=BitVec.ofNat 64 guess
  factorFits : guess<limbBase
  count : s.getReg .x23=BitVec.ofNat 64 divisor.length
  pointer : s.getReg .x27=wordAddress (s.getReg .x10) (8*start)
  mask : s.getReg .x24=4294967295#64
  lowStored : DigitsFrom s (s.getReg .x10) start low
  highStored : s.getMem (limbAddress (s.getReg .x10) (start+low.length))=BitVec.ofNat 64 high
  lowLength : low.length=divisor.length
  lowValid : ValidLimbs low
  highValid : high<limbBase
  borrowValid : borrow<2
  exactValue : limbValue (low++[high])+guess*limbValue divisor =
    value+limbBase^(divisor.length+1)*borrow

structure Repaired (s t : State) (start value : Nat) (divisor remainder : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1303)
  quotient : t.getReg .x21=BitVec.ofNat 64 (value/limbValue divisor)
  stored : DigitsFrom t (s.getReg .x10) start remainder
  length : remainder.length=divisor.length+1
  valid : ValidLimbs remainder
  value : limbValue remainder=value%limbValue divisor
  stable : DigitStable s t
  memory : ∀ addr, OutsideWindow addr (s.getReg .x10) start (divisor.length+1) → t.getMem addr=s.getMem addr

private theorem append_window_digit {s : State} {base : Word} {start : Nat}
    {low : List Nat} {high : Nat}
    (lower : DigitsFrom s base start low)
    (upper : s.getMem (limbAddress base (start+low.length))=BitVec.ofNat 64 high) :
    DigitsFrom s base start (low++[high]) := by
  intro i inside
  by_cases ilow : i<low.length
  · rw [List.getElem?_append_left ilow]
    exact lower i ilow
  · have top : i=low.length := by simp at inside; omega
    subst i
    simpa [List.getElem?_append_right] using upper

theorem run_repairWindow (s : State) (start value guess high borrow correctionCap : Nat)
    (low divisor : List Nat) (initial : RepairState s start value guess high borrow low divisor)
    (dPositive : 0<limbValue divisor) (dWidth : 0<divisor.length)
    (space : start+divisor.length<256) (dValid : ValidLimbs divisor)
    (dStored : DigitsFrom s (s.getReg .x18) 0 divisor)
    (dSafe : SlotSafe (s.getReg .x18)) (rSafe : SlotSafe (s.getReg .x10))
    (apart : SlotsDisjoint (s.getReg .x18) (s.getReg .x10))
    (lower : value/limbValue divisor≤guess) (upper : guess≤value/limbValue divisor+correctionCap) :
    ∃ t steps remainder, Runs Program.image s t steps steps ∧
      steps≤correctionCap*(11*divisor.length+11) ∧ Repaired s t start value divisor remainder := by
  induction correctionCap generalizing s guess high borrow low with
  | zero =>
    have guessEq : guess=value/limbValue divisor := by omega
    have valid : ValidLimbs (low++[high]) := by
      intro x h
      rcases List.mem_append.mp h with h | h
      · exact initial.lowValid x h
      · simpa [(List.mem_singleton.mp h)] using initial.highValid
    have len : (low++[high]).length=divisor.length+1 := by simp [initial.lowLength]
    have fits : limbValue (low++[high])<limbBase^(divisor.length+1) := by
      simpa only [len] using limbValue_lt_pow _ valid
    have identity := initial.exactValue
    rw [guessEq] at identity
    have noBorrow := QuotientEstimate.borrow_zero_of_exact_quotient _ _ _ _ _ fits identity
    have exact : limbValue (low++[high])=value%limbValue divisor := by
      have target := Nat.div_add_mod value (limbValue divisor)
      rw [Nat.mul_comm,add_comm] at target
      simp only [noBorrow,mul_zero,add_zero] at identity
      omega
    exact ⟨s,0,low++[high],Runs.zero _ _,by simp,by simpa [noBorrow] using initial.pc,
      initial.quotient.trans (congrArg _ guessEq),
      append_window_digit initial.lowStored initial.highStored,len,valid,exact,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ cap ih =>
    have loValid := initial.lowValid
    have hiValid := initial.highValid
    have same := initial.lowLength
    have valid : ValidLimbs (low++[high]) := by
      intro x h
      rcases List.mem_append.mp h with h | h
      · exact loValid x h
      · simpa [(List.mem_singleton.mp h)] using hiValid
    have len : (low++[high]).length=divisor.length+1 := by simp [same]
    let modulus := limbBase^(divisor.length+1)
    have fits : limbValue (low++[high]) < modulus := by
      simpa only [modulus,len] using limbValue_lt_pow _ valid
    have dSmall : limbValue divisor < modulus :=
      (limbValue_lt_pow _ dValid).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have repair := QuotientEstimate.radix_repair_step value (limbValue divisor) guess
      (limbValue (low++[high])) modulus borrow dPositive dSmall fits initial.borrowValid lower initial.exactValue
    by_cases done : borrow=0
    · rw [if_pos done] at repair
      exact ⟨s,0,low++[high],Runs.zero _ _,Nat.zero_le _,by simpa [done] using initial.pc,
        initial.quotient.trans (congrArg _ repair.1),
        append_window_digit initial.lowStored initial.highStored,len,valid,repair.2,fun _ _ => rfl,fun _ _ => rfl⟩
    · rw [if_neg done] at repair
      obtain ⟨next,run,step⟩ := run_addbackOnce s start guess high low divisor
        (by simpa [done] using initial.pc) initial.quotient initial.factorFits repair.1 initial.count
        dWidth space same loValid dValid hiValid initial.mask initial.pointer initial.lowStored
        initial.highStored dStored dSafe rSafe apart
      let added := addLimbs low divisor 0
      let top := high+added.2
      let nextBorrow := 1-top/limbBase
      let highNext := top%limbBase
      have carryEq : (limbValue (low++[high])+limbValue divisor)/modulus=top/limbBase := by
        simpa only [modulus,same] using QuotientEstimate.add_back_carry low divisor high same loValid dValid hiValid
      have carryBit : top/limbBase<2 := carryEq ▸ repair.2.1
      have nextSpec := add_repair_spec low divisor high same loValid dValid hiValid
      have rPointer := step.stable .x10 (by decide)
      have dPointer := step.stable .x18 (by decide)
      have addSpec := addLimbs_correct low divisor 0 same loValid dValid (by decide)
      have dNext (j : Nat) (index : j<divisor.length) :
          next.getMem (limbAddress (next.getReg .x18) (0+j))=BitVec.ofNat 64 (divisor[j]?.getD 0) := by
        rw [dPointer,step.memory, dStored j index]
        intro i active
        exact wordAddress_separate dSafe rSafe apart (16+8*(0+j)) (16+8*(start+i))
          (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)
      have ready : RepairState next start value (guess-1) highNext nextBorrow added.1 divisor := by
        refine ⟨?_,step.estimate,(Nat.sub_le _ _).trans_lt initial.factorFits,?_,?_,?_,?_,?_,
          addSpec.2.1.trans same,addSpec.1,Nat.mod_lt _ (by decide),(Nat.sub_le _ _).trans_lt (by decide : 1<2),?_⟩
        · have afterPC : next.pc=BitVec.ofNat 64 (4096+4*(if top/limbBase=0 then 1281 else 1303)) := step.pc
          rw [afterPC]
          by_cases noCarry : top/limbBase=0
          · simp [nextBorrow,noCarry]
          · have one : top/limbBase=1 :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp carryBit) (Nat.pos_of_ne_zero noCarry)
            simp [nextBorrow,one]
        · exact (step.stable .x23 (by decide)).trans initial.count
        · rw [step.stable .x27 (by decide),rPointer]; exact initial.pointer
        · exact (step.stable .x24 (by decide)).trans initial.mask
        · simpa only [rPointer] using step.lower
        · simpa only [rPointer] using step.upper
        · rw [nextSpec.2.2,same]
          rw [carryEq] at repair
          exact repair.2.2.2
      obtain ⟨finish,steps,remainder,tailRun,tailCost,result⟩ :=
        ih next (guess-1) highNext nextBorrow added.1 ready dNext (by rwa [dPointer])
          (by rwa [rPointer]) (by rwa [dPointer,rPointer]) repair.2.2.1 (by omega)
      refine ⟨finish,_,remainder,run.thenDo tailRun,?_,result.pc,result.quotient,?_,result.length,
        result.valid,result.value,step.stable.trans result.stable,?_⟩
      · calc
          (11*divisor.length+11)+steps ≤ (11*divisor.length+11)+cap*(11*divisor.length+11) :=
            Nat.add_le_add_left tailCost _
          _ = (cap+1)*(11*divisor.length+11) := by ring
      · simpa only [rPointer] using result.stored
      · intro addr outside
        rw [result.memory addr (by rwa [rPointer]),step.memory addr outside]

end HermiteSVP.RiscvCandidate.RadixDivision
