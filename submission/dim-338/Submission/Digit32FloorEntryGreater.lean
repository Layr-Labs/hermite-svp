import Submission.Digit32FloorEntryWordMath

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory Digit32MemorySplice
variable {whole : Image} {regions : Option MemoryRegions} {start heap n m : Nat} {s t : State} {negative : Bool}

def greaterState (t : State) (shift : Nat) : State :=
  readyState (Scan.state shift (normalizeState t))

theorem greater_register (t : State) (shift : Nat) (r : Reg)
    (apart : r∉[.x3,.x4,.x5,.x10,.x11,.x20,.x21,.x24,.x25,.x26]) :
    (greaterState t shift).getReg r=t.getReg r := by
  exact (ready_register _ r (by simp_all)).trans
    ((Scan.state_register shift _ r (by simp_all)).trans (normalize_register t r (by simp_all)))

theorem greater_normalized_register (t : State) (shift : Nat) (r : Reg)
    (apart : r∉[.x3,.x10,.x11,.x20,.x21]) :
    (greaterState t shift).getReg r=(normalizeState t).getReg r := by
  exact (ready_register _ r (by simp_all)).trans (Scan.state_register shift _ r (by simp_all))

theorem greater_exit (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start)
    (basic : Basic s t n m negative) (pc : t.pc=pcAt start 37)
    (greater : magnitudeD s m<magnitudeA s n) :
    Greater start s (greaterState t (normalizationShift (topD s m).toNat)) n m negative ∧
    Cps whole regions t (greaterState t (normalizationShift (topD s m).toNat))
      (4*normalizationShift (topD s m).toNat+23) ∧
    4*normalizationShift (topD s m).toNat+23≤147 := by
  let shift := normalizationShift (topD s m).toNat
  let prepared := normalizeState t
  let swept := Scan.state shift prepared
  let done := greaterState t shift
  have baseEq := basic.keep .x17 (by simp [Kept])
  have ctrlEq (off : Nat) : control t off=control s off := by simp only [control,baseEq]
  have prep17 : prepared.getReg .x17=s.getReg .x17 :=
    (normalize_register t .x17 (by simp)).trans baseEq
  have sweep17 : swept.getReg .x17=s.getReg .x17 :=
    (Scan.state_register shift prepared .x17 (by decide)).trans prep17
  have sweepCtrl (off : Nat) : control swept off=control s off := by simp only [control,sweep17]
  have currentFit : (t.getReg .x17).toNat+128≤2^64 := by rw [baseEq];exact input.control_space
  have preparedFrame : Frame s prepared (s.getReg .x17) (s.getReg .x20) := by
    have frame := normalize_allFrame t (s.getReg .x20)
    rw [baseEq] at frame
    exact basic.frame.trans frame
  have sweptFrame : Frame s swept (s.getReg .x17) (s.getReg .x20) :=
    preparedFrame.trans (Frame.of_mem (Scan.state_memory shift prepared) _ _)
  have finalFrame : Frame s done (s.getReg .x17) (s.getReg .x20) := by
    have frame := ready_allFrame swept (s.getReg .x20)
    rw [sweep17] at frame
    exact sweptFrame.trans frame
  have topEq : prepared.getReg .x3=topD s m := by
    rw [normalize_top,divisorTopAddress,basic.denominator,last_address _ m input.mPositive,
      basic.keep .x19 (by simp [Kept]),
      input.sourceD_mem prepared preparedFrame (m-1) (by have p:=input.mPositive;omega)]
    rfl
  have topSpec := input.topD_spec
  have shiftSpec := normalizationShift_spec (topD s m).toNat topSpec.1 topSpec.2
  have progress : Scan.Progress prepared (topD s m).toNat 0 := by
    refine ⟨?_,(normalize_scan t).1,(normalize_scan t).2⟩
    simpa using topEq
  have scanRun := Scan.run whole start bounded placed regions prepared (topD s m).toNat 0 shift
    topSpec.1 topSpec.2 (by simp [shift]) progress (normalize_pc t start pc)
  have normalizedSafe : StraightExecution.Safe whole regions normalizeBlock t := by
    apply normalize_safe whole regions t
    · rw [basic.denominator,last_address _ m input.mPositive,basic.keep .x19 (by simp [Kept])]
      exact input.mRead (m-1) (by have p:=input.mPositive;omega)
    · intro off member
      change Write whole regions (control t off)
      rw [ctrlEq]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      · exact input.control_write 8 (by decide)
      · exact input.control_write 9 (by decide)
      · exact input.control_write 10 (by decide)
  have readySafe : StraightExecution.Safe whole regions readyBlock swept := by
    apply ready_safe whole regions swept
    change Write whole regions (control swept 48)
    rw [sweepCtrl]
    exact input.control_write 6 (by decide)
  have run : Cps whole regions t done (4*shift+23) := by
    have joined := (normalize_cps whole start bounded placed regions t pc normalizedSafe).trans
      (scanRun.1.trans (ready_cps whole start bounded placed regions swept scanRun.2.1 readySafe))
    have cost : 18+(4*shift+1+4)=4*shift+23 := by omega
    rw [cost] at joined
    exact joined
  have finalShift : done.getReg .x10=BitVec.ofNat 64 shift :=
    (ready_register swept .x10 (by simp)).trans scanRun.2.2
  have sweepMemory (address : Word) : swept.getMem address=prepared.getMem address :=
    congrArg (fun mem => mem address) (Scan.state_memory shift prepared)
  have finalControl (i : Nat) (hi : i<16) (ne : i≠6) :
      done.getMem (control s (8*i))=prepared.getMem (control s (8*i)) := by
    apply Eq.trans (ready_frame swept _ ?_) (sweepMemory _)
    rw [sweepCtrl]
    exact control_ne s input.control_space i 6 hi (by decide) ne
  have saved (i : Nat) (hi : i<6) : done.getMem (control s (8*i))=savedValue s i := by
    rw [finalControl i (by omega) (by omega)]
    apply Eq.trans (normalize_frame t _ ?_) (basic.spills i hi)
    intro off member
    rw [ctrlEq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact control_ne s input.control_space i 8 (by omega) (by decide) (by omega)
    · exact control_ne s input.control_space i 9 (by omega) (by decide) (by omega)
    · exact control_ne s input.control_space i 10 (by omega) (by decide) (by omega)
  have pointerU : uPointer t=uPointer s := ctrlEq 128
  have pointerV : vPointer t=vPointer s := ctrlEq 144179336
  have pointerQ : qPointer t=qPointer s := ctrlEq 288358536
  have pu : prepared.getReg .x24=uPointer s := (normalize_pointers t).1.trans pointerU
  have pv : prepared.getReg .x25=vPointer s := (normalize_pointers t).2.1.trans pointerV
  have pq : prepared.getReg .x26=qPointer s := (normalize_pointers t).2.2.trans pointerQ
  have spills := normalize_spills t currentFit
  rw [ctrlEq 64,ctrlEq 72,ctrlEq 80,pointerU,pointerV,pointerQ] at spills
  have common : Common s done n m negative := by
    refine ⟨?_,?_,finalFrame,input.sourceA_frame done finalFrame,input.sourceD_frame done finalFrame,saved⟩
    · intro r member
      apply (greater_register t shift r ?_).trans (basic.keep r ?_)
      all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      all_goals rcases member with rfl|rfl|rfl|rfl <;> simp [Kept]
    · exact (greater_register t shift .x28 (by simp)).trans basic.sign
  refine ⟨?_,run,by dsimp [shift] at *;omega⟩
  refine {
    toCommon := common
    pc := ready_pc swept start (scanRun.2.1)
    greater := greater
    ordered := input.ordered greater
    source := (greater_register t shift .x18 (by simp)).trans (basic.keep .x18 (by simp [Kept]))
    numerator := (greater_register t shift .x22 (by simp)).trans basic.numerator
    denominator := (greater_register t shift .x23 (by simp)).trans basic.denominator
    u := (greater_normalized_register t shift .x24 (by simp)).trans pu
    v := (greater_normalized_register t shift .x25 (by simp)).trans pv
    q := (greater_normalized_register t shift .x26 (by simp)).trans pq
    shift := finalShift
    zero := (ready_values swept).1
    count := ?_
    destination := ?_
    small := ?_
    shiftSpill := ?_
    uSpill := ?_
    vSpill := ?_
    qSpill := ?_ }
  · exact (ready_values swept).2.2.trans
      ((Scan.state_register shift prepared .x22 (by decide)).trans
        ((normalize_register t .x22 (by simp)).trans basic.numerator))
  · exact (ready_values swept).2.1.trans ((Scan.state_register shift prepared .x24 (by decide)).trans pu)
  · rw [finalShift,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [shift];omega)]
    exact shiftSpec.1
  · have result := ready_spill swept
    rw [sweepCtrl 48] at result
    exact result.trans (ready_register swept .x10 (by simp)).symm
  · exact (finalControl 8 (by decide) (by decide)).trans spills.1
  · exact (finalControl 9 (by decide) (by decide)).trans spills.2.1
  · exact (finalControl 10 (by decide) (by decide)).trans spills.2.2

end HermiteSVP.Lll.Digit32FloorEntry
