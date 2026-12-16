import Submission.Digit32TrimLoop

namespace HermiteSVP.Lll.Digit32Trim
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def top (count : Nat) (s : State) : Word := s.getMem (s.getReg .x20-BitVec.ofNat 64 (8*count))
def run (count : Nat) (s : State) : State :=
  if top count s=0 then header (zero (discards count s)) else header (nonzero (discards count s))
def runSteps (count : Nat) (s : State) : Nat := 7*count+(if top count s=0 then 10 else 8)

theorem discards_getMem (count : Nat) (s : State) (address : Word) :
    (discards count s).getMem address=s.getMem address :=
  congrArg (fun m => m address) (discards_memory count s)

theorem discards_top (count : Nat) (s : State) :
    (discards count s).getMem ((discards count s).getReg .x20)=top count s := by
  rw [discards_pointer,discards_getMem]
  rfl

theorem runSteps_bound (count : Nat) (s : State) : runSteps count s≤7*count+10 := by
  unfold runSteps
  split <;> omega

theorem run_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (regions : Option MemoryRegions) (count n : Nat) (positive : 0<n) (bound : n+count<2^64)
    (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count))
    (pc : s.pc=atPC start 0) (zeroes : ZeroesBefore s count)
    (terminal : top count s=0 → n=1)
    (access : BackwardAccess outer regions (s.getReg .x20) (count+1))
    (lengthPermit : MemoryCopy.allows regions outer (s.getReg .x19-16) true=true)
    (signPermit : MemoryCopy.allows regions outer (s.getReg .x19-8) true=true)
    (lengthAligned : accessValid (s.getReg .x19-16) 8=true)
    (signAligned : accessValid (s.getReg .x19-8) 8=true) (fuel : Nat) :
    execute outer (runSteps count s+fuel) s regions=(execute outer fuel (run count s) regions).charge (runSteps count s) := by
  let t := discards count s
  have tpc : t.pc=atPC start 0 := discards_pc count n positive bound s counter start pc zeroes
  have tbase : t.getReg .x19=s.getReg .x19 := discards_register count s .x19 (by simp)
  have tcounter : t.getReg .x31=BitVec.ofNat 64 n := discards_counter count n s counter
  have tread := access count (by omega)
  have tread' : MemoryCopy.allows regions outer (t.getReg .x20) false=true ∧ accessValid (t.getReg .x20) 8=true := by
    rw [discards_pointer]
    exact tread
  have first (f : Nat) := discards_at outer start bounded codeAt regions count n positive bound s counter pc zeroes
    (by intro i hi;exact access i (by omega)) f
  by_cases topZero : top count s=0
  · have last : t.getReg .x31=1 := by rw [tcounter,terminal topZero];rfl
    have val : t.getMem (t.getReg .x20)=0 := (discards_top count s).trans topZero
    have hp := zero_pc t start tpc val last
    have base : (zero t).getReg .x19=s.getReg .x19 := (zero_register t .x19 (by simp)).trans tbase
    have ending := header_at outer start bounded codeAt (zero t) hp fuel regions
      (by rw [base];exact lengthPermit) (by rw [base];exact signPermit)
      (by rw [base];exact lengthAligned) (by rw [base];exact signAligned)
    simp only [runSteps,run,if_pos topZero]
    rw [show 7*count+10+fuel=7*count+(4+(6+fuel)) by omega,first]
    change (execute outer (4+(6+fuel)) t regions).charge (7*count)=_
    rw [zero_at outer start bounded codeAt t tpc val _ regions tread'.1 tread'.2,ending,charge_add,charge_add]
  · have val : t.getMem (t.getReg .x20)≠0 := by rw [discards_top];exact topZero
    have hp := nonzero_pc t start tpc val
    have base : (nonzero t).getReg .x19=s.getReg .x19 := (nonzero_register t .x19 (by decide)).trans tbase
    have ending := header_at outer start bounded codeAt (nonzero t) hp fuel regions
      (by rw [base];exact lengthPermit) (by rw [base];exact signPermit)
      (by rw [base];exact lengthAligned) (by rw [base];exact signAligned)
    simp only [runSteps,run,if_neg topZero]
    rw [show 7*count+8+fuel=7*count+(2+(6+fuel)) by omega,first]
    change (execute outer (2+(6+fuel)) t regions).charge (7*count)=_
    rw [nonzero_at outer start bounded codeAt t tpc _ regions tread'.1 tread'.2,ending,charge_add,charge_add]

theorem run_pc (count n : Nat) (positive : 0<n) (bound : n+count<2^64)
    (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count))
    (start : Nat) (pc : s.pc=atPC start 0) (zeroes : ZeroesBefore s count)
    (terminal : top count s=0 → n=1) : (run count s).pc=atPC start 13 := by
  have hpc := discards_pc count n positive bound s counter start pc zeroes
  by_cases h : top count s=0
  · rw [run,if_pos h,header_pc,zero_pc (discards count s) start hpc
      ((discards_top count s).trans h) (by rw [discards_counter count n s counter,terminal h];rfl)]
    exact pc_add start 7 6
  · rw [run,if_neg h,header_pc,nonzero_pc (discards count s) start hpc (by rw [discards_top];exact h)]
    exact pc_add start 7 6

theorem run_register (count : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x20,.x28,.x31]) :
    (run count s).getReg r=s.getReg r := by
  unfold run
  split
  · rw [header_register _ r (by simp_all),zero_register _ r (by simp_all),discards_register count s r (by simp_all)]
  · rw [header_register _ r (by simp_all),nonzero_register _ r (by simp_all),discards_register count s r (by simp_all)]

theorem run_pointer (count : Nat) (s : State) : (run count s).getReg .x20=s.getReg .x19 := by
  unfold run
  split
  · rw [header_pointer,zero_register _ .x19 (by simp),discards_register count s .x19 (by simp)]
  · rw [header_pointer,nonzero_register _ .x19 (by decide),discards_register count s .x19 (by simp)]

private theorem memory_headers_congr (s t : State) (same : s.mem=t.mem) (base len sign : Word) :
    ((s.setMem (base-16) len).setMem (base-8) sign).mem=
      ((t.setMem (base-16) len).setMem (base-8) sign).mem := by
  simp only [MachineState.setMem,same]

theorem run_memory (count n : Nat) (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count)) :
    (run count s).mem=((s.setMem (s.getReg .x19-16) (BitVec.ofNat 64 n)).setMem (s.getReg .x19-8)
      (signWord (top count s) (s.getReg .x28))).mem := by
  unfold run
  split
  · rw [header_memory,zero_register _ .x19 (by simp),zero_register _ .x31 (by simp),zero_register _ .x28 (by simp),zero_value,
      discards_register count s .x19 (by simp),discards_register count s .x28 (by simp),discards_counter count n s counter,discards_top]
    exact memory_headers_congr _ _ ((zero_memory (discards count s)).trans (discards_memory count s)) _ _ _
  · rw [header_memory,nonzero_register _ .x19 (by decide),nonzero_register _ .x31 (by decide),nonzero_register _ .x28 (by decide),nonzero_value,
      discards_register count s .x19 (by simp),discards_register count s .x28 (by simp),discards_counter count n s counter,discards_top]
    exact memory_headers_congr _ _ ((nonzero_memory (discards count s)).trans (discards_memory count s)) _ _ _

theorem run_fields (count n : Nat) (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count)) :
    (run count s).getMem (s.getReg .x19-16)=BitVec.ofNat 64 n ∧
    (run count s).getMem (s.getReg .x19-8)=signWord (top count s) (s.getReg .x28) :=
  header_readbacks s (run count s) (s.getReg .x19) (BitVec.ofNat 64 n)
    (signWord (top count s) (s.getReg .x28)) (run_memory count n s counter)

theorem run_frame (count n : Nat) (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count)) (address : Word)
    (apartLength : address≠s.getReg .x19-16) (apartSign : address≠s.getReg .x19-8) :
    (run count s).getMem address=s.getMem address :=
  frame_of_headers s (run count s) (s.getReg .x19) (BitVec.ofNat 64 n)
    (signWord (top count s) (s.getReg .x28)) address (run_memory count n s counter) apartLength apartSign

end HermiteSVP.Lll.Digit32Trim
