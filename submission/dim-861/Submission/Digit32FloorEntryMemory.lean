import Submission.Digit32FloorEntryFacts

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory

def savedValue (s : State) : Nat → Word
  | 0 => s.getReg .x18
  | 1 => s.getReg .x19
  | 2 => s.getReg .x20
  | 3 => inputN s
  | 4 => inputM s
  | 5 => inputSign s
  | _ => 0

theorem control_ne (s : State) (fits : (s.getReg .x17).toNat+128≤2^64)
    (i j : Nat) (hi : i<16) (hj : j<16) (ne : i≠j) : control s (8*i)≠control s (8*j) :=
  Digit32Loop.word_apart (s.getReg .x17) 16 fits i j hi hj ne

theorem header_spills (s : State) (fits : (s.getReg .x17).toNat+128≤2^64)
    (i : Nat) (inside : i<6) : (headerState s).getMem (control s (8*i))=savedValue s i := by
  change (headerState s).mem (control s (8*i))=_
  rw [header_memory]
  change (headerStore s).getMem (control s (8*i))=_
  interval_cases i
  · simp only [headerStore,savedValue]
    rw [MachineState.getMem_setMem_ne (control_ne s fits 0 5 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 0 4 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 0 3 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 0 2 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 0 1 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · simp only [headerStore,savedValue]
    rw [MachineState.getMem_setMem_ne (control_ne s fits 1 5 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 1 4 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 1 3 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 1 2 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · simp only [headerStore,savedValue]
    rw [MachineState.getMem_setMem_ne (control_ne s fits 2 5 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 2 4 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 2 3 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · simp only [headerStore,savedValue]
    rw [MachineState.getMem_setMem_ne (control_ne s fits 3 5 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 3 4 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · simp only [headerStore,savedValue]
    rw [MachineState.getMem_setMem_ne (control_ne s fits 4 5 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · simp only [headerStore,savedValue]
    rw [MachineState.getMem_setMem_eq]

theorem normalize_frame (s : State) (address : Word)
    (apart : ∀ off∈[64,72,80],address≠control s off) :
    (normalizeState s).getMem address=s.getMem address := by
  change (normalizeState s).mem address=_
  rw [normalize_memory]
  change (normalizeStore s).getMem address=_
  rw [normalizeStore,MachineState.getMem_setMem_ne (apart 80 (by simp)),
    MachineState.getMem_setMem_ne (apart 72 (by simp)),MachineState.getMem_setMem_ne (apart 64 (by simp))]

theorem normalize_spills (s : State) (fits : (s.getReg .x17).toNat+128≤2^64) :
    (normalizeState s).getMem (control s 64)=uPointer s ∧
    (normalizeState s).getMem (control s 72)=vPointer s ∧
    (normalizeState s).getMem (control s 80)=qPointer s := by
  have memory (address : Word) : (normalizeState s).getMem address=(normalizeStore s).getMem address :=
    congrArg (fun mem => mem address) (normalize_memory s)
  constructor
  · rw [memory,normalizeStore,MachineState.getMem_setMem_ne (control_ne s fits 8 10 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (control_ne s fits 8 9 (by decide) (by decide) (by decide)),MachineState.getMem_setMem_eq]
  · constructor
    · rw [memory,normalizeStore,MachineState.getMem_setMem_ne (control_ne s fits 9 10 (by decide) (by decide) (by decide)),MachineState.getMem_setMem_eq]
    · rw [memory,normalizeStore,MachineState.getMem_setMem_eq]

theorem ready_frame (s : State) (address : Word) (apart : address≠control s 48) :
    (readyState s).getMem address=s.getMem address := by
  change (readyState s).mem address=_
  rw [ready_memory]
  exact MachineState.getMem_setMem_ne apart

theorem ready_spill (s : State) : (readyState s).getMem (control s 48)=s.getReg .x10 := by
  change (readyState s).mem (control s 48)=_
  rw [ready_memory]
  exact MachineState.getMem_setMem_eq

theorem direct_written (s : State) : (directJump s).getMem (s.getReg .x20)=s.getReg .x2 := by
  change (directJump s).mem (s.getReg .x20)=_
  rw [directJump_memory]
  exact MachineState.getMem_setMem_eq

theorem direct_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (directJump s).getMem address=s.getMem address := by
  change (directJump s).mem address=_
  rw [directJump_memory]
  exact MachineState.getMem_setMem_ne apart

def Frame (s t : State) (ctrl output : Word) : Prop :=
  ∀ address,address≠output → (∀ i<16,address≠ctrl+BitVec.ofNat 64 (8*i)) → t.getMem address=s.getMem address

theorem Frame.refl (s : State) (ctrl output : Word) : Frame s s ctrl output := by
  intro address _ _
  rfl

theorem Frame.trans {s t u : State} {ctrl output : Word}
    (first : Frame s t ctrl output) (second : Frame t u ctrl output) : Frame s u ctrl output := by
  intro address out scratch
  exact (second address out scratch).trans (first address out scratch)

theorem Frame.of_mem {s t : State} (same : t.mem=s.mem) (ctrl output : Word) : Frame s t ctrl output := by
  intro address _ _
  exact congrArg (fun mem => mem address) same

theorem header_allFrame (s : State) (output : Word) : Frame s (headerState s) (s.getReg .x17) output := by
  intro address _ scratch
  apply header_frame
  intro off member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact scratch 0 (by decide)
  · exact scratch 1 (by decide)
  · exact scratch 2 (by decide)
  · exact scratch 3 (by decide)
  · exact scratch 4 (by decide)
  · exact scratch 5 (by decide)

theorem normalize_allFrame (s : State) (output : Word) : Frame s (normalizeState s) (s.getReg .x17) output := by
  intro address _ scratch
  apply normalize_frame
  intro off member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact scratch 8 (by decide)
  · exact scratch 9 (by decide)
  · exact scratch 10 (by decide)

theorem ready_allFrame (s : State) (output : Word) : Frame s (readyState s) (s.getReg .x17) output := by
  intro address _ scratch
  exact ready_frame s address (scratch 6 (by decide))

theorem direct_allFrame (s : State) (ctrl : Word) : Frame s (directJump s) ctrl (s.getReg .x20) := by
  intro address apart _
  exact direct_frame s address apart

end HermiteSVP.Lll.Digit32FloorEntry
