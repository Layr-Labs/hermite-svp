import Submission.Rank4CofactorArithmetic
import Submission.Rank4CofactorBlocks

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def accWord (s : State) : BitVec 128 := wideWord (s.getReg .x28) (s.getReg .x27)
abbrev reg128 (s : State) (r : Reg) : BitVec 128 := (s.getReg r).signExtend 128


/-- Semantic product difference at instruction 437. -/
theorem subprod_mod_437 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 437) :
    ∃ t, GuardedRuns regions s t 8 12 ∧ t.pc = pcAt 445 ∧
      accWord t = reg128 s .x18 * reg128 s .x19 - reg128 s .x21 * reg128 s .x21 ∧
      (∀ r : Reg, r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,lo,hi,_,_,_,frame,mem⟩ := subprod_437 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_sub,wide_mul_signed,wide_mul_signed]

/-- Semantic product difference at instruction 447. -/
theorem subprod_mod_447 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 447) :
    ∃ t, GuardedRuns regions s t 8 12 ∧ t.pc = pcAt 455 ∧
      accWord t = reg128 s .x21 * reg128 s .x23 - reg128 s .x19 * reg128 s .x22 ∧
      (∀ r : Reg, r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,lo,hi,_,_,_,frame,mem⟩ := subprod_447 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_sub,wide_mul_signed,wide_mul_signed]

/-- Semantic product difference at instruction 457. -/
theorem subprod_mod_457 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 457) :
    ∃ t, GuardedRuns regions s t 8 12 ∧ t.pc = pcAt 465 ∧
      accWord t = reg128 s .x21 * reg128 s .x22 - reg128 s .x18 * reg128 s .x23 ∧
      (∀ r : Reg, r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,lo,hi,_,_,_,frame,mem⟩ := subprod_457 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_sub,wide_mul_signed,wide_mul_signed]

/-- Semantic product difference at instruction 568. -/
theorem subprod_mod_568 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 568) :
    ∃ t, GuardedRuns regions s t 8 12 ∧ t.pc = pcAt 576 ∧
      accWord t = reg128 s .x18 * reg128 s .x22 - reg128 s .x19 * reg128 s .x21 ∧
      (∀ r : Reg, r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,lo,hi,_,_,_,frame,mem⟩ := subprod_568 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_sub,wide_mul_signed,wide_mul_signed]

/-- Semantic signed multiply-accumulate at instruction 472. -/
theorem cofmac_mod_472 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 472) :
    ∃ t, GuardedRuns regions s t 8 11 ∧ t.pc = pcAt 480 ∧
      accWord t = accWord s + wideWord (s.getReg .x30) (s.getReg .x29) * reg128 s .x31 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,_,_,_,lo,hi,frame,mem⟩ := cofmac_472 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_add,wide_mul_word]

/-- Semantic signed multiply-accumulate at instruction 483. -/
theorem cofmac_mod_483 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 483) :
    ∃ t, GuardedRuns regions s t 8 11 ∧ t.pc = pcAt 491 ∧
      accWord t = accWord s + wideWord (s.getReg .x30) (s.getReg .x29) * reg128 s .x31 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,_,_,_,lo,hi,frame,mem⟩ := cofmac_483 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_add,wide_mul_word]

/-- Semantic signed multiply-accumulate at instruction 494. -/
theorem cofmac_mod_494 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 494) :
    ∃ t, GuardedRuns regions s t 8 11 ∧ t.pc = pcAt 502 ∧
      accWord t = accWord s + wideWord (s.getReg .x30) (s.getReg .x29) * reg128 s .x31 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,_,_,_,lo,hi,frame,mem⟩ := cofmac_494 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_add,wide_mul_word]

/-- Semantic signed multiply-accumulate at instruction 509. -/
theorem cofmac_mod_509 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 509) :
    ∃ t, GuardedRuns regions s t 8 11 ∧ t.pc = pcAt 517 ∧
      accWord t = accWord s + wideWord (s.getReg .x30) (s.getReg .x29) * reg128 s .x31 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,_,_,_,lo,hi,frame,mem⟩ := cofmac_509 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_add,wide_mul_word]

/-- Semantic signed multiply-accumulate at instruction 520. -/
theorem cofmac_mod_520 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 520) :
    ∃ t, GuardedRuns regions s t 8 11 ∧ t.pc = pcAt 528 ∧
      accWord t = accWord s + wideWord (s.getReg .x30) (s.getReg .x29) * reg128 s .x31 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,_,_,_,lo,hi,frame,mem⟩ := cofmac_520 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_add,wide_mul_word]

/-- Semantic signed multiply-accumulate at instruction 531. -/
theorem cofmac_mod_531 {regions : MemoryRegions} {s : State} (hpc : s.pc = pcAt 531) :
    ∃ t, GuardedRuns regions s t 8 11 ∧ t.pc = pcAt 539 ∧
      accWord t = accWord s + wideWord (s.getReg .x30) (s.getReg .x29) * reg128 s .x31 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,run,pc,_,_,_,lo,hi,frame,mem⟩ := cofmac_531 (regions := regions) hpc
  refine ⟨t,run,pc,?_,frame,mem⟩
  unfold accWord
  rw [lo,hi,wide_add,wide_mul_word]

end HermiteSVP.Rank4Research
