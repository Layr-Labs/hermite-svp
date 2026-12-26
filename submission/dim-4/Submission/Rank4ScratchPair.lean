import Submission.Rank4ScratchBase
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
/-- Store the accumulator pair; the exact work addresses are the only writes. -/
theorem save_pair {regions : MemoryRegions} {s : State} {base : Word} {idx off : Nat}
    (hidx : idx+1<755) (hpc : s.pc = pcAt idx) (hb : s.getReg .x15 = base)
    (hs : ScratchSafe regions base) (hal : off % 8=0) (hhi : off+8<464)
    (h0 : expectedInstr idx = some (.base (.SD .x15 .x27 (BitVec.ofNat 12 off))))
    (h1 : expectedInstr (idx+1) = some (.base (.SD .x15 .x28 (BitVec.ofNat 12 (off+8))))) :
    ∃ t, GuardedRuns regions s t 2 2 ∧ t.pc = pcAt (idx+2) ∧
      workWide t base off = accWord s ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ workAddr base off → a ≠ workAddr base (off+8) → t.getMem a = s.getMem a) := by
  let v := (s.setMem (workAddr base off) (s.getReg .x27)).setPC (pcAt (idx+1))
  have run : GuardedRuns regions s v 1 1 :=
    step_work_sd (s := s) (idx := idx) (off := off) (rs := .x27) (by omega) hpc hb hs hal (by omega) h0
  have sp := mem_write_spec (s := s) (addr := workAddr base off) (v := s.getReg .x27)
    (p := pcAt (idx+1))
  have hv : ∀ r, v.getReg r = s.getReg r := sp.2.1
  let t := (v.setMem (workAddr base (off+8)) (v.getReg .x28)).setPC (pcAt (idx+2))
  have run' : GuardedRuns regions v t 1 1 :=
    step_work_sd (s := v) (idx := idx+1) (off := off+8) (rs := .x28) hidx rfl
      ((hv .x15).trans hb) hs (by omega) hhi h1
  have sp' := mem_write_spec (s := v) (addr := workAddr base (off+8)) (v := v.getReg .x28)
    (p := pcAt (idx+2))
  have ht : ∀ r, t.getReg r = v.getReg r := sp'.2.1
  have heq : t.getMem (workAddr base (off+8)) = s.getReg .x28 := sp'.2.2.1.trans (hv .x28)
  have hne : workAddr base off ≠ workAddr base (off+8) := workAddr_distinct base (by omega) hhi (by omega)
  have heq' : t.getMem (workAddr base off) = s.getReg .x27 :=
    (sp'.2.2.2 _ hne).trans sp.2.2.1
  refine ⟨t,run.thenDo run',rfl,?_,fun r => (ht r).trans (hv r),?_⟩
  · unfold workWide workWord accWord; rw [heq,heq']
  · intro a ha hb
    exact (sp'.2.2.2 a hb).trans (sp.2.2.2 a ha)

/-- Load the two words of a stored cofactor into x29,x30. -/
theorem load_pair {regions : MemoryRegions} {s : State} {base : Word} {idx off : Nat}
    (hidx : idx+1<755) (hpc : s.pc = pcAt idx) (hb : s.getReg .x15 = base)
    (hs : ScratchSafe regions base) (hal : off %8=0) (hhi : off+8<464)
    (h0 : expectedInstr idx = some (.base (.LD .x29 .x15 (BitVec.ofNat 12 off))))
    (h1 : expectedInstr (idx+1) = some (.base (.LD .x30 .x15 (BitVec.ofNat 12 (off+8))))) :
    ∃ t, GuardedRuns regions s t 2 2 ∧ t.pc = pcAt (idx+2) ∧
      t.getReg .x29 = workWord s base off ∧
      t.getReg .x30 = workWord s base (off+8) ∧
      (∀ r : Reg, r ≠ .x29 → r ≠ .x30 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  let v := (s.setReg .x29 (workWord s base off)).setPC (pcAt (idx+1))
  have run : GuardedRuns regions s v 1 1 := step_work_ld (s := s) (idx := idx) (off := off) (rd := .x29) (by omega) hpc hb hs hal (by omega) h0
  have sp := reg_write_spec (s := s) (rd := .x29) (v := workWord s base off)
    (p := pcAt (idx+1)) (by decide)
  let t := (v.setReg .x30 (workWord v base (off+8))).setPC (pcAt (idx+2))
  have run' : GuardedRuns regions v t 1 1 :=
    step_work_ld (s := v) (idx := idx+1) (off := off+8) (rd := .x30) hidx rfl ((sp.2.2.1 .x15 (by decide)).trans hb) hs (by omega) hhi h1
  have sp' := reg_write_spec (s := v) (rd := .x30) (v := workWord v base (off+8))
    (p := pcAt (idx+2)) (by decide)
  refine ⟨t,run.thenDo run',rfl,?_,?_,?_,?_⟩
  · exact (sp'.2.2.1 .x29 (by decide)).trans sp.2.1
  · exact sp'.2.1.trans (sp.2.2.2 _)
  · intro r hr hr'; exact (sp'.2.2.1 r hr').trans (sp.2.2.1 r hr)
  · intro a; exact (sp'.2.2.2 a).trans (sp.2.2.2 a)

/-- Clear x27 and x28 before accumulating the determinant/numerator. -/
theorem zero_acc {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx+1<755) (hpc : s.pc = pcAt idx)
    (h0 : expectedInstr idx = some (.base (.ADDI .x27 .x0 0)))
    (h1 : expectedInstr (idx+1) = some (.base (.ADDI .x28 .x0 0))) :
    ∃ t, GuardedRuns regions s t 2 2 ∧ t.pc = pcAt (idx+2) ∧ accWord t = 0#128 ∧
      (∀ r : Reg, r≠.x27 → r≠.x28 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  let v := (s.setReg .x27 0#64).setPC (pcAt (idx+1))
  have run : GuardedRuns regions s v 1 1 := step_mv (s := s) (idx := idx) (rd := .x27) (rs1 := .x0) (by omega) hpc h0 rfl
  have sp := reg_write_spec (s := s) (rd := .x27) (v := 0#64) (p := pcAt (idx+1)) (by decide)
  let t := (v.setReg .x28 0#64).setPC (pcAt (idx+2))
  have run' : GuardedRuns regions v t 1 1 := step_mv (s := v) (idx := idx+1) (rd := .x28) (rs1 := .x0) hidx rfl h1 rfl
  have sp' := reg_write_spec (s := v) (rd := .x28) (v := 0#64) (p := pcAt (idx+2)) (by decide)
  refine ⟨t,run.thenDo run',rfl,?_,?_,?_⟩
  · unfold accWord; rw [sp'.2.1, (sp'.2.2.1 .x27 (by decide)).trans sp.2.1, wide_zero]
  · intro r hr hr'; exact (sp'.2.2.1 r hr').trans (sp.2.2.1 r hr)
  · intro a; exact (sp'.2.2.2 a).trans (sp.2.2.2 a)

end HermiteSVP.Rank4Research
