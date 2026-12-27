import Submission.Rank4DispatchGramRaw
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem workVec_same_mem {s t : State} {base : Word} {o : Nat}
    (mem : ∀ a, t.getMem a=s.getMem a) : workVec t base o=workVec s base o := by
  simp only [workVec,workWord,mem]

/-- Prefix rank two arithmetic and branch: prepare the norm and both
    forms of the inner product, then enter CVP2 or the rank-three setup. -/
theorem prefix2_dispatch {regions : MemoryRegions} {s : State} {base : Word} {r : Nat}
    (hr : 2≤r) (hr3 : r≤3)
    (pc : s.pc=pcAt 41) (hb : s.getReg .x15=base) (h13 : s.getReg .x13=BitVec.ofNat 64 r)
    (safe : ScratchSafe regions base)
    (h19 : workWord s base 72=W64 (norm4 (workVec s base 40))) :
    ∃ t, GuardedRuns regions s t 20 24 ∧
      t.pc=(if r=2 then pcAt 203 else pcAt 61) ∧
      t.getReg .x19=W64 (norm4 (workVec t base 40)) ∧
      t.getReg .x20=W64 (dot4 (workVec t base 0) (workVec t base 40)) ∧
      t.getReg .x21=W64 (2*dot4 (workVec t base 0) (workVec t base 40)) ∧
      RFrame s t [.x6,.x19,.x20,.x21,.x30,.x31] ∧ (∀ a, t.getMem a=s.getMem a) := by
  obtain ⟨u,e0,pc0,x19,x20,x21,x6,f,m⟩ := prefix2_raw pc hb safe
  have cmp : (u.getReg .x13 == u.getReg .x6)=decide (r=2) := by
    rw [f .x13 (by decide),h13,x6]
    interval_cases r <;> decide
  let t := u.setPC (if r=2 then pcAt 203 else pcAt 61)
  have e1 : GuardedRuns regions u t 1 1 := by
    by_cases h : r=2
    · simpa only [t,if_pos h] using (step_beq_true (regions:=regions) (idx:=60) (rs1:=.x13) (rs2:=.x6) (target:=pcAt 203) (by decide) pc0 rfl (by rw [cmp]; exact decide_eq_true h) (by decide))
    · simpa only [t,if_neg h] using (step_beq_false (regions:=regions) (idx:=60) (rs1:=.x13) (rs2:=.x6) (by decide) pc0 rfl (by rw [cmp]; exact decide_eq_false h))
  have vm (o : Nat) : workVec t base o=workVec s base o := workVec_same_mem m
  refine ⟨t,e0.thenDo e1,rfl,?_,?_,?_,f,m⟩
  · rw [vm]; exact x19.trans h19
  · rw [vm,vm]; exact x20
  · rw [vm,vm]; exact x21

/-- Rank-three Gram preparation and the actual jump to the exact CVP3
    procedure. All six signed Gram register identities are established. -/
theorem prefix3_dispatch {regions : MemoryRegions} {s : State} {base : Word}
    (pc : s.pc=pcAt 61) (hb : s.getReg .x15=base) (safe : ScratchSafe regions base)
    (a : s.getReg .x18=W64 (norm4 (workVec s base 0)))
    (c : s.getReg .x19=W64 (norm4 (workVec s base 40)))
    (g : s.getReg .x21=W64 (2*dot4 (workVec s base 0) (workVec s base 40)))
    (b : workWord s base 112=W64 (norm4 (workVec s base 80))) :
    ∃ t, GuardedRuns regions s t 34 42 ∧ t.pc=pcAt 374 ∧ PrefixRegs3 t base ∧
      RFrame s t [.x20,.x22,.x23,.x30,.x31] ∧ (∀ a, t.getMem a=s.getMem a) := by
  obtain ⟨u,e0,pc0,x20,x22,x23,f,m⟩ := prefix3_raw pc hb safe
  let t := u.setPC (pcAt 374)
  have e1 : GuardedRuns regions u t 1 1 :=
    step_j (idx:=94) (target:=pcAt 374) (by decide) pc0 rfl (by decide)
  have vm (o : Nat) : workVec t base o=workVec s base o := workVec_same_mem m
  refine ⟨t,e0.thenDo e1,rfl,⟨?_,?_,?_,?_,?_,?_⟩,f,m⟩
  · rw [vm]; exact (f .x18 (by decide)).trans a
  · rw [vm]; exact (f .x19 (by decide)).trans c
  · rw [vm]; exact x20.trans b
  · rw [vm,vm]; exact (f .x21 (by decide)).trans g
  · rw [vm,vm]; exact x22
  · rw [vm,vm]; exact x23

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.prefix2_dispatch
#print axioms HermiteSVP.Rank4Research.prefix3_dispatch
