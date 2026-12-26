import Submission.Rank4SwapWord
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
/-- The five-word (four coordinates plus cached squared norm) record
    swap, through its actual return jump. -/
theorem swap_records {regions : MemoryRegions} {s : State} {base : Word}
    {l r retIdx : Nat} (hpc : s.pc=pcAt 128)
    (hl : s.getReg .x6=workAddr base l) (hr : s.getReg .x8=workAddr base r)
    (ret : s.getReg .x1=pcAt retIdx) (hret : retIdx<755)
    (safe : ScratchSafe regions base) (hl8 : l%8=0) (hr8 : r%8=0)
    (hlmax : l+32<464) (hrmax : r+32<464) (adj : r=l+40) :
    ∃ t, GuardedRuns regions s t 21 21 ∧ t.pc=pcAt retIdx ∧ RFrame s t [.x30,.x31] ∧
      (∀ j ∈ ([0,8,16,24,32] : List Nat), workWord t base (l+j)=workWord s base (r+j) ∧ workWord t base (r+j)=workWord s base (l+j)) ∧
      MFrame s t base [l+0,r+0,l+8,r+8,l+16,r+16,l+24,r+24,l+32,r+32] := by
  obtain ⟨s1,e1,p1,f1,a1,b1,m1⟩ := swap_word_block (idx:=128) (j:=0)
    (by decide) hpc hl hr safe (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
  have hl1 := (f1 .x6 (by decide)).trans hl
  have hr1 := (f1 .x8 (by decide)).trans hr
  obtain ⟨s2,e2,p2,f2,a2,b2,m2⟩ := swap_word_block (idx:=132) (j:=8)
    (by decide) p1 hl1 hr1 safe (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
  have hl2 := (f2 .x6 (by decide)).trans hl1
  have hr2 := (f2 .x8 (by decide)).trans hr1
  obtain ⟨s3,e3,p3,f3,a3,b3,m3⟩ := swap_word_block (idx:=136) (j:=16)
    (by decide) p2 hl2 hr2 safe (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
  have hl3 := (f3 .x6 (by decide)).trans hl2
  have hr3 := (f3 .x8 (by decide)).trans hr2
  obtain ⟨s4,e4,p4,f4,a4,b4,m4⟩ := swap_word_block (idx:=140) (j:=24)
    (by decide) p3 hl3 hr3 safe (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
  have hl4 := (f4 .x6 (by decide)).trans hl3
  have hr4 := (f4 .x8 (by decide)).trans hr3
  obtain ⟨s5,e5,p5,f5,a5,b5,m5⟩ := swap_word_block (idx:=144) (j:=32)
    (by decide) p4 hl4 hr4 safe (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
  have rf : RFrame s s5 [.x30,.x31] := by
    intro reg hh
    rw [f5 reg hh,f4 reg hh,f3 reg hh,f2 reg hh,f1 reg hh]
  let t := s5.setPC (pcAt retIdx)
  have rt : GuardedRuns regions s5 t 1 1 := step_jalr_ret (by decide) hret p5 rfl ((rf .x1 (by decide)).trans ret)
  have read_other {u v : State} {j k : Nat} (mf : MFrame u v base [l+j,r+j])
      (hj : j≤32) (hk : k≤32) (jn : j≠k) :
      workWord v base (l+k)=workWord u base (l+k) ∧ workWord v base (r+k)=workWord u base (r+k) := by
    constructor <;> apply mf.read (by omega) (by intro o ho; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho; rcases ho with rfl|rfl <;> omega) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] <;> omega
  have mf : MFrame s s5 base [l+0,r+0,l+8,r+8,l+16,r+16,l+24,r+24,l+32,r+32] :=
    m1.comp m2 |>.comp m3 |>.comp m4 |>.comp m5
  refine ⟨t,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo rt,rfl,rf,?_,mf⟩
  intro j hj
  change workWord s5 base (l+j)=workWord s base (r+j) ∧ workWord s5 base (r+j)=workWord s base (l+j)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · rw [(read_other (k:=0) m5 (by decide) (by decide) (by decide)).1,(read_other (k:=0) m5 (by decide) (by decide) (by decide)).2,
        (read_other (k:=0) m4 (by decide) (by decide) (by decide)).1,(read_other (k:=0) m4 (by decide) (by decide) (by decide)).2,
        (read_other (k:=0) m3 (by decide) (by decide) (by decide)).1,(read_other (k:=0) m3 (by decide) (by decide) (by decide)).2,
        (read_other (k:=0) m2 (by decide) (by decide) (by decide)).1,(read_other (k:=0) m2 (by decide) (by decide) (by decide)).2,a1,b1]
    exact ⟨rfl,rfl⟩
  · rw [(read_other (k:=8) m5 (by decide) (by decide) (by decide)).1,(read_other (k:=8) m5 (by decide) (by decide) (by decide)).2,
        (read_other (k:=8) m4 (by decide) (by decide) (by decide)).1,(read_other (k:=8) m4 (by decide) (by decide) (by decide)).2,
        (read_other (k:=8) m3 (by decide) (by decide) (by decide)).1,(read_other (k:=8) m3 (by decide) (by decide) (by decide)).2,a2,b2,
        (read_other (k:=8) m1 (by decide) (by decide) (by decide)).1,(read_other (k:=8) m1 (by decide) (by decide) (by decide)).2]
    exact ⟨rfl,rfl⟩
  · rw [(read_other (k:=16) m5 (by decide) (by decide) (by decide)).1,(read_other (k:=16) m5 (by decide) (by decide) (by decide)).2,
        (read_other (k:=16) m4 (by decide) (by decide) (by decide)).1,(read_other (k:=16) m4 (by decide) (by decide) (by decide)).2,a3,b3,
        (read_other (k:=16) m2 (by decide) (by decide) (by decide)).1,(read_other (k:=16) m2 (by decide) (by decide) (by decide)).2,
        (read_other (k:=16) m1 (by decide) (by decide) (by decide)).1,(read_other (k:=16) m1 (by decide) (by decide) (by decide)).2]
    exact ⟨rfl,rfl⟩
  · rw [(read_other (k:=24) m5 (by decide) (by decide) (by decide)).1,(read_other (k:=24) m5 (by decide) (by decide) (by decide)).2,a4,b4,
        (read_other (k:=24) m3 (by decide) (by decide) (by decide)).1,(read_other (k:=24) m3 (by decide) (by decide) (by decide)).2,
        (read_other (k:=24) m2 (by decide) (by decide) (by decide)).1,(read_other (k:=24) m2 (by decide) (by decide) (by decide)).2,
        (read_other (k:=24) m1 (by decide) (by decide) (by decide)).1,(read_other (k:=24) m1 (by decide) (by decide) (by decide)).2]
    exact ⟨rfl,rfl⟩
  · rw [a5,b5,
        (read_other (k:=32) m4 (by decide) (by decide) (by decide)).1,(read_other (k:=32) m4 (by decide) (by decide) (by decide)).2,
        (read_other (k:=32) m3 (by decide) (by decide) (by decide)).1,(read_other (k:=32) m3 (by decide) (by decide) (by decide)).2,
        (read_other (k:=32) m2 (by decide) (by decide) (by decide)).1,(read_other (k:=32) m2 (by decide) (by decide) (by decide)).2,
        (read_other (k:=32) m1 (by decide) (by decide) (by decide)).1,(read_other (k:=32) m1 (by decide) (by decide) (by decide)).2]
    exact ⟨rfl,rfl⟩

/-- Record-level swap preserves the exact signed vectors and transfers
    each stored squared norm to the other record. -/
theorem swap_records_vectors {regions : MemoryRegions} {s : State} {base : Word}
    {l r retIdx : Nat} (hpc : s.pc=pcAt 128)
    (hl : s.getReg .x6=workAddr base l) (hr : s.getReg .x8=workAddr base r)
    (ret : s.getReg .x1=pcAt retIdx) (hret : retIdx<755)
    (safe : ScratchSafe regions base) (hl8 : l%8=0) (hr8 : r%8=0)
    (hlmax : l+32<464) (hrmax : r+32<464) (adj : r=l+40)
    (ln : workWord s base (l+32)=HermiteSVP.Dim3.W64 (Rank4Local.norm4 (workVec s base l)))
    (rn : workWord s base (r+32)=HermiteSVP.Dim3.W64 (Rank4Local.norm4 (workVec s base r))) :
    ∃ t, GuardedRuns regions s t 21 21 ∧ t.pc=pcAt retIdx ∧ RFrame s t [.x30,.x31] ∧
      workVec t base l=workVec s base r ∧ workVec t base r=workVec s base l ∧
      workWord t base (l+32)=HermiteSVP.Dim3.W64 (Rank4Local.norm4 (workVec t base l)) ∧
      workWord t base (r+32)=HermiteSVP.Dim3.W64 (Rank4Local.norm4 (workVec t base r)) ∧
      MFrame s t base [l+0,r+0,l+8,r+8,l+16,r+16,l+24,r+24,l+32,r+32] := by
  obtain ⟨t,run,pc,f,words,m⟩ := swap_records hpc hl hr ret hret safe hl8 hr8 hlmax hrmax adj
  have ⟨a0,b0⟩ := words 0 (by decide)
  have ⟨a8,b8⟩ := words 8 (by decide)
  have ⟨a16,b16⟩ := words 16 (by decide)
  have ⟨a24,b24⟩ := words 24 (by decide)
  have ⟨an,bn⟩ := words 32 (by decide)
  simp only [Nat.add_zero] at a0 b0
  have le : workVec t base l=workVec s base r := by
    unfold workVec
    rw [a0,a8,a16,a24]
  have re : workVec t base r=workVec s base l := by
    unfold workVec
    rw [b0,b8,b16,b24]
  exact ⟨t,run,pc,f,le,re,by rw [an,rn,le],by rw [bn,ln,re],m⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.swap_records

#print axioms HermiteSVP.Rank4Research.swap_records_vectors
