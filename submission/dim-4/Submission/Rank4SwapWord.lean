import Submission.Rank4BasisInvariant
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Four actual instructions swapping a pair of aligned words. Addresses
    refer to the current pair of basis records in the scratch workspace. -/
theorem swap_word_block {regions : MemoryRegions} {s : State} {base : Word}
    {idx l r j : Nat}
    (hi : idx+3<755) (hpc : s.pc=pcAt idx)
    (hl : s.getReg .x6=workAddr base l) (hr : s.getReg .x8=workAddr base r)
    (safe : ScratchSafe regions base) (hl8 : (l+j)%8=0) (hr8 : (r+j)%8=0)
    (hlmax : l+j<464) (hrmax : r+j<464) (hne : l≠r)
    (e0 : expectedInstr idx=some (.base (.LD .x28 .x8 (BitVec.ofNat 12 j))))
    (e1 : expectedInstr (idx+1)=some (.base (.LD .x29 .x6 (BitVec.ofNat 12 j))))
    (e2 : expectedInstr (idx+2)=some (.base (.SD .x8 .x29 (BitVec.ofNat 12 j))))
    (e3 : expectedInstr (idx+3)=some (.base (.SD .x6 .x28 (BitVec.ofNat 12 j)))) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc=pcAt (idx+4) ∧
      RFrame s t [.x28,.x29] ∧
      workWord t base (l+j)=workWord s base (r+j) ∧ workWord t base (r+j)=workWord s base (l+j) ∧
      MFrame s t base [l+j,r+j] := by
  obtain ⟨al,pl,wl⟩ := scratch_permits safe hl8 hlmax
  obtain ⟨ar,pr,wr⟩ := scratch_permits safe hr8 hrmax
  let a := workAddr base (l+j)
  let b := workAddr base (r+j)
  have ab : a≠b := workAddr_distinct base hlmax hrmax (by omega)
  let s1 := (s.setReg .x28 (s.getMem b)).setPC (pcAt (idx+1))
  have p1 : GuardedRuns regions s s1 1 1 :=
    step_ld (by omega) hpc e0 (by rw [hr]; change workAddr (workAddr base r) j=workAddr base (r+j); exact workAddr_shift base r j hrmax) pr ar
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x28) (v:=s.getMem b) (p:=pcAt (idx+1)) (by decide)
  let s2 := (s1.setReg .x29 (s1.getMem a)).setPC (pcAt (idx+2))
  have hl1 : s1.getReg .x6=workAddr base l := (f1 .x6 (by decide)).trans hl
  have p2 : GuardedRuns regions s1 s2 1 1 :=
    step_ld (by omega) rfl e1 (by rw [hl1]; change workAddr (workAddr base l) j=workAddr base (l+j); exact workAddr_shift base l j hlmax) pl al
  obtain ⟨_,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x29) (v:=s1.getMem a) (p:=pcAt (idx+2)) (by decide)
  let s3 := (s2.setMem b (s2.getReg .x29)).setPC (pcAt (idx+3))
  have hr2 : s2.getReg .x8=workAddr base r := (f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans hr)
  have p3 : GuardedRuns regions s2 s3 1 1 :=
    step_sd (by omega) rfl e2 (by rw [hr2]; change workAddr (workAddr base r) j=workAddr base (r+j); exact workAddr_shift base r j hrmax) wr ar
  obtain ⟨_,f3,v3,m3⟩ := mem_write_spec (s:=s2) (addr:=b) (v:=s2.getReg .x29) (p:=pcAt (idx+3))
  let t := (s3.setMem a (s3.getReg .x28)).setPC (pcAt (idx+4))
  have hl3 : s3.getReg .x6=workAddr base l := (f3 .x6).trans ((f2 .x6 (by decide)).trans hl1)
  have p4 : GuardedRuns regions s3 t 1 1 :=
    step_sd hi rfl e3 (by rw [hl3]; change workAddr (workAddr base l) j=workAddr base (l+j); exact workAddr_shift base l j hlmax) wl al
  obtain ⟨_,f4,v4,m4⟩ := mem_write_spec (s:=s3) (addr:=a) (v:=s3.getReg .x28) (p:=pcAt (idx+4))
  refine ⟨t,p1.thenDo p2 |>.thenDo p3 |>.thenDo p4,rfl,?_,?_,?_,?_⟩
  · intro reg hreg
    have hrs : reg≠.x28 ∧ reg≠.x29 := by simpa using hreg
    exact (f4 reg).trans ((f3 reg).trans ((f2 reg hrs.2).trans (f1 reg hrs.1)))
  · change t.getMem a=s.getMem b
    exact v4.trans ((f3 .x28).trans ((f2 .x28 (by decide)).trans v1))
  · change t.getMem b=s.getMem a
    exact (m4 b (Ne.symm ab)).trans (v3.trans (v2.trans (m1 a)))
  · intro addr ha
    have h1 : addr≠a := ha (l+j) (by simp)
    have h2 : addr≠b := ha (r+j) (by simp)
    exact (m4 addr h1).trans ((m3 addr h2).trans ((m2 addr).trans (m1 addr)))

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.swap_word_block
