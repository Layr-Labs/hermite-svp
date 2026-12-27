import Submission.Rank4SortPair
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def innerClobber : List Reg := [.x6,.x30,.x31,.x1,.x8,.x28,.x29]

def sortClobber : List Reg := [.x6,.x30,.x31,.x1,.x8,.x13,.x28,.x29]

theorem RFrame.sameComp {s t u : State} {rs : List Reg} (h : RFrame s t rs) (h' : RFrame t u rs) :
    RFrame s u rs := fun r hr => (h' r hr).trans (h r hr)

theorem MFrame.sameComp {s t u : State} {base : Word} {os : List Nat} (h : MFrame s t base os) (h' : MFrame t u base os) :
    MFrame s u base os := fun a ha => (h' a ha).trans (h a ha)

theorem sort_pair_next {p k j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hj : j+1<k)
    {s : State} (pc : s.pc=pcAt 30) (h8 : s.getReg .x8=workAddr (initBase p k) (40*(j+1)))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k)) :
    ∃ t, GuardedRuns (initRegions p k) s t 2 2 ∧
      t.pc=(if j+2<k then pcAt 25 else pcAt 32) ∧
      t.getReg .x8=workAddr (initBase p k) (40*(j+2)) ∧ RFrame s t innerClobber ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let base := initBase p k
  let u := (s.setReg .x8 (workAddr base (40*(j+2)))).setPC (pcAt 31)
  have e1 : GuardedRuns (initRegions p k) s u 1 1 := by
    have e := step_addi (regions:=initRegions p k) (idx:=30) (rd:=.x8) (rs1:=.x8) (imm:=40) (by decide) pc rfl h8
    rw [workAddr_next base (j+1) (by omega)] at e
    convert e using 3 <;> omega
  obtain ⟨_,u8,rf,mf⟩ := reg_write_spec (s:=s) (rd:=.x8) (v:=workAddr base (40*(j+2))) (p:=pcAt 31) (by decide)
  have cmp : BitVec.slt (u.getReg .x8) (u.getReg .x9)=decide (j+2<k) := by
    rw [u8,rf .x9 (by decide),h9]
    exact col_end_cmp hk hkp hp hj
  let t := u.setPC (if j+2<k then pcAt 25 else pcAt 32)
  have e2 : GuardedRuns (initRegions p k) u t 1 1 := by
    by_cases h : j+2<k
    · simpa only [t,if_pos h] using (step_blt_true (regions:=initRegions p k) (idx:=31) (rs1:=.x8) (rs2:=.x9) (target:=pcAt 25) (by decide) (show u.pc=pcAt 31 from rfl) rfl (by rw [cmp]; exact decide_eq_true h) (by decide))
    · simpa only [t,if_neg h] using (step_blt_false (regions:=initRegions p k) (idx:=31) (rs1:=.x8) (rs2:=.x9) (by decide) (show u.pc=pcAt 31 from rfl) rfl (by rw [cmp]; exact decide_eq_false h))
  refine ⟨t,e1.thenDo e2,rfl,u8,?_,mf⟩
  intro r hr
  exact rf r (by intro h; subst r; exact hr (by decide))

theorem sort_pass_begin {regions : MemoryRegions} {s : State} {base : Word}
    (pc : s.pc=pcAt 24) (hb : s.getReg .x15=base) :
    ∃ t, GuardedRuns regions s t 1 1 ∧ t.pc=pcAt 25 ∧
      t.getReg .x8=workAddr base 40 ∧ RFrame s t innerClobber ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let t := (s.setReg .x8 (workAddr base 40)).setPC (pcAt 25)
  have e : GuardedRuns regions s t 1 1 := step_addi (idx:=24) (rd:=.x8) (rs1:=.x15) (imm:=40) (by decide) pc rfl hb
  obtain ⟨_,v,f,m⟩ := reg_write_spec (s:=s) (rd:=.x8) (v:=workAddr base 40) (p:=pcAt 25) (by decide)
  refine ⟨t,e,rfl,v,?_,m⟩
  intro r hr
  exact f r (by intro h; subst r; exact hr (by decide))

/-- Initial pass count and the special rank-one bypass. -/
theorem sort_start {regions : MemoryRegions} {s : State} {k : Nat}
    (hk : 0<k) (hk4 : k≤4) (pc : s.pc=pcAt 22)
    (h12 : s.getReg .x12=BitVec.ofNat 64 k) :
    ∃ t, GuardedRuns regions s t 2 2 ∧
      t.pc=(if k=1 then pcAt 34 else pcAt 24) ∧
      t.getReg .x13=BitVec.ofNat 64 (k-1) ∧ RFrame s t sortClobber ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let u := (s.setReg .x13 (BitVec.ofNat 64 (k-1))).setPC (pcAt 23)
  have e1 : GuardedRuns regions s u 1 1 := by
    have e := step_addi (regions:=regions) (idx:=22) (rd:=.x13) (rs1:=.x12) (imm:=(-1)) (by decide) pc rfl h12
    have h : BitVec.ofNat 64 k + signExtend12 (-1:BitVec 12)=BitVec.ofNat 64 (k-1) := by interval_cases k <;> decide
    rwa [h] at e
  obtain ⟨_,v,f,m⟩ := reg_write_spec (s:=s) (rd:=.x13) (v:=BitVec.ofNat 64 (k-1)) (p:=pcAt 23) (by decide)
  have cmp : (u.getReg .x13 == u.getReg .x0)=decide (k=1) := by
    rw [v,getReg_x0_eq]; interval_cases k <;> decide
  let t := u.setPC (if k=1 then pcAt 34 else pcAt 24)
  have e2 : GuardedRuns regions u t 1 1 := by
    by_cases h : k=1
    · simpa only [t,if_pos h] using (step_beq_true (regions:=regions) (idx:=23) (rs1:=.x13) (rs2:=.x0) (target:=pcAt 34) (by decide) (show u.pc=pcAt 23 from rfl) rfl (by rw [cmp]; exact decide_eq_true h) (by decide))
    · simpa only [t,if_neg h] using (step_beq_false (regions:=regions) (idx:=23) (rs1:=.x13) (rs2:=.x0) (by decide) (show u.pc=pcAt 23 from rfl) rfl (by rw [cmp]; exact decide_eq_false h))
  refine ⟨t,e1.thenDo e2,rfl,v,?_,m⟩
  intro r hr
  exact f r (by intro h; subst r; exact hr (by decide))

/-- Decrement the remaining pass count and branch to the next pass or exit. -/
theorem sort_pass_end {regions : MemoryRegions} {s : State} {n : Nat}
    (hn : 0<n) (hn4 : n≤3) (pc : s.pc=pcAt 32)
    (h13 : s.getReg .x13=BitVec.ofNat 64 n) :
    ∃ t, GuardedRuns regions s t 2 2 ∧
      t.pc=(if n=1 then pcAt 34 else pcAt 24) ∧
      t.getReg .x13=BitVec.ofNat 64 (n-1) ∧ RFrame s t sortClobber ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let u := (s.setReg .x13 (BitVec.ofNat 64 (n-1))).setPC (pcAt 33)
  have e1 : GuardedRuns regions s u 1 1 := by
    have e := step_addi (regions:=regions) (idx:=32) (rd:=.x13) (rs1:=.x13) (imm:=(-1)) (by decide) pc rfl h13
    have h : BitVec.ofNat 64 n + signExtend12 (-1:BitVec 12)=BitVec.ofNat 64 (n-1) := by interval_cases n <;> decide
    rwa [h] at e
  obtain ⟨_,v,f,m⟩ := reg_write_spec (s:=s) (rd:=.x13) (v:=BitVec.ofNat 64 (n-1)) (p:=pcAt 33) (by decide)
  have cmp : (u.getReg .x13 != u.getReg .x0)=decide (n≠1) := by
    rw [v,getReg_x0_eq]; interval_cases n <;> decide
  let t := u.setPC (if n=1 then pcAt 34 else pcAt 24)
  have e2 : GuardedRuns regions u t 1 1 := by
    by_cases h : n=1
    · simpa only [t,if_pos h] using (step_bne_false (regions:=regions) (idx:=33) (rs1:=.x13) (rs2:=.x0) (by decide) (show u.pc=pcAt 33 from rfl) rfl (by rw [cmp]; exact decide_eq_false (not_not_intro h)))
    · simpa only [t,if_neg h] using (step_bne_true (regions:=regions) (idx:=33) (rs1:=.x13) (rs2:=.x0) (target:=pcAt 24) (by decide) (show u.pc=pcAt 33 from rfl) rfl (by rw [cmp]; exact decide_eq_true h) (by decide))
  refine ⟨t,e1.thenDo e2,rfl,v,?_,m⟩
  intro r hr
  exact f r (by intro h; subst r; exact hr (by decide))

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.sort_pair_next
#print axioms HermiteSVP.Rank4Research.sort_start
#print axioms HermiteSVP.Rank4Research.sort_pass_end
