import Submission.Rank4InsertPair
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Pointer comparisons after insertion use numeric addresses within the ABI
    scratch region, so the signed branch agrees with index comparison. -/
theorem insert_left_cmp {p k j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hj : j<k) :
    BitVec.slt (initBase p k) (workAddr (initBase p k) (40*j))=decide (0<j) := by
  have hp0 : 1≤p := by omega
  interval_cases p <;> interval_cases k <;> interval_cases j <;> decide

/-- PC 110–112 moves the active pointer one column left after a swap.
    If the new position is zero it falls through to advancement; otherwise
    it reenters the insertion loop. -/
theorem insert_swap_ret {p k j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hj : j+1<k)
    {s : State} (pc : s.pc=pcAt 110) (h6 : s.getReg .x6=workAddr (initBase p k) (40*j))
    (h13 : s.getReg .x13=BitVec.ofNat 64 (j+1)) (h15 : s.getReg .x15=initBase p k) :
    ∃ t, GuardedRuns (initRegions p k) s t 3 3 ∧
      t.pc=(if 0<j then pcAt 105 else pcAt 113) ∧
      t.getReg .x8=workAddr (initBase p k) (40*j) ∧
      t.getReg .x13=BitVec.ofNat 64 j ∧ RFrame s t [.x8,.x13] ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let base := initBase p k
  let u := (s.setReg .x8 (workAddr base (40*j))).setPC (pcAt 111)
  have e1 : GuardedRuns (initRegions p k) s u 1 1 :=
    step_mv (idx:=110) (rd:=.x8) (rs1:=.x6) (by decide) pc rfl h6
  obtain ⟨_,u8,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x8) (v:=workAddr base (40*j)) (p:=pcAt 111) (by decide)
  let v := (u.setReg .x13 (BitVec.ofNat 64 j)).setPC (pcAt 112)
  have e2 : GuardedRuns (initRegions p k) u v 1 1 := by
    have e := step_addi (regions:=initRegions p k) (idx:=111) (rd:=.x13) (rs1:=.x13) (imm:=(-1)) (by decide) (show u.pc=pcAt 111 from rfl) rfl ((f1 .x13 (by decide)).trans h13)
    have h : BitVec.ofNat 64 (j+1) + signExtend12 (-1 : BitVec 12)=BitVec.ofNat 64 j := by
      have hcap : j≤2 := by omega
      interval_cases j <;> decide
    rwa [h] at e
  obtain ⟨_,v13,f2,m2⟩ := reg_write_spec (s:=u) (rd:=.x13) (v:=BitVec.ofNat 64 j) (p:=pcAt 112) (by decide)
  have v8 : v.getReg .x8=workAddr base (40*j) := (f2 .x8 (by decide)).trans u8
  have v15 : v.getReg .x15=base := (f2 .x15 (by decide)).trans ((f1 .x15 (by decide)).trans h15)
  have cmp : BitVec.slt (v.getReg .x15) (v.getReg .x8)=decide (0<j) := by
    rw [v15,v8]
    exact insert_left_cmp hk hkp hp (by omega)
  let t := v.setPC (if 0<j then pcAt 105 else pcAt 113)
  have e3 : GuardedRuns (initRegions p k) v t 1 1 := by
    by_cases h : 0<j
    · simpa only [t,if_pos h] using (step_blt_true (regions:=initRegions p k) (idx:=112) (rs1:=.x15) (rs2:=.x8) (target:=pcAt 105) (by decide) (show v.pc=pcAt 112 from rfl) rfl (by rw [cmp]; exact decide_eq_true h) (by decide))
    · simpa only [t,if_neg h] using (step_blt_false (regions:=initRegions p k) (idx:=112) (rs1:=.x15) (rs2:=.x8) (by decide) (show v.pc=pcAt 112 from rfl) rfl (by rw [cmp]; exact decide_eq_false h))
  refine ⟨t,e1.thenDo e2 |>.thenDo e3,rfl,v8,v13,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    exact (f2 r hr.2).trans (f1 r hr.1)
  · intro a; exact (m2 a).trans (m1 a)

/-- PC 113–115 advances to the next target or the final output.
    This is also the fall-through when a swap reaches position zero. -/
theorem insert_advance {p k j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hj : j<k)
    {s : State} (pc : s.pc=pcAt 113) (h8 : s.getReg .x8=workAddr (initBase p k) (40*j))
    (h13 : s.getReg .x13=BitVec.ofNat 64 j) (h9 : s.getReg .x9=workAddr (initBase p k) (40*k)) :
    ∃ t, GuardedRuns (initRegions p k) s t 3 3 ∧
      t.pc=(if j+1<k then pcAt 37 else pcAt 116) ∧
      t.getReg .x8=workAddr (initBase p k) (40*(j+1)) ∧
      t.getReg .x13=BitVec.ofNat 64 (j+1) ∧ RFrame s t [.x8,.x13] ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let base := initBase p k
  let u := (s.setReg .x8 (workAddr base (40*(j+1)))).setPC (pcAt 114)
  have e1 : GuardedRuns (initRegions p k) s u 1 1 := by
    have e := step_addi (regions:=initRegions p k) (idx:=113) (rd:=.x8) (rs1:=.x8) (imm:=40) (by decide) pc rfl h8
    rwa [workAddr_next base j (by omega)] at e
  obtain ⟨_,u8,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x8) (v:=workAddr base (40*(j+1))) (p:=pcAt 114) (by decide)
  let v := (u.setReg .x13 (BitVec.ofNat 64 (j+1))).setPC (pcAt 115)
  have e2 : GuardedRuns (initRegions p k) u v 1 1 := by
    have e := step_addi (regions:=initRegions p k) (idx:=114) (rd:=.x13) (rs1:=.x13) (imm:=1) (by decide) (show u.pc=pcAt 114 from rfl) rfl ((f1 .x13 (by decide)).trans h13)
    have h : BitVec.ofNat 64 j + signExtend12 (1 : BitVec 12)=BitVec.ofNat 64 (j+1) := by
      have hcap : j≤3 := by omega
      interval_cases j <;> decide
    rwa [h] at e
  obtain ⟨_,v13,f2,m2⟩ := reg_write_spec (s:=u) (rd:=.x13) (v:=BitVec.ofNat 64 (j+1)) (p:=pcAt 115) (by decide)
  have v8 : v.getReg .x8=workAddr base (40*(j+1)) := (f2 .x8 (by decide)).trans u8
  have v9 : v.getReg .x9=workAddr base (40*k) := (f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans h9)
  have cmp : BitVec.slt (v.getReg .x8) (v.getReg .x9)=decide (j+1<k) := by
    rw [v8,v9]
    exact col_end_cmp hk hkp hp hj
  let t := v.setPC (if j+1<k then pcAt 37 else pcAt 116)
  have e3 : GuardedRuns (initRegions p k) v t 1 1 := by
    by_cases h : j+1<k
    · simpa only [t,if_pos h] using (step_blt_true (regions:=initRegions p k) (idx:=115) (rs1:=.x8) (rs2:=.x9) (target:=pcAt 37) (by decide) (show v.pc=pcAt 115 from rfl) rfl (by rw [cmp]; exact decide_eq_true h) (by decide))
    · simpa only [t,if_neg h] using (step_blt_false (regions:=initRegions p k) (idx:=115) (rs1:=.x8) (rs2:=.x9) (by decide) (show v.pc=pcAt 115 from rfl) rfl (by rw [cmp]; exact decide_eq_false h))
  refine ⟨t,e1.thenDo e2 |>.thenDo e3,rfl,v8,v13,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    exact (f2 r hr.2).trans (f1 r hr.1)
  · intro a; exact (m2 a).trans (m1 a)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.insert_swap_ret
#print axioms HermiteSVP.Rank4Research.insert_advance
