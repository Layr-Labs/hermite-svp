import Submission.Rank4CopyBounds
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem col_end_cmp {p k j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hj : j<k) :
    BitVec.slt (workAddr (initBase p k) (40*(j+1))) (workAddr (initBase p k) (40*k)) =
    decide (j+1<k) := by
  have hp0 : 1≤p := by omega
  interval_cases p <;> interval_cases k <;> interval_cases j <;> decide

theorem col_input_next (k j : Nat) :
    inputAddr k 0 j+8#64=inputAddr k 0 (j+1) := by
  unfold inputAddr
  rw [← show BitVec.ofNat 64 8=8#64 by rfl,← BitVec.ofNat_add]
  congr 1

/-- Instructions 18–21: store the squared norm, advance column pointers,
    and branch exactly when one more column remains. -/
theorem copy_col_end {p k j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hj : j<k)
    {s : State} {norm : Word}
    (pc : s.pc=pcAt 18) (h8 : s.getReg .x8=workAddr (initBase p k) (40*j))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h14 : s.getReg .x14=inputAddr k 0 j) (hn : s.getReg .x17=norm) :
    ∃ t, GuardedRuns (initRegions p k) s t 4 4 ∧
      t.pc=(if j+1<k then pcAt 6 else pcAt 22) ∧
      t.getReg .x8=workAddr (initBase p k) (40*(j+1)) ∧
      t.getReg .x14=inputAddr k 0 (j+1) ∧
      workWord t (initBase p k) (40*j+32)=norm ∧
      RFrame s t [.x8,.x14] ∧ MFrame s t (initBase p k) [40*j+32] := by
  let base := initBase p k
  have safe := initial_scratch_safe hk hkp hp
  have hnm : 40*j+32<464 := by omega
  have hinc : 40*j+40<464 := by omega
  obtain ⟨ac,_,per⟩ := scratch_permits safe (off:=40*j+32) (by omega) hnm
  let s1 := (s.setMem (workAddr base (40*j+32)) norm).setPC (pcAt 19)
  have e1 : GuardedRuns (initRegions p k) s s1 1 1 := by
    have e := step_sd (regions:=initRegions p k) (idx:=18) (rs1:=.x8) (rs2:=.x17) (off:=32)
      (addr:=workAddr base (40*j+32)) (by decide) pc rfl (by
        rw [h8]
        change workAddr (workAddr base (40*j)) 32=_
        exact workAddr_shift base (40*j) 32 hnm) per ac
    rwa [hn] at e
  obtain ⟨_,f1,v1,m1⟩ := mem_write_spec (s:=s) (addr:=workAddr base (40*j+32)) (v:=norm) (p:=pcAt 19)
  let s2 := (s1.setReg .x8 (workAddr base (40*(j+1)))).setPC (pcAt 20)
  have h8' := (f1 .x8).trans h8
  have e2 : GuardedRuns (initRegions p k) s1 s2 1 1 := by
    have e := step_addi (regions:=initRegions p k) (idx:=19) (rd:=.x8) (rs1:=.x8) (imm:=40)
      (by decide) (show s1.pc=pcAt 19 from rfl) rfl h8'
    have h : workAddr base (40*j)+signExtend12 (40:BitVec 12)=workAddr base (40*(j+1)) := by
      change workAddr (workAddr base (40*j)) 40=_
      rw [workAddr_shift _ _ _ hinc]
      congr 1
    rwa [h] at e
  obtain ⟨_,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x8) (v:=workAddr base (40*(j+1))) (p:=pcAt 20) (by decide)
  let s3 := (s2.setReg .x14 (inputAddr k 0 (j+1))).setPC (pcAt 21)
  have hv := (f2 .x14 (by decide)).trans ((f1 .x14).trans h14)
  have e3 : GuardedRuns (initRegions p k) s2 s3 1 1 := by
    have e := step_addi (regions:=initRegions p k) (idx:=20) (rd:=.x14) (rs1:=.x14) (imm:=8)
      (by decide) (show s2.pc=pcAt 20 from rfl) rfl hv
    rwa [show signExtend12 (8:BitVec 12)=8#64 by decide,col_input_next] at e
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x14) (v:=inputAddr k 0 (j+1)) (p:=pcAt 21) (by decide)
  have x8 := (f3 .x8 (by decide)).trans v2
  have x9 := (f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9).trans h9))
  have cmp : BitVec.slt (s3.getReg .x8) (s3.getReg .x9)=decide (j+1<k) := by
    rw [x8,x9,col_end_cmp hk hkp hp hj]
  let t := s3.setPC (if j+1<k then pcAt 6 else pcAt 22)
  have e4 : GuardedRuns (initRegions p k) s3 t 1 1 := by
    by_cases h : j+1<k
    · have hcmp : BitVec.slt (s3.getReg .x8) (s3.getReg .x9)=true := by simpa [h] using cmp
      simpa only [t,if_pos h] using (step_blt_true (regions:=initRegions p k) (idx:=21) (target:=pcAt 6)
        (by decide) (show s3.pc=pcAt 21 from rfl) rfl hcmp (by decide))
    · have hcmp : BitVec.slt (s3.getReg .x8) (s3.getReg .x9)=false := by simpa [h] using cmp
      simpa only [t,if_neg h] using (step_blt_false (regions:=initRegions p k) (idx:=21)
        (by decide) (show s3.pc=pcAt 21 from rfl) rfl hcmp)
  refine ⟨t,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4,rfl,x8,v3,?_,?_,?_⟩
  · change s3.getMem (workAddr base (40*j+32))=norm
    rw [m3,m2,v1]
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    exact (f3 r hr.2).trans ((f2 r hr.1).trans (f1 r))
  · intro a ha
    exact (m3 a).trans ((m2 a).trans (m1 a (ha _ (by simp))))

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.copy_col_end
