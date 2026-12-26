import Submission.Rank4OutputABI
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem output_addr_distinct {p k i j : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (hi : i<k) (hj : j<k) (hne : i≠j) : outputAddr p k i≠outputAddr p k j := by
  intro e
  have he := congrArg BitVec.toNat e
  rw [output_addr_numeric hk hkp hp (by omega : i≤k),output_addr_numeric hk hkp hp (by omega : j≤k)] at he
  omega

/-- PC 119--124: one exact six-cycle iteration of the final output loop. -/
theorem output_copy_row {p k i count : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (hi : i<k) (hc : 0<count) (hc4 : count≤4) {s : State}
    (pc : s.pc=pcAt 119) (h6 : s.getReg .x6=workAddr (initBase p k) (8*i))
    (h7 : s.getReg .x7=outputAddr p k i) (h16 : s.getReg .x16=BitVec.ofNat 64 count) :
    ∃ t, GuardedRuns (initRegions p k) s t 6 6 ∧
      t.pc=(if count=1 then pcAt 125 else pcAt 119) ∧
      t.getReg .x6=workAddr (initBase p k) (8*(i+1)) ∧
      t.getReg .x7=outputAddr p k (i+1) ∧
      t.getReg .x16=BitVec.ofNat 64 (count-1) ∧
      t.getMem (outputAddr p k i)=workWord s (initBase p k) (8*i) ∧
      (∀ a, a≠outputAddr p k i → t.getMem a=s.getMem a) := by
  let base := initBase p k
  let regions := initRegions p k
  let val := workWord s base (8*i)
  let s1 := (s.setReg .x30 val).setPC (pcAt 120)
  obtain ⟨acc1,pe1,_⟩ := scratch_permits (initial_scratch_safe hk hkp hp) (off:=8*i) (by omega) (by omega)
  have e1 : GuardedRuns regions s s1 1 1 :=
    step_ld (idx:=119) (rd:=.x30) (rs1:=.x6) (off:=0) (addr:=workAddr base (8*i))
      (by decide) pc rfl (by rw [h6,show signExtend12 0=0#64 by decide,BitVec.add_zero]) pe1 acc1
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=val) (p:=pcAt 120) (by decide)
  obtain ⟨pe2,acc2⟩ := output_store_ok4 hk hkp hp i hi
  let s2 := (s1.setMem (outputAddr p k i) val).setPC (pcAt 121)
  have e2 : GuardedRuns regions s1 s2 1 1 := by
    have e := step_sd (regions:=regions) (idx:=120) (rs1:=.x7) (rs2:=.x30) (off:=0) (addr:=outputAddr p k i)
      (by decide) (show s1.pc=pcAt 120 from rfl) rfl
      (by rw [f1 .x7 (by decide),h7,show signExtend12 0=0#64 by decide,BitVec.add_zero]) pe2 acc2
    rwa [v1] at e
  obtain ⟨_,f2,v2,m2⟩ := mem_write_spec (s:=s1) (addr:=outputAddr p k i) (v:=val) (p:=pcAt 121)
  let s3 := (s2.setReg .x6 (workAddr base (8*(i+1)))).setPC (pcAt 122)
  have e3 : GuardedRuns regions s2 s3 1 1 := by
    have e := step_addi (regions:=regions) (idx:=121) (rd:=.x6) (rs1:=.x6) (imm:=8)
      (by decide) (show s2.pc=pcAt 121 from rfl) rfl ((f2 .x6).trans ((f1 .x6 (by decide)).trans h6))
    rw [show signExtend12 (8:BitVec 12)=8#64 by decide,copy_off_add base (8*i) (by omega)] at e
    have he : 8*i+8=8*(i+1) := by omega
    rwa [he] at e
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x6) (v:=workAddr base (8*(i+1))) (p:=pcAt 122) (by decide)
  let s4 := (s3.setReg .x7 (outputAddr p k (i+1))).setPC (pcAt 123)
  have e4 : GuardedRuns regions s3 s4 1 1 := by
    have e := step_addi (regions:=regions) (idx:=122) (rd:=.x7) (rs1:=.x7) (imm:=8)
      (by decide) (show s3.pc=pcAt 122 from rfl) rfl
      ((f3 .x7 (by decide)).trans ((f2 .x7).trans ((f1 .x7 (by decide)).trans h7)))
    rwa [show signExtend12 (8:BitVec 12)=8#64 by decide,output_addr_advance] at e
  obtain ⟨_,v4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x7) (v:=outputAddr p k (i+1)) (p:=pcAt 123) (by decide)
  let s5 := (s4.setReg .x16 (BitVec.ofNat 64 (count-1))).setPC (pcAt 124)
  have e5 : GuardedRuns regions s4 s5 1 1 := by
    have e := step_addi (regions:=regions) (idx:=123) (rd:=.x16) (rs1:=.x16) (imm:=(-1))
      (by decide) (show s4.pc=pcAt 123 from rfl) rfl
      ((f4 .x16 (by decide)).trans ((f3 .x16 (by decide)).trans ((f2 .x16).trans ((f1 .x16 (by decide)).trans h16))))
    have he : BitVec.ofNat 64 count+signExtend12 (-1:BitVec 12)=BitVec.ofNat 64 (count-1) := by
      interval_cases count <;> decide
    rwa [he] at e
  obtain ⟨_,v5,f5,m5⟩ := reg_write_spec (s:=s4) (rd:=.x16) (v:=BitVec.ofNat 64 (count-1)) (p:=pcAt 124) (by decide)
  let t := s5.setPC (if count=1 then pcAt 125 else pcAt 119)
  have e6 : GuardedRuns regions s5 t 1 1 := by
    by_cases h : count=1
    · have hnot : (s5.getReg .x16 != s5.getReg .x0)=false := by rw [v5,getReg_x0_eq,h]; decide
      simpa only [t,if_pos h] using (step_bne_false (regions:=regions) (idx:=124) (rs1:=.x16) (rs2:=.x0)
        (by decide) (show s5.pc=pcAt 124 from rfl) rfl hnot)
    · have hyes : (s5.getReg .x16 != s5.getReg .x0)=true := by
        rw [v5,getReg_x0_eq]; interval_cases count <;> first | contradiction | decide
      simpa only [t,if_neg h] using (step_bne_true (regions:=regions) (idx:=124) (rs1:=.x16) (rs2:=.x0) (target:=pcAt 119)
        (by decide) (show s5.pc=pcAt 124 from rfl) rfl hyes (by decide))
  refine ⟨t,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6,rfl,?_,?_,v5,?_,?_⟩
  · exact (f5 .x6 (by decide)).trans ((f4 .x6 (by decide)).trans v3)
  · exact (f5 .x7 (by decide)).trans v4
  · change s5.getMem (outputAddr p k i)=val
    rw [m5,m4,m3,v2]
  · intro a ha
    change s5.getMem a=s.getMem a
    rw [m5,m4,m3,m2 a ha,m1]

/-- Every remaining output row copied, with an exact memory frame outside
    the written output interval. -/
theorem output_copy_rows {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (n i : Nat) (hn : 0<n) (hc : i+n=k) {s : State}
    (pc : s.pc=pcAt 119) (h6 : s.getReg .x6=workAddr (initBase p k) (8*i))
    (h7 : s.getReg .x7=outputAddr p k i) (h16 : s.getReg .x16=BitVec.ofNat 64 n) :
    ∃ t, GuardedRuns (initRegions p k) s t (6*n) (6*n) ∧ t.pc=pcAt 125 ∧
      (∀ l<n, t.getMem (outputAddr p k (i+l))=workWord s (initBase p k) (8*(i+l))) ∧
      (∀ a, (∀ l<n, a≠outputAddr p k (i+l)) → t.getMem a=s.getMem a) := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,run,upc,u6,u7,u16,word,frame⟩ :=
      output_copy_row hk hkp hp (by omega : i<k) (by omega : 0<n+1) (by omega : n+1≤4) pc h6 h7 h16
    by_cases hz : n=0
    · subst n
      refine ⟨u,run,by simpa using upc,?_,?_⟩
      · intro l hl
        have h : l=0 := by omega
        subst l; simpa only [Nat.add_zero] using word
      · intro a ha
        apply frame a
        simpa only [Nat.add_zero] using ha 0 (by decide)
    · have upc' : u.pc=pcAt 119 := by rw [upc,if_neg (by omega)]
      obtain ⟨t,run',pc',words',frame'⟩ :=
        ih (i:=i+1) (s:=u) (by omega) (by omega) upc' u6 u7 (by simpa using u16)
      have runAll : GuardedRuns (initRegions p k) s t (6*(n+1)) (6*(n+1)) := by
        convert run.thenDo run' using 1 <;> omega
      refine ⟨t,runAll,pc',?_,?_⟩
      · intro l hl
        by_cases h0 : l=0
        · subst l
          simp only [Nat.add_zero]
          rw [frame' _ (by intro j hj; exact output_addr_distinct hk hkp hp (by omega) (by omega) (by omega)),word]
        · obtain h := words' (l-1) (by omega)
          have he : i+1+(l-1)=i+l := by omega
          rw [he] at h
          rw [h]
          unfold workWord
          exact frame _ (output_scratch_ne hk hkp hp (by omega) (by omega))
      · intro a ha
        rw [frame' a (by
          intro l hl
          have h := ha (l+1) (by omega)
          have he : i+(l+1)=i+1+l := by omega
          rw [he] at h
          exact h)]
        exact frame a (by simpa only [Nat.add_zero] using ha 0 (by omega))

def outputProjection {k : Nat} (hk4 : k≤4) (v : Vec4) : Vector k :=
  fun i => officialVec v ⟨i.val,by omega⟩

theorem output_projection_word {k : Nat} (hk4 : k≤4) (s : State) (base : Word) (i : Fin k) :
    outputProjection hk4 (workVec s base 0) i=(workWord s base (8*i.val)).toInt := by
  obtain ⟨i,hi⟩ := i
  have : i≤3 := by omega
  interval_cases i <;> rfl

/-- PC 116--126 (before ECALL): exact successful output preparation,
    including the official ABI decoder, at all supported dimensions. -/
theorem output_ready {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) {s : State}
    (pc : s.pc=pcAt 116) (h15 : s.getReg .x15=initBase p k)
    (h11 : s.getReg .x11=outputBase p k) (h12 : s.getReg .x12=BitVec.ofNat 64 k) :
    ∃ t, GuardedRuns (initRegions p k) s t (5+6*k) (5+6*k) ∧
      t.pc=pcAt 127 ∧ t.getReg .x5=1#64 ∧ t.getReg .x10=0#64 ∧
      riscvDimensionOutput p k A B t=outputProjection (by omega) (workVec s (initBase p k) 0) ∧
      (∀ l<k, t.getMem (outputAddr p k l)=workWord s (initBase p k) (8*l)) ∧
      (∀ a, (∀ l<k, a≠outputAddr p k l) → t.getMem a=s.getMem a) := by
  let regions := initRegions p k
  let base := initBase p k
  let s1 := (s.setReg .x6 base).setPC (pcAt 117)
  have e1 : GuardedRuns regions s s1 1 1 := step_mv (idx:=116) (rd:=.x6) (rs1:=.x15) (by decide) pc rfl h15
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x6) (v:=base) (p:=pcAt 117) (by decide)
  let s2 := (s1.setReg .x7 (outputBase p k)).setPC (pcAt 118)
  have e2 : GuardedRuns regions s1 s2 1 1 := step_mv (idx:=117) (rd:=.x7) (rs1:=.x11) (by decide) rfl rfl ((f1 .x11 (by decide)).trans h11)
  obtain ⟨_,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x7) (v:=outputBase p k) (p:=pcAt 118) (by decide)
  let s3 := (s2.setReg .x16 (BitVec.ofNat 64 k)).setPC (pcAt 119)
  have e3 : GuardedRuns regions s2 s3 1 1 := step_mv (idx:=118) (rd:=.x16) (rs1:=.x12) (by decide) rfl rfl ((f2 .x12 (by decide)).trans ((f1 .x12 (by decide)).trans h12))
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x16) (v:=BitVec.ofNat 64 k) (p:=pcAt 119) (by decide)
  have h6 : s3.getReg .x6=workAddr base (8*0) := by
    rw [f3 .x6 (by decide),f2 .x6 (by decide),v1]
    simp [workAddr,show signExtend12 (BitVec.ofNat 12 0)=0#64 by decide]
  have h7 : s3.getReg .x7=outputAddr p k 0 := by
    rw [f3 .x7 (by decide),v2]; rfl
  obtain ⟨u,run,pc',words,frame⟩ := output_copy_rows hk hkp hp k 0 hk (by omega) rfl h6 h7 v3
  let u1 := (u.setReg .x5 1#64).setPC (pcAt 126)
  have e4 : GuardedRuns regions u u1 1 1 := step_addi (idx:=125) (rd:=.x5) (rs1:=.x0) (imm:=1) (by decide) pc' rfl (getReg_x0_eq _)
  obtain ⟨_,v4,f4,m4⟩ := reg_write_spec (s:=u) (rd:=.x5) (v:=1#64) (p:=pcAt 126) (by decide)
  let t := (u1.setReg .x10 0#64).setPC (pcAt 127)
  have e5 : GuardedRuns regions u1 t 1 1 := step_mv (idx:=126) (rd:=.x10) (rs1:=.x0) (by decide) rfl rfl (getReg_x0_eq _)
  obtain ⟨_,v5,f5,m5⟩ := reg_write_spec (s:=u1) (rd:=.x10) (v:=0#64) (p:=pcAt 127) (by decide)
  have allRun : GuardedRuns regions s t (5+6*k) (5+6*k) := by
    convert (e1.thenDo e2 |>.thenDo e3 |>.thenDo run |>.thenDo e4 |>.thenDo e5) using 1 <;> omega
  have allWords : ∀ l<k, t.getMem (outputAddr p k l)=workWord s base (8*l) := by
    intro l hl
    have he := words l hl
    simp only [Nat.zero_add] at he
    rw [m5,m4,he]
    unfold workWord; rw [m3,m2,m1]
  refine ⟨t,allRun,rfl,(f5 .x5 (by decide)).trans v4,v5,?_,allWords,?_⟩
  · funext i
    rw [decode_output4 hk hkp hp,allWords _ i.isLt,output_projection_word]
  · intro a ha
    rw [m5,m4,frame a (by simpa only [Nat.zero_add] using ha),m3,m2,m1]

/-- Output and ECALL composed with any previously verified machine trace.
    The epilogue costs exactly 6+6*k cycles and the same number of instructions. -/
theorem output_halt {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    {s0 s : State} {steps cycles : Nat}
    (run : GuardedRuns (initRegions p k) s0 s steps cycles)
    (pc : s.pc=pcAt 116) (h15 : s.getReg .x15=initBase p k)
    (h11 : s.getReg .x11=outputBase p k) (h12 : s.getReg .x12=BitVec.ofNat 64 k)
    (extra : Nat) :
    ∃ t, execute image (steps+(6+6*k)+extra) s0 (some (initRegions p k))=
        {exit:=.success,state:=t,cycles:=cycles+(6+6*k)} ∧
      riscvDimensionOutput p k A B t=outputProjection (by omega) (workVec s (initBase p k) 0) := by
  obtain ⟨t,hout,tpc,t5,t10,decode,_,_⟩ := output_ready hk hkp hp pc h15 h11 h12
  have he := (run.thenDo hout).halt_success (fetch_at t 127 (by decide) tpc (.base .ECALL) rfl) t5 t10 extra
  refine ⟨t,?_,decode⟩
  convert he using 2 <;> omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.output_copy_row
#print axioms HermiteSVP.Rank4Research.output_copy_rows
#print axioms HermiteSVP.Rank4Research.output_ready
#print axioms HermiteSVP.Rank4Research.output_halt
