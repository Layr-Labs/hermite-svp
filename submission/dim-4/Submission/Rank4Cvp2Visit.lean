import Submission.Rank4LowCall
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def gain2Word (s : State) (q : Word) : Word :=
  (((s.getReg .x25 <<< 1) - s.getReg .x26*s.getReg .x19)*s.getReg .x26) +
  ((((s.getReg .x24 - s.getReg .x26*s.getReg .x20) <<< 1) - q*s.getReg .x18)*q)

def choose2 (best gain old new : Word) : Word := if best.slt gain then new else old

theorem cvp2_select {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 260) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, ∃ n : Nat, n ≤ 4 ∧ GuardedRuns regions s t n n ∧ t.pc = pcAt 264 ∧
      t.getReg .x17 = choose2 (s.getReg .x17) (s.getReg .x27) (s.getReg .x17) (s.getReg .x27) ∧
      t.getReg .x14 = choose2 (s.getReg .x17) (s.getReg .x27) (s.getReg .x14) (s.getReg .x31) ∧
      t.getReg .x16 = choose2 (s.getReg .x17) (s.getReg .x27) (s.getReg .x16) (s.getReg .x26) ∧
      RFrame s t [.x17,.x14,.x16] ∧ MFrame s t base [] := by
  by_cases hc : (s.getReg .x17).slt (s.getReg .x27) = true
  · let u := s.setPC (pcAt 261)
    have r0 : GuardedRuns regions s u 1 1 := step_bge_false (idx := 260) (off := (16 : BitVec 13)) (by decide) hpc rfl hc
    obtain ⟨t,r1,p,b,q,j,f,m⟩ := cvp2_record_raw (s := u) rfl hb safe
    simp only [u,MachineState.getReg_setPC,show signExtend12 (0 : BitVec 12) = 0#64 by decide,BitVec.add_zero] at b q j
    refine ⟨t,4,by decide,r0.thenDo r1,p,?_,?_,?_,f,m⟩ <;> simp [choose2,hc,b,q,j]
  · have hc' : (s.getReg .x17).slt (s.getReg .x27) = false := by cases h : (s.getReg .x17).slt (s.getReg .x27) <;> simp_all
    let t := s.setPC (pcAt 264)
    have r0 : GuardedRuns regions s t 1 1 := step_bge_true (idx := 260) (off := (16 : BitVec 13)) (by decide) hpc rfl hc' (by decide)
    exact ⟨t,1,by decide,r0,rfl,by simp [t,choose2,hc'],by simp [t,choose2,hc'],by simp [t,choose2,hc'],by intro r _; rfl,by intro a _; rfl⟩

theorem cvp2_next {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 264) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 2 2 ∧
      t.pc = (if s.getReg .x26 + 1#64 = s.getReg .x29 then pcAt 266 else pcAt 247) ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      RFrame s t [.x26] ∧ MFrame s t base [] := by
  obtain ⟨u,r0,p0,j,f,m⟩ := cvp2_inc_raw hpc hb safe
  rw [show signExtend12 (1 : BitVec 12) = 1#64 by decide] at j
  have stop := f .x29 (by decide)
  by_cases he : s.getReg .x26 + 1#64 = s.getReg .x29
  · let t := u.setPC (pcAt 266)
    have cmp : (u.getReg .x26 != u.getReg .x29) = false := by rw [j,stop,he]; simp
    have r1 : GuardedRuns regions u t 1 1 := step_bne_false (idx := 265) (off := (-72 : BitVec 13)) (by decide) p0 rfl cmp
    exact ⟨t,r0.thenDo r1,by simp [t,he],j,f,m⟩
  · let t := u.setPC (pcAt 247)
    have cmp : (u.getReg .x26 != u.getReg .x29) = true := by rw [j,stop]; simp [he]
    have r1 : GuardedRuns regions u t 1 1 := step_bne_true (idx := 265) (off := (-72 : BitVec 13)) (by decide) p0 rfl cmp (by decide)
    exact ⟨t,r0.thenDo r1,by simp [t,he],j,f,m⟩

def cvp2VisitClobber : List Reg := [.x1,.x14,.x16,.x17,.x26,.x27,.x28,.x30,.x31]

/-- One complete rank-two candidate, including the rounded first coefficient,
    gain calculation, signed winner comparison, record update and loop branch. -/
theorem cvp2_visit {regions : MemoryRegions} {s : State} {base : Word} {g d : Int}
    (hpc : s.pc = pcAt 247) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (hg : s.getReg .x24 - s.getReg .x26*s.getReg .x20 = W64 g)
    (hd : s.getReg .x18 = W64 d) (bounds : Round64Bounds g d) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 26 ∧ cycles ≤ 34 ∧
      GuardedRuns regions s t steps cycles ∧
      t.pc = (if s.getReg .x26 + 1#64 = s.getReg .x29 then pcAt 266 else pcAt 247) ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      t.getReg .x17 = choose2 (s.getReg .x17) (gain2Word s (W64 (roundTZ g d))) (s.getReg .x17) (gain2Word s (W64 (roundTZ g d))) ∧
      t.getReg .x14 = choose2 (s.getReg .x17) (gain2Word s (W64 (roundTZ g d))) (s.getReg .x14) (W64 (roundTZ g d)) ∧
      t.getReg .x16 = choose2 (s.getReg .x17) (gain2Word s (W64 (roundTZ g d))) (s.getReg .x16) (s.getReg .x26) ∧
      RFrame s t cvp2VisitClobber ∧ MFrame s t base [] := by
  obtain ⟨u,r0,p0,d0,g0,f0,m0⟩ := cvp2_inputs_raw hpc hb safe
  simp only [show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero] at d0
  obtain ⟨v,n,c,hn,hc,r1,p1,q,f1,m1⟩ :=
    call_round_low (base := base) (idx := 250) (off := (-404 : BitVec 21)) (by decide) p0 rfl (by decide)
      (g0.trans hg) (d0.trans hd) bounds
  have f01 := f0.comp f1
  obtain ⟨w,r2,p2,gain,f2,m2⟩ := cvp2_gain_raw p1 ((f01 .x15 (by decide)).trans hb) safe
  have f02 := f01.comp f2
  have eqGain : w.getReg .x27 = gain2Word s (W64 (roundTZ g d)) := by
    rw [gain,q,f01 .x25 (by decide),f01 .x26 (by decide),f01 .x19 (by decide),f01 .x18 (by decide),f1 .x28 (by decide),g0]
    rfl
  obtain ⟨z,k,hk,r3,p3,b,a,j,f3,m3⟩ := cvp2_select p2 ((f02 .x15 (by decide)).trans hb) safe
  have f03 := f02.comp f3
  obtain ⟨t,r4,p4,j4,f4,m4⟩ := cvp2_next p3 ((f03 .x15 (by decide)).trans hb) safe
  refine ⟨t,3+n+9+k+2,4+c+13+k+2,by omega,by omega,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [f03 .x26 (by decide),f03 .x29 (by decide)] at p4
  · rwa [f03 .x26 (by decide)] at j4
  · rw [f4 .x17 (by decide),b,eqGain,f02 .x17 (by decide)]
  · rw [f4 .x14 (by decide),a,eqGain,f02 .x17 (by decide),f02 .x14 (by decide),f2 .x31 (by decide),q]
  · rw [f4 .x16 (by decide),j,eqGain,f02 .x17 (by decide),f02 .x16 (by decide),f02 .x26 (by decide)]
  · exact (f03.comp f4).weaken (by decide)
  · exact m0.comp m1 |>.comp m2 |>.comp m3 |>.comp m4

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_visit
