import Submission.Rank4LowBlocks
import Submission.Rank4RoundWide
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Exact vector and squared-norm update, followed by the jump to insertion. -/
theorem cvp1_apply_low {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 174) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 40) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 29 35 ∧ t.pc = pcAt 95 ∧
      workWord t base 72 = workWord s base 72 - (((s.getReg .x28 <<< 1) - (s.getReg .x31 * s.getReg .x18)) * s.getReg .x31) ∧
      workWord t base 40 = workWord s base 40 - (workWord s base 0 * (s.getReg .x31)) ∧
      workWord t base 48 = workWord s base 48 - (workWord s base 8 * (s.getReg .x31)) ∧
      workWord t base 56 = workWord s base 56 - (workWord s base 16 * (s.getReg .x31)) ∧
      workWord t base 64 = workWord s base 64 - (workWord s base 24 * (s.getReg .x31)) ∧
      RFrame s t [.x14,.x28,.x30,.x31] ∧ MFrame s t base [72, 40, 48, 56, 64] := by
  obtain ⟨u0,r0,p0,q,v0,f0,m0⟩ := cvp1_norm_raw hpc hb safe ht
  simp only [show signExtend12 (0 : BitVec 12) = (0#64) by decide, BitVec.add_zero] at q v0
  have b0 := (f0 .x15 (by decide)).trans hb
  have h0 := (f0 .x8 (by decide)).trans ht
  obtain ⟨u1,r1,p1,v1,f1,m1⟩ := cvp1_coord_0_raw p0 b0 safe h0
  have b1 := (f1 .x15 (by decide)).trans b0
  have h1 := (f1 .x8 (by decide)).trans h0
  obtain ⟨u2,r2,p2,v2,f2,m2⟩ := cvp1_coord_1_raw p1 b1 safe h1
  have b2 := (f2 .x15 (by decide)).trans b1
  have h2 := (f2 .x8 (by decide)).trans h1
  obtain ⟨u3,r3,p3,v3,f3,m3⟩ := cvp1_coord_2_raw p2 b2 safe h2
  have b3 := (f3 .x15 (by decide)).trans b2
  have h3 := (f3 .x8 (by decide)).trans h2
  obtain ⟨u4,r4,p4,v4,f4,m4⟩ := cvp1_coord_3_raw p3 b3 safe h3
  have out1 : workWord u1 base 40 = workWord s base 40 - (workWord s base 0 * (s.getReg .x31)) := by
    rw [v1]
    rw [q]
    rw [m0.read_small (off := 40) (by decide) (by decide) (by decide)]
    rw [m0.read_small (off := 0) (by decide) (by decide) (by decide)]
  have out2 : workWord u2 base 48 = workWord s base 48 - (workWord s base 8 * (s.getReg .x31)) := by
    rw [v2]
    rw [f1 .x14 (by decide), q]
    rw [m1.read_small (off := 48) (by decide) (by decide) (by decide), m0.read_small (off := 48) (by decide) (by decide) (by decide)]
    rw [m1.read_small (off := 8) (by decide) (by decide) (by decide), m0.read_small (off := 8) (by decide) (by decide) (by decide)]
  have out3 : workWord u3 base 56 = workWord s base 56 - (workWord s base 16 * (s.getReg .x31)) := by
    rw [v3]
    rw [f2 .x14 (by decide), f1 .x14 (by decide), q]
    rw [m2.read_small (off := 56) (by decide) (by decide) (by decide), m1.read_small (off := 56) (by decide) (by decide) (by decide), m0.read_small (off := 56) (by decide) (by decide) (by decide)]
    rw [m2.read_small (off := 16) (by decide) (by decide) (by decide), m1.read_small (off := 16) (by decide) (by decide) (by decide), m0.read_small (off := 16) (by decide) (by decide) (by decide)]
  have out4 : workWord u4 base 64 = workWord s base 64 - (workWord s base 24 * (s.getReg .x31)) := by
    rw [v4]
    rw [f3 .x14 (by decide), f2 .x14 (by decide), f1 .x14 (by decide), q]
    rw [m3.read_small (off := 64) (by decide) (by decide) (by decide), m2.read_small (off := 64) (by decide) (by decide) (by decide), m1.read_small (off := 64) (by decide) (by decide) (by decide), m0.read_small (off := 64) (by decide) (by decide) (by decide)]
    rw [m3.read_small (off := 24) (by decide) (by decide) (by decide), m2.read_small (off := 24) (by decide) (by decide) (by decide), m1.read_small (off := 24) (by decide) (by decide) (by decide), m0.read_small (off := 24) (by decide) (by decide) (by decide)]
  let t := u4.setPC (pcAt 95)
  have r5 : GuardedRuns regions u4 t 1 1 := step_j (idx := 202) (off := (-428 : BitVec 21)) (by decide) p4 rfl (by decide)
  refine ⟨t,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change workWord u4 base 72 = _
    rw [m4.read_small (off := 72) (by decide) (by decide) (by decide), m3.read_small (off := 72) (by decide) (by decide) (by decide), m2.read_small (off := 72) (by decide) (by decide) (by decide), m1.read_small (off := 72) (by decide) (by decide) (by decide), v0]
  · change workWord u4 base 40 = _
    rw [m4.read_small (off := 40) (by decide) (by decide) (by decide), m3.read_small (off := 40) (by decide) (by decide) (by decide), m2.read_small (off := 40) (by decide) (by decide) (by decide), out1]
  · change workWord u4 base 48 = _
    rw [m4.read_small (off := 48) (by decide) (by decide) (by decide), m3.read_small (off := 48) (by decide) (by decide) (by decide), out2]
  · change workWord u4 base 56 = _
    rw [m4.read_small (off := 56) (by decide) (by decide) (by decide), out3]
  · change workWord u4 base 64 = _
    rw [out4]
  · have f := f0.comp f1 |>.comp f2 |>.comp f3 |>.comp f4
    exact f.weaken (by decide)
  · have m := m0.comp m1 |>.comp m2 |>.comp m3 |>.comp m4
    exact m.weaken (by decide)

/-- Exact vector and squared-norm update, followed by the jump to insertion. -/
theorem cvp2_apply_low {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 267) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 80) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 36 44 ∧ t.pc = pcAt 95 ∧
      workWord t base 112 = workWord s base 112 - s.getReg .x17 ∧
      workWord t base 80 = workWord s base 80 - (workWord s base 0 * (s.getReg .x14) + workWord s base 40 * (s.getReg .x16)) ∧
      workWord t base 88 = workWord s base 88 - (workWord s base 8 * (s.getReg .x14) + workWord s base 48 * (s.getReg .x16)) ∧
      workWord t base 96 = workWord s base 96 - (workWord s base 16 * (s.getReg .x14) + workWord s base 56 * (s.getReg .x16)) ∧
      workWord t base 104 = workWord s base 104 - (workWord s base 24 * (s.getReg .x14) + workWord s base 64 * (s.getReg .x16)) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [112, 80, 88, 96, 104] := by
  obtain ⟨u0,r0,p0,v0,f0,m0⟩ := cvp2_norm_raw hpc hb safe ht
  have b0 := (f0 .x15 (by decide)).trans hb
  have h0 := (f0 .x8 (by decide)).trans ht
  obtain ⟨u1,r1,p1,v1,f1,m1⟩ := cvp2_coord_0_raw p0 b0 safe h0
  have b1 := (f1 .x15 (by decide)).trans b0
  have h1 := (f1 .x8 (by decide)).trans h0
  obtain ⟨u2,r2,p2,v2,f2,m2⟩ := cvp2_coord_1_raw p1 b1 safe h1
  have b2 := (f2 .x15 (by decide)).trans b1
  have h2 := (f2 .x8 (by decide)).trans h1
  obtain ⟨u3,r3,p3,v3,f3,m3⟩ := cvp2_coord_2_raw p2 b2 safe h2
  have b3 := (f3 .x15 (by decide)).trans b2
  have h3 := (f3 .x8 (by decide)).trans h2
  obtain ⟨u4,r4,p4,v4,f4,m4⟩ := cvp2_coord_3_raw p3 b3 safe h3
  have out1 : workWord u1 base 80 = workWord s base 80 - (workWord s base 0 * (s.getReg .x14) + workWord s base 40 * (s.getReg .x16)) := by
    rw [v1]
    rw [f0 .x14 (by decide)]
    rw [f0 .x16 (by decide)]
    rw [m0.read_small (off := 80) (by decide) (by decide) (by decide)]
    rw [m0.read_small (off := 0) (by decide) (by decide) (by decide)]
    rw [m0.read_small (off := 40) (by decide) (by decide) (by decide)]
  have out2 : workWord u2 base 88 = workWord s base 88 - (workWord s base 8 * (s.getReg .x14) + workWord s base 48 * (s.getReg .x16)) := by
    rw [v2]
    rw [f1 .x14 (by decide), f0 .x14 (by decide)]
    rw [f1 .x16 (by decide), f0 .x16 (by decide)]
    rw [m1.read_small (off := 88) (by decide) (by decide) (by decide), m0.read_small (off := 88) (by decide) (by decide) (by decide)]
    rw [m1.read_small (off := 8) (by decide) (by decide) (by decide), m0.read_small (off := 8) (by decide) (by decide) (by decide)]
    rw [m1.read_small (off := 48) (by decide) (by decide) (by decide), m0.read_small (off := 48) (by decide) (by decide) (by decide)]
  have out3 : workWord u3 base 96 = workWord s base 96 - (workWord s base 16 * (s.getReg .x14) + workWord s base 56 * (s.getReg .x16)) := by
    rw [v3]
    rw [f2 .x14 (by decide), f1 .x14 (by decide), f0 .x14 (by decide)]
    rw [f2 .x16 (by decide), f1 .x16 (by decide), f0 .x16 (by decide)]
    rw [m2.read_small (off := 96) (by decide) (by decide) (by decide), m1.read_small (off := 96) (by decide) (by decide) (by decide), m0.read_small (off := 96) (by decide) (by decide) (by decide)]
    rw [m2.read_small (off := 16) (by decide) (by decide) (by decide), m1.read_small (off := 16) (by decide) (by decide) (by decide), m0.read_small (off := 16) (by decide) (by decide) (by decide)]
    rw [m2.read_small (off := 56) (by decide) (by decide) (by decide), m1.read_small (off := 56) (by decide) (by decide) (by decide), m0.read_small (off := 56) (by decide) (by decide) (by decide)]
  have out4 : workWord u4 base 104 = workWord s base 104 - (workWord s base 24 * (s.getReg .x14) + workWord s base 64 * (s.getReg .x16)) := by
    rw [v4]
    rw [f3 .x14 (by decide), f2 .x14 (by decide), f1 .x14 (by decide), f0 .x14 (by decide)]
    rw [f3 .x16 (by decide), f2 .x16 (by decide), f1 .x16 (by decide), f0 .x16 (by decide)]
    rw [m3.read_small (off := 104) (by decide) (by decide) (by decide), m2.read_small (off := 104) (by decide) (by decide) (by decide), m1.read_small (off := 104) (by decide) (by decide) (by decide), m0.read_small (off := 104) (by decide) (by decide) (by decide)]
    rw [m3.read_small (off := 24) (by decide) (by decide) (by decide), m2.read_small (off := 24) (by decide) (by decide) (by decide), m1.read_small (off := 24) (by decide) (by decide) (by decide), m0.read_small (off := 24) (by decide) (by decide) (by decide)]
    rw [m3.read_small (off := 64) (by decide) (by decide) (by decide), m2.read_small (off := 64) (by decide) (by decide) (by decide), m1.read_small (off := 64) (by decide) (by decide) (by decide), m0.read_small (off := 64) (by decide) (by decide) (by decide)]
  let t := u4.setPC (pcAt 95)
  have r5 : GuardedRuns regions u4 t 1 1 := step_j (idx := 302) (off := (-828 : BitVec 21)) (by decide) p4 rfl (by decide)
  refine ⟨t,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change workWord u4 base 112 = _
    rw [m4.read_small (off := 112) (by decide) (by decide) (by decide), m3.read_small (off := 112) (by decide) (by decide) (by decide), m2.read_small (off := 112) (by decide) (by decide) (by decide), m1.read_small (off := 112) (by decide) (by decide) (by decide), v0]
  · change workWord u4 base 80 = _
    rw [m4.read_small (off := 80) (by decide) (by decide) (by decide), m3.read_small (off := 80) (by decide) (by decide) (by decide), m2.read_small (off := 80) (by decide) (by decide) (by decide), out1]
  · change workWord u4 base 88 = _
    rw [m4.read_small (off := 88) (by decide) (by decide) (by decide), m3.read_small (off := 88) (by decide) (by decide) (by decide), out2]
  · change workWord u4 base 96 = _
    rw [m4.read_small (off := 96) (by decide) (by decide) (by decide), out3]
  · change workWord u4 base 104 = _
    rw [out4]
  · have f := f0.comp f1 |>.comp f2 |>.comp f3 |>.comp f4
    exact f.weaken (by decide)
  · have m := m0.comp m1 |>.comp m2 |>.comp m3 |>.comp m4
    exact m.weaken (by decide)

end HermiteSVP.Rank4Research
