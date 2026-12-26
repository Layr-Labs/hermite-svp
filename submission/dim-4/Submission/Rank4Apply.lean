import Submission.Rank4ApplyBlocks
import Submission.Rank4Best
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def appliedWord (s : State) (base : Word) (o j : Nat) : Word :=
  workWord s base (o+j) - ((workWord s base j*(bestRecord s base).q1 +
    workWord s base (40+j)*(bestRecord s base).q2) + workWord s base (80+j)*(bestRecord s base).q3)

def applyWrites (o : Nat) : List Nat := [o+32,o+0,o+8,o+16,o+24]

/-- Load the winning coefficients and norm, then update all four target
    coordinates, with exact modulo arithmetic and precise memory frames. -/
theorem cvp3_apply {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 622) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) :
    ∃ t, GuardedRuns regions s t 49 61 ∧ t.pc = pcAt 671 ∧
      workWord t base (o+0) = appliedWord s base o 0 ∧
      workWord t base (o+8) = appliedWord s base o 8 ∧
      workWord t base (o+16) = appliedWord s base o 16 ∧
      workWord t base (o+24) = appliedWord s base o 24 ∧
      workWord t base (o+32) = (bestRecord s base).cost ∧
      RFrame s t [.x14,.x16,.x17,.x30,.x31] ∧ MFrame s t base (applyWrites o) := by
  obtain ⟨u0,r0,p0,q1,q2,q3,n,f0,m0⟩ := apply_load_raw hpc hb safe
  have b0 := (f0 .x15 (by decide)).trans hb
  have h0 := (f0 .x8 (by decide)).trans ht
  obtain ⟨u1,r1,p1,out1,f1,m1⟩ := apply_32_raw p0 b0 h0 safe rec
  have b1 := (f1 .x15 (by decide)).trans b0
  have h1 := (f1 .x8 (by decide)).trans h0
  obtain ⟨u2,r2,p2,out2,f2,m2⟩ := apply_0_raw p1 b1 h1 safe rec
  have b2 := (f2 .x15 (by decide)).trans b1
  have h2 := (f2 .x8 (by decide)).trans h1
  obtain ⟨u3,r3,p3,out3,f3,m3⟩ := apply_8_raw p2 b2 h2 safe rec
  have b3 := (f3 .x15 (by decide)).trans b2
  have h3 := (f3 .x8 (by decide)).trans h2
  obtain ⟨u4,r4,p4,out4,f4,m4⟩ := apply_16_raw p3 b3 h3 safe rec
  have b4 := (f4 .x15 (by decide)).trans b3
  have h4 := (f4 .x8 (by decide)).trans h3
  obtain ⟨u5,r5,p5,out5,f5,m5⟩ := apply_24_raw p4 b4 h4 safe rec
  have apply0 : workWord u2 base (o+0) = appliedWord s base o 0 := by
    rw [out2]
    rw [f1 .x14 (by decide),q1]
    rw [f1 .x16 (by decide),q2]
    rw [f1 .x17 (by decide),q3]
    rw [m1.read_small (off := (o+0)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 0) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 40) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 80) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := (o+0)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 0) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 40) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 80) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rfl
  have apply8 : workWord u3 base (o+8) = appliedWord s base o 8 := by
    rw [out3]
    rw [f2 .x14 (by decide),f1 .x14 (by decide),q1]
    rw [f2 .x16 (by decide),f1 .x16 (by decide),q2]
    rw [f2 .x17 (by decide),f1 .x17 (by decide),q3]
    rw [m2.read_small (off := (o+8)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 8) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 48) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 88) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := (o+8)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 8) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 48) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 88) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := (o+8)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 8) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 48) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 88) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rfl
  have apply16 : workWord u4 base (o+16) = appliedWord s base o 16 := by
    rw [out4]
    rw [f3 .x14 (by decide),f2 .x14 (by decide),f1 .x14 (by decide),q1]
    rw [f3 .x16 (by decide),f2 .x16 (by decide),f1 .x16 (by decide),q2]
    rw [f3 .x17 (by decide),f2 .x17 (by decide),f1 .x17 (by decide),q3]
    rw [m3.read_small (off := (o+16)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := 16) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := 56) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := 96) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := (o+16)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 16) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 56) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 96) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := (o+16)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 16) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 56) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 96) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := (o+16)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 16) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 56) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 96) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rfl
  have apply24 : workWord u5 base (o+24) = appliedWord s base o 24 := by
    rw [out5]
    rw [f4 .x14 (by decide),f3 .x14 (by decide),f2 .x14 (by decide),f1 .x14 (by decide),q1]
    rw [f4 .x16 (by decide),f3 .x16 (by decide),f2 .x16 (by decide),f1 .x16 (by decide),q2]
    rw [f4 .x17 (by decide),f3 .x17 (by decide),f2 .x17 (by decide),f1 .x17 (by decide),q3]
    rw [m4.read_small (off := (o+24)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m4.read_small (off := 24) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m4.read_small (off := 64) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m4.read_small (off := 104) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := (o+24)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := 24) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := 64) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m3.read_small (off := 104) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := (o+24)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 24) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 64) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m2.read_small (off := 104) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := (o+24)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 24) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 64) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m1.read_small (off := 104) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := (o+24)) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 24) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 64) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rw [m0.read_small (off := 104) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    rfl
  refine ⟨u5,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5,p5,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [m5.read_small (off := o+0) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),m4.read_small (off := o+0) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),m3.read_small (off := o+0) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    exact apply0
  · rw [m5.read_small (off := o+8) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),m4.read_small (off := o+8) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    exact apply8
  · rw [m5.read_small (off := o+16) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
    exact apply16
  · exact apply24
  · rw [m5.read_small (off := o+32) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),m4.read_small (off := o+32) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),m3.read_small (off := o+32) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),m2.read_small (off := o+32) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),out1,n]
    rfl
  · exact (f0.comp f1 |>.comp f2 |>.comp f3 |>.comp f4 |>.comp f5).weaken (by intro r h; simp at h ⊢; tauto)
  · exact m0.comp m1 |>.comp m2 |>.comp m3 |>.comp m4 |>.comp m5

/-- Integer meaning of the vector update, when its final coordinate fits.
    No intermediate product overflow restriction is required. -/
def appliedInt (s : State) (base : Word) (o j : Nat) : Int :=
  memInt s base (o+j) - ((memInt s base j*(bestRecord s base).q1.toInt +
    memInt s base (40+j)*(bestRecord s base).q2.toInt) + memInt s base (80+j)*(bestRecord s base).q3.toInt)

theorem appliedWord_int (s : State) (base : Word) (o j : Nat) :
    appliedWord s base o j = W64 (appliedInt s base o j) := by
  simp only [appliedWord,appliedInt,← W64_sub,← W64_add,← W64_mul,word_as_int]

theorem appliedWord_toInt {s : State} {base : Word} {o j : Nat} (h : Fits64 (appliedInt s base o j)) :
    (appliedWord s base o j).toInt = appliedInt s base o j := by rw [appliedWord_int,toInt_W64 h]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_apply
