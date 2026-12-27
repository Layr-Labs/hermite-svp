import Submission.Rank4CandidateMath
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def leafNum (s : State) (base : Word) : Int := memInt s base 352-memInt s base 336*memInt s base 184

def leafQ (s : State) (base : Word) : Int := roundTZ (leafNum s base) (memInt s base 160)

def leafCost (s : State) (base : Word) : Int :=
  memInt s base 368 - ((2*memInt s base 360-memInt s base 336*memInt s base 168)*memInt s base 336 +
     (2*leafNum s base-leafQ s base*memInt s base 160)*leafQ s base)

/-- One complete leaf evaluation before its signed comparison with the
    incumbent. The q1 coefficient is the exact nearest-integer quotient;
    cost arithmetic is correct modulo 2^64, even if an intermediate wraps. -/
theorem cvp3_leaf_score {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 583) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (hnum : -(2:Int)^60 ≤ leafNum s base ∧ leafNum s base < 2^60)
    (hden : 0 < memInt s base 160 ∧ memInt s base 160 < 2^60) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 30 ∧ cycles ≤ 38 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 606 ∧
      t.getReg .x14 = W64 (leafQ s base) ∧ t.getReg .x16 = workWord s base 336 ∧
      t.getReg .x23 = W64 (leafCost s base) ∧ t.getReg .x30 = workWord s base 376 ∧
      RFrame s t [.x1,.x14,.x16,.x18,.x19,.x20,.x21,.x22,.x23,.x27,.x28,.x30,.x31] ∧
      MFrame s t base [] := by
  obtain ⟨u,r0,p0,j,a,c,g,x,y,n,den,num,rf0,mf0⟩ := leaf_inputs_raw hpc hb safe
  have bu := (rf0 .x15 (by decide)).trans hb
  have hg : u.getReg .x28 = W64 (leafNum s base) := by
    rw [num]; simp only [leafNum,← W64_sub,← W64_mul,word_as_int]
  have hd : u.getReg .x27 = W64 (memInt s base 160) := by
    rw [den,W64_signExtend12_zero,W64_zero,BitVec.add_zero,word_as_int]
  let v := (u.setReg .x1 (pcAt 594)).setPC (pcAt 149)
  have r1 : GuardedRuns regions u v 1 1 :=
    step_jal (s := u) (idx := 593) (rd := .x1) (off := -1776) (target := pcAt 149) (by decide) p0 rfl (by decide)
  have sp := reg_write_spec (s := u) (rd := .x1) (v := pcAt 594) (p := pcAt 149) (by decide)
  have hvn : v.getReg .x28 = W64 (leafNum s base) := (sp.2.2.1 .x28 (by decide)).trans hg
  have hvd : v.getReg .x27 = W64 (memInt s base 160) := (sp.2.2.1 .x27 (by decide)).trans hd
  obtain ⟨w,steps,cycles,r2,hs,hc,p2,out,rf2,mf2⟩ := round64_spec (regions := regions) (retIdx := 594)
    (by decide) rfl sp.2.1 hvn hvd hnum hden
  have bw := (rf2 .x15 (by decide) (by decide)).trans ((sp.2.2.1 .x15 (by decide)).trans bu)
  obtain ⟨t,r3,p3,q1,cost,old,rf3,mf3⟩ := leaf_cost_raw p2 bw safe
  have keep (r : Reg) (h1 : r≠.x1) (h30 : r≠.x30) (h31 : r≠.x31) : w.getReg r = u.getReg r :=
    (rf2 r h30 h31).trans (sp.2.2.1 r h1)
  have mem : ∀ a, w.getMem a = s.getMem a := fun a => (mf2 a).trans ((sp.2.2.2 a).trans (mf0 a (by simp)))
  have q : t.getReg .x14 = W64 (leafQ s base) := by
    rw [q1,out,W64_signExtend12_zero,W64_add,add_zero]; rfl
  have cj : t.getReg .x16 = workWord s base 336 := by
    rw [rf3 .x16 (by decide),keep .x16 (by decide) (by decide) (by decide),j]
  have cp : t.getReg .x23 = W64 (leafCost s base) := by
    rw [cost,keep .x23 (by decide) (by decide) (by decide),keep .x22 (by decide) (by decide) (by decide),
      keep .x16 (by decide) (by decide) (by decide),keep .x19 (by decide) (by decide) (by decide),
      keep .x18 (by decide) (by decide) (by decide),keep .x28 (by decide) (by decide) (by decide),
      n,y,j,c,a,hg,out,W64_signExtend12_zero,W64_add,add_zero]
    -- Rewrite only the original memory words into signed encodings.
    conv_lhs => rw [← word_as_int (workWord s base 368), ← word_as_int (workWord s base 360),
      ← word_as_int (workWord s base 336), ← word_as_int (workWord s base 168), ← word_as_int (workWord s base 160)]
    simp only [W64_shift1,W64_mul,W64_sub,W64_add,leafCost,leafQ]
  have hp : t.getReg .x30 = workWord s base 376 := by
    unfold workWord at *; rw [old,mem]
  refine ⟨t,11+steps+12,12+cycles+16,by omega,by omega,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,p3,q,cj,cp,hp,?_,?_⟩
  · intro r hr
    have h0 : r ∉ ([.x16,.x18,.x19,.x20,.x21,.x22,.x23,.x28,.x27] : List Reg) := by simp at hr ⊢; tauto
    have h3 : r ∉ ([.x14,.x30,.x28,.x27,.x23] : List Reg) := by simp at hr ⊢; tauto
    have hr1 : r ≠ .x1 := by intro h; apply hr; simp [h]
    have hr30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have hr31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    rw [rf3 r h3,keep r hr1 hr30 hr31,rf0 r h0]
  · intro a ha; rw [mf3 a (by simp),mem]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_leaf_score
