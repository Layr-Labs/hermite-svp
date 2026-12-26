import Submission.Rank4CandidateBlocks
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

abbrev memInt (s : State) (base : Word) (off : Nat) : Int := (workWord s base off).toInt

theorem word_as_int (w : Word) : W64 w.toInt = w := by simp

theorem W64_shift1 (x : Int) : W64 x <<< 1 = W64 (2*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = W64 2 by decide, W64_mul, mul_comm]

theorem word_shift1 (w : Word) : w <<< 1 = W64 (2*w.toInt) := by
  rw [← W64_shift1,word_as_int]

theorem MFrame.read_small {s t : State} {base : Word} {os : List Nat} {off : Nat}
    (h : MFrame s t base os) (ho : off<464) (hmax : os.all (fun o => decide (o<464)) = true)
    (hne : off ∉ os) : workWord t base off = workWord s base off := by
  apply h.read ho ?_ hne
  intro o hm
  exact of_decide_eq_true (List.all_eq_true.mp hmax o hm)

/-- The two projected dot products and squared norm after fixing q3. -/
def adjX (s : State) (base : Word) : Int := memInt s base 208 - memInt s base 320 * memInt s base 192
def adjY (s : State) (base : Word) : Int := memInt s base 216 - memInt s base 320 * memInt s base 200
def adjNorm (s : State) (base : Word) : Int :=
  memInt s base 232 - (2*memInt s base 224 - memInt s base 320 * memInt s base 176)*memInt s base 320

def secondNum (s : State) (base : Word) : Int :=
  memInt s base 160 * adjY s base - memInt s base 184 * adjX s base

def secondDen (s : State) (base : Word) : Int :=
  memInt s base 160 * memInt s base 168 - (memInt s base 184)^2

theorem q3_adjust_int {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 546) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 22 26 ∧ t.pc = pcAt 568 ∧
      t.getReg .x18 = workWord s base 160 ∧ t.getReg .x19 = workWord s base 184 ∧
      t.getReg .x21 = W64 (adjX s base) ∧ t.getReg .x22 = W64 (adjY s base) ∧
      workWord t base 352 = W64 (adjX s base) ∧ workWord t base 360 = W64 (adjY s base) ∧
      workWord t base 368 = W64 (adjNorm s base) ∧
      RFrame s t [.x14,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27] ∧ MFrame s t base [352,360,368] := by
  obtain ⟨t,run,pc,_,a,g,x,y,n,xm,ym,nm,rf,mf⟩ := q3_adjust_raw hpc hb safe
  have ex : W64 (adjX s base) = workWord s base 208 - workWord s base 320*workWord s base 192 := by
    simp only [adjX, ← W64_sub, ← W64_mul, word_as_int]
  have ey : W64 (adjY s base) = workWord s base 216 - workWord s base 320*workWord s base 200 := by
    simp only [adjY, ← W64_sub, ← W64_mul, word_as_int]
  have en : W64 (adjNorm s base) = workWord s base 232 - ((workWord s base 224 <<< 1)-workWord s base 320*workWord s base 176)*workWord s base 320 := by
    rw [word_shift1]
    simp only [adjNorm, ← W64_sub, ← W64_mul, word_as_int]
  refine ⟨t,run,pc,a,g,x.trans ex.symm,y.trans ey.symm,xm.trans ex.symm,ym.trans ey.symm,nm.trans en.symm,rf,mf⟩

end HermiteSVP.Rank4Research
