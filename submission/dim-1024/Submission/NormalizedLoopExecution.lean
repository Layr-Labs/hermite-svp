import Submission.NormalizedQuotientSafety
import Submission.NormalizedQuotientMemory

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HermiteSVP.Lll.NormalizedLoopExecution
open RiscvZkvm.Rv64 Riscv RiscvCandidate
open NormalizedBufferInvariant

def costSum {α : Type} (advance : α → α) (cost : α → Nat) : Nat → α → Nat
  | 0, _ => 0
  | remaining+1, s => cost s + costSum advance cost remaining (advance s)

theorem costSum_bound {α : Type} (advance : α → α) (cost : α → Nat)
    (bound : Nat) (bounded : ∀ s, cost s ≤ bound) (remaining : Nat) (s : α) :
    costSum advance cost remaining s ≤ remaining * bound := by
  induction remaining generalizing s with
  | zero => simp [costSum]
  | succ remaining ih =>
    rw [costSum, Nat.succ_mul]
    have tail := ih (advance s)
    have head := bounded s
    omega

def steps (m remaining : Nat) (s : State) : Nat :=
  costSum (fun t => NormalizedQuotient.state t m) (fun t => NormalizedQuotient.steps t m) remaining s
def cycles (m remaining : Nat) (s : State) : Nat :=
  costSum (fun t => NormalizedQuotient.state t m) (fun t => NormalizedQuotient.cycles t m) remaining s
def loopPC (start remaining : Nat) : Word :=
  BitVec.ofNat 64 (4096+4*(start+(if remaining=0 then 101 else 13)))

theorem steps_bound (m remaining : Nat) (s : State) :
    steps m remaining s ≤ remaining * (29*m+59) :=
  costSum_bound _ _ _ (fun t => NormalizedQuotient.steps_bound t m) remaining s
theorem cycles_bound (m remaining : Nat) (s : State) :
    cycles m remaining s ≤ remaining * (30*m+65) :=
  costSum_bound _ _ _ (fun t => NormalizedQuotient.cycles_bound t m) remaining s

theorem next_pc {s : State} {u v q : Word} {m k j originalN originalV start : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV)
    (pc : s.pc=loopPC start (j+1)) :
    (NormalizedQuotient.state s m).pc=loopPC start j := by
  have mbound : m < 2^64 := by have fits := layout.vFits; omega
  have jbound : j < 2^64 := by
    have fits := layout.qFits
    have remaining := current.remaining_le
    omega
  have counter : s.getReg .x23 = BitVec.ofNat 64 j := by
    simpa using current.header.counter (by omega)
  have atBody : s.pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
    simpa [loopPC] using pc
  have result := NormalizedQuotient.state_pc s m start layout.mPositive mbound
    current.header.dimension atBody
  by_cases zero : j=0
  · subst j
    simpa [counter, loopPC] using result
  · have different : s.getReg .x23 ≠ 0 := by
      rw [counter]
      intro same
      have h := congrArg BitVec.toNat same
      have : j=0 := by
        simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt jbound,show (0:Word).toNat=0 from rfl] using h
      exact zero this
    have branch : (if s.getReg .x23 == 0 then 101 else 13 : Nat)=13 := by
      split
      · next h => exact False.elim (different (eq_of_beq h))
      · rfl
    rw [branch] at result
    simpa only [loopPC,ite_eq_right_iff.mpr (fun h => False.elim (zero h))] using result

theorem run_pc {s : State} {u v q : Word} {m k remaining originalN originalV start : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k remaining originalN originalV)
    (pc : s.pc=loopPC start remaining) :
    (NormalizedQuotientMemory.run m remaining s).pc=BitVec.ofNat 64 (4096+4*(start+101)) := by
  induction remaining generalizing s with
  | zero => simpa [NormalizedQuotientMemory.run,loopPC] using pc
  | succ j ih => exact ih (NormalizedQuotientMemory.step layout current) (next_pc layout current pc)

theorem loop_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101, image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (u v q : Word)
    (m k remaining originalN originalV : Nat)
    (layout : Layout u v q m k) (current : Invariant s u v q m k remaining originalN originalV)
    (buffers : NormalizedQuotientSafety.Buffers image regions u v q m k)
    (pc : s.pc=loopPC start remaining) (fuel : Nat) :
    execute image (steps m remaining s+fuel) s regions=
      (execute image fuel (NormalizedQuotientMemory.run m remaining s) regions).charge (cycles m remaining s) := by
  induction remaining generalizing s with
  | zero => simp [steps,cycles,costSum,NormalizedQuotientMemory.run,charge_zero]
  | succ j ih =>
    have mbound : m < 2^64 := by have fits := layout.vFits; omega
    have inside : j < k := by have h := current.remaining_le; omega
    have atBody : s.pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
      simpa [loopPC] using pc
    have access := NormalizedQuotientSafety.Buffers.access buffers current.header layout.mPositive inside
    have first := NormalizedQuotient.quotient_at image start bounded codeAt s m layout.mPositive mbound
      current.header.dimension atBody (steps m j (NormalizedQuotient.state s m)+fuel) regions access
    have rest := ih (NormalizedQuotient.state s m) (NormalizedQuotientMemory.step layout current)
      (next_pc layout current pc)
    change execute image (NormalizedQuotient.steps s m+steps m j (NormalizedQuotient.state s m)+fuel) s regions=
      (execute image fuel (NormalizedQuotientMemory.run m j (NormalizedQuotient.state s m)) regions).charge
        (NormalizedQuotient.cycles s m+cycles m j (NormalizedQuotient.state s m))
    rw [Nat.add_assoc,first,rest,charge_add,Nat.add_comm]

end HermiteSVP.Lll.NormalizedLoopExecution

#print axioms HermiteSVP.Lll.NormalizedLoopExecution.steps_bound
#print axioms HermiteSVP.Lll.NormalizedLoopExecution.cycles_bound
#print axioms HermiteSVP.Lll.NormalizedLoopExecution.run_pc
#print axioms HermiteSVP.Lll.NormalizedLoopExecution.loop_at
