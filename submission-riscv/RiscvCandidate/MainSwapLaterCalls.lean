import RiscvCandidate.MainSwapLaterBlocks
import RiscvCandidate.SwapCycles

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem run_copyCall (block : Block) (state : State) (n k i : Nat) (value : Int) (valueBits : Nat)
    (copy : IsCopy block) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*callIndex block))
    (control : MainSwapRows.Control state n k i)
    (stored : StoresInt state (workSlot (leftIndex block k i)) value)
    (valueBound : value.natAbs ≤ 2^valueBits) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps ≤ copyCallBudget valueBits + 7 ∧
      CallResult state finish block k i value := by
  have target : callTarget block=520 ∧ (instructions block).length≤7 := by
    rcases copy with rfl|rfl|rfl|rfl <;> simp [callTarget,instructions]
  have ids:=indices block k i hk hi
  have args:=callEnd_arguments block state n k i control
  have fields:=callEnd_control block state pc
  have prepare:=callEnd_effect block state
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workCopyBounded (callEnd block state) (destination block k i) (leftIndex block k i) value valueBits
      (by simpa only [target.1] using fields.1) args.1 args.2.1
      (prepare.frame _ (by omega) (by simp) stored)
      (by omega) (by omega) ids.2.2.2.1 valueBound (control.after prepare.main).stack
  refine ⟨finish,(instructions block).length+steps,(run_setup block state pc).thenDo run,
    by have h:=target.2; omega,⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2]; exact return_aligned block
  · simpa using prepare.trans result.effect

theorem run_mulCall (block : Block) (state : State) (n k i : Nat)
    (left right : Int) (leftBits rightBits : Nat) (multiply : IsMul block)
    (hk : k<8) (hi : i<8) (pc : state.pc=BitVec.ofNat 64 (4096+4*callIndex block))
    (control : MainSwapRows.Control state n k i)
    (leftStored : StoresInt state (workSlot (leftIndex block k i)) left)
    (rightStored : StoresInt state (workSlot (rightIndex block)) right)
    (leftBound : left.natAbs≤2^leftBits) (rightBound : right.natAbs≤2^rightBits)
    (capacity : leftBits/32+1+(rightBits/32+1)≤256) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramMul.multiplicationCallBudget (leftBits/32+1) (rightBits/32+1) + 7 ∧
      CallResult state finish block k i (left*right) := by
  have target : callTarget block=707 ∧ ¬IsCopy block ∧ (instructions block).length≤7 := by
    rcases multiply with rfl|rfl|rfl|rfl <;> simp [callTarget,IsCopy,instructions]
  have ids:=indices block k i hk hi
  have args:=callEnd_arguments block state n k i control
  have fields:=callEnd_control block state pc
  have prepare:=callEnd_effect block state
  obtain ⟨finish,steps,cycles,run,budget,result⟩ :=
    run_workMul (callEnd block state) (destination block k i) (leftIndex block k i)
      (rightIndex block) left right leftBits rightBits
      (by simpa only [target.1] using fields.1) args.1 args.2.1 (args.2.2 target.2.1)
      (prepare.frame _ (by omega) (by simp) leftStored)
      (prepare.frame _ (by omega) (by simp) rightStored)
      (by omega) (by omega) (by omega) ids.2.2.2.1 ids.2.2.2.2
      leftBound rightBound capacity (control.after prepare.main).stack
  refine ⟨finish,(instructions block).length+steps,(instructions block).length+cycles,
    (run_setup block state pc).thenDo run,by have h:=target.2.2; omega,
    ⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2]; exact return_aligned block
  · simpa using prepare.trans result.effect

theorem run_addCall (block : Block) (state : State) (n k i : Nat) (left right : Int) (operandBits : Nat)
    (add : block=.sum ∨ block=.difference) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*callIndex block))
    (control : MainSwapRows.Control state n k i)
    (leftStored : StoresInt state (workSlot (leftIndex block k i)) left)
    (rightStored : StoresInt state (workSlot (rightIndex block)) right)
    (leftBound : left.natAbs≤2^operandBits) (rightBound : right.natAbs≤2^operandBits)
    (capacity : operandBits/32+1 < 256) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps ≤ addSubCallBudget operandBits + 4 ∧
      CallResult state finish block k i (if block=.difference then left-right else left+right) := by
  have target : callTarget block=ProgramAddSub.entryIndex (decide (block=.difference)) ∧
      ¬IsCopy block ∧ (instructions block).length≤4 := by
    rcases add with rfl|rfl <;> simp [callTarget,IsCopy,instructions,ProgramAddSub.entryIndex]
  have ids:=indices block k i hk hi
  have args:=callEnd_arguments block state n k i control
  have fields:=callEnd_control block state pc
  have prepare:=callEnd_effect block state
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workAddSubBounded (callEnd block state) (destination block k i) (leftIndex block k i)
      (rightIndex block) left right (decide (block=.difference)) operandBits
      (by simpa only [target.1] using fields.1) args.1 args.2.1 (args.2.2 target.2.1)
      (prepare.frame _ (by omega) (by simp) leftStored)
      (prepare.frame _ (by omega) (by simp) rightStored)
      (by omega) (by omega) (by omega) ids.2.2.2.1 ids.2.2.2.2
      leftBound rightBound capacity (control.after prepare.main).stack
  refine ⟨finish,(instructions block).length+steps,(run_setup block state pc).thenDo run,
    by have h:=target.2.2; omega,⟨?_,?_,?_⟩⟩
  · simpa only [decide_eq_true_eq] using result.stored
  · rw [result.pc,fields.2]; exact return_aligned block
  · simpa using prepare.trans result.effect

theorem later_numerator_bound (d a B b : Int) (dBits aBits pBits bBits : Nat)
    (hd : d.natAbs ≤ 2 ^ dBits) (ha : a.natAbs ≤ 2 ^ aBits)
    (hB : B.natAbs ≤ 2 ^ pBits) (hb : b.natAbs ≤ 2 ^ bBits) :
    (d * a + B * b).natAbs ≤ 2 ^ swapNumeratorBits dBits aBits pBits bBits ∧
      (d * a - B * b).natAbs ≤ 2 ^ swapNumeratorBits dBits aBits pBits bBits := by
  let width := max (dBits + aBits) (pBits + bBits)
  have first : (d*a).natAbs ≤ 2 ^ width := (mul_abs_pow_bound d a dBits aBits hd ha).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_left (dBits + aBits) (pBits + bBits)))
  have second : (B*b).natAbs ≤ 2 ^ width := (mul_abs_pow_bound B b pBits bBits hB hb).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right (dBits + aBits) (pBits + bBits)))
  refine ⟨add_abs_pow_bound _ _ width first second, ?_⟩
  simpa only [sub_eq_add_neg, Int.natAbs_neg, swapNumeratorBits, width] using
    add_abs_pow_bound (d * a) (-(B * b)) width first (by simpa using second)

theorem run_divCall (block : Block) (state : State) (n k i : Nat) (num den : Int) (numeratorBits divisorBits quotientBits : Nat)
    (divide : IsDivision block) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*callIndex block))
    (control : MainSwapRows.Control state n k i)
    (numeratorStored : StoresInt state (workSlot (leftIndex block k i)) num)
    (denominatorStored : StoresInt state (workSlot (rightIndex block)) den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (numBound : num.natAbs ≤ 2 ^ numeratorBits) (denBound : den.natAbs ≤ 2 ^ divisorBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506) (positive : 0<den)
    (quotientBound : (num/den).natAbs ≤ 2^quotientBits) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramDiv.divisionCallBudgetWithQuotient numeratorBits divisorBits quotientBits + 4 ∧
      finish.pc=BitVec.ofNat 64 (4096+4*returnIndex block) ∧
      StoresInt finish (workSlot (destination block k i)) (num/den) ∧
      WorkEffect state finish [destination block k i,280,281] := by
  have target : callTarget block=836 ∧ ¬IsCopy block ∧ (instructions block).length≤4 := by
    rcases divide with rfl|rfl <;> simp [callTarget,IsCopy,instructions]
  have ids:=indices block k i hk hi
  have args:=callEnd_arguments block state n k i control
  have fields:=callEnd_control block state pc
  have prepare:=callEnd_effect block state
  have absBound : num.natAbs / den.natAbs ≤ 2 ^ quotientBits := by
    rw [Int.natAbs_ediv] at quotientBound
    exact (Nat.le_add_right _ _).trans quotientBound
  obtain ⟨finish,steps,cycles,run,budget,result⟩ :=
    run_workDivWithQuotient (callEnd block state) (destination block k i) (leftIndex block k i)
      (rightIndex block) num den numeratorBits divisorBits quotientBits (by simpa only [target.1] using fields.1)
      args.1 args.2.1 (args.2.2 target.2.1)
      (prepare.frame _ (by omega) (by simp) numeratorStored)
      (prepare.frame _ (by omega) (by simp) denominatorStored)
      (prepare.frame _ (by decide) (by simp) oneStored)
      ids.1 ids.2.1 ids.2.2.1 (Ne.symm ids.2.2.2.1) (Ne.symm ids.2.2.2.2)
      numBound denBound absBound numRoom denRoom positive (control.after prepare.main).stack
  refine ⟨finish,(instructions block).length+steps,(instructions block).length+cycles,(run_setup block state pc).thenDo run,
    by have h:=target.2.2; omega,?_,result.stored,?_⟩
  · rw [result.pc,fields.2]; exact return_aligned block
  · simpa using prepare.trans result.effect

end HermiteSVP.RiscvCandidate.MainSwapLater
