import RiscvCandidate.Program
import RiscvCandidate.DimensionOne
import RiscvCandidate.ProgramLayout

/-! Exact input-word decoding for the protected byte serialization. -/
namespace HermiteSVP.RiscvCandidate.ProgramInitialInput
open Riscv RiscvZkvm.Rv64 ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem flatMap_get {α β : Type} (xs : List α) (f : α → List β) (width : Nat)
    (uniform : ∀ x∈xs,(f x).length=width) (i j : Nat)
    (hi : i<xs.length) (hj : j<width) :
    (xs.flatMap f)[width*i+j]?=(f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero]
      exact List.getElem?_append_left (by rw [uniform x (by simp)];exact hj)
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [uniform x (by simp)];simp only [Nat.mul_add,Nat.mul_one];omega)]
      rw [uniform x (by simp)]
      have offset : width*(i+1)+j-width=width*i+j := by simp only [Nat.mul_add,Nat.mul_one];omega
      rw [offset]
      exact ih (fun a ha => uniform a (by simp [ha])) i (by simpa using hi)

theorem entry_index {n : Nat} (i j : Fin n) : n*i.val+j.val<n*n := by
  have lower := Nat.mul_le_mul_left n (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.mul_succ] at lower
  omega

theorem input_words_entry {n : Nat} (basis : Basis n) (i j : Fin n) :
    (riscvInputWords basis)[1+n*i.val+j.val]?=some (BitVec.ofInt 64 (basis i j)) := by
  have index : 1+n*i.val+j.val=(n*i.val+j.val)+1 := by omega
  rw [index]
  simp only [riscvInputWords,List.getElem?_cons_succ]
  rw [flatMap_get (List.finRange n) _ n (by intro a ha;simp) i.val j.val
    (by simpa using i.isLt) j.isLt]
  simp [List.getElem?_map,List.getElem?_eq_getElem,j.isLt]

/-- Read one input word through the exact byte-packing definition. -/
theorem input_word {n : Nat} (basis : Basis n) (nle : n≤8) (index : Nat)
    (inside : index<1+n*n) :
    (riscvInitial Program.image basis).getMem (BitVec.ofNat 64 (riscvInputBase+8*index))=
      (riscvInputWords basis)[index]?.getD 0 := by
  simp only [riscvInitial,MachineState.getMem_setReg]
  change BitVec.ofNat 64 _ = _
  apply Eq.trans ?_ (DimensionOne.from_bytes ((riscvInputWords basis)[index]?.getD 0))
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have jbound : j<8 := Finset.mem_range.mp hj
  have nbound : n*n≤64 := by nlinarith
  have address : (BitVec.ofNat 64 (riscvInputBase+8*index)).toNat=riscvInputBase+8*index := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold riscvInputBase;omega
  rw [address]
  have inRange : riscvInputBase≤riscvInputBase+8*index+j ∧
      riscvInputBase+8*index+j<riscvInputBase+8*(1+n*n) := by omega
  simp only [inRange,↓reduceIte]
  have offset : riscvInputBase+8*index+j-riscvInputBase=8*index+j := by omega
  rw [offset]
  have div : (8*index+j)/8=index := by omega
  have mod : (8*index+j)%8=j := by omega
  simp [riscvInputByte,div,mod]

theorem input_entry {n : Nat} (basis : Basis n) (nle : n≤8) (i j : Fin n) :
    (riscvInitial Program.image basis).getMem
      (BitVec.ofNat 64 (riscvInputBase+8*(1+n*i.val+j.val)))=BitVec.ofInt 64 (basis i j) := by
  rw [input_word basis nle _ (by have h:=entry_index i j;omega),input_words_entry]
  rfl

theorem initial_registers {n : Nat} (basis : Basis n) :
    (riscvInitial Program.image basis).pc=4096#64 ∧
    (riscvInitial Program.image basis).getReg .x10=65536#64 ∧
    (riscvInitial Program.image basis).getReg .x11=131072#64 ∧
    (riscvInitial Program.image basis).getReg .x12=BitVec.ofNat 64 n := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end HermiteSVP.RiscvCandidate.ProgramInitialInput
