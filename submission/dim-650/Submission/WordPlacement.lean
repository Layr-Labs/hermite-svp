import Submission.WordExecution
import Submission.WordMultiply
import Submission.RegisterExecution

/-! Relocatable scalar kernels, including the five-instruction multiply-add.
The caller supplies a code-fragment equality; the theorem executes those exact
encoded instructions at any bounded location in the complete image. -/
namespace HermiteSVP.Lll.WordArithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate

def mulAddImage : Image :=
  {code := [0x02b506b3, 0x02b53733, 0x00c687b3, 0x00d7b833, 0x01070733], data := []}

theorem mulImage_at (image : Image) (start : Nat) (bounded : start+2<2^40)
    (codeAt : ∀ j<2, image.code[start+j]?=mulImage.code[j]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (2+fuel) s regions =
      (execute image fuel (runBlock mulBlock s) regions).charge 4 := by
  apply registerBlock_at mulBlock ?_ image start bounded ?_ s hpc fuel regions
  · intro i hi
    simp only [mulBlock, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro j hj
    change j<2 at hj
    rw [codeAt j hj]
    interval_cases j <;> rfl

theorem addImage_at (image : Image) (start : Nat) (bounded : start+2<2^40)
    (codeAt : ∀ j<2, image.code[start+j]?=addImage.code[j]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (2+fuel) s regions =
      (execute image fuel (runBlock addBlock s) regions).charge 2 := by
  apply registerBlock_at addBlock ?_ image start bounded ?_ s hpc fuel regions
  · intro i hi
    simp only [addBlock, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro j hj
    change j<2 at hj
    rw [codeAt j hj]
    interval_cases j <;> rfl

theorem adcImage_at (image : Image) (start : Nat) (bounded : start+5<2^40)
    (codeAt : ∀ j<5, image.code[start+j]?=adcImage.code[j]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (5+fuel) s regions =
      (execute image fuel (runBlock adcBlock s) regions).charge 5 := by
  apply registerBlock_at adcBlock ?_ image start bounded ?_ s hpc fuel regions
  · intro i hi
    simp only [adcBlock, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    change j<5 at hj
    rw [codeAt j hj]
    interval_cases j <;> rfl

theorem sbcImage_at (image : Image) (start : Nat) (bounded : start+5<2^40)
    (codeAt : ∀ j<5, image.code[start+j]?=sbcImage.code[j]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (5+fuel) s regions =
      (execute image fuel (runBlock sbcBlock s) regions).charge 5 := by
  apply registerBlock_at sbcBlock ?_ image start bounded ?_ s hpc fuel regions
  · intro i hi
    simp only [sbcBlock, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    change j<5 at hj
    rw [codeAt j hj]
    interval_cases j <;> rfl

theorem mulAddImage_at (image : Image) (start : Nat) (bounded : start+5<2^40)
    (codeAt : ∀ j<5, image.code[start+j]?=mulAddImage.code[j]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (5+fuel) s regions =
      (execute image fuel (runBlock mulAddBlock s) regions).charge 7 := by
  apply registerBlock_at mulAddBlock ?_ image start bounded ?_ s hpc fuel regions
  · intro i hi
    simp only [mulAddBlock, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    change j<5 at hj
    rw [codeAt j hj]
    interval_cases j <;> rfl

theorem mulAddImage_run (s : State) (hpc : s.pc=4096) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute mulAddImage (5+fuel) s regions =
      (execute mulAddImage fuel (runBlock mulAddBlock s) regions).charge 7 := by
  exact mulAddImage_at mulAddImage 0 (by decide) (by intro j hj; simp) s hpc fuel regions

theorem mulAddImage_exact (s : State) (hpc : s.pc=4096)
    (regions : Option MemoryRegions) :
    let result := execute mulAddImage 5 s regions
    (result.state.getReg .x15).toNat+(result.state.getReg .x14).toNat*radix=
      (s.getReg .x10).toNat*(s.getReg .x11).toNat+(s.getReg .x12).toNat ∧
      result.cycles=7 := by
  have he := mulAddImage_run s hpc 0 regions
  simp only [Nat.add_zero] at he
  dsimp
  rw [he]
  exact ⟨mulAddBlock_exact s, rfl⟩

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.mulImage_at
#print axioms HermiteSVP.Lll.WordArithmetic.adcImage_at
#print axioms HermiteSVP.Lll.WordArithmetic.sbcImage_at
#print axioms HermiteSVP.Lll.WordArithmetic.mulAddImage_exact
