import Submission.CellImage64Leaves

set_option autoImplicit false
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate

/-- A single literal slice equality supplies every instruction placement,
without repeatedly reducing the entire preceding image for each word. -/
theorem decoded_slice (whole : Image) (start : Nat) (instructions : List Instr)
    (slice : ((whole.code.drop start).take instructions.length).map decodeInstruction=
      instructions.map (some ∘ Instruction.base)) :
    ∀i (hi : i < instructions.length),
      (whole.code[start+i]?).bind decodeInstruction=some (.base instructions[i]) := by
  intro i hi
  have entry := congrArg (fun words : List (Option Instruction) => words[i]?) slice
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_take_of_lt hi,List.getElem?_drop] at entry
  have lookup : instructions[i]?=some instructions[i] := by simp [hi]
  rw [lookup] at entry
  cases address : whole.code[start+i]? with
  | none => simp [address] at entry
  | some word =>
    simpa only [address,Option.map_some,Option.bind_some,Function.comp_apply,Option.some.injEq] using entry

end HermiteSVP.Lll.CellImage64
