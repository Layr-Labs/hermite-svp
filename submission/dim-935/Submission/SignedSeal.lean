import Submission.SignedMultiply

/-! Four real RV instructions that copy/normalize a source sign after a magnitude
operation, optionally negating that sign for subtraction. -/
namespace HermiteSVP.Lll.SignedSeal
open RiscvZkvm.Rv64 Riscv WordArithmetic LimbArithmetic LimbMemory SignedMemory SignedMultiply

def sealBlock (offset : BitVec 12) (src : Reg) (flip : Bool) : List Instr := [
  .LD .x10 src offset, .SLTU .x10 .x0 .x10,
  .XORI .x10 .x10 (if flip then 1 else 0), .SD .x20 .x10 offset]

theorem seal_memory (s : State) (offset : BitVec 12) (src : Reg) (flip : Bool) :
    (runBlock (sealBlock offset src flip) s).mem=
      (s.setMem (s.getReg .x20+signExtend12 offset)
        (bitWord (wordSign (s.getMem (s.getReg src+signExtend12 offset)) ^^ flip))).mem := by
  have raw : (runBlock (sealBlock offset src flip) s).mem=
      (s.setMem (s.getReg .x20+signExtend12 offset)
        ((if (0 : Word).ult (s.getMem (s.getReg src+signExtend12 offset)) then 1 else 0) ^^^
          signExtend12 (if flip then 1 else 0))).mem := by
    cases flip <;>
      simp [runBlock, sealBlock, execInstrBr, MachineState.getReg, MachineState.setReg,
        MachineState.setPC, MachineState.setMem, MachineState.getMem]
    all_goals rfl
  have hs : signExtend12 (if flip then 1 else 0)=bitWord flip := by cases flip <;> rfl
  rw [normalized_sign, hs, bitWord_xor] at raw
  exact raw

theorem seal_pointers (s : State) (offset : BitVec 12) (src : Reg) (flip : Bool) :
    (runBlock (sealBlock offset src flip) s).getReg .x18=s.getReg .x18 ∧
    (runBlock (sealBlock offset src flip) s).getReg .x19=s.getReg .x19 ∧
    (runBlock (sealBlock offset src flip) s).getReg .x20=s.getReg .x20 := by
  exact ⟨rfl,rfl,rfl⟩

theorem seal_after_write (initial u : State) (dst source : Word) (ws : List Word)
    (offset : BitVec 12) (src : Reg) (flip : Bool)
    (effect : u.mem=(initial.writeWords dst ws).mem)
    (dstReg : u.getReg .x20=dst) (srcReg : u.getReg src=source)
    (offsetValue : signExtend12 offset=BitVec.ofNat 64 (8*ws.length))
    (apart : ∀ j<ws.length, source+signExtend12 offset≠dst+BitVec.ofNat 64 (8*j)) :
    (runBlock (sealBlock offset src flip) u).mem=
      (writeSigned initial dst
        ⟨wordSign (initial.getMem (source+signExtend12 offset)) ^^ flip,ws⟩).mem := by
  have hread : u.getMem (source+signExtend12 offset)=initial.getMem (source+signExtend12 offset) := by
    calc
      _ = (initial.writeWords dst ws).getMem (source+signExtend12 offset) := by
        simp only [MachineState.getMem, effect]
      _ = _ := writeWords_frame initial dst ws _ apart
  rw [seal_memory, dstReg, srcReg, hread]
  simp only [writeSigned, MachineState.setMem, effect, offsetValue]

theorem seal_decode (initial u : State) (dst source : Word) (ws : List Word)
    (offset : BitVec 12) (src : Reg) (flip : Bool)
    (effect : u.mem=(initial.writeWords dst ws).mem)
    (dstReg : u.getReg .x20=dst) (srcReg : u.getReg src=source)
    (offsetValue : signExtend12 offset=BitVec.ofNat 64 (8*ws.length))
    (apart : ∀ j<ws.length, source+signExtend12 offset≠dst+BitVec.ofNat 64 (8*j))
    (noWrap : dst.toNat+8*(ws.length+1)≤2^64) :
    readSigned (runBlock (sealBlock offset src flip) u) dst ws.length=
      ⟨wordSign (initial.getMem (source+signExtend12 offset)) ^^ flip,ws⟩ := by
  exact readSigned_of_write_effect initial (runBlock (sealBlock offset src flip) u) dst
    ⟨wordSign (initial.getMem (source+signExtend12 offset)) ^^ flip,ws⟩
    (seal_after_write initial u dst source ws offset src flip effect dstReg srcReg offsetValue apart) noWrap

end HermiteSVP.Lll.SignedSeal

#print axioms HermiteSVP.Lll.SignedSeal.seal_memory
#print axioms HermiteSVP.Lll.SignedSeal.seal_after_write
