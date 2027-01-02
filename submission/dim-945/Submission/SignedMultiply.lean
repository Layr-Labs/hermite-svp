import Submission.MemoryMultiply
import Submission.SignedMemory

/-! Signed 256×256→512-bit product. Source signs occupy offset32; output sign
occupies offset64. Output magnitude must not overwrite either input sign word. -/
namespace HermiteSVP.Lll.SignedMultiply
open RiscvZkvm.Rv64 Riscv WordArithmetic LimbArithmetic LimbMemory SignedMemory MemoryMultiply

theorem normalized_sign (w : Word) :
    (if (0 : Word).ult w then (1 : Word) else 0)=bitWord (wordSign w) := by
  by_cases hw : w=0
  · subst w; rfl
  · have hn : w.toNat≠0 := by
      intro he
      exact hw (BitVec.eq_of_toNat_eq he)
    have hp : (0 : Word).ult w=true := by
      apply BitVec.ult_iff_toNat_lt.2
      change 0<w.toNat
      omega
    have hb : (w != 0)=true := bne_iff_ne.2 hw
    unfold bitWord wordSign
    rw [hp, hb]

theorem bitWord_xor (a b : Bool) : bitWord a ^^^ bitWord b=bitWord (a ^^ b) := by
  cases a <;> cases b <;> rfl

def signTailBlock : List Instr := [
  .LD .x10 .x18 32, .LD .x11 .x19 32,
  .SLTU .x10 .x0 .x10, .SLTU .x11 .x0 .x11,
  .XOR .x12 .x10 .x11, .SD .x20 .x12 64]

def signTailImage : Image :=
  {code := [0x02093503,0x0209b583,0x00a03533,0x00b035b3,0x00b54633,0x04ca3023],data := []}

theorem signTail_memory (s : State) :
    (runBlock signTailBlock s).mem=
      (s.setMem (s.getReg .x20+64)
        (bitWord (wordSign (s.getMem (s.getReg .x18+32)) ^^
          wordSign (s.getMem (s.getReg .x19+32))))).mem := by
  have raw : (runBlock signTailBlock s).mem=
      (s.setMem (s.getReg .x20+64)
        ((if (0 : Word).ult (s.getMem (s.getReg .x18+32)) then 1 else 0) ^^^
          (if (0 : Word).ult (s.getMem (s.getReg .x19+32)) then 1 else 0))).mem := by
    simp [runBlock, signTailBlock, execInstrBr, MachineState.getReg, MachineState.setReg,
      MachineState.setPC, MachineState.setMem, MachineState.getMem, signExtend12]
    rfl
  rw [normalized_sign, normalized_sign, bitWord_xor] at raw
  exact raw

def signedMul4Block : List Instr := mul4Block++signTailBlock
def signedMul4Image : Image := {code := mul4Image.code++signTailImage.code,data := []}

def signedProduct (s : State) : SignedWords :=
  ⟨wordSign (s.getMem (s.getReg .x18+32)) ^^ wordSign (s.getMem (s.getReg .x19+32)),
    productWords s⟩

theorem signedProduct_exact (s : State) :
    signedValue (signedProduct s)=
      signedValue (readSigned s (s.getReg .x18) 4)*signedValue (readSigned s (s.getReg .x19) 4) := by
  let an := wordSign (s.getMem (s.getReg .x18+32))
  let bn := wordSign (s.getMem (s.getReg .x19+32))
  change (if an ^^ bn then -(value (productWords s) : Int) else (value (productWords s) : Int))=
    (if an then -(value (s.readWords (s.getReg .x18) 4) : Int) else (value (s.readWords (s.getReg .x18) 4) : Int))*
    (if bn then -(value (s.readWords (s.getReg .x19) 4) : Int) else (value (s.readWords (s.getReg .x19) 4) : Int))
  rw [productWords_exact]
  cases an <;> cases bn <;> simp

theorem signedMul4_memory (s : State)
    (signA : ∀ i<8, s.getReg .x18+32≠s.getReg .x20+BitVec.ofNat 64 (8*i))
    (signB : ∀ i<8, s.getReg .x19+32≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (runBlock signedMul4Block s).mem=(writeSigned s (s.getReg .x20) (signedProduct s)).mem := by
  let u := runBlock mul4Block s
  have hm : u.mem=(s.writeWords (s.getReg .x20) (productWords s)).mem := mul4_memory s
  have ha : u.getMem (s.getReg .x18+32)=s.getMem (s.getReg .x18+32) := by
    calc
      _ = (s.writeWords (s.getReg .x20) (productWords s)).getMem (s.getReg .x18+32) := by
        simp only [MachineState.getMem, hm]
      _ = _ := writeWords_frame s _ _ _ (by simpa only [productWords_length] using signA)
  have hb : u.getMem (s.getReg .x19+32)=s.getMem (s.getReg .x19+32) := by
    calc
      _ = (s.writeWords (s.getReg .x20) (productWords s)).getMem (s.getReg .x19+32) := by
        simp only [MachineState.getMem, hm]
      _ = _ := writeWords_frame s _ _ _ (by simpa only [productWords_length] using signB)
  have hp18 : u.getReg .x18=s.getReg .x18 := (mul4_preserves s).2.1
  have hp19 : u.getReg .x19=s.getReg .x19 := (mul4_preserves s).2.2.1
  have hp20 : u.getReg .x20=s.getReg .x20 := (mul4_preserves s).2.2.2.1
  change (runBlock signTailBlock u).mem=_
  rw [signTail_memory, hp18, hp19, hp20, ha, hb]
  simp only [writeSigned, signedProduct, productWords_length, MachineState.setMem, hm]
  rfl

theorem signedMul4_exact (s : State)
    (signA : ∀ i<8, s.getReg .x18+32≠s.getReg .x20+BitVec.ofNat 64 (8*i))
    (signB : ∀ i<8, s.getReg .x19+32≠s.getReg .x20+BitVec.ofNat 64 (8*i))
    (noWrap : (s.getReg .x20).toNat+72≤2^64) :
    signedValue (readSigned (runBlock signedMul4Block s) (s.getReg .x20) 8)=
      signedValue (readSigned s (s.getReg .x18) 4)*signedValue (readSigned s (s.getReg .x19) 4) := by
  have he := readSigned_of_write_effect s (runBlock signedMul4Block s) (s.getReg .x20)
    (signedProduct s) (signedMul4_memory s signA signB) (by
      change (s.getReg .x20).toNat+8*((productWords s).length+1)≤2^64
      rw [productWords_length]
      exact noWrap)
  have hh : readSigned (runBlock signedMul4Block s) (s.getReg .x20) 8=signedProduct s := by
    simpa only [signedProduct, productWords_length] using he
  rw [hh, signedProduct_exact]

end HermiteSVP.Lll.SignedMultiply

#print axioms HermiteSVP.Lll.SignedMultiply.signedMul4_exact
