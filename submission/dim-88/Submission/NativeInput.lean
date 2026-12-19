import Submission.MemoryCopy
import Submission.MemoryView
import Submission.SignedLimb
import Submission.SignedMemory
import Submission.RegisterExecution

/-! Decode one signed64 input entry into four magnitude limbs followed by a sign flag.
The source is x18, destination x20. Only x10 through x13 are clobbered; all loads
precede stores, so the local conversion is safe even with overlapping buffers. -/
namespace HermiteSVP.Lll.NativeInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def signBit (w : Word) : Word := w >>> 63
def magnitude (w : Word) : Word := (w ^^^ (0-signBit w))-(0-signBit w)
def decoded (w : Word) : SignedWords := ⟨w.msb,[w.abs,0,0,0]⟩
def decodedWords (w : Word) : List Word := [w.abs,0,0,0,BitVec.ofNat 64 w.msb.toNat]

theorem signBit_eq (w : Word) : signBit w=BitVec.ofNat 64 w.msb.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold signBit
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  cases hm : w.msb
  · have bound := BitVec.toNat_lt_of_msb_false hm
    simpa only [hm,Bool.toNat_false,BitVec.toNat_ofNat,Nat.zero_mod] using Nat.div_eq_of_lt bound
  · have bound := BitVec.toNat_ge_of_msb_true hm
    have limit := w.isLt
    simp only [hm,Bool.toNat_true,BitVec.toNat_ofNat]
    norm_num at bound limit ⊢
    omega

theorem magnitude_eq (w : Word) : magnitude w=w.abs := by
  unfold magnitude
  rw [signBit_eq]
  cases hm : w.msb
  · simp [hm,BitVec.abs]
  · change (w ^^^ (0-1))-(0-1)=w.abs
    rw [show (0-1 : Word)=BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
    have absolute : w.abs = -w := by simp [BitVec.abs,hm]
    rw [absolute]
    calc
      _ = (~~~w)+1 := by
        rw [BitVec.sub_eq_add_neg]
        rfl
      _ = -w := (BitVec.neg_eq_not_add w).symm

theorem decoded_exact (w : Word) : signedValue (decoded w)=w.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  cases hm : w.msb
  · simp [signedValue,decoded,value,BitVec.toNat_abs,hm]
  · have bound := w.isLt.le
    simp only [signedValue,decoded,value,BitVec.toNat_abs,hm,↓reduceIte,
      BitVec.toNat_zero,Nat.mul_zero,Nat.add_zero]
    change -((2^64-w.toNat : Nat) : Int) = (w.toNat : Int)-(2^64 : Nat)
    rw [Int.natCast_sub bound]
    ring

def decode4Block : List Instr := [
  .LD .x10 .x18 0,
  .SRLI .x11 .x10 63,
  .SUB .x12 .x0 .x11,
  .XOR .x13 .x10 .x12,
  .SUB .x13 .x13 .x12,
  .SD .x20 .x13 0,
  .SD .x20 .x0 8,
  .SD .x20 .x0 16,
  .SD .x20 .x0 24,
  .SD .x20 .x11 32]
def decode4Image : Image := {code := [0x93503, 0x3f55593, 0x40b00633, 0xc546b3, 0x40c686b3, 0xda3023, 0xa3423, 0xa3823, 0xa3c23, 0x2ba3023], data := []}

theorem decode4_decode : decode4Image.code.map decodeInstruction=decode4Block.map (some ∘ Instruction.base) := by rfl

theorem decode4_preserved (s : State) :
    (runBlock decode4Block s).getReg .x1=s.getReg .x1 ∧
    (runBlock decode4Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock decode4Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock decode4Block s).getReg .x21=s.getReg .x21 ∧
    (runBlock decode4Block s).getReg .x29=s.getReg .x29 ∧
    (runBlock decode4Block s).getReg .x30=s.getReg .x30 ∧
    (runBlock decode4Block s).getReg .x31=s.getReg .x31 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem decode4_memory (s : State) :
    (runBlock decode4Block s).mem=
      (s.writeWords (s.getReg .x20) (decodedWords (s.getMem (s.getReg .x18)))).mem := by
  have hm := magnitude_eq (s.getMem (s.getReg .x18))
  have hs := signBit_eq (s.getMem (s.getReg .x18))
  simp [magnitude,signBit,MachineState.getReg,MachineState.getMem] at hm hs
  rw [hs] at hm
  simp [runBlock,decode4Block,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.setMem,MachineState.getMem,MachineState.writeWords,
    decodedWords,signExtend12,BitVec.add_assoc,hm,hs]

private theorem load_step (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rd rs : Reg) (offset : BitVec 12)
    (found : fetch image s=some (.base (.LD rd rs offset)))
    (allowed : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (aligned : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.LD rd rs offset)) regions).charge 1 := by
  have ha : instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true := by
    cases regions <;> exact allowed
  have hs : ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
    change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl
  rw [execute, found]
  simp only [ha, hs, instructionCycles]

private theorem store_step (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rs rt : Reg) (offset : BitVec 12)
    (found : fetch image s=some (.base (.SD rs rt offset)))
    (allowed : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (aligned : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.SD rs rt offset)) regions).charge 1 := by
  have ha : instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true := by
    cases regions <;> exact allowed
  have hs : ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
    change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl
  rw [execute, found]
  simp only [ha, hs, instructionCycles]

theorem decode4_at (image : Image) (start : Nat) (bounded : start+10<2^40)
    (codeAt : ∀ i<10, image.code[start+i]?=decode4Image.code[i]?)
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : ∀ i<5, MemoryCopy.allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*i)) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : ∀ i<5, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*i)) 8=true) :
    execute image (10+fuel) s regions =
      (execute image fuel (runBlock decode4Block s) regions).charge 10 := by
  let s1 := execInstrBr s (.LD .x10 .x18 0)
  have pc1 : s1.pc=BitVec.ofNat 64 (4096+4*(start+1)) := by
    change s.pc+4=_
    rw [hpc]
    have he : 4096+4*(start+0)+4=4096+4*(start+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f0 : fetch image s=some (.base (.LD .x10 .x18 0)) :=
    fetch_of_code image s (start+0) _ (by omega) hpc
      (by rw [codeAt 0 (by decide)]; rfl)
  have a0 : MemoryCopy.allows regions image (s.getReg .x18+signExtend12 (0 : BitVec 12)) false=true := by simpa [signExtend12] using loadAllowed
  have v0 : accessValid (s.getReg .x18+signExtend12 (0 : BitVec 12)) 8=true := by simpa [signExtend12] using loadAligned
  let s2 := execInstrBr s1 (.SRLI .x11 .x10 63)
  have pc2 : s2.pc=BitVec.ofNat 64 (4096+4*(start+2)) := by
    change s1.pc+4=_
    rw [pc1]
    have he : 4096+4*(start+1)+4=4096+4*(start+2) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f1 : fetch image s1=some (.base (.SRLI .x11 .x10 63)) :=
    fetch_of_code image s1 (start+1) _ (by omega) pc1
      (by rw [codeAt 1 (by decide)]; rfl)
  let s3 := execInstrBr s2 (.SUB .x12 .x0 .x11)
  have pc3 : s3.pc=BitVec.ofNat 64 (4096+4*(start+3)) := by
    change s2.pc+4=_
    rw [pc2]
    have he : 4096+4*(start+2)+4=4096+4*(start+3) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f2 : fetch image s2=some (.base (.SUB .x12 .x0 .x11)) :=
    fetch_of_code image s2 (start+2) _ (by omega) pc2
      (by rw [codeAt 2 (by decide)]; rfl)
  let s4 := execInstrBr s3 (.XOR .x13 .x10 .x12)
  have pc4 : s4.pc=BitVec.ofNat 64 (4096+4*(start+4)) := by
    change s3.pc+4=_
    rw [pc3]
    have he : 4096+4*(start+3)+4=4096+4*(start+4) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f3 : fetch image s3=some (.base (.XOR .x13 .x10 .x12)) :=
    fetch_of_code image s3 (start+3) _ (by omega) pc3
      (by rw [codeAt 3 (by decide)]; rfl)
  let s5 := execInstrBr s4 (.SUB .x13 .x13 .x12)
  have pc5 : s5.pc=BitVec.ofNat 64 (4096+4*(start+5)) := by
    change s4.pc+4=_
    rw [pc4]
    have he : 4096+4*(start+4)+4=4096+4*(start+5) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f4 : fetch image s4=some (.base (.SUB .x13 .x13 .x12)) :=
    fetch_of_code image s4 (start+4) _ (by omega) pc4
      (by rw [codeAt 4 (by decide)]; rfl)
  let s6 := execInstrBr s5 (.SD .x20 .x13 0)
  have pc6 : s6.pc=BitVec.ofNat 64 (4096+4*(start+6)) := by
    change s5.pc+4=_
    rw [pc5]
    have he : 4096+4*(start+5)+4=4096+4*(start+6) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f5 : fetch image s5=some (.base (.SD .x20 .x13 0)) :=
    fetch_of_code image s5 (start+5) _ (by omega) pc5
      (by rw [codeAt 5 (by decide)]; rfl)
  have a5 : MemoryCopy.allows regions image (s5.getReg .x20+signExtend12 (0 : BitVec 12)) true=true := storeAllowed 0 (by decide)
  have v5 : accessValid (s5.getReg .x20+signExtend12 (0 : BitVec 12)) 8=true := storeAligned 0 (by decide)
  let s7 := execInstrBr s6 (.SD .x20 .x0 8)
  have pc7 : s7.pc=BitVec.ofNat 64 (4096+4*(start+7)) := by
    change s6.pc+4=_
    rw [pc6]
    have he : 4096+4*(start+6)+4=4096+4*(start+7) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f6 : fetch image s6=some (.base (.SD .x20 .x0 8)) :=
    fetch_of_code image s6 (start+6) _ (by omega) pc6
      (by rw [codeAt 6 (by decide)]; rfl)
  have a6 : MemoryCopy.allows regions image (s6.getReg .x20+signExtend12 (8 : BitVec 12)) true=true := storeAllowed 1 (by decide)
  have v6 : accessValid (s6.getReg .x20+signExtend12 (8 : BitVec 12)) 8=true := storeAligned 1 (by decide)
  let s8 := execInstrBr s7 (.SD .x20 .x0 16)
  have pc8 : s8.pc=BitVec.ofNat 64 (4096+4*(start+8)) := by
    change s7.pc+4=_
    rw [pc7]
    have he : 4096+4*(start+7)+4=4096+4*(start+8) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f7 : fetch image s7=some (.base (.SD .x20 .x0 16)) :=
    fetch_of_code image s7 (start+7) _ (by omega) pc7
      (by rw [codeAt 7 (by decide)]; rfl)
  have a7 : MemoryCopy.allows regions image (s7.getReg .x20+signExtend12 (16 : BitVec 12)) true=true := storeAllowed 2 (by decide)
  have v7 : accessValid (s7.getReg .x20+signExtend12 (16 : BitVec 12)) 8=true := storeAligned 2 (by decide)
  let s9 := execInstrBr s8 (.SD .x20 .x0 24)
  have pc9 : s9.pc=BitVec.ofNat 64 (4096+4*(start+9)) := by
    change s8.pc+4=_
    rw [pc8]
    have he : 4096+4*(start+8)+4=4096+4*(start+9) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f8 : fetch image s8=some (.base (.SD .x20 .x0 24)) :=
    fetch_of_code image s8 (start+8) _ (by omega) pc8
      (by rw [codeAt 8 (by decide)]; rfl)
  have a8 : MemoryCopy.allows regions image (s8.getReg .x20+signExtend12 (24 : BitVec 12)) true=true := storeAllowed 3 (by decide)
  have v8 : accessValid (s8.getReg .x20+signExtend12 (24 : BitVec 12)) 8=true := storeAligned 3 (by decide)
  let s10 := execInstrBr s9 (.SD .x20 .x11 32)
  have pc10 : s10.pc=BitVec.ofNat 64 (4096+4*(start+10)) := by
    change s9.pc+4=_
    rw [pc9]
    have he : 4096+4*(start+9)+4=4096+4*(start+10) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
  have f9 : fetch image s9=some (.base (.SD .x20 .x11 32)) :=
    fetch_of_code image s9 (start+9) _ (by omega) pc9
      (by rw [codeAt 9 (by decide)]; rfl)
  have a9 : MemoryCopy.allows regions image (s9.getReg .x20+signExtend12 (32 : BitVec 12)) true=true := storeAllowed 4 (by decide)
  have v9 : accessValid (s9.getReg .x20+signExtend12 (32 : BitVec 12)) 8=true := storeAligned 4 (by decide)
  calc
    execute image (10+fuel) s regions = (execute image (fuel+9) s1 regions).charge 1 := by
      rw [show 10+fuel=(fuel+9)+1 by omega, load_step _ _ _ _ .x10 .x18 0 f0 a0 v0]
    _ = (execute image (fuel+8) s2 regions).charge 2 := by
      rw [show fuel+9=(fuel+8)+1 by omega, register_step image s1 _ regions (.SRLI .x11 .x10 63) (by rfl) f1, charge_add]
      rfl
    _ = (execute image (fuel+7) s3 regions).charge 3 := by
      rw [show fuel+8=(fuel+7)+1 by omega, register_step image s2 _ regions (.SUB .x12 .x0 .x11) (by rfl) f2, charge_add]
      rfl
    _ = (execute image (fuel+6) s4 regions).charge 4 := by
      rw [show fuel+7=(fuel+6)+1 by omega, register_step image s3 _ regions (.XOR .x13 .x10 .x12) (by rfl) f3, charge_add]
      rfl
    _ = (execute image (fuel+5) s5 regions).charge 5 := by
      rw [show fuel+6=(fuel+5)+1 by omega, register_step image s4 _ regions (.SUB .x13 .x13 .x12) (by rfl) f4, charge_add]
      rfl
    _ = (execute image (fuel+4) s6 regions).charge 6 := by
      rw [show fuel+5=(fuel+4)+1 by omega, store_step _ _ _ _ .x20 .x13 0 f5 a5 v5, charge_add]
    _ = (execute image (fuel+3) s7 regions).charge 7 := by
      rw [show fuel+4=(fuel+3)+1 by omega, store_step _ _ _ _ .x20 .x0 8 f6 a6 v6, charge_add]
    _ = (execute image (fuel+2) s8 regions).charge 8 := by
      rw [show fuel+3=(fuel+2)+1 by omega, store_step _ _ _ _ .x20 .x0 16 f7 a7 v7, charge_add]
    _ = (execute image (fuel+1) s9 regions).charge 9 := by
      rw [show fuel+2=(fuel+1)+1 by omega, store_step _ _ _ _ .x20 .x0 24 f8 a8 v8, charge_add]
    _ = (execute image (fuel+0) s10 regions).charge 10 := by
      rw [show fuel+1=(fuel+0)+1 by omega, store_step _ _ _ _ .x20 .x11 32 f9 a9 v9, charge_add]
      rfl
    _ = (execute image fuel (runBlock decode4Block s) regions).charge 10 := by rfl

theorem decode4_signed_memory (s : State) :
    (runBlock decode4Block s).mem=
      (SignedMemory.writeSigned s (s.getReg .x20)
        (decoded (s.getMem (s.getReg .x18)))).mem := by
  rw [decode4_memory]
  cases hm : (s.getMem (s.getReg .x18)).msb <;>
    simp [SignedMemory.writeSigned,decoded,decodedWords,MachineState.writeWords,
      bitWord,BitVec.add_assoc,hm]

theorem decode4_readSigned (s : State)
    (noWrap : (s.getReg .x20).toNat+40≤2^64) :
    SignedMemory.readSigned (runBlock decode4Block s) (s.getReg .x20) 4=
      decoded (s.getMem (s.getReg .x18)) := by
  exact SignedMemory.readSigned_of_write_effect s (runBlock decode4Block s)
    (s.getReg .x20) (decoded (s.getMem (s.getReg .x18))) (decode4_signed_memory s) noWrap

theorem decode4_value (s : State)
    (noWrap : (s.getReg .x20).toNat+40≤2^64) :
    signedValue (SignedMemory.readSigned (runBlock decode4Block s) (s.getReg .x20) 4)=
      (s.getMem (s.getReg .x18)).toInt := by
  rw [decode4_readSigned s noWrap,decoded_exact]

theorem decoded_ofInt (x : Int) (lo : -(2: Int)^63≤x) (hi : x<(2:Int)^63) :
    signedValue (decoded (BitVec.ofInt 64 x))=x := by
  rw [decoded_exact,BitVec.toInt_ofInt_eq_self (by decide) lo hi]

end HermiteSVP.Lll.NativeInput
