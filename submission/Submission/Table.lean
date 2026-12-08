import Submission.PairLayout

set_option maxRecDepth 300000

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvZkvm.Rv64

/-- Slot `1024-n` starts the length-`n` suffix. Two output bases cover the full
signed 12-bit store-offset range with one straight-line body. -/
def header : List (BitVec 32) := [0x0300306f, 0x006585b3, 0x80058493, 0x00001437,
  0x40848433, 0x00261393, 0x006383b3, 0x000042b7, 0x407282b3, 0x02828067]

def baseReg (slot : Nat) : Reg := if slot < 512 then .x8 else .x9

def displacement (slot : Nat) : Int := 8 * (slot : Int) - (if slot < 512 then 2048 else 6144)
def imm (slot : Nat) := BitVec.ofInt 12 (displacement slot)

private def storeEncoding (slot : Nat) : BitVec 32 :=
  let offset := imm slot
  let base := if slot < 512 then 8#5 else 9#5
  offset.extractLsb' 5 7 ++ 7#5 ++ base ++ 3#3 ++ offset.extractLsb' 0 5 ++ 0x23#7

def slotWord (slot part : Nat) : BitVec 32 :=
  if part = 0 then 0x00853383 else if part = 1 then storeEncoding slot
  else if slot = 1023 then 0x00100293 else 0x00650533

def table : List (BitVec 32) := List.ofFn (n := 3072) fun i => slotWord (i.val / 3) (i.val % 3)

def image : Image := ⟨header ++ (table ++ ([0x00000513, 0x00000073] ++ PairLayout.header ++ PairLayout.blocks.flatten)), RiscvArtifact.image.data⟩

private theorem tableWord {slot part : Nat} (hs : slot < 1024) (hp : part < 3) :
    image.code[10 + 3 * slot + part]? = some (slotWord slot part) := by
  change (header ++ (table ++ _))[10 + 3 * slot + part]? = _
  have hheader : header.length = 10 := rfl
  rw [List.getElem?_append_right (by omega), hheader]
  have pos : 10 + 3*slot + part - 10 = 3*slot + part := by omega
  have bound : 3*slot+part < 3072 := by omega
  have len : table.length = 3072 := List.length_ofFn
  rw [pos, List.getElem?_append_left (len ▸ bound), table, List.getElem?_ofFn,
    dif_pos bound]
  change some (slotWord ((3*slot+part)/3) ((3*slot+part)%3)) = _
  rw [show (3*slot+part)/3 = slot by omega, show (3*slot+part)%3 = part by omega]

/-- The encoded S-type fields decode to the specified signed store offset. -/
private def storeCorrect (slot : Nat) : Bool :=
  match decodeInstruction (storeEncoding slot) with
  | some (.base (.SD rs1 rs2 off)) => rs1 == baseReg slot && rs2 == .x7 && off == imm slot
  | _ => false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem stores_checked : ∀ i : Fin 1024, storeCorrect i.val = true := by decide

private theorem store_decoded (s : Nat) (hs : s < 1024) :
    decodeInstruction (storeEncoding s) = some (.base (.SD (baseReg s) .x7 (imm s))) := by
  have good := stores_checked ⟨s, hs⟩
  unfold storeCorrect at good
  split at good
  · rename_i reg data off eq
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    rw [eq, good.1.1, good.1.2, good.2]
  · contradiction

theorem fetch_load {s : Nat} (hs : s < 1024) :
    (image.code[10+3*s]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  rw [show 10+3*s = 10+3*s+0 by omega, tableWord hs (by decide : 0 < 3)]; rw [show slotWord s 0 = 0x00853383 by simp [slotWord]]; rfl

theorem fetch_store {s : Nat} (hs : s < 1024) :
    (image.code[10+3*s+1]?).bind decodeInstruction = some (.base (.SD (baseReg s) .x7 (imm s))) := by
  rw [tableWord hs (by decide : 1 < 3)]; exact store_decoded s hs

theorem fetch_advance {s : Nat} (hs : s < 1023) :
    (image.code[10+3*s+2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  rw [tableWord (by omega) (by decide : 2 < 3)]; simp only [slotWord, if_neg (by decide : 2 ≠ 0),
    if_neg (by decide : 2 ≠ 1), if_neg (by omega : s ≠ 1023)]; rfl

theorem fetch_halt_code : (image.code[3081]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := by
  change (image.code[10+3*1023+2]?).bind decodeInstruction = _
  rw [tableWord (by decide : 1023 < 1024) (by decide : 2 < 3)]; rfl

theorem fetch_status : (image.code[3082]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
  change (header ++ (table ++ ([0x00000513, 0x00000073] ++ PairLayout.header ++ PairLayout.blocks.flatten)))[3082]?.bind decodeInstruction = _
  have h : header.length = 10 := rfl
  have len : table.length = 3072 := List.length_ofFn
  rw [List.getElem?_append_right (by omega), h, List.getElem?_append_right (by omega), len]; rfl

theorem fetch_ecall : (image.code[3083]?).bind decodeInstruction = some (.base .ECALL) := by
  change (header ++ (table ++ ([0x00000513, 0x00000073] ++ PairLayout.header ++ PairLayout.blocks.flatten)))[3083]?.bind decodeInstruction = _
  have h : header.length = 10 := rfl
  have len : table.length = 3072 := List.length_ofFn
  rw [List.getElem?_append_right (by omega), h, List.getElem?_append_right (by omega), len]; rfl

end HermiteSVP.FirstColumnCopy
