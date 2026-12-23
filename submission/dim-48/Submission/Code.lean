import RiscvArtifact
import Submission.StepLib
import OutputCapacity

namespace HermiteSVP.Dim48

open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option linter.unusedTactic false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

abbrev image : Image := RiscvArtifact.image

private theorem len_code_0 : RiscvArtifact.code_0.length = 32 := rfl
private theorem len_code_1 : RiscvArtifact.code_1.length = 32 := rfl
private theorem len_code_2 : RiscvArtifact.code_2.length = 32 := rfl
private theorem len_code_3 : RiscvArtifact.code_3.length = 16 := rfl
private theorem len_code_join_0_0 : RiscvArtifact.code_join_0_0.length = 64 := by unfold RiscvArtifact.code_join_0_0; rw [List.length_append, len_code_0, len_code_1]
private theorem len_code_join_0_1 : RiscvArtifact.code_join_0_1.length = 48 := by unfold RiscvArtifact.code_join_0_1; rw [List.length_append, len_code_2, len_code_3]
private theorem len_code_join_1_0 : RiscvArtifact.code_join_1_0.length = 112 := by unfold RiscvArtifact.code_join_1_0; rw [List.length_append, len_code_join_0_0, len_code_join_0_1]

theorem dec_0 : (image.code[0]?).bind decodeInstruction = some (.base (.ADDI .x1 .x10 (8#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[0]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[0]? = RiscvArtifact.code_0[0]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 0) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 0) (by rw [len_code_0]; omega))))]; rfl
theorem dec_1 : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x2 .x11 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[1]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[1]? = RiscvArtifact.code_0[1]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 1) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 1) (by rw [len_code_0]; omega))))]; rfl
theorem dec_2 : (image.code[2]?).bind decodeInstruction = some (.base (.ADDI .x3 .x12 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[2]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[2]? = RiscvArtifact.code_0[2]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 2) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 2) (by rw [len_code_0]; omega))))]; rfl
theorem dec_3 : (image.code[3]?).bind decodeInstruction = some (.base (.MUL .x4 .x12 .x13)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[3]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[3]? = RiscvArtifact.code_0[3]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 3) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 3) (by rw [len_code_0]; omega))))]; rfl
theorem dec_4 : (image.code[4]?).bind decodeInstruction = some (.base (.SLLI .x4 .x4 (3#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[4]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[4]? = RiscvArtifact.code_0[4]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 4) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 4) (by rw [len_code_0]; omega))))]; rfl
theorem dec_5 : (image.code[5]?).bind decodeInstruction = some (.base (.ADD .x9 .x13 .x14)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[5]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[5]? = RiscvArtifact.code_0[5]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 5) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 5) (by rw [len_code_0]; omega))))]; rfl
theorem dec_6 : (image.code[6]?).bind decodeInstruction = some (.base (.ADDI .x7 .x9 (4093#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[6]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[6]? = RiscvArtifact.code_0[6]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 6) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 6) (by rw [len_code_0]; omega))))]; rfl
theorem dec_7 : (image.code[7]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (392#13))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[7]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[7]? = RiscvArtifact.code_0[7]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 7) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 7) (by rw [len_code_0]; omega))))]; rfl
theorem dec_8 : (image.code[8]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[8]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[8]? = RiscvArtifact.code_0[8]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 8) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 8) (by rw [len_code_0]; omega))))]; rfl
theorem dec_9 : (image.code[9]?).bind decodeInstruction = some (.base (.BLTU .x3 .x6 (336#13))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[9]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[9]? = RiscvArtifact.code_0[9]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 9) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 9) (by rw [len_code_0]; omega))))]; rfl
theorem dec_10 : (image.code[10]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[10]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[10]? = RiscvArtifact.code_0[10]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 10) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 10) (by rw [len_code_0]; omega))))]; rfl
theorem dec_11 : (image.code[11]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[11]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[11]? = RiscvArtifact.code_0[11]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 11) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 11) (by rw [len_code_0]; omega))))]; rfl
theorem dec_12 : (image.code[12]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[12]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[12]? = RiscvArtifact.code_0[12]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 12) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 12) (by rw [len_code_0]; omega))))]; rfl
theorem dec_13 : (image.code[13]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (8#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[13]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[13]? = RiscvArtifact.code_0[13]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 13) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 13) (by rw [len_code_0]; omega))))]; rfl
theorem dec_14 : (image.code[14]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[14]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[14]? = RiscvArtifact.code_0[14]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 14) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 14) (by rw [len_code_0]; omega))))]; rfl
theorem dec_15 : (image.code[15]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[15]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[15]? = RiscvArtifact.code_0[15]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 15) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 15) (by rw [len_code_0]; omega))))]; rfl
theorem dec_16 : (image.code[16]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (16#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[16]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[16]? = RiscvArtifact.code_0[16]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 16) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 16) (by rw [len_code_0]; omega))))]; rfl
theorem dec_17 : (image.code[17]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[17]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[17]? = RiscvArtifact.code_0[17]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 17) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 17) (by rw [len_code_0]; omega))))]; rfl
theorem dec_18 : (image.code[18]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (24#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[18]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[18]? = RiscvArtifact.code_0[18]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 18) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 18) (by rw [len_code_0]; omega))))]; rfl
theorem dec_19 : (image.code[19]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[19]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[19]? = RiscvArtifact.code_0[19]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 19) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 19) (by rw [len_code_0]; omega))))]; rfl
theorem dec_20 : (image.code[20]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[20]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[20]? = RiscvArtifact.code_0[20]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 20) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 20) (by rw [len_code_0]; omega))))]; rfl
theorem dec_21 : (image.code[21]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (32#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[21]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[21]? = RiscvArtifact.code_0[21]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 21) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 21) (by rw [len_code_0]; omega))))]; rfl
theorem dec_22 : (image.code[22]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[22]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[22]? = RiscvArtifact.code_0[22]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 22) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 22) (by rw [len_code_0]; omega))))]; rfl
theorem dec_23 : (image.code[23]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (40#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[23]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[23]? = RiscvArtifact.code_0[23]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 23) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 23) (by rw [len_code_0]; omega))))]; rfl
theorem dec_24 : (image.code[24]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[24]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[24]? = RiscvArtifact.code_0[24]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 24) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 24) (by rw [len_code_0]; omega))))]; rfl
theorem dec_25 : (image.code[25]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[25]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[25]? = RiscvArtifact.code_0[25]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 25) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 25) (by rw [len_code_0]; omega))))]; rfl
theorem dec_26 : (image.code[26]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (48#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[26]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[26]? = RiscvArtifact.code_0[26]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 26) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 26) (by rw [len_code_0]; omega))))]; rfl
theorem dec_27 : (image.code[27]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[27]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[27]? = RiscvArtifact.code_0[27]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 27) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 27) (by rw [len_code_0]; omega))))]; rfl
theorem dec_28 : (image.code[28]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (56#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[28]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[28]? = RiscvArtifact.code_0[28]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 28) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 28) (by rw [len_code_0]; omega))))]; rfl
theorem dec_29 : (image.code[29]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[29]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[29]? = RiscvArtifact.code_0[29]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 29) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 29) (by rw [len_code_0]; omega))))]; rfl
theorem dec_30 : (image.code[30]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[30]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[30]? = RiscvArtifact.code_0[30]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 30) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 30) (by rw [len_code_0]; omega))))]; rfl
theorem dec_31 : (image.code[31]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (64#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[31]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[31]? = RiscvArtifact.code_0[31]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 31) (by rw [len_code_join_0_0]; omega)).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 31) (by rw [len_code_0]; omega))))]; rfl
theorem dec_32 : (image.code[32]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[32]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[32]? = RiscvArtifact.code_1[0]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 32) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 32) (by rw [len_code_0])).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_33 : (image.code[33]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (72#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[33]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[33]? = RiscvArtifact.code_1[1]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 33) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 33) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_34 : (image.code[34]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[34]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[34]? = RiscvArtifact.code_1[2]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 34) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 34) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_35 : (image.code[35]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[35]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[35]? = RiscvArtifact.code_1[3]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 35) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 35) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_36 : (image.code[36]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (80#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[36]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[36]? = RiscvArtifact.code_1[4]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 36) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 36) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_37 : (image.code[37]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[37]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[37]? = RiscvArtifact.code_1[5]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 37) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 37) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_38 : (image.code[38]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (88#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[38]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[38]? = RiscvArtifact.code_1[6]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 38) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 38) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_39 : (image.code[39]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[39]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[39]? = RiscvArtifact.code_1[7]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 39) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 39) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_40 : (image.code[40]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[40]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[40]? = RiscvArtifact.code_1[8]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 40) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 40) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_41 : (image.code[41]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (96#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[41]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[41]? = RiscvArtifact.code_1[9]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 41) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 41) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_42 : (image.code[42]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[42]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[42]? = RiscvArtifact.code_1[10]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 42) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 42) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_43 : (image.code[43]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (104#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[43]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[43]? = RiscvArtifact.code_1[11]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 43) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 43) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_44 : (image.code[44]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[44]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[44]? = RiscvArtifact.code_1[12]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 44) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 44) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_45 : (image.code[45]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[45]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[45]? = RiscvArtifact.code_1[13]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 45) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 45) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_46 : (image.code[46]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (112#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[46]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[46]? = RiscvArtifact.code_1[14]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 46) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 46) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_47 : (image.code[47]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[47]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[47]? = RiscvArtifact.code_1[15]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 47) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 47) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_48 : (image.code[48]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (120#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[48]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[48]? = RiscvArtifact.code_1[16]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 48) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 48) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_49 : (image.code[49]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[49]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[49]? = RiscvArtifact.code_1[17]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 49) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 49) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_50 : (image.code[50]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[50]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[50]? = RiscvArtifact.code_1[18]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 50) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 50) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_51 : (image.code[51]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (128#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[51]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[51]? = RiscvArtifact.code_1[19]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 51) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 51) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_52 : (image.code[52]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[52]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[52]? = RiscvArtifact.code_1[20]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 52) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 52) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_53 : (image.code[53]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (136#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[53]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[53]? = RiscvArtifact.code_1[21]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 53) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 53) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_54 : (image.code[54]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[54]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[54]? = RiscvArtifact.code_1[22]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 54) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 54) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_55 : (image.code[55]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[55]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[55]? = RiscvArtifact.code_1[23]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 55) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 55) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_56 : (image.code[56]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (144#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[56]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[56]? = RiscvArtifact.code_1[24]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 56) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 56) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_57 : (image.code[57]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[57]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[57]? = RiscvArtifact.code_1[25]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 57) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 57) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_58 : (image.code[58]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (152#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[58]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[58]? = RiscvArtifact.code_1[26]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 58) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 58) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_59 : (image.code[59]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[59]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[59]? = RiscvArtifact.code_1[27]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 59) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 59) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_60 : (image.code[60]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[60]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[60]? = RiscvArtifact.code_1[28]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 60) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 60) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_61 : (image.code[61]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (160#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[61]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[61]? = RiscvArtifact.code_1[29]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 61) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 61) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_62 : (image.code[62]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[62]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[62]? = RiscvArtifact.code_1[30]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 62) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 62) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_63 : (image.code[63]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (168#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[63]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[63]? = RiscvArtifact.code_1[31]? from ((List.getElem?_append_left (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 63) (by rw [len_code_join_0_0]; omega)).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_0) (l₂ := RiscvArtifact.code_1) (i := 63) (by rw [len_code_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_1[k]?) (by rw [len_code_0])))))]; rfl
theorem dec_64 : (image.code[64]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[64]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[64]? = RiscvArtifact.code_2[0]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 64) (by rw [len_code_join_0_0])).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 0) (by rw [len_code_2]; omega))))]; rfl
theorem dec_65 : (image.code[65]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[65]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[65]? = RiscvArtifact.code_2[1]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 65) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 1) (by rw [len_code_2]; omega))))]; rfl
theorem dec_66 : (image.code[66]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (176#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[66]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[66]? = RiscvArtifact.code_2[2]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 66) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 2) (by rw [len_code_2]; omega))))]; rfl
theorem dec_67 : (image.code[67]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[67]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[67]? = RiscvArtifact.code_2[3]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 67) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 3) (by rw [len_code_2]; omega))))]; rfl
theorem dec_68 : (image.code[68]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (184#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[68]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[68]? = RiscvArtifact.code_2[4]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 68) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 4) (by rw [len_code_2]; omega))))]; rfl
theorem dec_69 : (image.code[69]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[69]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[69]? = RiscvArtifact.code_2[5]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 69) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 5) (by rw [len_code_2]; omega))))]; rfl
theorem dec_70 : (image.code[70]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[70]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[70]? = RiscvArtifact.code_2[6]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 70) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 6) (by rw [len_code_2]; omega))))]; rfl
theorem dec_71 : (image.code[71]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (192#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[71]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[71]? = RiscvArtifact.code_2[7]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 71) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 7) (by rw [len_code_2]; omega))))]; rfl
theorem dec_72 : (image.code[72]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[72]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[72]? = RiscvArtifact.code_2[8]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 72) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 8) (by rw [len_code_2]; omega))))]; rfl
theorem dec_73 : (image.code[73]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (200#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[73]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[73]? = RiscvArtifact.code_2[9]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 73) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 9) (by rw [len_code_2]; omega))))]; rfl
theorem dec_74 : (image.code[74]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[74]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[74]? = RiscvArtifact.code_2[10]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 74) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 10) (by rw [len_code_2]; omega))))]; rfl
theorem dec_75 : (image.code[75]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[75]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[75]? = RiscvArtifact.code_2[11]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 75) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 11) (by rw [len_code_2]; omega))))]; rfl
theorem dec_76 : (image.code[76]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (208#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[76]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[76]? = RiscvArtifact.code_2[12]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 76) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 12) (by rw [len_code_2]; omega))))]; rfl
theorem dec_77 : (image.code[77]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[77]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[77]? = RiscvArtifact.code_2[13]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 77) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 13) (by rw [len_code_2]; omega))))]; rfl
theorem dec_78 : (image.code[78]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (216#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[78]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[78]? = RiscvArtifact.code_2[14]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 78) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 14) (by rw [len_code_2]; omega))))]; rfl
theorem dec_79 : (image.code[79]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[79]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[79]? = RiscvArtifact.code_2[15]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 79) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 15) (by rw [len_code_2]; omega))))]; rfl
theorem dec_80 : (image.code[80]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[80]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[80]? = RiscvArtifact.code_2[16]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 80) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 16) (by rw [len_code_2]; omega))))]; rfl
theorem dec_81 : (image.code[81]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (224#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[81]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[81]? = RiscvArtifact.code_2[17]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 81) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 17) (by rw [len_code_2]; omega))))]; rfl
theorem dec_82 : (image.code[82]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[82]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[82]? = RiscvArtifact.code_2[18]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 82) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 18) (by rw [len_code_2]; omega))))]; rfl
theorem dec_83 : (image.code[83]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (232#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[83]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[83]? = RiscvArtifact.code_2[19]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 83) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 19) (by rw [len_code_2]; omega))))]; rfl
theorem dec_84 : (image.code[84]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[84]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[84]? = RiscvArtifact.code_2[20]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 84) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 20) (by rw [len_code_2]; omega))))]; rfl
theorem dec_85 : (image.code[85]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[85]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[85]? = RiscvArtifact.code_2[21]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 85) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 21) (by rw [len_code_2]; omega))))]; rfl
theorem dec_86 : (image.code[86]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (240#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[86]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[86]? = RiscvArtifact.code_2[22]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 86) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 22) (by rw [len_code_2]; omega))))]; rfl
theorem dec_87 : (image.code[87]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[87]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[87]? = RiscvArtifact.code_2[23]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 87) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 23) (by rw [len_code_2]; omega))))]; rfl
theorem dec_88 : (image.code[88]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (248#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[88]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[88]? = RiscvArtifact.code_2[24]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 88) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 24) (by rw [len_code_2]; omega))))]; rfl
theorem dec_89 : (image.code[89]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[89]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[89]? = RiscvArtifact.code_2[25]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 89) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 25) (by rw [len_code_2]; omega))))]; rfl
theorem dec_90 : (image.code[90]?).bind decodeInstruction = some (.base (.ADDI .x2 .x2 (256#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[90]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[90]? = RiscvArtifact.code_2[26]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 90) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 26) (by rw [len_code_2]; omega))))]; rfl
theorem dec_91 : (image.code[91]?).bind decodeInstruction = some (.base (.ADDI .x3 .x3 (4080#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[91]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[91]? = RiscvArtifact.code_2[27]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 91) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 27) (by rw [len_code_2]; omega))))]; rfl
theorem dec_92 : (image.code[92]?).bind decodeInstruction = some (.base (.BGEU .x3 .x6 (7864#13))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[92]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[92]? = RiscvArtifact.code_2[28]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 92) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 28) (by rw [len_code_2]; omega))))]; rfl
theorem dec_93 : (image.code[93]?).bind decodeInstruction = some (.base (.BEQ .x3 .x0 (36#13))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[93]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[93]? = RiscvArtifact.code_2[29]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 93) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 29) (by rw [len_code_2]; omega))))]; rfl
theorem dec_94 : (image.code[94]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[94]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[94]? = RiscvArtifact.code_2[30]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 94) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 30) (by rw [len_code_2]; omega))))]; rfl
theorem dec_95 : (image.code[95]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[95]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[95]? = RiscvArtifact.code_2[31]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 95) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans (List.getElem?_append_left (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 31) (by rw [len_code_2]; omega))))]; rfl
theorem dec_96 : (image.code[96]?).bind decodeInstruction = some (.base (.SRAI .x8 .x7 (63#6))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[96]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[96]? = RiscvArtifact.code_3[0]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 96) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 32) (by rw [len_code_2])).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_97 : (image.code[97]?).bind decodeInstruction = some (.base (.SD .x2 .x8 (8#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[97]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[97]? = RiscvArtifact.code_3[1]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 97) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 33) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_98 : (image.code[98]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[98]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[98]? = RiscvArtifact.code_3[2]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 98) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 34) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_99 : (image.code[99]?).bind decodeInstruction = some (.base (.ADDI .x2 .x2 (16#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[99]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[99]? = RiscvArtifact.code_3[3]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 99) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 35) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_100 : (image.code[100]?).bind decodeInstruction = some (.base (.ADDI .x3 .x3 (4095#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[100]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[100]? = RiscvArtifact.code_3[4]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 100) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 36) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_101 : (image.code[101]?).bind decodeInstruction = some (.base (.BNE .x3 .x0 (8164#13))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[101]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[101]? = RiscvArtifact.code_3[5]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 101) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 37) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_102 : (image.code[102]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[102]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[102]? = RiscvArtifact.code_3[6]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 102) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 38) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_103 : (image.code[103]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[103]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[103]? = RiscvArtifact.code_3[7]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 103) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 39) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_104 : (image.code[104]?).bind decodeInstruction = some (.base .ECALL) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[104]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[104]? = RiscvArtifact.code_3[8]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 104) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 40) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_105 : (image.code[105]?).bind decodeInstruction = some (.base (.LD .x7 .x1 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[105]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[105]? = RiscvArtifact.code_3[9]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 105) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 41) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_106 : (image.code[106]?).bind decodeInstruction = some (.base (.SD .x2 .x7 (0#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[106]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[106]? = RiscvArtifact.code_3[10]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 106) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 42) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_107 : (image.code[107]?).bind decodeInstruction = some (.base (.ADD .x1 .x1 .x4)) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[107]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[107]? = RiscvArtifact.code_3[11]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 107) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 43) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_108 : (image.code[108]?).bind decodeInstruction = some (.base (.ADDI .x2 .x2 (8#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[108]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[108]? = RiscvArtifact.code_3[12]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 108) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 44) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_109 : (image.code[109]?).bind decodeInstruction = some (.base (.ADDI .x3 .x3 (4095#12))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[109]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[109]? = RiscvArtifact.code_3[13]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 109) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 45) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_110 : (image.code[110]?).bind decodeInstruction = some (.base (.BNE .x3 .x0 (8172#13))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[110]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[110]? = RiscvArtifact.code_3[14]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 110) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 46) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl
theorem dec_111 : (image.code[111]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116#21))) := by change ((RiscvArtifact.code_join_1_0.map (BitVec.ofNat 32))[111]?).bind decodeInstruction = _; rw [List.getElem?_map, (show RiscvArtifact.code_join_1_0[111]? = RiscvArtifact.code_3[15]? from (((List.getElem?_append_right (l₁ := RiscvArtifact.code_join_0_0) (l₂ := RiscvArtifact.code_join_0_1) (i := 111) (by rw [len_code_join_0_0]; omega)).trans (congrArg (fun k => RiscvArtifact.code_join_0_1[k]?) (by rw [len_code_join_0_0]))).trans ((List.getElem?_append_right (l₁ := RiscvArtifact.code_2) (l₂ := RiscvArtifact.code_3) (i := 47) (by rw [len_code_2]; omega)).trans (congrArg (fun k => RiscvArtifact.code_3[k]?) (by rw [len_code_2])))))]; rfl

def N_CLAIM : Nat := 48
def W_CLAIM : Nat := 301
def S_CLAIM : Nat := 159360
def GAMMA_NUM : Nat := 185977538646
def GAMMA_DEN : Nat := 100

theorem image_byteSize_eq : image.byteSize = 448 := by
  change 4 * RiscvArtifact.code_join_1_0.length + (RiscvArtifact.data_empty.map (BitVec.ofNat 8)).length = _
  rw [len_code_join_1_0]; rfl

theorem gamma_ceil_eq : GAMMA_NUM ⌈/⌉ GAMMA_DEN = 1859775387 := by decide
theorem gamma_log2_eq : (1859775387 : Nat).log2 = 30 := by decide

theorem le_ceilDiv_of_mul_lt {a b q : Nat} (hb : 0 < b) (h : (q - 1) * b < a) : q ≤ a ⌈/⌉ b := by
  by_contra hlt; push_neg at hlt
  have h1 : a ⌈/⌉ b ≤ q - 1 := by omega
  have h2 := (ceilDiv_le_iff_le_mul hb).1 h1
  exact Nat.not_le_of_gt (by rw [Nat.mul_comm]; exact h) h2

theorem ceilDiv_eq_of_bounds {a b q : Nat} (hb : 0 < b) (hlo : (q - 1) * b < a) (hhi : a ≤ q * b) :
    a ⌈/⌉ b = q := by
  have h1 := le_ceilDiv_of_mul_lt hb hlo
  have h2 : a ⌈/⌉ b ≤ q := (ceilDiv_le_iff_le_mul hb).2 (by rw [Nat.mul_comm]; exact hhi)
  omega

theorem entryBits_le_max {p : Nat} (hpn : p ≤ 48) : riscvDimensionEntryBits p ≤ 28 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have : p ⌈/⌉ 4 ≤ 12 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

theorem entryBits_le_limbs {p : Nat} : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p := by
  have h := (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).1 (le_refl (inputLimbs p))
  simpa [SIGN_BIT_COUNT, Nat.mul_comm] using h

theorem inputLimbs_le_max {p : Nat} (hpn : p ≤ 48) : inputLimbs p ≤ 1 := by
  have hb := entryBits_le_max hpn
  unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
  exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

theorem outputLimbs_le_max {p : Nat} (hpn : p ≤ 48) : outputLimbs p GAMMA_NUM GAMMA_DEN ≤ 2 := by
  have hb := entryBits_le_max hpn
  unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
  dsimp only
  rw [gamma_ceil_eq, gamma_log2_eq]
  exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)


theorem regime_0_limbs {p : Nat} (hlo : 1 ≤ p) (hhi : p ≤ 24) :
    inputLimbs p = 1 ∧ outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by
  have heb_lo : 17 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have : 1 ≤ p ⌈/⌉ 4 := le_ceilDiv_of_mul_lt (by decide : 0 < 4) (by omega)
    omega
  have heb_hi : riscvDimensionEntryBits p ≤ 22 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have : p ⌈/⌉ 4 ≤ 6 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  constructor
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact ceilDiv_eq_of_bounds (by decide : 0 < 64) (by omega) (by omega)
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    dsimp only
    rw [gamma_ceil_eq, gamma_log2_eq]
    exact ceilDiv_eq_of_bounds (by decide : 0 < 64) (by omega) (by omega)

theorem regime_1_limbs {p : Nat} (hlo : 25 ≤ p) (hhi : p ≤ 48) :
    inputLimbs p = 1 ∧ outputLimbs p GAMMA_NUM GAMMA_DEN = 2 := by
  have heb_lo : 23 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have : 7 ≤ p ⌈/⌉ 4 := le_ceilDiv_of_mul_lt (by decide : 0 < 4) (by omega)
    omega
  have heb_hi : riscvDimensionEntryBits p ≤ 28 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have : p ⌈/⌉ 4 ≤ 12 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  constructor
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact ceilDiv_eq_of_bounds (by decide : 0 < 64) (by omega) (by omega)
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    dsimp only
    rw [gamma_ceil_eq, gamma_log2_eq]
    exact ceilDiv_eq_of_bounds (by decide : 0 < 64) (by omega) (by omega)


theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 48) :
    DimensionLayoutValid p k image S_CLAIM GAMMA_NUM GAMMA_DEN := by
  have hiw := inputLimbs_le_max hpn
  have how := outputLimbs_le_max hpn
  have hkk : k * k ≤ 48 * 48 := Nat.mul_le_mul (by omega) (by omega)
  have hkkiw : k * k * inputLimbs p ≤ 48 * 48 * 1 := Nat.mul_le_mul hkk hiw
  have hkow : k * outputLimbs p GAMMA_NUM GAMMA_DEN ≤ 48 * 2 := Nat.mul_le_mul (by omega) how
  have hdb : dataBase image = 2 ^ 64 := rfl
  have hfix : fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN ≤ S_CLAIM := by
    unfold fixedSpaceBits inputBytes outputBytes S_CLAIM WORD_BITS
    rw [image_byteSize_eq]
    have : 8 * k * outputLimbs p GAMMA_NUM GAMMA_DEN = 8 * (k * outputLimbs p GAMMA_NUM GAMMA_DEN) := by ring
    omega
  simp only [DimensionLayoutValid, dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes,
    image_byteSize_eq, hdb, S_CLAIM, MAX_PROGRAM_BYTES, DIMENSION_INPUT_BASE]
  refine ⟨by omega, hfix, by
    have : 8 * k * outputLimbs p GAMMA_NUM GAMMA_DEN = 8 * (k * outputLimbs p GAMMA_NUM GAMMA_DEN) := by ring
    omega⟩

theorem col0_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) : InLattice B (fun i => B i ⟨0, hk⟩) :=
  ⟨fun j => if j = ⟨0, hk⟩ then 1 else 0, fun i => by simp [mul_ite]⟩

theorem col0_ne_zero {k : Nat} (hk : 0 < k) (B : Basis k) (hdet : B.det ≠ 0) : (fun i => B i ⟨0, hk⟩) ≠ 0 :=
  fun hz => hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hz i))

theorem col0_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 48)
    (B : Basis k) (input : RiscvDimensionInput p B) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN B (fun i => B i ⟨0, hk⟩) := by
  refine ⟨col0_ne_zero hk B input.1, col0_inLattice hk B, ?_⟩
  unfold HermiteLengthBound
  have hbits := entryBits_le_max hpn
  have hentry (i : Fin k) : (B i ⟨0, hk⟩) ^ 2 ≤ ((2 ^ 28 - 1 : Int)) ^ 2 := by
    have hlt := input.2 i ⟨0, hk⟩
    have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hbits
    have habs : (B i ⟨0, hk⟩).natAbs ≤ 2 ^ 28 - 1 := by omega
    have hi : |B i ⟨0, hk⟩| ≤ (2 ^ 28 - 1 : Int) := by rw [← Int.natCast_natAbs]; omega
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hsn : squaredNorm (fun i => B i ⟨0, hk⟩) ≤ (48 : Int) * ((2 ^ 28 - 1 : Int)) ^ 2 := by
    calc squaredNorm (fun i => B i ⟨0, hk⟩) ≤ ∑ _ : Fin k, ((2 ^ 28 - 1 : Int)) ^ 2 :=
          Finset.sum_le_sum fun i _ => hentry i
      _ = (k : Int) * ((2 ^ 28 - 1 : Int)) ^ 2 := by simp
      _ ≤ (48 : Int) * ((2 ^ 28 - 1 : Int)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 48 by omega)) (by positivity)
  have hsn_sq : (squaredNorm (fun i => B i ⟨0, hk⟩) : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by
    have h1 : (squaredNorm (fun i => B i ⟨0, hk⟩) : ℝ) ≤ (48 : ℝ) * ((2 ^ 28 - 1 : ℝ)) ^ 2 := by exact_mod_cast hsn
    have h2 : (48 : ℝ) * ((2 ^ 28 - 1 : ℝ)) ^ 2 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by
      unfold GAMMA_NUM GAMMA_DEN; norm_num
    exact h1.trans h2
  have hdet_ge1 : (1 : ℝ) ≤ |(B.det : ℝ)| := by
    have : (1 : Int) ≤ |B.det| := Int.one_le_abs input.1
    exact_mod_cast this
  have hrpow_ge1 : (1 : ℝ) ≤ |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) := Real.one_le_rpow hdet_ge1 (by positivity)
  have hsqrt : Real.sqrt (squaredNorm (fun i => B i ⟨0, hk⟩) : ℝ) ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by unfold GAMMA_NUM GAMMA_DEN; positivity, hsn_sq⟩
  calc Real.sqrt (squaredNorm (fun i => B i ⟨0, hk⟩) : ℝ)
      ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) * 1 := by linarith
    _ ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hrpow_ge1 (by unfold GAMMA_NUM GAMMA_DEN; positivity)

/-! ## Multi-Limb Sign-Extension & Memory Helpers -/

theorem sshiftRight63_signedLimb_eq {x : Int} {iw l : Nat} (hiw : 0 < iw) (hl : iw ≤ l)
    (hlo : -((2 : Int) ^ (64 * iw - 1)) ≤ x) (hhi : x < (2 : Int) ^ (64 * iw - 1)) :
    BitVec.sshiftRight (signedLimb x (iw - 1)) 63 = signedLimb x l := by
  have hlim_top : signedLimb x (iw - 1) = BitVec.ofInt 64 (x / (2 : Int) ^ (64 * (iw - 1))) := by
    cases iw with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp [signedLimb]
      | succ m' => rfl
  have hlim_l : signedLimb x l = BitVec.ofInt 64 (x / (2 : Int) ^ (64 * l)) := by
    cases l with
    | zero => omega
    | succ l' => rfl
  rw [hlim_top, hlim_l]
  apply BitVec.eq_of_toInt_eq
  have hdiv_pos : (0 : Int) < (2 : Int) ^ (64 * (iw - 1)) := by positivity
  have hmul_eq : (2 : Int) ^ 63 * (2 : Int) ^ (64 * (iw - 1)) = (2 : Int) ^ (64 * iw - 1) := by
    rw [← pow_add]; congr 1; omega
  have hy_lo : -((2 : Int) ^ 63) ≤ x / (2 : Int) ^ (64 * (iw - 1)) := by
    rw [Int.le_ediv_iff_mul_le hdiv_pos, neg_mul, hmul_eq]; exact hlo
  have hy_hi : x / (2 : Int) ^ (64 * (iw - 1)) < (2 : Int) ^ 63 := by
    rw [Int.ediv_lt_iff_lt_mul hdiv_pos, hmul_eq]; exact hhi
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show ((2 ^ 63 : Nat) : Int) = (2 : Int) ^ 63 by decide,
      BitVec.toInt_ofInt_eq_self (by decide) hy_lo hy_hi]
  have hpow_le : (2 : Int) ^ (64 * iw - 1) ≤ (2 : Int) ^ (64 * l) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases hx : 0 ≤ x
  · have hy_nn : 0 ≤ x / (2 : Int) ^ (64 * (iw - 1)) := Int.ediv_nonneg hx (le_of_lt hdiv_pos)
    have h1 : (x / (2 : Int) ^ (64 * (iw - 1))) / (2 : Int) ^ 63 = 0 := Int.ediv_eq_zero_of_lt hy_nn hy_hi
    have h2 : x / (2 : Int) ^ (64 * l) = 0 := Int.ediv_eq_zero_of_lt hx (lt_of_lt_of_le hhi hpow_le)
    rw [h1, h2]; rfl
  · push_neg at hx
    have hy_neg : x / (2 : Int) ^ (64 * (iw - 1)) < 0 := by
      rw [Int.ediv_lt_iff_lt_mul hdiv_pos, zero_mul]; exact hx
    have h1 : (x / (2 : Int) ^ (64 * (iw - 1))) / (2 : Int) ^ 63 = -1 := by omega
    have h2_ge : -1 ≤ x / (2 : Int) ^ (64 * l) := by
      rw [Int.le_ediv_iff_mul_le (by positivity : (0 : Int) < (2 : Int) ^ (64 * l)), neg_one_mul]
      linarith
    have h2_lt : x / (2 : Int) ^ (64 * l) < 0 := by
      rw [Int.ediv_lt_iff_lt_mul (by positivity : (0 : Int) < (2 : Int) ^ (64 * l)), zero_mul]; exact hx
    have h2 : x / (2 : Int) ^ (64 * l) = -1 := by omega
    rw [h1, h2]; rfl

theorem bv_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

theorem accessValid_word {addr : Nat} (h1 : addr + 8 ≤ MEMORY_BYTES) (h2 : addr % 8 = 0) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at h1; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  simp [accessValid, rangeValid, hnat, h1, h2]

theorem signExtend12_ofNat_small {x : Nat} (hx : x < 2048) :
    signExtend12 (BitVec.ofNat 12 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [signExtend12, BitVec.toInt_signExtend, show min 64 12 = 12 by rfl]
  have h1 : (BitVec.ofNat 12 x).toInt = (x : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 x).toInt = (x : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
  rw [h1, h2, Int.bmod_eq_of_le (by omega) (by omega)]

theorem bv_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem signExtend12_neg1 : signExtend12 (4095#12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
theorem signExtend12_negU : signExtend12 (4080#12) = BitVec.ofNat 64 (2 ^ 64 - 16) := by decide

theorem permits_in {p k iw : Nat} (hiw : inputLimbs p = iw) (hkp : k ≤ p) (hpn : p ≤ 48)
    (i l : Nat) (hi : i < k) (hl : l < iw) :
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * iw * i + 8 * l)).toNat 8 false = true := by
  have hiw_le : iw ≤ 1 := hiw ▸ inputLimbs_le_max hpn
  have hkk : k * k ≤ 48 * 48 := Nat.mul_le_mul (by omega) (by omega)
  have hki : k * i + 1 ≤ k * k := by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
  have hbound : (k * i) * iw + l + 1 ≤ k * k * iw := by
    have := Nat.mul_le_mul_right iw hki; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hkk_iw : k * k * iw ≤ 48 * 48 * 1 := Nat.mul_le_mul hkk hiw_le
  have hlt : DIMENSION_INPUT_BASE + 8 + 8 * k * iw * i + 8 * l < 2 ^ 64 := by
    have : 8 * k * iw * i = 8 * ((k * i) * iw) := by ring
    unfold DIMENSION_INPUT_BASE; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hall : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
      (DIMENSION_INPUT_BASE + 8 + 8 * k * iw * i + 8 * l) 8 = true := by
    have : 8 * k * iw * i = 8 * ((k * i) * iw) := by ring
    simp [regionContains, inputBytes, hiw]; omega
  simp [MemoryRegions.permits, dimensionRegions, hall]

theorem permits_out {p k iw ow : Nat} (hiw : inputLimbs p = iw) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = ow)
    (hkp : k ≤ p) (hpn : p ≤ 48) (off : Nat) (hoff : off + 8 ≤ 8 * k * ow) :
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).permits image
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + off)).toNat 8 true = true := by
  have hiw_le : iw ≤ 1 := hiw ▸ inputLimbs_le_max hpn
  have how_le : ow ≤ 2 := how ▸ outputLimbs_le_max hpn
  have hkk : k * k * iw ≤ 48 * 48 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hiw_le
  have hkow : k * ow ≤ 48 * 2 := Nat.mul_le_mul (by omega) how_le
  have h8kow : 8 * k * ow = 8 * (k * ow) := by ring
  have hlt : DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hall : regionContains (riscvDimensionOutputBase p k, outputBytes p k GAMMA_NUM GAMMA_DEN)
      (DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + off) 8 = true := by
    simp [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, hiw, how]; omega
  simp [MemoryRegions.permits, dimensionRegions, hall]

def OutOk {k : Nat} (iw ow : Nat) (hk : 0 < k) (B : Basis k) (m : Word → Word) (done : Nat) : Prop :=
  (∀ j : Nat, (hj : j < done) → (hjk : j < k) → ∀ l : Nat, l < ow →
    m (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + 8 * (j * ow + l))) =
      signedLimb (B ⟨j, hjk⟩ ⟨0, hk⟩) l) ∧
  (∀ j : Nat, (hjk : j < k) → ∀ l : Nat, l < iw →
    m (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * k * iw * j + 8 * l)) =
      signedLimb (B ⟨j, hjk⟩ ⟨0, hk⟩) l)

theorem outOk_congr {k iw ow : Nat} {hk : 0 < k} {B : Basis k} {m : Word → Word} {d1 d2 : Nat}
    (h : d1 = d2) (hok : OutOk iw ow hk B m d1) : OutOk iw ow hk B m d2 := h ▸ hok

theorem reaches_rebind {regions image s0 idx steps cyc rf1 rf2 m}
    (h : Reaches regions image s0 idx steps cyc rf1 m)
    (heq : ∀ r, rf1.get r = rf2.get r) :
    Reaches regions image s0 idx steps cyc rf2 m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  exact ⟨s, hrun, ⟨hsnap.pc, fun r => (hsnap.regs r).trans (heq r), hsnap.mem⟩⟩

theorem bv_slli3 {x : Nat} (hx : 8 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< 3 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring

theorem outOk_init {p k iw ow : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 48)
    (hiw : inputLimbs p = iw) (B : Basis k) :
    OutOk iw ow hk B (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN).getMem 0 := by
  refine ⟨fun _ hj => by omega, fun j hjk l hl => ?_⟩
  have h := dimensionInitial_limb (by omega : p ≤ 1024) hkp image B S_CLAIM GAMMA_NUM GAMMA_DEN ⟨j, hjk⟩ ⟨0, hk⟩ l (by omega)
  rw [hiw] at h
  convert h using 2
  ring

theorem outOk_write_out {k iw ow : Nat} (hk : 0 < k) (hk_le : k ≤ 48) (hiw_le : iw ≤ 1) (how_le : ow ≤ 2)
    (B : Basis k) {m : Word → Word} {done : Nat} (hdone : done < k) {l0 : Nat} (hl0 : l0 < ow)
    (v : Word) (hok : OutOk iw ow hk B m done) :
    OutOk iw ow hk B
      (fun a => if a = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + 8 * (done * ow + l0)) then v else m a)
      done := by
  have hkk : k * k * iw ≤ 48 * 48 * 1 := Nat.mul_le_mul (Nat.mul_le_mul hk_le hk_le) hiw_le
  have hkow : k * ow ≤ 48 * 2 := Nat.mul_le_mul hk_le how_le
  have hdow : done * ow + l0 < k * ow := by
    have : (done + 1) * ow ≤ k * ow := Nat.mul_le_mul_right ow (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  constructor
  · intro j hj hjk l hl
    have hjow : j * ow + l < done * ow := by
      have : (j + 1) * ow ≤ done * ow := Nat.mul_le_mul_right ow (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hne := bv_ne_of_lt
      (a := DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + 8 * (j * ow + l))
      (b := DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + 8 * (done * ow + l0))
      (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    simp only [hne, ↓reduceIte]
    exact hok.1 j hj hjk l hl
  · intro j hjk l hl
    have hkj : (k * j) * iw + l + 1 ≤ k * k * iw := by
      have h1 : k * j + 1 ≤ k * k := by
        have := Nat.mul_le_mul_left k (show j + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
      have h2 := Nat.mul_le_mul_right iw h1; rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have heq : 8 * k * iw * j = 8 * ((k * j) * iw) := by ring
    have hne := bv_ne_of_lt
      (a := DIMENSION_INPUT_BASE + 8 + 8 * k * iw * j + 8 * l)
      (b := DIMENSION_INPUT_BASE + 8 * (1 + k * k * iw) + 8 * (done * ow + l0))
      (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega) (by omega)
    simp only [hne, ↓reduceIte]
    exact hok.2 j hjk l hl

theorem finish_halt {p k iw ow : Nat} (hk : 0 < k) (hkp : k ≤ p) (hpn : p ≤ 48)
    (hiw : inputLimbs p = iw) (how : outputLimbs p GAMMA_NUM GAMMA_DEN = ow)
    (B : Basis k) (input : RiscvDimensionInput p B) {st cy : Nat} {rf : RF} {m : Word → Word}
    (hst : st + 3 ≤ W_CLAIM) (hcy : cy + 3 ≤ W_CLAIM)
    (hok : OutOk iw ow hk B m k)
    (h : Reaches (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
           (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN) 102 st cy rf m) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ W_CLAIM := by
  have h1 := step_ADDI (rd := .x5) (rs1 := .x0) (imm := 1#12) (v := 1#64) h (by decide) dec_102 rfl
  have h2 := step_ADDI (rd := .x10) (rs1 := .x0) (imm := 0#12) (v := 0#64) h1 (by decide) dec_103 rfl
  obtain ⟨hex, hmem, hcyc⟩ := halt_ECALL h2 (by decide) dec_104 rfl rfl (by omega)
  refine ⟨hex, ?_, by rw [hcyc]; omega⟩
  have hshort := col0_short hk hkp hpn B input
  have hout : riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN
      (execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
        (some (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN))).state = fun i => B i ⟨0, hk⟩ := by
    funext i
    have hrt := hermite_output_roundTrip hk hkp (by omega : p ≤ 1024) (by decide) input hshort.2.2 i
    rw [how] at hrt
    unfold riscvDimensionOutput; rw [how]
    have hdec_eq : ∀ (m_n : Nat) (f g : Nat → BitVec 64), (∀ l < m_n, f l = g l) → decodeSigned m_n f = decodeSigned m_n g := by
      intro m_n; induction m_n with
      | zero => intro _ _ _; rfl
      | succ m' ih =>
        cases m' with
        | zero => intro f g hfg; simp [decodeSigned, hfg 0 (by omega)]
        | succ m'' =>
          intro f g hfg
          simp only [decodeSigned, hfg 0 (by omega)]
          rw [ih (fun l => f (l + 1)) (fun l => g (l + 1)) (fun l hl => hfg (l + 1) (by omega))]
    rw [hdec_eq ow _ (signedLimb (B i ⟨0, hk⟩))]
    · exact hrt
    · intro l hl
      rw [hmem]
      have hm := hok.1 i.val i.isLt i.isLt l hl
      convert hm using 2
      simp [riscvDimensionOutputBase, inputBytes, hiw]
  rw [hout]; exact hshort

end HermiteSVP.Dim48
