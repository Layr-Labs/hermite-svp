import InputLayout
import RiscvCandidate.Execution

/-!
# Assembled RV64IM Image & Execution Primitives for `dim-3`

Exact 182-instruction (728-byte, 0 data bytes) RV64IM image,
named label PCs, `GuardedRuns` combinators, and per-index fetch/decode lemmas.
-/

namespace HermiteSVP.Dim3

open Riscv RiscvZkvm.Rv64 RiscvCandidate

def image : Image := ⟨[
  0x00853903#32, -- [0] ld s2 a0 8
  0x00100293#32, -- [1] addi t0 x0 1
  0x20560a63#32, -- [2] beq a2 t0 store_1
  0x00200293#32, -- [3] addi t0 x0 2
  0x1c560c63#32, -- [4] beq a2 t0 load_2
  0x01053a83#32, -- [5] ld s5 a0 16
  0x01853c03#32, -- [6] ld s8 a0 24
  0x02053983#32, -- [7] ld s3 a0 32
  0x02853b03#32, -- [8] ld s6 a0 40
  0x03053c83#32, -- [9] ld s9 a0 48
  0x03853a03#32, -- [10] ld s4 a0 56
  0x04053b83#32, -- [11] ld s7 a0 64
  0x04853d03#32, -- [12] ld s10 a0 72
  0x03290433#32, -- [13] mul s0 s2 s2
  0x03398f33#32, -- [14] mul t5 s3 s3
  0x01e40433#32, -- [15] add s0 s0 t5
  0x034a0fb3#32, -- [16] mul t6 s4 s4
  0x01f40433#32, -- [17] add s0 s0 t6
  0x035a84b3#32, -- [18] mul s1 s5 s5
  0x036b0f33#32, -- [19] mul t5 s6 s6
  0x01e484b3#32, -- [20] add s1 s1 t5
  0x037b8fb3#32, -- [21] mul t6 s7 s7
  0x01f484b3#32, -- [22] add s1 s1 t6
  0x038c0db3#32, -- [23] mul s11 s8 s8
  0x039c8f33#32, -- [24] mul t5 s9 s9
  0x01ed8db3#32, -- [25] add s11 s11 t5
  0x03ad0fb3#32, -- [26] mul t6 s10 s10
  0x01fd8db3#32, -- [27] add s11 s11 t6
  0x1bc000ef#32, -- [28] jal ra gauss2d
  0x00100293#32, -- [29] addi t0 x0 1
  0x032c0533#32, -- [30] mul a0 s8 s2
  0x033c8f33#32, -- [31] mul t5 s9 s3
  0x01e50533#32, -- [32] add a0 a0 t5
  0x034d0fb3#32, -- [33] mul t6 s10 s4
  0x01f50533#32, -- [34] add a0 a0 t6
  0x00040693#32, -- [35] addi a3 s0 0
  0x228000ef#32, -- [36] jal ra round_tz
  0x00051663#32, -- [37] bne a0 x0 do_v1
  0x08028463#32, -- [38] beq t0 x0 step_b2
  0x0300006f#32, -- [39] jal x0 proj_v2
  0x03250f33#32, -- [40] mul t5 a0 s2
  0x41ec0c33#32, -- [41] sub s8 s8 t5
  0x03350f33#32, -- [42] mul t5 a0 s3
  0x41ec8cb3#32, -- [43] sub s9 s9 t5
  0x03450f33#32, -- [44] mul t5 a0 s4
  0x41ed0d33#32, -- [45] sub s10 s10 t5
  0x038c0db3#32, -- [46] mul s11 s8 s8
  0x039c8f33#32, -- [47] mul t5 s9 s9
  0x01ed8db3#32, -- [48] add s11 s11 t5
  0x03ad0fb3#32, -- [49] mul t6 s10 s10
  0x01fd8db3#32, -- [50] add s11 s11 t6
  0x00000293#32, -- [51] addi t0 x0 0
  0x035c0533#32, -- [52] mul a0 s8 s5
  0x036c8f33#32, -- [53] mul t5 s9 s6
  0x01e50533#32, -- [54] add a0 a0 t5
  0x037d0fb3#32, -- [55] mul t6 s10 s7
  0x01f50533#32, -- [56] add a0 a0 t6
  0x00048693#32, -- [57] addi a3 s1 0
  0x1d0000ef#32, -- [58] jal ra round_tz
  0x02050a63#32, -- [59] beq a0 x0 step_b2
  0x03550f33#32, -- [60] mul t5 a0 s5
  0x41ec0c33#32, -- [61] sub s8 s8 t5
  0x03650f33#32, -- [62] mul t5 a0 s6
  0x41ec8cb3#32, -- [63] sub s9 s9 t5
  0x03750f33#32, -- [64] mul t5 a0 s7
  0x41ed0d33#32, -- [65] sub s10 s10 t5
  0x038c0db3#32, -- [66] mul s11 s8 s8
  0x039c8f33#32, -- [67] mul t5 s9 s9
  0x01ed8db3#32, -- [68] add s11 s11 t5
  0x03ad0fb3#32, -- [69] mul t6 s10 s10
  0x01fd8db3#32, -- [70] add s11 s11 t6
  0xf5dff06f#32, -- [71] jal x0 proj_v1
  0x032c0e33#32, -- [72] mul t3 s8 s2
  0x033c8f33#32, -- [73] mul t5 s9 s3
  0x01ee0e33#32, -- [74] add t3 t3 t5
  0x034d0fb3#32, -- [75] mul t6 s10 s4
  0x01fe0e33#32, -- [76] add t3 t3 t6
  0x035c0eb3#32, -- [77] mul t4 s8 s5
  0x036c8f33#32, -- [78] mul t5 s9 s6
  0x01ee8eb3#32, -- [79] add t4 t4 t5
  0x037d0fb3#32, -- [80] mul t6 s10 s7
  0x01fe8eb3#32, -- [81] add t4 t4 t6
  0x000e4a63#32, -- [82] blt t3 x0 diag_add_v1
  0x412c0733#32, -- [83] sub a4 s8 s2
  0x413c87b3#32, -- [84] sub a5 s9 s3
  0x414d0833#32, -- [85] sub a6 s10 s4
  0x0100006f#32, -- [86] jal x0 diag_v2
  0x012c0733#32, -- [87] add a4 s8 s2
  0x013c87b3#32, -- [88] add a5 s9 s3
  0x014d0833#32, -- [89] add a6 s10 s4
  0x000eca63#32, -- [90] blt t4 x0 diag_add_v2
  0x41570733#32, -- [91] sub a4 a4 s5
  0x416787b3#32, -- [92] sub a5 a5 s6
  0x41780833#32, -- [93] sub a6 a6 s7
  0x0100006f#32, -- [94] jal x0 diag_check
  0x01570733#32, -- [95] add a4 a4 s5
  0x016787b3#32, -- [96] add a5 a5 s6
  0x01780833#32, -- [97] add a6 a6 s7
  0x02e70e33#32, -- [98] mul t3 a4 a4
  0x02f78f33#32, -- [99] mul t5 a5 a5
  0x01ee0e33#32, -- [100] add t3 t3 t5
  0x03080fb3#32, -- [101] mul t6 a6 a6
  0x01fe0e33#32, -- [102] add t3 t3 t6
  0x01be5a63#32, -- [103] bge t3 s11 step_c
  0x00070c13#32, -- [104] addi s8 a4 0
  0x00078c93#32, -- [105] addi s9 a5 0
  0x00080d13#32, -- [106] addi s10 a6 0
  0x000e0d93#32, -- [107] addi s11 t3 0
  0x069dd263#32, -- [108] bge s11 s1 store_3
  0x000a8f13#32, -- [109] addi t5 s5 0
  0x000c0a93#32, -- [110] addi s5 s8 0
  0x000f0c13#32, -- [111] addi s8 t5 0
  0x000b0f13#32, -- [112] addi t5 s6 0
  0x000c8b13#32, -- [113] addi s6 s9 0
  0x000f0c93#32, -- [114] addi s9 t5 0
  0x000b8f13#32, -- [115] addi t5 s7 0
  0x000d0b93#32, -- [116] addi s7 s10 0
  0x000f0d13#32, -- [117] addi s10 t5 0
  0x00048f13#32, -- [118] addi t5 s1 0
  0x000d8493#32, -- [119] addi s1 s11 0
  0x000f0d93#32, -- [120] addi s11 t5 0
  0xe8dff06f#32, -- [121] jal x0 outer_loop
  0x01053a83#32, -- [122] ld s5 a0 16
  0x01853983#32, -- [123] ld s3 a0 24
  0x02053b03#32, -- [124] ld s6 a0 32
  0x03290433#32, -- [125] mul s0 s2 s2
  0x03398f33#32, -- [126] mul t5 s3 s3
  0x01e40433#32, -- [127] add s0 s0 t5
  0x035a84b3#32, -- [128] mul s1 s5 s5
  0x036b0f33#32, -- [129] mul t5 s6 s6
  0x01e484b3#32, -- [130] add s1 s1 t5
  0x020000ef#32, -- [131] jal ra gauss2d
  0x0080006f#32, -- [132] jal x0 store_2
  0x0145b823#32, -- [133] sd a1 s4 16
  0x0135b423#32, -- [134] sd a1 s3 8
  0x0125b023#32, -- [135] sd a1 s2 0
  0x00100293#32, -- [136] addi t0 x0 1
  0x00000513#32, -- [137] addi a0 x0 0
  0x00000073#32, -- [138] ecall 
  0x00008893#32, -- [139] addi a7 ra 0
  0x0284da63#32, -- [140] bge s1 s0 g2_ordered
  0x00090f13#32, -- [141] addi t5 s2 0
  0x000a8913#32, -- [142] addi s2 s5 0
  0x000f0a93#32, -- [143] addi s5 t5 0
  0x00098f13#32, -- [144] addi t5 s3 0
  0x000b0993#32, -- [145] addi s3 s6 0
  0x000f0b13#32, -- [146] addi s6 t5 0
  0x000a0f13#32, -- [147] addi t5 s4 0
  0x000b8a13#32, -- [148] addi s4 s7 0
  0x000f0b93#32, -- [149] addi s7 t5 0
  0x00040f13#32, -- [150] addi t5 s0 0
  0x00048413#32, -- [151] addi s0 s1 0
  0x000f0493#32, -- [152] addi s1 t5 0
  0x03590533#32, -- [153] mul a0 s2 s5
  0x03698f33#32, -- [154] mul t5 s3 s6
  0x01e50533#32, -- [155] add a0 a0 t5
  0x037a0fb3#32, -- [156] mul t6 s4 s7
  0x01f50533#32, -- [157] add a0 a0 t6
  0x00040693#32, -- [158] addi a3 s0 0
  0x03c000ef#32, -- [159] jal ra round_tz
  0x02050a63#32, -- [160] beq a0 x0 g2_done
  0x03250f33#32, -- [161] mul t5 a0 s2
  0x41ea8ab3#32, -- [162] sub s5 s5 t5
  0x03350f33#32, -- [163] mul t5 a0 s3
  0x41eb0b33#32, -- [164] sub s6 s6 t5
  0x03450f33#32, -- [165] mul t5 a0 s4
  0x41eb8bb3#32, -- [166] sub s7 s7 t5
  0x035a84b3#32, -- [167] mul s1 s5 s5
  0x036b0f33#32, -- [168] mul t5 s6 s6
  0x01e484b3#32, -- [169] add s1 s1 t5
  0x037b8fb3#32, -- [170] mul t6 s7 s7
  0x01f484b3#32, -- [171] add s1 s1 t6
  0xf81ff06f#32, -- [172] jal x0 g2_loop
  0x00088067#32, -- [173] jalr x0 a7 0
  0xfff68313#32, -- [174] addi t1 a3 -1
  0x00135313#32, -- [175] srli t1 t1 1
  0x43f55393#32, -- [176] srai t2 a0 63
  0x00734333#32, -- [177] xor t1 t1 t2
  0x40730333#32, -- [178] sub t1 t1 t2
  0x00650533#32, -- [179] add a0 a0 t1
  0x02d54533#32, -- [180] div a0 a0 a3
  0x00008067#32 -- [181] jalr x0 x1 0
], []⟩

abbrev pcAt (idx : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * idx)

abbrev PC_entry : Word := pcAt 0
abbrev PC_outer_loop : Word := pcAt 28
abbrev PC_proj_v1 : Word := pcAt 30
abbrev PC_do_v1 : Word := pcAt 40
abbrev PC_proj_v2 : Word := pcAt 51
abbrev PC_step_b2 : Word := pcAt 72
abbrev PC_diag_add_v1 : Word := pcAt 87
abbrev PC_diag_v2 : Word := pcAt 90
abbrev PC_diag_add_v2 : Word := pcAt 95
abbrev PC_diag_check : Word := pcAt 98
abbrev PC_step_c : Word := pcAt 108
abbrev PC_load_2 : Word := pcAt 122
abbrev PC_store_3 : Word := pcAt 133
abbrev PC_store_2 : Word := pcAt 134
abbrev PC_store_1 : Word := pcAt 135
abbrev PC_gauss2d : Word := pcAt 139
abbrev PC_g2_loop : Word := pcAt 140
abbrev PC_g2_ordered : Word := pcAt 153
abbrev PC_g2_done : Word := pcAt 173
abbrev PC_round_tz : Word := pcAt 174

/-- A block runs for `steps` ordinary instructions and charges `cycles` modeled cycles. -/
def GuardedRuns (regions : MemoryRegions) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (state : State) :
    GuardedRuns regions state state 0 0 := by
  intro fuel; simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {start middle finish : State}
    {s1 c1 s2 c2 : Nat}
    (h1 : GuardedRuns regions start middle s1 c1)
    (h2 : GuardedRuns regions middle finish s2 c2) :
    GuardedRuns regions start finish (s1 + s2) (c1 + c2) := by
  intro fuel
  rw [Nat.add_assoc, h1, h2, charge_add]

theorem execute_allowed_step (regions : MemoryRegions) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions instruction state next fuel fetched allowed stepped

theorem GuardedRuns.halt_success {regions : MemoryRegions} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run]
  have hhalt : execute image (extra + 1) finish (some regions) =
      { exit := .success, state := finish, cycles := 1 } := by
    simp [execute, fetched, halt, status]
  rw [hhalt]; rfl

/-- Expected decoded instruction at each index `0..181`. -/
def expectedInstr : Nat → Option Instruction
  | 0 => some (.base (.LD .x18 .x10 (8 : BitVec 12)))
  | 1 => some (.base (.ADDI .x5 .x0 (1 : BitVec 12)))
  | 2 => some (.base (.BEQ .x12 .x5 (532 : BitVec 13)))
  | 3 => some (.base (.ADDI .x5 .x0 (2 : BitVec 12)))
  | 4 => some (.base (.BEQ .x12 .x5 (472 : BitVec 13)))
  | 5 => some (.base (.LD .x21 .x10 (16 : BitVec 12)))
  | 6 => some (.base (.LD .x24 .x10 (24 : BitVec 12)))
  | 7 => some (.base (.LD .x19 .x10 (32 : BitVec 12)))
  | 8 => some (.base (.LD .x22 .x10 (40 : BitVec 12)))
  | 9 => some (.base (.LD .x25 .x10 (48 : BitVec 12)))
  | 10 => some (.base (.LD .x20 .x10 (56 : BitVec 12)))
  | 11 => some (.base (.LD .x23 .x10 (64 : BitVec 12)))
  | 12 => some (.base (.LD .x26 .x10 (72 : BitVec 12)))
  | 13 => some (.base (.MUL .x8 .x18 .x18))
  | 14 => some (.base (.MUL .x30 .x19 .x19))
  | 15 => some (.base (.ADD .x8 .x8 .x30))
  | 16 => some (.base (.MUL .x31 .x20 .x20))
  | 17 => some (.base (.ADD .x8 .x8 .x31))
  | 18 => some (.base (.MUL .x9 .x21 .x21))
  | 19 => some (.base (.MUL .x30 .x22 .x22))
  | 20 => some (.base (.ADD .x9 .x9 .x30))
  | 21 => some (.base (.MUL .x31 .x23 .x23))
  | 22 => some (.base (.ADD .x9 .x9 .x31))
  | 23 => some (.base (.MUL .x27 .x24 .x24))
  | 24 => some (.base (.MUL .x30 .x25 .x25))
  | 25 => some (.base (.ADD .x27 .x27 .x30))
  | 26 => some (.base (.MUL .x31 .x26 .x26))
  | 27 => some (.base (.ADD .x27 .x27 .x31))
  | 28 => some (.base (.JAL .x1 (444 : BitVec 21)))
  | 29 => some (.base (.ADDI .x5 .x0 (1 : BitVec 12)))
  | 30 => some (.base (.MUL .x10 .x24 .x18))
  | 31 => some (.base (.MUL .x30 .x25 .x19))
  | 32 => some (.base (.ADD .x10 .x10 .x30))
  | 33 => some (.base (.MUL .x31 .x26 .x20))
  | 34 => some (.base (.ADD .x10 .x10 .x31))
  | 35 => some (.base (.ADDI .x13 .x8 (0 : BitVec 12)))
  | 36 => some (.base (.JAL .x1 (552 : BitVec 21)))
  | 37 => some (.base (.BNE .x10 .x0 (12 : BitVec 13)))
  | 38 => some (.base (.BEQ .x5 .x0 (136 : BitVec 13)))
  | 39 => some (.base (.JAL .x0 (48 : BitVec 21)))
  | 40 => some (.base (.MUL .x30 .x10 .x18))
  | 41 => some (.base (.SUB .x24 .x24 .x30))
  | 42 => some (.base (.MUL .x30 .x10 .x19))
  | 43 => some (.base (.SUB .x25 .x25 .x30))
  | 44 => some (.base (.MUL .x30 .x10 .x20))
  | 45 => some (.base (.SUB .x26 .x26 .x30))
  | 46 => some (.base (.MUL .x27 .x24 .x24))
  | 47 => some (.base (.MUL .x30 .x25 .x25))
  | 48 => some (.base (.ADD .x27 .x27 .x30))
  | 49 => some (.base (.MUL .x31 .x26 .x26))
  | 50 => some (.base (.ADD .x27 .x27 .x31))
  | 51 => some (.base (.ADDI .x5 .x0 (0 : BitVec 12)))
  | 52 => some (.base (.MUL .x10 .x24 .x21))
  | 53 => some (.base (.MUL .x30 .x25 .x22))
  | 54 => some (.base (.ADD .x10 .x10 .x30))
  | 55 => some (.base (.MUL .x31 .x26 .x23))
  | 56 => some (.base (.ADD .x10 .x10 .x31))
  | 57 => some (.base (.ADDI .x13 .x9 (0 : BitVec 12)))
  | 58 => some (.base (.JAL .x1 (464 : BitVec 21)))
  | 59 => some (.base (.BEQ .x10 .x0 (52 : BitVec 13)))
  | 60 => some (.base (.MUL .x30 .x10 .x21))
  | 61 => some (.base (.SUB .x24 .x24 .x30))
  | 62 => some (.base (.MUL .x30 .x10 .x22))
  | 63 => some (.base (.SUB .x25 .x25 .x30))
  | 64 => some (.base (.MUL .x30 .x10 .x23))
  | 65 => some (.base (.SUB .x26 .x26 .x30))
  | 66 => some (.base (.MUL .x27 .x24 .x24))
  | 67 => some (.base (.MUL .x30 .x25 .x25))
  | 68 => some (.base (.ADD .x27 .x27 .x30))
  | 69 => some (.base (.MUL .x31 .x26 .x26))
  | 70 => some (.base (.ADD .x27 .x27 .x31))
  | 71 => some (.base (.JAL .x0 (-164 : BitVec 21)))
  | 72 => some (.base (.MUL .x28 .x24 .x18))
  | 73 => some (.base (.MUL .x30 .x25 .x19))
  | 74 => some (.base (.ADD .x28 .x28 .x30))
  | 75 => some (.base (.MUL .x31 .x26 .x20))
  | 76 => some (.base (.ADD .x28 .x28 .x31))
  | 77 => some (.base (.MUL .x29 .x24 .x21))
  | 78 => some (.base (.MUL .x30 .x25 .x22))
  | 79 => some (.base (.ADD .x29 .x29 .x30))
  | 80 => some (.base (.MUL .x31 .x26 .x23))
  | 81 => some (.base (.ADD .x29 .x29 .x31))
  | 82 => some (.base (.BLT .x28 .x0 (20 : BitVec 13)))
  | 83 => some (.base (.SUB .x14 .x24 .x18))
  | 84 => some (.base (.SUB .x15 .x25 .x19))
  | 85 => some (.base (.SUB .x16 .x26 .x20))
  | 86 => some (.base (.JAL .x0 (16 : BitVec 21)))
  | 87 => some (.base (.ADD .x14 .x24 .x18))
  | 88 => some (.base (.ADD .x15 .x25 .x19))
  | 89 => some (.base (.ADD .x16 .x26 .x20))
  | 90 => some (.base (.BLT .x29 .x0 (20 : BitVec 13)))
  | 91 => some (.base (.SUB .x14 .x14 .x21))
  | 92 => some (.base (.SUB .x15 .x15 .x22))
  | 93 => some (.base (.SUB .x16 .x16 .x23))
  | 94 => some (.base (.JAL .x0 (16 : BitVec 21)))
  | 95 => some (.base (.ADD .x14 .x14 .x21))
  | 96 => some (.base (.ADD .x15 .x15 .x22))
  | 97 => some (.base (.ADD .x16 .x16 .x23))
  | 98 => some (.base (.MUL .x28 .x14 .x14))
  | 99 => some (.base (.MUL .x30 .x15 .x15))
  | 100 => some (.base (.ADD .x28 .x28 .x30))
  | 101 => some (.base (.MUL .x31 .x16 .x16))
  | 102 => some (.base (.ADD .x28 .x28 .x31))
  | 103 => some (.base (.BGE .x28 .x27 (20 : BitVec 13)))
  | 104 => some (.base (.ADDI .x24 .x14 (0 : BitVec 12)))
  | 105 => some (.base (.ADDI .x25 .x15 (0 : BitVec 12)))
  | 106 => some (.base (.ADDI .x26 .x16 (0 : BitVec 12)))
  | 107 => some (.base (.ADDI .x27 .x28 (0 : BitVec 12)))
  | 108 => some (.base (.BGE .x27 .x9 (100 : BitVec 13)))
  | 109 => some (.base (.ADDI .x30 .x21 (0 : BitVec 12)))
  | 110 => some (.base (.ADDI .x21 .x24 (0 : BitVec 12)))
  | 111 => some (.base (.ADDI .x24 .x30 (0 : BitVec 12)))
  | 112 => some (.base (.ADDI .x30 .x22 (0 : BitVec 12)))
  | 113 => some (.base (.ADDI .x22 .x25 (0 : BitVec 12)))
  | 114 => some (.base (.ADDI .x25 .x30 (0 : BitVec 12)))
  | 115 => some (.base (.ADDI .x30 .x23 (0 : BitVec 12)))
  | 116 => some (.base (.ADDI .x23 .x26 (0 : BitVec 12)))
  | 117 => some (.base (.ADDI .x26 .x30 (0 : BitVec 12)))
  | 118 => some (.base (.ADDI .x30 .x9 (0 : BitVec 12)))
  | 119 => some (.base (.ADDI .x9 .x27 (0 : BitVec 12)))
  | 120 => some (.base (.ADDI .x27 .x30 (0 : BitVec 12)))
  | 121 => some (.base (.JAL .x0 (-372 : BitVec 21)))
  | 122 => some (.base (.LD .x21 .x10 (16 : BitVec 12)))
  | 123 => some (.base (.LD .x19 .x10 (24 : BitVec 12)))
  | 124 => some (.base (.LD .x22 .x10 (32 : BitVec 12)))
  | 125 => some (.base (.MUL .x8 .x18 .x18))
  | 126 => some (.base (.MUL .x30 .x19 .x19))
  | 127 => some (.base (.ADD .x8 .x8 .x30))
  | 128 => some (.base (.MUL .x9 .x21 .x21))
  | 129 => some (.base (.MUL .x30 .x22 .x22))
  | 130 => some (.base (.ADD .x9 .x9 .x30))
  | 131 => some (.base (.JAL .x1 (32 : BitVec 21)))
  | 132 => some (.base (.JAL .x0 (8 : BitVec 21)))
  | 133 => some (.base (.SD .x11 .x20 (16 : BitVec 12)))
  | 134 => some (.base (.SD .x11 .x19 (8 : BitVec 12)))
  | 135 => some (.base (.SD .x11 .x18 (0 : BitVec 12)))
  | 136 => some (.base (.ADDI .x5 .x0 (1 : BitVec 12)))
  | 137 => some (.base (.ADDI .x10 .x0 (0 : BitVec 12)))
  | 138 => some (.base .ECALL)
  | 139 => some (.base (.ADDI .x17 .x1 (0 : BitVec 12)))
  | 140 => some (.base (.BGE .x9 .x8 (52 : BitVec 13)))
  | 141 => some (.base (.ADDI .x30 .x18 (0 : BitVec 12)))
  | 142 => some (.base (.ADDI .x18 .x21 (0 : BitVec 12)))
  | 143 => some (.base (.ADDI .x21 .x30 (0 : BitVec 12)))
  | 144 => some (.base (.ADDI .x30 .x19 (0 : BitVec 12)))
  | 145 => some (.base (.ADDI .x19 .x22 (0 : BitVec 12)))
  | 146 => some (.base (.ADDI .x22 .x30 (0 : BitVec 12)))
  | 147 => some (.base (.ADDI .x30 .x20 (0 : BitVec 12)))
  | 148 => some (.base (.ADDI .x20 .x23 (0 : BitVec 12)))
  | 149 => some (.base (.ADDI .x23 .x30 (0 : BitVec 12)))
  | 150 => some (.base (.ADDI .x30 .x8 (0 : BitVec 12)))
  | 151 => some (.base (.ADDI .x8 .x9 (0 : BitVec 12)))
  | 152 => some (.base (.ADDI .x9 .x30 (0 : BitVec 12)))
  | 153 => some (.base (.MUL .x10 .x18 .x21))
  | 154 => some (.base (.MUL .x30 .x19 .x22))
  | 155 => some (.base (.ADD .x10 .x10 .x30))
  | 156 => some (.base (.MUL .x31 .x20 .x23))
  | 157 => some (.base (.ADD .x10 .x10 .x31))
  | 158 => some (.base (.ADDI .x13 .x8 (0 : BitVec 12)))
  | 159 => some (.base (.JAL .x1 (60 : BitVec 21)))
  | 160 => some (.base (.BEQ .x10 .x0 (52 : BitVec 13)))
  | 161 => some (.base (.MUL .x30 .x10 .x18))
  | 162 => some (.base (.SUB .x21 .x21 .x30))
  | 163 => some (.base (.MUL .x30 .x10 .x19))
  | 164 => some (.base (.SUB .x22 .x22 .x30))
  | 165 => some (.base (.MUL .x30 .x10 .x20))
  | 166 => some (.base (.SUB .x23 .x23 .x30))
  | 167 => some (.base (.MUL .x9 .x21 .x21))
  | 168 => some (.base (.MUL .x30 .x22 .x22))
  | 169 => some (.base (.ADD .x9 .x9 .x30))
  | 170 => some (.base (.MUL .x31 .x23 .x23))
  | 171 => some (.base (.ADD .x9 .x9 .x31))
  | 172 => some (.base (.JAL .x0 (-128 : BitVec 21)))
  | 173 => some (.base (.JALR .x0 .x17 (0 : BitVec 12)))
  | 174 => some (.base (.ADDI .x6 .x13 (-1 : BitVec 12)))
  | 175 => some (.base (.SRLI .x6 .x6 (1 : BitVec 6)))
  | 176 => some (.base (.SRAI .x7 .x10 (63 : BitVec 6)))
  | 177 => some (.base (.XOR .x6 .x6 .x7))
  | 178 => some (.base (.SUB .x6 .x6 .x7))
  | 179 => some (.base (.ADD .x10 .x10 .x6))
  | 180 => some (.base (.DIV .x10 .x10 .x13))
  | 181 => some (.base (.JALR .x0 .x1 (0 : BitVec 12)))
  | _ => none

/-- Single kernel check verifies all 182 machine words decode to `expectedInstr`! -/
theorem decode_all : ∀ idx < 182, (image.code[idx]?).bind decodeInstruction = expectedInstr idx := by
  intro idx hidx
  interval_cases idx <;> rfl

theorem fetch_at (state : State) (idx : Nat) (hidx : idx < 182)
    (hpc : state.pc = pcAt idx) (instr : Instruction) (heq : expectedInstr idx = some instr) :
    fetch image state = some instr := by
  apply fetch_of_code image state idx instr (by omega) hpc
  rw [decode_all idx hidx, heq]

end HermiteSVP.Dim3
