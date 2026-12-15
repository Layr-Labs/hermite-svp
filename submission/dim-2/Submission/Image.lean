import RiscvMachine

namespace HermiteSVP.GaussMachine

/-- Optimized exact integer Gauss reduction (41 instructions):
    uses `a3 = inputLimbs(p) = 1` for the `k = 1` test, hoists `norm(u)` before
    the loop, and updates only `x5 = norm(u)` on swap. -/
def image : Riscv.Image := ⟨[
  0x00853403, --  0: ld x8 8(x10)
  0x08d60863, --  1: beq x12 x13 +144 (to 37)
  0x01853483, --  2: ld x9 24(x10)
  0x01053903, --  3: ld x18 16(x10)
  0x02053983, --  4: ld x19 32(x10)
  0x028402b3, --  5: mul x5 x8 x8
  0x02948333, --  6: mul x6 x9 x9
  0x006282b3, --  7: add x5 x5 x6
  0x03290333, --  8: mul x6 x18 x18
  0x033983b3, --  9: mul x7 x19 x19
  0x00730333, -- 10: add x6 x6 x7
  0x02537063, -- 11: bgeu x6 x5 +32 (to 19)
  0x00040393, -- 12: addi x7 x8 0
  0x00090413, -- 13: addi x8 x18 0
  0x00038913, -- 14: addi x18 x7 0
  0x00048393, -- 15: addi x7 x9 0
  0x00098493, -- 16: addi x9 x19 0
  0x00038993, -- 17: addi x19 x7 0
  0x00030293, -- 18: addi x5 x6 0
  0x032403b3, -- 19: mul x7 x8 x18
  0x03348e33, -- 20: mul x28 x9 x19
  0x01c383b3, -- 21: add x7 x7 x28
  0x0003d863, -- 22: bge x7 x0 +16 (to 26)
  0x41200933, -- 23: sub x18 x0 x18
  0x413009b3, -- 24: sub x19 x0 x19
  0x407003b3, -- 25: sub x7 x0 x7
  0x00139e13, -- 26: slli x28 x7 1
  0x03c2f263, -- 27: bgeu x5 x28 +36 (to 36)
  0x0012de13, -- 28: srli x28 x5 1
  0x01c38e33, -- 29: add x28 x7 x28
  0x025e5e33, -- 30: divu x28 x28 x5
  0x028e0eb3, -- 31: mul x29 x28 x8
  0x41d90933, -- 32: sub x18 x18 x29
  0x029e0eb3, -- 33: mul x29 x28 x9
  0x41d989b3, -- 34: sub x19 x19 x29
  0xf95ff06f, -- 35: jal x0 -108 (to 8)
  0x0095b423, -- 36: sd x11 x9 8
  0x0085b023, -- 37: sd x11 x8 0
  0x00100293, -- 38: addi x5 x0 1
  0x00000513, -- 39: addi x10 x0 0
  0x00000073  -- 40: ecall
], []⟩

end HermiteSVP.GaussMachine
