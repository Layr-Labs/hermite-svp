import RiscvMachine

namespace HermiteSVP.GaussMachine

/-- Optimized 41-instruction RV64IM Gauss reduction with 64-bit linear vector packing
    `P(x, y) = x + 2^32 * y (mod 2^64)`, `ADDIW`/`SUB`/`MULH` packed norm computation,
    signed nearest-integer division `DIV` (no vector negation branch), incremental dot-product
    tracking (`d' = d - q * nu`), no-initial-sort sentinel entry (`x5 = -1`), and rotated
    bottom-tested loop (`bltu x6 x5 -72` combining loop back-edge and exit fall-through,
    zero unconditional `JAL` inside the loop, 26 cycles/round). -/
def image : Riscv.Image := ⟨[
  0x00853483, --  0 (0x1000): ld x9 8(x10)
  0x08d60863, --  1 (0x1004): beq x12 x13 +144 (to 37)
  0x01853403, --  2 (0x1008): ld x8 24(x10)
  0x01053903, --  3 (0x100c): ld x18 16(x10)
  0x02053983, --  4 (0x1010): ld x19 32(x10)
  0x032483b3, --  5 (0x1014): mul x7 x9 x18
  0x03340e33, --  6 (0x1018): mul x28 x8 x19
  0x01c383b3, --  7 (0x101c): add x7 x7 x28
  0x02041413, --  8 (0x1020): slli x8 x8 32
  0x00940433, --  9 (0x1024): add x8 x8 x9
  0x02099993, -- 10 (0x1028): slli x19 x19 32
  0x01390933, -- 11 (0x102c): add x18 x18 x19
  0xfff00293, -- 12 (0x1030): addi x5 x0 -1
  0x0380006f, -- 13 (0x1034): jal x0 +56 (to 27)
  0x00040e93, -- 14 (0x1038): addi x29 x8 0
  0x00090413, -- 15 (0x103c): addi x8 x18 0
  0x000e8913, -- 16 (0x1040): addi x18 x29 0
  0x00030293, -- 17 (0x1044): addi x5 x6 0
  0x0012de13, -- 18 (0x1048): srli x28 x5 1
  0x0003d463, -- 19 (0x104c): bge x7 x0 +8 (to 21)
  0x41c00e33, -- 20 (0x1050): sub x28 x0 x28
  0x01c38e33, -- 21 (0x1054): add x28 x7 x28
  0x025e4e33, -- 22 (0x1058): div x28 x28 x5
  0x028e0eb3, -- 23 (0x105c): mul x29 x28 x8
  0x41d90933, -- 24 (0x1060): sub x18 x18 x29
  0x025e0eb3, -- 25 (0x1064): mul x29 x28 x5
  0x41d383b3, -- 26 (0x1068): sub x7 x7 x29
  0x00090e1b, -- 27 (0x106c): addiw x28 x18 0
  0x41c90eb3, -- 28 (0x1070): sub x29 x18 x28
  0x03ce0333, -- 29 (0x1074): mul x6 x28 x28
  0x03de9eb3, -- 30 (0x1078): mulh x29 x29 x29
  0x01d30333, -- 31 (0x107c): add x6 x6 x29
  0xfa536ce3, -- 32 (0x1080): bltu x6 x5 -72 (to 14)
  0x0004049b, -- 33 (0x1084): addiw x9 x8 0
  0x40940433, -- 34 (0x1088): sub x8 x8 x9
  0x42045413, -- 35 (0x108c): srai x8 x8 32
  0x0085b423, -- 36 (0x1090): sd x11 x8 8
  0x0095b023, -- 37 (0x1094): sd x11 x9 0
  0x00100293, -- 38 (0x1098): addi x5 x0 1
  0x00000513, -- 39 (0x109c): addi x10 x0 0
  0x00000073  -- 40 (0x10a0): ecall
], []⟩

end HermiteSVP.GaussMachine
