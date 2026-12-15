import RiscvMachine

namespace HermiteSVP.GaussMachine

/-- Exact integer Gauss reduction; the one-dimensional path copies its sole entry. -/
def image : Riscv.Image := ⟨[
  0x00853403, -- 0: ld 8 10 8
  0x00100f93, -- 1: addi 31 0 1
  0x09f60c63, -- 2: beq 12 31 40
  0x01853483, -- 3: ld 9 10 24
  0x01053903, -- 4: ld 18 10 16
  0x02053983, -- 5: ld 19 10 32
  0x028402b3, -- 6: mul 5 8 8
  0x02948333, -- 7: mul 6 9 9
  0x006282b3, -- 8: add 5 5 6
  0x03290333, -- 9: mul 6 18 18
  0x033983b3, -- 10: mul 7 19 19
  0x00730333, -- 11: add 6 6 7
  0x02537463, -- 12: bgeu 6 5 22
  0x00040393, -- 13: addi 7 8 0
  0x00090413, -- 14: addi 8 18 0
  0x00038913, -- 15: addi 18 7 0
  0x00048393, -- 16: addi 7 9 0
  0x00098493, -- 17: addi 9 19 0
  0x00038993, -- 18: addi 19 7 0
  0x00028393, -- 19: addi 7 5 0
  0x00030293, -- 20: addi 5 6 0
  0x00038313, -- 21: addi 6 7 0
  0x032403b3, -- 22: mul 7 8 18
  0x03348e33, -- 23: mul 28 9 19
  0x01c383b3, -- 24: add 7 7 28
  0x0003d863, -- 25: bge 7 0 29
  0x41200933, -- 26: sub 18 0 18
  0x413009b3, -- 27: sub 19 0 19
  0x407003b3, -- 28: sub 7 0 7
  0x00139e13, -- 29: slli 28 7 1
  0x03c2f263, -- 30: bgeu 5 28 39
  0x0012de13, -- 31: srli 28 5 1
  0x01c38e33, -- 32: add 28 7 28
  0x025e5e33, -- 33: divu 28 28 5
  0x028e0eb3, -- 34: mul 29 28 8
  0x41d90933, -- 35: sub 18 18 29
  0x029e0eb3, -- 36: mul 29 28 9
  0x41d989b3, -- 37: sub 19 19 29
  0xf81ff06f, -- 38: jal 0 6
  0x0095b423, -- 39: sd 11 9 8
  0x0085b023, -- 40: sd 11 8 0
  0x00100293, -- 41: addi 5 0 1
  0x00000513, -- 42: addi 10 0 0
  0x00000073 -- 43: ecall
], []⟩

end HermiteSVP.GaussMachine
