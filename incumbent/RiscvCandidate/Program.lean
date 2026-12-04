import RiscvMachine
import RiscvCandidate.LimbShift
import Challenge

/-!
Concrete RV64IM LLL baseline image. Every arithmetic operation is implemented
with ordinary instructions. The sign/length/32-bit-limb representation and
fixed scratch addresses are defined below. Overflow, invalid
division, or exhausted outer-loop fuel produce a nonzero HALT status.
This image alone is not a submission certificate: its complete refinement
and worst-case cycle proof remain separate obligations.
-/

namespace HermiteSVP.RiscvCandidate.Program

open Riscv

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def limbCapacity : Nat := 256
def integerBytes : Nat := 4096
def basisBase : Nat := 0x100000
def coefficientsBase : Nat := 0x140000
def gramBase : Nat := 0x180000
def determinantsBase : Nat := 0x1c0000
def temporaryBase : Nat := 0x200000
def stackTop : Nat := 0x3000000

/-- The exact decoded instruction image; comments give the assembly source. -/
def code : List (BitVec 32) := [
  -- entry:
  0x00100293, -- addi x5,x0,1
  0x00560463, -- beq x12,x5,dimension_one
  0x0180006f, -- jal x0,main
  -- dimension_one:
  0x00853303, -- ld x6,8(x10)
  0x0065b023, -- sd x6,0(x11)
  0x00100293, -- addi x5,x0,1
  0x00000513, -- addi x10,x0,0
  0x00000073, -- ecall
  -- main:
  0x03000137, -- lui x2,12288
  0x00060913, -- addi x18,x12,0
  0x0021a537, -- lui x10,538
  0x00100593, -- addi x11,x0,1
  0x029000ef, -- jal x1,set_word
  0x0021b537, -- lui x10,539
  0x00200593, -- addi x11,x0,2
  0x01d000ef, -- jal x1,set_word
  0x0021c537, -- lui x10,540
  0x04d00593, -- addi x11,x0,77
  0x011000ef, -- jal x1,set_word
  0x0021d537, -- lui x10,541
  0x06000593, -- addi x11,x0,96
  0x005000ef, -- jal x1,set_word
  0x00000993, -- addi x19,x0,0
  -- input_row:
  0x00000a13, -- addi x20,x0,0
  -- input_col:
  0x032a02b3, -- mul x5,x20,x18
  0x013282b3, -- add x5,x5,x19
  0x00329293, -- slli x5,x5,3
  0x00010337, -- lui x6,16
  0x00830313, -- addi x6,x6,8
  0x006282b3, -- add x5,x5,x6
  0x0002b583, -- ld x11,x5,0
  0x00399513, -- slli x10,x19,3
  0x01450533, -- add x10,x10,x20
  0x00c51513, -- slli x10,x10,12
  0x001007b7, -- lui x15,256
  0x00f50533, -- add x10,x10,x15
  0x7c8000ef, -- jal x1,set_word
  0x001a0a13, -- addi x20,x20,1
  0xfd2a64e3, -- bltu x20,x18,input_col
  0x00198993, -- addi x19,x19,1
  0xfb29eee3, -- bltu x19,x18,input_row
  0x00000993, -- addi x19,x0,0
  -- gram_row:
  0x00000a13, -- addi x20,x0,0
  -- gram_col:
  0x00000a93, -- addi x21,x0,0
  0x00000b13, -- addi x22,x0,0
  -- gram_dot:
  0x00399293, -- slli x5,x19,3
  0x015282b3, -- add x5,x5,x21
  0x00c29293, -- slli x5,x5,12
  0x001007b7, -- lui x15,256
  0x00f282b3, -- add x5,x5,x15
  0x0102b303, -- ld x6,x5,16
  0x0002b383, -- ld x7,x5,0
  0x00038463, -- beq x7,x0,gram_left_positive
  0x40600333, -- sub x6,x0,x6
  -- gram_left_positive:
  0x003a1293, -- slli x5,x20,3
  0x015282b3, -- add x5,x5,x21
  0x00c29293, -- slli x5,x5,12
  0x001007b7, -- lui x15,256
  0x00f282b3, -- add x5,x5,x15
  0x0102b383, -- ld x7,x5,16
  0x0002b403, -- ld x8,x5,0
  0x00040463, -- beq x8,x0,gram_right_positive
  0x407003b3, -- sub x7,x0,x7
  -- gram_right_positive:
  0x02730333, -- mul x6,x6,x7
  0x006b0b33, -- add x22,x22,x6
  0x001a8a93, -- addi x21,x21,1
  0xfb2ae6e3, -- bltu x21,x18,gram_dot
  0x00399513, -- slli x10,x19,3
  0x01450533, -- add x10,x10,x20
  0x00c51513, -- slli x10,x10,12
  0x001807b7, -- lui x15,384
  0x00f50533, -- add x10,x10,x15
  0x000b0593, -- addi x11,x22,0
  0x734000ef, -- jal x1,set_word
  0x001a0a13, -- addi x20,x20,1
  0xf92a60e3, -- bltu x20,x18,gram_col
  0x00198993, -- addi x19,x19,1
  0xf729eae3, -- bltu x19,x18,gram_row
  0x001c0537, -- lui x10,448
  0x0021a5b7, -- lui x11,538
  0x6e0000ef, -- jal x1,copy
  0x00000993, -- addi x19,x0,0
  -- gso_step:
  0x00198a13, -- addi x20,x19,1
  0x00ca1513, -- slli x10,x20,12
  0x001c07b7, -- lui x15,448
  0x00f50533, -- add x10,x10,x15
  0x00399593, -- slli x11,x19,3
  0x013585b3, -- add x11,x11,x19
  0x00c59593, -- slli x11,x11,12
  0x001807b7, -- lui x15,384
  0x00f585b3, -- add x11,x11,x15
  0x6b4000ef, -- jal x1,copy
  0x00ca1293, -- slli x5,x20,12
  0x001c07b7, -- lui x15,448
  0x00f282b3, -- add x5,x5,x15
  0x0082b303, -- ld x6,x5,8
  0x68030463, -- beq x6,x0,failure
  0x0002b303, -- ld x6,x5,0
  0x68031063, -- bne x6,x0,failure
  0x00098a13, -- addi x20,x19,0
  -- gso_copy_column:
  0x003a1513, -- slli x10,x20,3
  0x01350533, -- add x10,x10,x19
  0x00c51513, -- slli x10,x10,12
  0x001407b7, -- lui x15,320
  0x00f50533, -- add x10,x10,x15
  0x003a1593, -- slli x11,x20,3
  0x013585b3, -- add x11,x11,x19
  0x00c59593, -- slli x11,x11,12
  0x001807b7, -- lui x15,384
  0x00f585b3, -- add x11,x11,x15
  0x668000ef, -- jal x1,copy
  0x001a0a13, -- addi x20,x20,1
  0xfd2a68e3, -- bltu x20,x18,gso_copy_column
  0x00198a13, -- addi x20,x19,1
  0x0d2a7e63, -- bgeu x20,x18,gso_done
  -- gso_update_row:
  0x00198a93, -- addi x21,x19,1
  -- gso_update_col:
  0x00200537, -- lui x10,512
  0x00399593, -- slli x11,x19,3
  0x013585b3, -- add x11,x11,x19
  0x00c59593, -- slli x11,x11,12
  0x001807b7, -- lui x15,384
  0x00f585b3, -- add x11,x11,x15
  0x003a1613, -- slli x12,x20,3
  0x01560633, -- add x12,x12,x21
  0x00c61613, -- slli x12,x12,12
  0x001807b7, -- lui x15,384
  0x00f60633, -- add x12,x12,x15
  0x111000ef, -- jal x1,mul
  0x00201537, -- lui x10,513
  0x003a1593, -- slli x11,x20,3
  0x013585b3, -- add x11,x11,x19
  0x00c59593, -- slli x11,x11,12
  0x001807b7, -- lui x15,384
  0x00f585b3, -- add x11,x11,x15
  0x00399613, -- slli x12,x19,3
  0x01560633, -- add x12,x12,x21
  0x00c61613, -- slli x12,x12,12
  0x001807b7, -- lui x15,384
  0x00f60633, -- add x12,x12,x15
  0x0e1000ef, -- jal x1,mul
  0x00202537, -- lui x10,514
  0x002005b7, -- lui x11,512
  0x00201637, -- lui x12,513
  0x6f4000ef, -- jal x1,sub
  0x00203537, -- lui x10,515
  0x002025b7, -- lui x11,514
  0x00c99613, -- slli x12,x19,12
  0x001c07b7, -- lui x15,448
  0x00f60633, -- add x12,x12,x15
  0x2bd000ef, -- jal x1,div
  0x003a1513, -- slli x10,x20,3
  0x01550533, -- add x10,x10,x21
  0x00c51513, -- slli x10,x10,12
  0x001807b7, -- lui x15,384
  0x00f50533, -- add x10,x10,x15
  0x002035b7, -- lui x11,515
  0x5b0000ef, -- jal x1,copy
  0x001a8a93, -- addi x21,x21,1
  0xf52aece3, -- bltu x21,x18,gso_update_col
  0x003a1513, -- slli x10,x20,3
  0x01350533, -- add x10,x10,x19
  0x00c51513, -- slli x10,x10,12
  0x001807b7, -- lui x15,384
  0x00f50533, -- add x10,x10,x15
  0x584000ef, -- jal x1,zero
  0x001a0a13, -- addi x20,x20,1
  0xf32a6ae3, -- bltu x20,x18,gso_update_row
  0x00198993, -- addi x19,x19,1
  0xea9ff06f, -- jal x0,gso_step
  -- gso_done:
  0x00100993, -- addi x19,x0,1
  0x00007bb7, -- lui x23,7
  0x2ac0206f, -- jal x0,shadow_in_2390
  -- lll_outer:
  0x0129fc63, -- bgeu x19,x18,shadow_exit_178
  0x540b8a63, -- beq x23,x0,failure
  0xfffb8b93, -- addi x23,x23,-1
  0x2980406f, -- jal 0 4437
  -- reduce_column:
  0x001a0c13, -- addi x24,x20,1
  0x2d80406f, -- jal 0 4455
  0x2ec0206f, -- jal x0,shadow_out_2413
  0x520b8e63, -- beq x23,x0,lll_done (skip head after a swap)
  0xfffb8b93, -- addi x23,x23,-1
  0x1b80006f, -- jal x0,lovasz (skip the no-op sweep)
  0x00f585b3, -- add x11,x11,x15
  0x00399613, -- slli x12,x19,3
  0x01460633, -- add x12,x12,x20
  0x00c61613, -- slli x12,x12,12
  0x001407b7, -- lui x15,320
  0x00f60633, -- add x12,x12,x15
  0x638000ef, -- jal x1,add
  0x002005b7, -- lui x11,512
  0x00cc1613, -- slli x12,x24,12
  0x001c07b7, -- lui x15,448
  0x00f60633, -- add x12,x12,x15
  0x5d4000ef, -- jal x1,compare_abs
  0x00100293, -- addi x5,x0,1
  0x16551a63, -- bne x10,x5,reduce_next
  0x26d0106f, -- jal x0,nq_1887
  0x00cc1593, -- slli 11 24 12
  0x001c07b7, -- lui 15 448
  0x00f585b3, -- add 11 11 15
  0x00053283, -- ld 5 10 0
  0x0005b303, -- ld 6 11 0
  0x0062c3b3, -- xor 7 5 6
  0xfff38393, -- addi 7 7 -1
  0x007844b3, -- xor 9 16 7
  0x407484b3, -- sub 9 9 7
  0x00853603, -- ld 12 10 8
  0x0085b683, -- ld 13 11 8
  0x4d1010ef, -- jal 1 2052
  0x13c0006f, -- jal 0 288
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00202637, -- lui x12,514
  0x12060663, -- beq 12 0 288
  0x0bc0406f, -- jal 0 4357
  -- reduce_basis:
  0x3b50106f, -- jal 0 1988
  0x002105b7, -- lui x11,528
  0x003a1613, -- slli x12,x20,3
  0x01560633, -- add x12,x12,x21
  0x00c61613, -- slli x12,x12,12
  0x001007b7, -- lui x15,256
  0x00f60633, -- add x12,x12,x15
  0x794000ef, -- jal x1,mul
  0x00204537, -- lui x10,516
  0x00399593, -- slli x11,x19,3
  0x015585b3, -- add x11,x11,x21
  0x00c59593, -- slli x11,x11,12
  0x001007b7, -- lui x15,256
  0x00f585b3, -- add x11,x11,x15
  0x00203637, -- lui x12,515
  0x598000ef, -- jal x1,sub
  0x00399513, -- slli x10,x19,3
  0x01550533, -- add x10,x10,x21
  0x00c51513, -- slli x10,x10,12
  0x001007b7, -- lui x15,256
  0x00f50533, -- add x10,x10,x15
  0x002045b7, -- lui x11,516
  0x46c000ef, -- jal x1,copy
  0x001a8a93, -- addi x21,x21,1
  0xfb2ae0e3, -- bltu x21,x18,reduce_basis
  0x040a0863, -- beq 20 0 260
  0x1a40406f, -- jal 0 4442
  -- reduce_nu:
  0x3880406f, -- jal 0 4564
  0x001407b7, -- lui 15 320
  0x00f50533, -- add 10 10 15
  0x413a0b33, -- sub 22 20 19
  0x00fb1b13, -- slli 22 22 15
  0x000018b7, -- lui 17 1
  0x0500006f, -- jal 0 268
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x0700006f, -- jal 0 288
  0x001407b7, -- lui 15 320
  0x00f50533, -- add 10 10 15
  0xef9ff06f, -- jal 0 197
  0x00000013, -- nop
  0x001a8a93, -- addi x21,x21,1
  0xfb4ae0e3, -- bltu x21,x20,reduce_nu
  -- reduce_pivot:
  0x3b80106f, -- jal x0,axpy_pivot
  0x016505b3, -- add 11 10 22
  0x00053283, -- ld 5 10 0
  0x0005b303, -- ld 6 11 0
  0x0062c3b3, -- xor 7 5 6
  0xfff38393, -- addi 7 7 -1
  0x007844b3, -- xor 9 16 7
  0x407484b3, -- sub 9 9 7
  0x00853603, -- ld 12 10 8
  0x0085b683, -- ld 13 11 8
  0x3bd010ef, -- jal 1 2052
  0x01150533, -- add 10 10 17
  0x001a8a93, -- addi 21 21 1
  0xfd4ae8e3, -- bltu 21 20 268
  0x01c0006f, -- jal 0 288
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  -- reduce_next:
  0xf40a04e3, -- beq 20 0 242
  0xfffa0a13, -- addi x20,x20,-1
  0xe39ff06f, -- jal x0,reduce_column
  -- lovasz:
  0xfff98a13, -- addi x20,x19,-1
  0x00198c13, -- addi x24,x19,1
  0x00200537, -- lui x10,512
  0x00cc1593, -- slli x11,x24,12
  0x001c07b7, -- lui x15,448
  0x00f585b3, -- add x11,x11,x15
  0x00ca1613, -- slli x12,x20,12
  0x001c07b7, -- lui x15,448
  0x00f60633, -- add x12,x12,x15
  0x65c000ef, -- jal x1,mul
  0x00201537, -- lui x10,513
  0x00399593, -- slli x11,x19,3
  0x014585b3, -- add x11,x11,x20
  0x00c59593, -- slli x11,x11,12
  0x001407b7, -- lui x15,320
  0x00f585b3, -- add x11,x11,x15
  0x00399613, -- slli x12,x19,3
  0x01460633, -- add x12,x12,x20
  0x00c61613, -- slli x12,x12,12
  0x001407b7, -- lui x15,320
  0x00f60633, -- add x12,x12,x15
  0x62c000ef, -- jal x1,mul
  0x00216537, -- lui x10,534
  0x002005b7, -- lui x11,512
  0x00201637, -- lui x12,513
  0x438000ef, -- jal x1,add
  0x00c99613, -- slli 12 19 12
  0x001d27b7, -- lui 15 466
  0x00f60633, -- add 12 12 15
  0x4510106f, -- jal 0 2132
  0x00c99513, -- slli 10 19 12
  0x001d27b7, -- lui 15 466
  0x00f50533, -- add 10 10 15
  0x00c99593, -- slli 11 19 12
  0x001c07b7, -- lui 15 448
  0x00f585b3, -- add 11 11 15
  0x00058613, -- addi 12 11 0
  0x5ec000ef, -- jal 1 707
  0x07c0006f, -- jal 0 360
  0x002005b7, -- lui x11,512
  0x0021c637, -- lui x12,540
  0x5dc000ef, -- jal x1,mul
  0x002025b7, -- lui x11,514
  0x00203637, -- lui x12,515
  0x39c000ef, -- jal x1,compare_abs
  0x00054663, -- blt x10,x0,swap
  0x00198993, -- addi x19,x19,1
  0xd69ff06f, -- jal x0,lll_outer
  -- swap:
  0x00211537, -- lui x10,529
  0x00c99593, -- slli x11,x19,12
  0x001c07b7, -- lui x15,448
  0x00f585b3, -- add x11,x11,x15
  0x2c4000ef, -- jal x1,copy
  0x00212537, -- lui x10,530
  0x00399593, -- slli x11,x19,3
  0x014585b3, -- add x11,x11,x20
  0x00c59593, -- slli x11,x11,12
  0x001407b7, -- lui x15,320
  0x00f585b3, -- add x11,x11,x15
  0x2a8000ef, -- jal x1,copy
  0x00c99513, -- slli 10 19 12
  0x001c07b7, -- lui 15 448
  0x00f50533, -- add 10 10 15
  0x002165b7, -- lui 11 534
  0x00211637, -- lui 12 529
  0x7f5000ef, -- jal 1 1377
  0xf71ff06f, -- jal 0 321
  0x00000013, -- nop
  0x00000013, -- nop
  0x5e50106f, -- jal x0,swp_2273
  -- swap_basis:
  0x00209537, -- lui x10,521
  0x00399593, -- slli x11,x19,3
  0x015585b3, -- add x11,x11,x21
  0x00c59593, -- slli x11,x11,12
  0x001007b7, -- lui x15,256
  0x00f585b3, -- add x11,x11,x15
  0x264000ef, -- jal x1,copy
  0x00399513, -- slli x10,x19,3
  0x01550533, -- add x10,x10,x21
  0x00c51513, -- slli x10,x10,12
  0x001007b7, -- lui x15,256
  0x00f50533, -- add x10,x10,x15
  0x003a1593, -- slli x11,x20,3
  0x015585b3, -- add x11,x11,x21
  0x00c59593, -- slli x11,x11,12
  0x001007b7, -- lui x15,256
  0x00f585b3, -- add x11,x11,x15
  0x238000ef, -- jal x1,copy
  0x003a1513, -- slli x10,x20,3
  0x01550533, -- add x10,x10,x21
  0x00c51513, -- slli x10,x10,12
  0x001007b7, -- lui x15,256
  0x00f50533, -- add x10,x10,x15
  0x002095b7, -- lui x11,521
  0x21c000ef, -- jal x1,copy
  0x001a8a93, -- addi x21,x21,1
  0xf92aece3, -- bltu x21,x18,swap_basis
  0x00000a93, -- addi x21,x0,0
  0x060a0863, -- beq x20,x0,swap_later_start
  -- swap_prefix:
  0x00209537, -- lui x10,521
  0x00399593, -- slli x11,x19,3
  0x015585b3, -- add x11,x11,x21
  0x00c59593, -- slli x11,x11,12
  0x001407b7, -- lui x15,320
  0x00f585b3, -- add x11,x11,x15
  0x1f0000ef, -- jal x1,copy
  0x00399513, -- slli x10,x19,3
  0x01550533, -- add x10,x10,x21
  0x00c51513, -- slli x10,x10,12
  0x001407b7, -- lui x15,320
  0x00f50533, -- add x10,x10,x15
  0x003a1593, -- slli x11,x20,3
  0x015585b3, -- add x11,x11,x21
  0x00c59593, -- slli x11,x11,12
  0x001407b7, -- lui x15,320
  0x00f585b3, -- add x11,x11,x15
  0x1c4000ef, -- jal x1,copy
  0x003a1513, -- slli x10,x20,3
  0x01550533, -- add x10,x10,x21
  0x00c51513, -- slli x10,x10,12
  0x001407b7, -- lui x15,320
  0x00f50533, -- add x10,x10,x15
  0x002095b7, -- lui x11,521
  0x1a8000ef, -- jal x1,copy
  0x001a8a93, -- addi x21,x21,1
  0xf94aece3, -- bltu x21,x20,swap_prefix
  -- swap_later_start:
  0x00198a93, -- addi x21,x19,1
  0x112af663, -- bgeu x21,x18,swap_done
  -- swap_later:
  0x03c0006f, -- jal 0 434
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x001c07b7, -- lui 15 448
  0x00ca1c93, -- slli 25 20 12
  0x00fc8cb3, -- add 25 25 15
  0x00cc1d13, -- slli 26 24 12
  0x00fd0d33, -- add 26 26 15
  0x001407b7, -- lui 15 320
  0x003a9e13, -- slli 28 21 3
  0x014e0e33, -- add 28 28 20
  0x00ce1e13, -- slli 28 28 12
  0x00fe0e33, -- add 28 28 15
  0x00001eb7, -- lui 29 1
  0x01de0db3, -- add 27 28 29
  0x00008eb7, -- lui 29 8
  0x0b80306f, -- jal 0 3565
  0x000c8593, -- addi 11 25 0
  0x000d8613, -- addi 12 27 0
  0x709010ef, -- jal 1 2436
  0x00201537, -- lui 10 513
  0x002125b7, -- lui 11 530
  0x000e0613, -- addi 12 28 0
  0x6f9010ef, -- jal 1 2436
  0x00202537, -- lui 10 514
  0x002005b7, -- lui 11 512
  0x00201637, -- lui 12 513
  0x00000693, -- addi 13 0 0
  0x394010ef, -- jal 1 1712
  0x00200537, -- lui 10 512
  0x000d0593, -- addi 11 26 0
  0x000e0613, -- addi 12 28 0
  0x6d5010ef, -- jal 1 2436
  0x00201537, -- lui 10 513
  0x002125b7, -- lui 11 530
  0x000d8613, -- addi 12 27 0
  0x6c5010ef, -- jal 1 2436
  0x000e0513, -- addi 10 28 0
  0x002025b7, -- lui 11 514
  0x00211637, -- lui 12 529
  0x411020ef, -- jal 1 3291
  0x00202537, -- lui 10 514
  0x002005b7, -- lui 11 512
  0x00201637, -- lui 12 513
  0x00100693, -- addi 13 0 1
  0x350010ef, -- jal 1 1712
  0x000d8513, -- addi 10 27 0
  0x002025b7, -- lui 11 514
  0x00211637, -- lui 12 529
  0x3ed020ef, -- jal 1 3291
  0x001a8a93, -- addi 21 21 1
  0x01dd8db3, -- add 27 27 29
  0x01de0e33, -- add 28 28 29
  0xf72ae6e3, -- bltu 21 18 top
  -- swap_done:
  0x00100293, -- addi x5,x0,1
  0xb0598ce3, -- beq x19,x5,lll_outer
  0xfff98993, -- addi x19,x19,-1
  0xb2dff06f, -- jal x0,skip_head
  -- output:
  0x00000993, -- addi x19,x0,0
  0x00000a13, -- addi x20,x0,0
  0x00020ab7, -- lui x21,32
  -- output_loop:
  0x003a1293, -- slli x5,x20,3
  0x013282b3, -- add x5,x5,x19
  0x00c29293, -- slli x5,x5,12
  0x001007b7, -- lui x15,256
  0x00f282b3, -- add x5,x5,x15
  0x0082b303, -- ld x6,x5,8
  0x00100393, -- addi x7,x0,1
  0x0263ee63, -- bltu x7,x6,failure
  0x00000313, -- addi x6,x0,0
  0x0082b383, -- ld x7,x5,8
  0x00038a63, -- beq x7,x0,output_zero
  0x0102b303, -- ld x6,x5,16
  0x0002b383, -- ld x7,x5,0
  0x00038463, -- beq x7,x0,output_zero
  0x40600333, -- sub x6,x0,x6
  -- output_zero:
  0x006ab023, -- sd x6,0(x21)
  0x008a8a93, -- addi x21,x21,8
  0x00198993, -- addi x19,x19,1
  0xfb29ece3, -- bltu x19,x18,output_loop
  0x00000513, -- addi x10,x0,0
  0x00100293, -- addi x5,x0,1
  0x00000073, -- ecall
  -- failure:
  0x00100513, -- addi x10,x0,1
  0x00100293, -- addi x5,x0,1
  0x00000073, -- ecall
  -- zero:
  0x00053023, -- sd x0,0(x10)
  0x00053423, -- sd x0,8(x10)
  0x00008067, -- jalr x0,x1,0
  -- copy:
  0x0005b283, -- ld x5,x11,0
  0x0085b303, -- ld x6,x11,8
  0x00553023, -- sd x5,0(x10)
  0x00653423, -- sd x6,8(x10)
  0x01050513, -- addi x10,x10,16
  0x01058593, -- addi x11,x11,16
  0x00030e63, -- beq x6,x0,copy_done
  -- copy_loop:
  0x0005b283, -- ld x5,x11,0
  0x00553023, -- sd x5,0(x10)
  0x00850513, -- addi x10,x10,8
  0x00858593, -- addi x11,x11,8
  0xfff30313, -- addi x6,x6,-1
  0xfe0316e3, -- bne x6,x0,copy_loop
  -- copy_done:
  0x00008067, -- jalr x0,x1,0
  -- set_word:
  0x00000293, -- addi x5,x0,0
  0x0005d663, -- bge x11,x0,set_word_positive
  0x00100293, -- addi x5,x0,1
  0x40b005b3, -- sub x11,x0,x11
  -- set_word_positive:
  0x00553023, -- sd x5,0(x10)
  0x02059313, -- slli x6,x11,32
  0x02035313, -- srli x6,x6,32
  0x00653823, -- sd x6,16(x10)
  0x0205d393, -- srli x7,x11,32
  0x00753c23, -- sd x7,24(x10)
  0x00200293, -- addi x5,x0,2
  0x00039a63, -- bne x7,x0,set_word_store_len
  0x00100293, -- addi x5,x0,1
  0x00031663, -- bne x6,x0,set_word_store_len
  0x00000293, -- addi x5,x0,0
  0x00053023, -- sd x0,0(x10)
  -- set_word_store_len:
  0x00553423, -- sd x5,8(x10)
  0x00008067, -- jalr x0,x1,0
  -- normalize:
  0x00853283, -- ld x5,x10,8
  0x10000313, -- addi x6,x0,256
  0xf65360e3, -- bltu x6,x5,failure
  -- normalize_loop:
  0x02028063, -- beq x5,x0,normalize_zero
  0xfff28313, -- addi x6,x5,-1
  0x00331313, -- slli x6,x6,3
  0x00a30333, -- add x6,x6,x10
  0x01033383, -- ld x7,x6,16
  0x00039863, -- bne x7,x0,normalize_done
  0xfff28293, -- addi x5,x5,-1
  0xfe5ff06f, -- jal x0,normalize_loop
  -- normalize_zero:
  0x00053023, -- sd x0,0(x10)
  -- normalize_done:
  0x00553423, -- sd x5,8(x10)
  0x00008067, -- jalr x0,x1,0
  -- compare_abs:
  0x0085b283, -- ld x5,x11,8
  0x00863303, -- ld x6,x12,8
  0x0262e863, -- bltu x5,x6,compare_less
  0x02536a63, -- bltu x6,x5,compare_greater
  -- compare_loop:
  0x02028c63, -- beq x5,x0,compare_equal
  0xfff28293, -- addi x5,x5,-1
  0x00329313, -- slli x6,x5,3
  0x006583b3, -- add x7,x11,x6
  0x0103b383, -- ld x7,x7,16
  0x00660433, -- add x8,x12,x6
  0x01043403, -- ld x8,x8,16
  0x0083e663, -- bltu x7,x8,compare_less
  0x00746863, -- bltu x8,x7,compare_greater
  0xfddff06f, -- jal x0,compare_loop
  -- compare_less:
  0xfff00513, -- addi x10,x0,-1
  0x00008067, -- jalr x0,x1,0
  -- compare_greater:
  0x00100513, -- addi x10,x0,1
  0x00008067, -- jalr x0,x1,0
  -- compare_equal:
  0x00000513, -- addi x10,x0,0
  0x00008067, -- jalr x0,x1,0
  -- add:
  0x00000693, -- addi x13,x0,0
  0x1940106f, -- jal 0 1712
  -- sub:
  0x00100693, -- addi x13,x0,1
  0x18c0106f, -- jal 0 1712
  -- signed_add:
  0x1880106f, -- jal x0,addsub
  0x00113023, -- sd x1,0(x2)
  0x01013423, -- sd x16,8(x2)
  0x01113823, -- sd x17,16(x2)
  0x01213c23, -- sd x18,24(x2)
  0x03313023, -- sd x19,32(x2)
  0x03413423, -- sd x20,40(x2)
  0x03513823, -- sd x21,48(x2)
  0x03613c23, -- sd x22,56(x2)
  0x05713023, -- sd x23,64(x2)
  0x05813423, -- sd x24,72(x2)
  0x05913823, -- sd x25,80(x2)
  0x05a13c23, -- sd x26,88(x2)
  0x07b13023, -- sd x27,96(x2)
  0x07c13423, -- sd x28,104(x2)
  0x07d13823, -- sd x29,112(x2)
  0x07e13c23, -- sd x30,120(x2)
  0x09f13023, -- sd x31,128(x2)
  0x00050813, -- addi x16,x10,0
  0x00058893, -- addi x17,x11,0
  0x00060913, -- addi x18,x12,0
  0x0008b983, -- ld x19,x17,0
  0x00093a03, -- ld x20,x18,0
  0x00da4a33, -- xor x20,x20,x13
  0x09498463, -- beq x19,x20,add_magnitudes
  0xf3dff0ef, -- jal x1,compare_abs
  0x10050c63, -- beq x10,x0,signed_add_zero
  0x00055a63, -- bge x10,x0,subtract_magnitudes
  0x00088293, -- addi x5,x17,0
  0x00090893, -- addi x17,x18,0
  0x00028913, -- addi x18,x5,0
  0x000a0993, -- addi x19,x20,0
  -- subtract_magnitudes:
  0x0088ba03, -- ld x20,x17,8
  0x00893a83, -- ld x21,x18,8
  0x00000b13, -- addi x22,x0,0
  0x00000b93, -- addi x23,x0,0
  -- sub_digit:
  0x054b7263, -- bgeu x22,x20,sub_digits_done
  0x003b1293, -- slli x5,x22,3
  0x00588333, -- add x6,x17,x5
  0x01033303, -- ld x6,x6,16
  0x00000393, -- addi x7,x0,0
  0x015b7663, -- bgeu x22,x21,sub_rhs_zero
  0x005903b3, -- add x7,x18,x5
  0x0103b383, -- ld x7,x7,16
  -- sub_rhs_zero:
  0x017383b3, -- add x7,x7,x23
  0x40730433, -- sub x8,x6,x7
  0x00733bb3, -- sltu x23,x6,x7
  0x02041413, -- slli x8,x8,32
  0x02045413, -- srli x8,x8,32
  0x005802b3, -- add x5,x16,x5
  0x0082b823, -- sd x8,16(x5)
  0x001b0b13, -- addi x22,x22,1
  0xfc1ff06f, -- jal x0,sub_digit
  -- sub_digits_done:
  0x01383023, -- sd x19,0(x16)
  0x01483423, -- sd x20,8(x16)
  0x00080513, -- addi x10,x16,0
  0xe89ff0ef, -- jal x1,normalize
  0x0a40006f, -- jal x0,signed_add_done
  -- add_magnitudes:
  0x0088ba03, -- ld x20,x17,8
  0x00893a83, -- ld x21,x18,8
  0x000a0c13, -- addi x24,x20,0
  0x015a7463, -- bgeu x20,x21,add_max_known
  0x000a8c13, -- addi x24,x21,0
  -- add_max_known:
  0x00000b13, -- addi x22,x0,0
  0x00000b93, -- addi x23,x0,0
  -- add_digit:
  0x058b7663, -- bgeu x22,x24,add_digits_done
  0x003b1293, -- slli x5,x22,3
  0x00000313, -- addi x6,x0,0
  0x00000393, -- addi x7,x0,0
  0x014b7663, -- bgeu x22,x20,add_lhs_zero
  0x00588333, -- add x6,x17,x5
  0x01033303, -- ld x6,x6,16
  -- add_lhs_zero:
  0x015b7663, -- bgeu x22,x21,add_rhs_zero
  0x005903b3, -- add x7,x18,x5
  0x0103b383, -- ld x7,x7,16
  -- add_rhs_zero:
  0x00730433, -- add x8,x6,x7
  0x01740433, -- add x8,x8,x23
  0x02045b93, -- srli x23,x8,32
  0x02041413, -- slli x8,x8,32
  0x02045413, -- srli x8,x8,32
  0x005802b3, -- add x5,x16,x5
  0x0082b823, -- sd x8,16(x5)
  0x001b0b13, -- addi x22,x22,1
  0xfb9ff06f, -- jal x0,add_digit
  -- add_digits_done:
  0x000b8e63, -- beq x23,x0,add_store_len
  0x10000293, -- addi x5,x0,256
  0xd65c7ce3, -- bgeu x24,x5,failure
  0x003c1293, -- slli x5,x24,3
  0x005802b3, -- add x5,x16,x5
  0x0172b823, -- sd x23,16(x5)
  0x001c0c13, -- addi x24,x24,1
  -- add_store_len:
  0x01383023, -- sd x19,0(x16)
  0x01883423, -- sd x24,8(x16)
  0x00080513, -- addi x10,x16,0
  0xdf1ff0ef, -- jal x1,normalize
  0x00c0006f, -- jal x0,signed_add_done
  -- signed_add_zero:
  0x00080513, -- addi x10,x16,0
  0xd59ff0ef, -- jal x1,zero
  -- signed_add_done:
  0x00013083, -- ld x1,x2,0
  0x00813803, -- ld x16,x2,8
  0x01013883, -- ld x17,x2,16
  0x01813903, -- ld x18,x2,24
  0x02013983, -- ld x19,x2,32
  0x02813a03, -- ld x20,x2,40
  0x03013a83, -- ld x21,x2,48
  0x03813b03, -- ld x22,x2,56
  0x04013b83, -- ld x23,x2,64
  0x04813c03, -- ld x24,x2,72
  0x05013c83, -- ld x25,x2,80
  0x05813d03, -- ld x26,x2,88
  0x06013d83, -- ld x27,x2,96
  0x06813e03, -- ld x28,x2,104
  0x07013e83, -- ld x29,x2,112
  0x07813f03, -- ld x30,x2,120
  0x08013f83, -- ld x31,x2,128
  0x09010113, -- addi x2,x2,144
  0x00008067, -- jalr x0,x1,0
  -- mul:
  0x3050106f, -- jal 0 2436
  0x00113023, -- sd x1,0(x2)
  0x01013423, -- sd x16,8(x2)
  0x01113823, -- sd x17,16(x2)
  0x01213c23, -- sd x18,24(x2)
  0x03313023, -- sd x19,32(x2)
  0x03413423, -- sd x20,40(x2)
  0x03513823, -- sd x21,48(x2)
  0x03613c23, -- sd x22,56(x2)
  0x05713023, -- sd x23,64(x2)
  0x05813423, -- sd x24,72(x2)
  0x05913823, -- sd x25,80(x2)
  0x05a13c23, -- sd x26,88(x2)
  0x07b13023, -- sd x27,96(x2)
  0x07c13423, -- sd x28,104(x2)
  0x07d13823, -- sd x29,112(x2)
  0x07e13c23, -- sd x30,120(x2)
  0x09f13023, -- sd x31,128(x2)
  0x00050813, -- addi x16,x10,0
  0x00058893, -- addi x17,x11,0
  0x00060913, -- addi x18,x12,0
  0x0088b983, -- ld x19,x17,8
  0x00893a03, -- ld x20,x18,8
  0x0a098e63, -- beq x19,x0,mul_zero
  0x0a0a0c63, -- beq x20,x0,mul_zero
  0x01498ab3, -- add x21,x19,x20
  0x10000293, -- addi x5,x0,256
  0xc952e8e3, -- bltu x5,x21,failure
  0x01583423, -- sd x21,8(x16)
  0x0008b283, -- ld x5,x17,0
  0x00093303, -- ld x6,x18,0
  0x0062c2b3, -- xor x5,x5,x6
  0x00583023, -- sd x5,0(x16)
  0x01080293, -- addi x5,x16,16
  0x000a8313, -- addi x6,x21,0
  -- mul_clear:
  0x0002b023, -- sd x0,0(x5)
  0x00828293, -- addi x5,x5,8
  0xfff30313, -- addi x6,x6,-1
  0xfe031ae3, -- bne x6,x0,mul_clear
  0x00000a93, -- addi x21,x0,0
  -- mul_row:
  0x003a9293, -- slli x5,x21,3
  0x00588333, -- add x6,x17,x5
  0x01033283, -- ld x5,x6,16
  0x00000493, -- addi x9,x0,0
  0x01090613, -- addi x12,x18,16
  0x003a9713, -- slli x14,x21,3
  0x01070733, -- add x14,x14,x16
  0x01070713, -- addi x14,x14,16
  0x000a0793, -- addi x15,x20,0
  -- limb_row_block:
  0x02078e63, -- checked limbRowCode[0]
  0x00063303, -- checked limbRowCode[1]
  0x00073383, -- checked limbRowCode[2]
  0x02628433, -- checked limbRowCode[3]
  0x00740433, -- checked limbRowCode[4]
  0x00940433, -- checked limbRowCode[5]
  0x02041513, -- checked limbRowCode[6]
  0x02055513, -- checked limbRowCode[7]
  0x02045593, -- checked limbRowCode[8]
  0x00a73023, -- checked limbRowCode[9]
  0x00058493, -- checked limbRowCode[10]
  0x00860613, -- checked limbRowCode[11]
  0x00870713, -- checked limbRowCode[12]
  0xfff78793, -- checked limbRowCode[13]
  0xfc0796e3, -- checked limbRowCode[14]
  0x00973023, -- checked limbRowCode[15]
  0x001a8a93, -- addi x21,x21,1
  0xf93aece3, -- bltu x21,x19,mul_row
  0x00080513, -- addi x10,x16,0
  0xc85ff0ef, -- jal x1,normalize
  0x00c0006f, -- jal x0,mul_done
  -- mul_zero:
  0x00080513, -- addi x10,x16,0
  0xbedff0ef, -- jal x1,zero
  -- mul_done:
  0x00013083, -- ld x1,x2,0
  0x00813803, -- ld x16,x2,8
  0x01013883, -- ld x17,x2,16
  0x01813903, -- ld x18,x2,24
  0x02013983, -- ld x19,x2,32
  0x02813a03, -- ld x20,x2,40
  0x03013a83, -- ld x21,x2,48
  0x03813b03, -- ld x22,x2,56
  0x04013b83, -- ld x23,x2,64
  0x04813c03, -- ld x24,x2,72
  0x05013c83, -- ld x25,x2,80
  0x05813d03, -- ld x26,x2,88
  0x06013d83, -- ld x27,x2,96
  0x06813e03, -- ld x28,x2,104
  0x07013e83, -- ld x29,x2,112
  0x07813f03, -- ld x30,x2,120
  0x08013f83, -- ld x31,x2,128
  0x09010113, -- addi x2,x2,144
  0x00008067, -- jalr x0,x1,0
  -- shift_one:
  0xfd010113, -- addi x2,x2,-48
  0x00113023, -- sd x1,0(x2)
  0x01013423, -- sd x16,8(x2)
  0x01113823, -- sd x17,16(x2)
  0x01213c23, -- sd x18,24(x2)
  0x03313023, -- sd x19,32(x2)
  0x03413423, -- sd x20,40(x2)
  0x00050813, -- addi x16,x10,0
  0x00058313, -- addi x6,x11,0
  0x00883883, -- ld x17,x16,8
  0x00000913, -- addi x18,x0,0
  0x01080993, -- addi x19,x16,16
  -- shift_digit:
  0x03197863, -- bgeu x18,x17,shift_digits_done
  0x0009b283, -- ld x5,x19,0
  -- limb_shift_block:
  0x00129393, -- checked limbShiftCode[0]
  0x006383b3, -- checked limbShiftCode[1]
  0x02039513, -- checked limbShiftCode[2]
  0x02055513, -- checked limbShiftCode[3]
  0x0203d593, -- checked limbShiftCode[4]
  0x00a9b023, -- sd x10,0(x19)
  0x00058313, -- addi x6,x11,0
  0x00898993, -- addi x19,x19,8
  0x00190913, -- addi x18,x18,1
  0xfd5ff06f, -- jal x0,shift_digit
  -- shift_digits_done:
  0x00030c63, -- beq x6,x0,shift_done
  0x10000293, -- addi x5,x0,256
  0xb258f4e3, -- bgeu x17,x5,failure
  0x0069b023, -- sd x6,0(x19)
  0x00188893, -- addi x17,x17,1
  0x01183423, -- sd x17,8(x16)
  -- shift_done:
  0x00013083, -- ld x1,x2,0
  0x00813803, -- ld x16,x2,8
  0x01013883, -- ld x17,x2,16
  0x01813903, -- ld x18,x2,24
  0x02013983, -- ld x19,x2,32
  0x02813a03, -- ld x20,x2,40
  0x03010113, -- addi x2,x2,48
  0x00008067, -- jalr x0,x1,0
  -- div:
  0xf7010113, -- addi x2,x2,-144
  0x00113023, -- sd x1,0(x2)
  0x01013423, -- sd x16,8(x2)
  0x01113823, -- sd x17,16(x2)
  0x01213c23, -- sd x18,24(x2)
  0x03313023, -- sd x19,32(x2)
  0x03413423, -- sd x20,40(x2)
  0x03513823, -- sd x21,48(x2)
  0x03613c23, -- sd x22,56(x2)
  0x05713023, -- sd x23,64(x2)
  0x05813423, -- sd x24,72(x2)
  0x05913823, -- sd x25,80(x2)
  0x05a13c23, -- sd x26,88(x2)
  0x07b13023, -- sd x27,96(x2)
  0x07c13423, -- sd x28,104(x2)
  0x07d13823, -- sd x29,112(x2)
  0x07e13c23, -- sd x30,120(x2)
  0x09f13023, -- sd x31,128(x2)
  0x00050813, -- addi x16,x10,0
  0x00058893, -- addi x17,x11,0
  0x00060913, -- addi x18,x12,0
  0x0008b983, -- ld x19,x17,0
  0x0088ba03, -- ld x20,x17,8
  0x005a1a13, -- slli x20,x20,5
  0x00893283, -- ld x5,x18,8
  0xa8028ae3, -- beq x5,x0,failure
  0x00093283, -- ld x5,x18,0
  0xa80296e3, -- bne x5,x0,failure
  0x00080513, -- addi x10,x16,0
  0xa91ff0ef, -- jal x1,zero
  0x00218537, -- lui x10,536
  0x218000ef, -- jal x1, unsigned division selector
  -- div_bit:
  0x060a0863, -- beq x20,x0,div_unsigned_done
  0xfffa0a13, -- addi x20,x20,-1
  0x005a5293, -- srli x5,x20,5
  0x00329293, -- slli x5,x5,3
  0x005882b3, -- add x5,x17,x5
  0x0102b283, -- ld x5,x5,16
  0x01fa7313, -- andi x6,x20,31
  0x0062d5b3, -- srl x11,x5,x6
  0x0015f593, -- andi x11,x11,1
  0x00218537, -- lui x10,536
  0x178000ef, -- jal x1,leaf_shift
  0x002185b7, -- lui x11,536
  0x00090613, -- addi x12,x18,0
  0xb15ff0ef, -- jal x1,compare_abs
  0x00000a93, -- addi x21,x0,0
  0x02054263, -- blt x10,x0,div_quotient_bit
  0x00050693, -- addi x13,x10,0
  0x002185b7, -- lui x11,536
  0x00090613, -- addi x12,x18,0
  0x1a8000ef, -- jal x1,div_truncate_sub
  0x00218537, -- lui x10,536
  0x002195b7, -- lui x11,537
  0xa39ff0ef, -- jal x1,copy
  0x00100a93, -- addi x21,x0,1
  -- div_quotient_bit:
  0x00080513, -- addi x10,x16,0
  0x000a8593, -- addi x11,x21,0
  0x138000ef, -- jal x1,leaf_shift
  0xf95ff06f, -- jal x0,div_bit
  -- div_unsigned_done:
  0x02098e63, -- beq x19,x0,div_done
  0x002182b7, -- lui x5,536
  0x0082b283, -- ld x5,x5,8
  0x02028063, -- beq x5,x0,div_negative_sign
  0x00219537, -- lui x10,537
  0x00080593, -- addi x11,x16,0
  0x0021a637, -- lui x12,538
  0xb0dff0ef, -- jal x1,add
  0x00080513, -- addi x10,x16,0
  0x002195b7, -- lui x11,537
  0x9f9ff0ef, -- jal x1,copy
  -- div_negative_sign:
  0x00883283, -- ld x5,x16,8
  0x00028663, -- beq x5,x0,div_done
  0x00100293, -- addi x5,x0,1
  0x00583023, -- sd x5,0(x16)
  -- div_done:
  0x00013083, -- ld x1,x2,0
  0x00813803, -- ld x16,x2,8
  0x01013883, -- ld x17,x2,16
  0x01813903, -- ld x18,x2,24
  0x02013983, -- ld x19,x2,32
  0x02813a03, -- ld x20,x2,40
  0x03013a83, -- ld x21,x2,48
  0x03813b03, -- ld x22,x2,56
  0x04013b83, -- ld x23,x2,64
  0x04813c03, -- ld x24,x2,72
  0x05013c83, -- ld x25,x2,80
  0x05813d03, -- ld x26,x2,88
  0x06013d83, -- ld x27,x2,96
  0x06813e03, -- ld x28,x2,104
  0x07013e83, -- ld x29,x2,112
  0x07813f03, -- ld x30,x2,120
  0x08013f83, -- ld x31,x2,128
  0x09010113, -- addi x2,x2,144
  0x00008067, -- jalr x0,x1,0
  -- div_seed:
  0x00053023, -- sd x0,0(x10)
  0x00893283, -- ld x5,8(x18)
  0xfff28293, -- addi x5,x5,-1
  0x005a5313, -- srli x6,x20,5
  0x0062e463, -- bltu x5,x6,div_seed_count
  0x00030293, -- addi x5,x6,0
  -- div_seed_count:
  0x00553423, -- sd x5,8(x10)
  0x405303b3, -- sub x7,x6,x5
  0x00539a13, -- slli x20,x7,5
  0x00339393, -- slli x7,x7,3
  0x007883b3, -- add x7,x17,x7
  0x00050413, -- addi x8,x10,0
  0x00028e63, -- beq x5,x0,div_seed_return
  -- div_seed_copy:
  0x0103b483, -- ld x9,16(x7)
  0x00943823, -- sd x9,16(x8)
  0x00838393, -- addi x7,x7,8
  0x00840413, -- addi x8,x8,8
  0xfff28293, -- addi x5,x5,-1
  0xfe0296e3, -- bne x5,x0,div_seed_copy
  -- div_seed_return:
  0x00008067, -- jalr x0,x1,0
  -- div_sub_inplace:
  0x00058513, -- addi x10,x11,0
  0x00070313, -- addi x6,x14,0
  0x00653423, -- sd x6,8(x10)
  0x00000293, -- addi x5,x0,0
  0x00050393, -- addi x7,x10,0
  0x00060413, -- addi x8,x12,0
  0x00000493, -- addi x9,x0,0
  0x02030a63, -- beq x6,x0,div_sub_normalize
  -- div_sub_pair:
  0x0103b683, -- ld x13,16(x7)
  0x01043703, -- ld x14,16(x8)
  0x00970733, -- add x14,x14,x9
  0x00e6b4b3, -- sltu x9,x13,x14
  0x40e686b3, -- sub x13,x13,x14
  0x02069693, -- slli x13,x13,32
  0x0206d693, -- srli x13,x13,32
  0x00d3b823, -- sd x13,16(x7)
  0x00838393, -- addi x7,x7,8
  0x00840413, -- addi x8,x8,8
  0xfff30313, -- addi x6,x6,-1
  0xfc031ae3, -- bne x6,x0,div_sub_pair
  -- div_sub_normalize:
  0x979ff0ef, -- jal x1,normalize
  0xec1ff06f, -- jal x0,div_set_quotient_bit
  -- leaf_shift:
  0x00853283, -- ld x5,8(x10)
  0x00058313, -- addi x6,x11,0
  0x00050393, -- addi x7,x10,0
  0x00028493, -- addi x9,x5,0
  0xfff00793, -- addi x15,x0,-1
  0x0207d793, -- srli x15,x15,32
  0x02028463, -- beq x5,x0,leaf_shift_carry
  -- leaf_shift_digit:
  0x0103b403, -- ld x8,16(x7)
  0x00141413, -- slli x8,x8,1
  0x00640433, -- add x8,x8,x6
  0x02045313, -- srli x6,x8,32
  0x00f47433, -- and x8,x8,x15
  0x0083b823, -- sd x8,16(x7)
  0x00838393, -- addi x7,x7,8
  0xfff28293, -- addi x5,x5,-1
  0xfe0290e3, -- bne x5,x0,leaf_shift_digit
  -- leaf_shift_carry:
  0x00030863, -- beq x6,x0,leaf_shift_return
  0x0063b823, -- sd x6,16(x7)
  0x00148493, -- addi x9,x9,1
  0x00953423, -- sd x9,8(x10)
  -- leaf_shift_return:
  0x00008067, -- jalr x0,x1,0
  -- div_truncate_sub:
  0x00863703, -- ld x14,8(x12)
  0x0085b783, -- ld x15,8(x11)
  0x00f71a63, -- bne x14,x15,div_truncate_enter
  0x00068663, -- beq x13,x0,div_truncate_zero
  0x00128713, -- addi x14,x5,1
  0xf41ff06f, -- jal x0,div_sub_inplace
  -- div_truncate_zero:
  0x00000713, -- addi x14,x0,0
  -- div_truncate_enter:
  0xf39ff06f, -- jal x0,div_sub_inplace
  -- unsigned divide selector and packed two-limb path:
  0x00893283, -- 1001: ld 5 18 8
  0x00200313, -- 1002: addi 6 0 2
  0x00536863, -- 1003: bltu 6 5 +16
  0x04000393, -- 1004: addi 7 0 64
  0x0943ee63, -- 1005: bltu x7,x20,single_limb_check
  0x0080006f, -- 1006: jal 0 +8
  0x0f40006f, -- 1007: jal 0 244
  0x00000413, -- 1008: addi 8 0 0
  0x000a0c63, -- 1009: beq 20 0 +24
  0x0108b403, -- 1010: ld 8 17 16
  0x007a1863, -- 1011: bne 20 7 +16
  0x0188b483, -- 1012: ld 9 17 24
  0x02049493, -- 1013: slli 9 9 32
  0x00848433, -- 1014: add 8 9 8
  0x01093483, -- 1015: ld 9 18 16
  0x00629863, -- 1016: bne 5 6 +16
  0x01893583, -- 1017: ld 11 18 24
  0x02059593, -- 1018: slli 11 11 32
  0x009584b3, -- 1019: add 9 11 9
  0x029455b3, -- 1020: divu 11 8 9
  0x02947633, -- 1021: remu 12 8 9
  0xfff00793, -- 1022: addi 15 0 -1
  0x0207d793, -- 1023: srli 15 15 32
  0x00f5f2b3, -- 1024: and 5 11 15
  0x0205d313, -- 1025: srli 6 11 32
  0x00583823, -- 1026: sd 16 5 16
  0x00683c23, -- 1027: sd 16 6 24
  0x00b032b3, -- 1028: sltu 5 0 11
  0x00603333, -- 1029: sltu 6 0 6
  0x006282b3, -- 1030: add 5 5 6
  0x00583423, -- 1031: sd 16 5 8
  0x00083023, -- 1032: sd 16 0 0
  0x00f672b3, -- 1033: and 5 12 15
  0x02065313, -- 1034: srli 6 12 32
  0x00553823, -- 1035: sd 10 5 16
  0x00653c23, -- 1036: sd 10 6 24
  0x00c032b3, -- 1037: sltu 5 0 12
  0x00603333, -- 1038: sltu 6 0 6
  0x006282b3, -- 1039: add 5 5 6
  0x00553423, -- 1040: sd 10 5 8
  0x00053023, -- 1041: sd 10 0 0
  0x00000a13, -- 1042: addi 20 0 0
  0xd45ff06f, -- 1043: jal 0 -700
  -- long division by one base-2^32 limb:
  0x00100313, -- 1044 ('ADDI', 6, 0, 1)
  0x04629e63, -- 1045: bne 5 6 92
  0x01093603, -- 1046 ('LD', 12, 18, 16)
  0x00000313, -- 1047 ('ADDI', 6, 0, 0)
  0xfe0a0a13, -- 1048 ('ADDI', 20, 20, -32)
  0x002a5293, -- 1049 ('SRLI', 5, 20, 2)
  0x005883b3, -- 1050 ('ADD', 7, 17, 5)
  0x0103b403, -- 1051 ('LD', 8, 7, 16)
  0x02031313, -- 1052 ('SLLI', 6, 6, 32)
  0x00640433, -- 1053 ('ADD', 8, 8, 6)
  0x02c454b3, -- 1054 ('DIVU', 9, 8, 12)
  0x02c47333, -- 1055 ('REMU', 6, 8, 12)
  0x005803b3, -- 1056 ('ADD', 7, 16, 5)
  0x0093b823, -- 1057 ('SD', 7, 9, 16)
  0xfc0a1ce3, -- 1058 ('BNE', 20, 0, 'oneLimbDigit')
  0x0088b283, -- 1059 ('LD', 5, 17, 8)
  0x00583423, -- 1060 ('SD', 16, 5, 8)
  0x00653823, -- 1061 ('SD', 10, 6, 16)
  0x006032b3, -- 1062 ('SLTU', 5, 0, 6)
  0x00553423, -- 1063 ('SD', 10, 5, 8)
  0x00053023, -- 1064 ('SD', 10, 0, 0)
  0x00080513, -- 1065 ('ADDI', 10, 16, 0)
  0xff8ff0ef, -- 1066 ('JAL', 1, 'normalize')
  0xce5ff06f, -- 1067 ('JAL', 0, 'exit')
  0x005a5313, -- 1068: ('SRLI', 6, 20, 5)
  0x1c536063, -- 1069: ('BLTU', 6, 5, 'restoring')
  0x00128393, -- 1070: ('ADDI', 7, 5, 1)
  0x1a63ec63, -- 1071: ('BLTU', 7, 6, 'restoring')
  0x00028b93, -- 1072: ('ADDI', 23, 5, 0)
  0xffe28393, -- 1073: ('ADDI', 7, 5, -2)
  0x00339393, -- 1074: ('SLLI', 7, 7, 3)
  0x00790433, -- 1075: ('ADD', 8, 18, 7)
  0x01043d83, -- 1076: ('LD', 27, 8, 16)
  0x01843603, -- 1077: ('LD', 12, 8, 24)
  0x00000593, -- 1078: ('ADDI', 11, 0, 0)
  0x00100693, -- 1079: ('ADDI', 13, 0, 1)
  0x01069493, -- 1080: ('SLLI', 9, 13, 16)
  0x00967663, -- 1081: ('BGEU', 12, 9, 'shift=16')
  0x01061613, -- 1082: ('SLLI', 12, 12, 16)
  0x01058593, -- 1083: ('ADDI', 11, 11, 16)
  0x01869493, -- 1084: ('SLLI', 9, 13, 24)
  0x00967663, -- 1085: ('BGEU', 12, 9, 'shift=8')
  0x00861613, -- 1086: ('SLLI', 12, 12, 8)
  0x00858593, -- 1087: ('ADDI', 11, 11, 8)
  0x01c69493, -- 1088: ('SLLI', 9, 13, 28)
  0x00967663, -- 1089: ('BGEU', 12, 9, 'shift=4')
  0x00461613, -- 1090: ('SLLI', 12, 12, 4)
  0x00458593, -- 1091: ('ADDI', 11, 11, 4)
  0x01e69493, -- 1092: ('SLLI', 9, 13, 30)
  0x00967663, -- 1093: ('BGEU', 12, 9, 'shift=2')
  0x00261613, -- 1094: ('SLLI', 12, 12, 2)
  0x00258593, -- 1095: ('ADDI', 11, 11, 2)
  0x01f69493, -- 1096: ('SLLI', 9, 13, 31)
  0x00967663, -- 1097: ('BGEU', 12, 9, 'shift=1')
  0x00161613, -- 1098: ('SLLI', 12, 12, 1)
  0x00158593, -- 1099: ('ADDI', 11, 11, 1)
  0x02000493, -- 1100: ('ADDI', 9, 0, 32)
  0x40b484b3, -- 1101: ('SUB', 9, 9, 11)
  0x009dddb3, -- 1102: ('SRL', 27, 27, 9)
  0x01b60633, -- 1103: ('ADD', 12, 12, 27)
  0x00788433, -- 1104: ('ADD', 8, 17, 7)
  0x01043683, -- 1105: ('LD', 13, 8, 16)
  0x01843703, -- 1106: ('LD', 14, 8, 24)
  0x00000b13, -- 1107: ('ADDI', 22, 0, 0)
  0x01730863, -- 1108: ('BEQ', 6, 23, 'pack')
  0x02043b03, -- 1109: ('LD', 22, 8, 32)
  0x009b57b3, -- 1110: ('SRL', 15, 22, 9)
  0x10079c63, -- 1111: ('BNE', 15, 0, 'restoring')
  0x020b1793, -- 1112: ('SLLI', 15, 22, 32)
  0x00e787b3, -- 1113: ('ADD', 15, 15, 14)
  0x00b797b3, -- 1114: ('SLL', 15, 15, 11)
  0x0096d6b3, -- 1115: ('SRL', 13, 13, 9)
  0x00d787b3, -- 1116: ('ADD', 15, 15, 13)
  0x02c7dab3, -- 1117: ('DIVU', 21, 15, 12)
  0x00100693, -- 1118: ('ADDI', 13, 0, 1)
  0x01f69693, -- 1119: ('SLLI', 13, 13, 31)
  0x0edafa63, -- 1120: ('BGEU', 21, 13, 'restoring')
  0xfff00c13, -- 1121: ('ADDI', 24, 0, -1)
  0x020c5c13, -- 1122: ('SRLI', 24, 24, 32)
  0x00088e13, -- 1123: ('ADDI', 28, 17, 0)
  0x00090e93, -- 1124: ('ADDI', 29, 18, 0)
  0x00050f13, -- 1125: ('ADDI', 30, 10, 0)
  0x000b8f93, -- 1126: ('ADDI', 31, 23, 0)
  0x00000c93, -- 1127: ('ADDI', 25, 0, 0)
  0x00000d13, -- 1128: ('ADDI', 26, 0, 0)
  0x010e3383, -- 1129: ('LD', 7, 28, 16)
  0x010eb403, -- 1130: ('LD', 8, 29, 16)
  0x035404b3, -- 1131: ('MUL', 9, 8, 21)
  0x019484b3, -- 1132: ('ADD', 9, 9, 25)
  0x0204dc93, -- 1133: ('SRLI', 25, 9, 32)
  0x0184f4b3, -- 1134: ('AND', 9, 9, 24)
  0x01a484b3, -- 1135: ('ADD', 9, 9, 26)
  0x0093bd33, -- 1136: ('SLTU', 26, 7, 9)
  0x409383b3, -- 1137: ('SUB', 7, 7, 9)
  0x0183f3b3, -- 1138: ('AND', 7, 7, 24)
  0x007f3823, -- 1139: ('SD', 30, 7, 16)
  0x008e0e13, -- 1140: ('ADDI', 28, 28, 8)
  0x008e8e93, -- 1141: ('ADDI', 29, 29, 8)
  0x008f0f13, -- 1142: ('ADDI', 30, 30, 8)
  0xffff8f93, -- 1143: ('ADDI', 31, 31, -1)
  0xfc0f92e3, -- 1144: ('BNE', 31, 0, 'subtract_dig')
  0x01ac84b3, -- 1145: ('ADD', 9, 25, 26)
  0x009b3d33, -- 1146: ('SLTU', 26, 22, 9)
  0x409b03b3, -- 1147: ('SUB', 7, 22, 9)
  0x0183f3b3, -- 1148: ('AND', 7, 7, 24)
  0x007f3823, -- 1149: ('SD', 30, 7, 16)
  0x040d0a63, -- 1150: ('BEQ', 26, 0, 'store')
  0xfffa8a93, -- 1151: ('ADDI', 21, 21, -1)
  0x00090e93, -- 1152: ('ADDI', 29, 18, 0)
  0x00050f13, -- 1153: ('ADDI', 30, 10, 0)
  0x000b8f93, -- 1154: ('ADDI', 31, 23, 0)
  0x00000c93, -- 1155: ('ADDI', 25, 0, 0)
  0x010f3383, -- 1156: ('LD', 7, 30, 16)
  0x010eb403, -- 1157: ('LD', 8, 29, 16)
  0x008383b3, -- 1158: ('ADD', 7, 7, 8)
  0x019383b3, -- 1159: ('ADD', 7, 7, 25)
  0x0203dc93, -- 1160: ('SRLI', 25, 7, 32)
  0x0183f3b3, -- 1161: ('AND', 7, 7, 24)
  0x007f3823, -- 1162: ('SD', 30, 7, 16)
  0x008e8e93, -- 1163: ('ADDI', 29, 29, 8)
  0x008f0f13, -- 1164: ('ADDI', 30, 30, 8)
  0xffff8f93, -- 1165: ('ADDI', 31, 31, -1)
  0xfc0f9ce3, -- 1166: ('BNE', 31, 0, 'restore_dig')
  0x010f3383, -- 1167: ('LD', 7, 30, 16)
  0x019383b3, -- 1168: ('ADD', 7, 7, 25)
  0x0183f3b3, -- 1169: ('AND', 7, 7, 24)
  0x007f3823, -- 1170: ('SD', 30, 7, 16)
  0x00083023, -- 1171: ('SD', 16, 0, 0)
  0x015032b3, -- 1172: ('SLTU', 5, 0, 21)
  0x00583423, -- 1173: ('SD', 16, 5, 8)
  0x01583823, -- 1174: ('SD', 16, 21, 16)
  0x00053023, -- 1175: ('SD', 10, 0, 0)
  0x001b8293, -- 1176: ('ADDI', 5, 23, 1)
  0x00553423, -- 1177: ('SD', 10, 5, 8)
  0xe38ff0ef, -- 1178: ('JAL', 1, 'normalize')
  0x00000a13, -- 1179: ('ADDI', 20, 0, 0)
  0xb21ff06f, -- 1180: ('JAL', 0, 'exit')
  0x0040006f, -- 1181: jal 0 4
  0x005a5313, -- 1182: ('SRLI', 6, 20, 5)
  0xc05366e3, -- 1183: ('BLTU', 6, 5, 'seed')
  0x00028b93, -- 1184: ('ADDI', 23, 5, 0)
  0xfff00c13, -- 1185: ('ADDI', 24, 0, -1)
  0x020c5c13, -- 1186: ('SRLI', 24, 24, 32)
  0xffe28393, -- 1187: ('ADDI', 7, 5, -2)
  0x00339393, -- 1188: ('SLLI', 7, 7, 3)
  0x00790433, -- 1189: ('ADD', 8, 18, 7)
  0x01043703, -- 1190: ('LD', 14, 8, 16)
  0x01843603, -- 1191: ('LD', 12, 8, 24)
  0x00000593, -- 1192: ('ADDI', 11, 0, 0)
  0x00100693, -- 1193: ('ADDI', 13, 0, 1)
  0x01069493, -- 1194: ('SLLI', 9, 13, 16)
  0x00967663, -- 1195: ('BGEU', 12, 9, 'radix_shift=16')
  0x01061613, -- 1196: ('SLLI', 12, 12, 16)
  0x01058593, -- 1197: ('ADDI', 11, 11, 16)
  0x01869493, -- 1198: ('SLLI', 9, 13, 24)
  0x00967663, -- 1199: ('BGEU', 12, 9, 'radix_shift=8')
  0x00861613, -- 1200: ('SLLI', 12, 12, 8)
  0x00858593, -- 1201: ('ADDI', 11, 11, 8)
  0x01c69493, -- 1202: ('SLLI', 9, 13, 28)
  0x00967663, -- 1203: ('BGEU', 12, 9, 'radix_shift=4')
  0x00461613, -- 1204: ('SLLI', 12, 12, 4)
  0x00458593, -- 1205: ('ADDI', 11, 11, 4)
  0x01e69493, -- 1206: ('SLLI', 9, 13, 30)
  0x00967663, -- 1207: ('BGEU', 12, 9, 'radix_shift=2')
  0x00261613, -- 1208: ('SLLI', 12, 12, 2)
  0x00258593, -- 1209: ('ADDI', 11, 11, 2)
  0x01f69493, -- 1210: ('SLLI', 9, 13, 31)
  0x00967663, -- 1211: ('BGEU', 12, 9, 'radix_shift=1')
  0x00161613, -- 1212: ('SLLI', 12, 12, 1)
  0x00158593, -- 1213: ('ADDI', 11, 11, 1)
  0x02000693, -- 1214: ('ADDI', 13, 0, 32)
  0x40b686b3, -- 1215: ('SUB', 13, 13, 11)
  0x00d75733, -- 1216: ('SRL', 14, 14, 13)
  0x00e60633, -- 1217: ('ADD', 12, 12, 14)
  0x00088713, -- 1218: ('ADDI', 14, 17, 0)
  0x00050793, -- 1219: ('ADDI', 15, 10, 0)
  0x00030b13, -- 1220: ('ADDI', 22, 6, 0)
  0x01073383, -- 1221: ('LD', 7, 14, 16)
  0x0077b823, -- 1222: ('SD', 15, 7, 16)
  0x00870713, -- 1223: ('ADDI', 14, 14, 8)
  0x00878793, -- 1224: ('ADDI', 15, 15, 8)
  0xfffb0b13, -- 1225: ('ADDI', 22, 22, -1)
  0xfe0b16e3, -- 1226: ('BNE', 22, 0, 'radix_copy')
  0x0007b823, -- 1227: ('SD', 15, 0, 16)
  0x41730333, -- 1228: ('SUB', 6, 6, 23)
  0x00331393, -- 1229: ('SLLI', 7, 6, 3)
  0x00750db3, -- 1230: ('ADD', 27, 10, 7)
  0x00130313, -- 1231: ('ADDI', 6, 6, 1)
  0x00683423, -- 1232: ('SD', 16, 6, 8)
  0x00083023, -- 1233: ('SD', 16, 0, 0)
  0x01753423, -- 1234: ('SD', 10, 23, 8)
  0x00053023, -- 1235: ('SD', 10, 0, 0)
  0xffeb8393, -- 1236: ('ADDI', 7, 23, -2)
  0x00339393, -- 1237: ('SLLI', 7, 7, 3)
  0x007d8433, -- 1238: ('ADD', 8, 27, 7)
  0x02043b03, -- 1239: ('LD', 22, 8, 32)
  0x00db57b3, -- 1240: ('SRL', 15, 22, 13)
  0x02079463, -- 1241: ('BNE', 15, 0, 'radix_saturate')
  0x01843703, -- 1242: ('LD', 14, 8, 24)
  0x01043783, -- 1243: ('LD', 15, 8, 16)
  0x020b1393, -- 1244: ('SLLI', 7, 22, 32)
  0x00e383b3, -- 1245: ('ADD', 7, 7, 14)
  0x00b393b3, -- 1246: ('SLL', 7, 7, 11)
  0x00d7d7b3, -- 1247: ('SRL', 15, 15, 13)
  0x00f387b3, -- 1248: ('ADD', 15, 7, 15)
  0x02c7dab3, -- 1249: ('DIVU', 21, 15, 12)
  0x015c7463, -- 1250: ('BGEU', 24, 21, 'radix_guess')
  0x000c0a93, -- 1251: ('ADDI', 21, 24, 0)
  0x0c0a8663, -- 1252: ('BEQ', 21, 0, 'radix_write')
  0x000d8e13, -- 1253: ('ADDI', 28, 27, 0)
  0x00090e93, -- 1254: ('ADDI', 29, 18, 0)
  0x000d8f13, -- 1255: ('ADDI', 30, 27, 0)
  0x000b8f93, -- 1256: ('ADDI', 31, 23, 0)
  0x00000c93, -- 1257: ('ADDI', 25, 0, 0)
  0x00000d13, -- 1258: ('ADDI', 26, 0, 0)
  0x010e3383, -- 1259: ('LD', 7, 28, 16)
  0x010eb403, -- 1260: ('LD', 8, 29, 16)
  0x035404b3, -- 1261: ('MUL', 9, 8, 21)
  0x019484b3, -- 1262: ('ADD', 9, 9, 25)
  0x0204dc93, -- 1263: ('SRLI', 25, 9, 32)
  0x0184f4b3, -- 1264: ('AND', 9, 9, 24)
  0x01a484b3, -- 1265: ('ADD', 9, 9, 26)
  0x0093bd33, -- 1266: ('SLTU', 26, 7, 9)
  0x409383b3, -- 1267: ('SUB', 7, 7, 9)
  0x0183f3b3, -- 1268: ('AND', 7, 7, 24)
  0x007f3823, -- 1269: ('SD', 30, 7, 16)
  0x008e0e13, -- 1270: ('ADDI', 28, 28, 8)
  0x008e8e93, -- 1271: ('ADDI', 29, 29, 8)
  0x008f0f13, -- 1272: ('ADDI', 30, 30, 8)
  0xffff8f93, -- 1273: ('ADDI', 31, 31, -1)
  0xfc0f92e3, -- 1274: ('BNE', 31, 0, 'radix_subtract')
  0x01ac84b3, -- 1275: ('ADD', 9, 25, 26)
  0x009b3d33, -- 1276: ('SLTU', 26, 22, 9)
  0x409b03b3, -- 1277: ('SUB', 7, 22, 9)
  0x0183f3b3, -- 1278: ('AND', 7, 7, 24)
  0x007f3823, -- 1279: ('SD', 30, 7, 16)
  0x040d0e63, -- 1280: ('BEQ', 26, 0, 'radix_write')
  0xfffa8a93, -- 1281: ('ADDI', 21, 21, -1)
  0x00090e93, -- 1282: ('ADDI', 29, 18, 0)
  0x000d8f13, -- 1283: ('ADDI', 30, 27, 0)
  0x000b8f93, -- 1284: ('ADDI', 31, 23, 0)
  0x00000c93, -- 1285: ('ADDI', 25, 0, 0)
  0x010f3383, -- 1286: ('LD', 7, 30, 16)
  0x010eb403, -- 1287: ('LD', 8, 29, 16)
  0x008383b3, -- 1288: ('ADD', 7, 7, 8)
  0x019383b3, -- 1289: ('ADD', 7, 7, 25)
  0x0203dc93, -- 1290: ('SRLI', 25, 7, 32)
  0x0183f3b3, -- 1291: ('AND', 7, 7, 24)
  0x007f3823, -- 1292: ('SD', 30, 7, 16)
  0x008e8e93, -- 1293: ('ADDI', 29, 29, 8)
  0x008f0f13, -- 1294: ('ADDI', 30, 30, 8)
  0xffff8f93, -- 1295: ('ADDI', 31, 31, -1)
  0xfc0f9ce3, -- 1296: ('BNE', 31, 0, 'radix_add')
  0x010f3383, -- 1297: ('LD', 7, 30, 16)
  0x019383b3, -- 1298: ('ADD', 7, 7, 25)
  0x0203d413, -- 1299: ('SRLI', 8, 7, 32)
  0x0183f3b3, -- 1300: ('AND', 7, 7, 24)
  0x007f3823, -- 1301: ('SD', 30, 7, 16)
  0xfa0406e3, -- 1302: ('BEQ', 8, 0, 'radix_addback')
  0x40ad8e33, -- 1303: ('SUB', 28, 27, 10)
  0x01c80e33, -- 1304: ('ADD', 28, 16, 28)
  0x015e3823, -- 1305: ('SD', 28, 21, 16)
  0xff8d8d93, -- 1306: ('ADDI', 27, 27, -8)
  0xfff30313, -- 1307: ('ADDI', 6, 6, -1)
  0xee0310e3, -- 1308: ('BNE', 6, 0, 'radix_digit')
  0xc2cff0ef, -- 1309: ('JAL', 1, 'normalize')
  0x00050d93, -- 1310: ('ADDI', 27, 10, 0)
  0x00080513, -- 1311: ('ADDI', 10, 16, 0)
  0xc20ff0ef, -- 1312: ('JAL', 1, 'normalize')
  0x000d8513, -- 1313: ('ADDI', 10, 27, 0)
  0x00000a13, -- 1314: ('ADDI', 20, 0, 0)
  0x905ff06f, -- 1315: ('JAL', 0, 'exit')
  -- lovasz_numerator:
  0x00399293, -- slli x5,x19,3
  0x2e3f45b7, -- lui x11,189428
  0x34a58593, -- addi x11,x11,842
  0x02059593, -- slli x11,x11,32
  0x4f546337, -- lui x6,324934
  0x90030313, -- addi x6,x6,-1792
  0x006585b3, -- add x11,x11,x6
  0x0055d5b3, -- srl x11,x11,x5
  0x0ff5f593, -- andi x11,x11,255
  0x00201537, -- lui x10,513
  0xba0ff0ef, -- jal x1,set_word
  0x00203537, -- lui x10,515
  0x002005b7, -- lui x11,512
  0x00201637, -- lui x12,513
  0x868ff06f, -- jal x0,lovasz_numerator_return
  -- reduce_basis_fast:
  0x003a1293, -- .SLLI .x5 .x20 3
  0x015282b3, -- .ADD .x5 .x5 .x21
  0x00c29293, -- .SLLI .x5 .x5 12
  0x001007b7, -- .LUI .x15 256
  0x00f282b3, -- .ADD .x5 .x5 .x15
  0x002103b7, -- .LUI .x7 528
  0x0083b403, -- .LD .x8 .x7 8
  0x0103b483, -- .LD .x9 .x7 16
  0x40800433, -- .SUB .x8 .x0 .x8
  0x0084f4b3, -- .AND .x9 .x9 .x8
  0x0003b403, -- .LD .x8 .x7 0
  0x40800433, -- .SUB .x8 .x0 .x8
  0x0084c4b3, -- .XOR .x9 .x9 .x8
  0x408484b3, -- .SUB .x9 .x9 .x8
  0x0082b403, -- .LD .x8 .x5 8
  0x0102b303, -- .LD .x6 .x5 16
  0x40800433, -- .SUB .x8 .x0 .x8
  0x00837333, -- .AND .x6 .x6 .x8
  0x0002b403, -- .LD .x8 .x5 0
  0x40800433, -- .SUB .x8 .x0 .x8
  0x00834333, -- .XOR .x6 .x6 .x8
  0x40830333, -- .SUB .x6 .x6 .x8
  0x026484b3, -- .MUL .x9 .x9 .x6
  0x00399513, -- .SLLI .x10 .x19 3
  0x01550533, -- .ADD .x10 .x10 .x21
  0x00c51513, -- .SLLI .x10 .x10 12
  0x00f50533, -- .ADD .x10 .x10 .x15
  0x00853583, -- .LD .x11 .x10 8
  0x01053603, -- .LD .x12 .x10 16
  0x01853683, -- .LD .x13 .x10 24
  0x00b03733, -- .SLTU .x14 .x0 .x11
  0x40e00733, -- .SUB .x14 .x0 .x14
  0x00e67633, -- .AND .x12 .x12 .x14
  0x0025b713, -- .SLTIU .x14 .x11 2
  0xfff70713, -- .ADDI .x14 .x14 (BitVec.ofInt 12 (-1))
  0x00e6f6b3, -- .AND .x13 .x13 .x14
  0x02069693, -- .SLLI .x13 .x13 32
  0x00d60633, -- .ADD .x12 .x12 .x13
  0x00053583, -- .LD .x11 .x10 0
  0x40b005b3, -- .SUB .x11 .x0 .x11
  0x00b64633, -- .XOR .x12 .x12 .x11
  0x40b60633, -- .SUB .x12 .x12 .x11
  0x409605b3, -- .SUB .x11 .x12 .x9
  0x000010b7, -- .LUI .x1 1
  0x3b808093, -- .ADDI .x1 .x1 952
  0xad8ff06f, -- .JAL .x0 (BitVec.ofInt 21 (-3368))
  0x0085b683, -- .LD .x13 .x11 8
  0x1c068c63, -- .BEQ .x13 .x0 472
  0x0005b283, -- .LD .x5 .x11 0
  0x00553023, -- .SD .x10 .x5 0
  0xfff00193, -- .ADDI .x3 .x0 (BitVec.ofInt 12 (-1))
  0x0201d193, -- .SRLI .x3 .x3 32
  0x00863703, -- .LD .x14 .x12 8
  0x40e687b3, -- .SUB .x15 .x13 .x14
  0x00178793, -- .ADDI .x15 .x15 1
  0x01060313, -- .ADDI .x6 .x12 16
  0x00033383, -- .LD .x7 .x6 0
  0x00039663, -- .BNE .x7 .x0 12
  0x00830313, -- .ADDI .x6 .x6 8
  0xff5ff06f, -- .JAL .x0 (BitVec.ofInt 21 (-12))
  0x00000213, -- .ADDI .x4 .x0 0
  0x03039493, -- .SLLI .x9 .x7 48
  0x0014b493, -- .SLTIU .x9 .x9 1
  0x00449493, -- .SLLI .x9 .x9 4
  0x0093d3b3, -- .SRL .x7 .x7 .x9
  0x00920233, -- .ADD .x4 .x4 .x9
  0x03839493, -- .SLLI .x9 .x7 56
  0x0014b493, -- .SLTIU .x9 .x9 1
  0x00349493, -- .SLLI .x9 .x9 3
  0x0093d3b3, -- .SRL .x7 .x7 .x9
  0x00920233, -- .ADD .x4 .x4 .x9
  0x03c39493, -- .SLLI .x9 .x7 60
  0x0014b493, -- .SLTIU .x9 .x9 1
  0x00249493, -- .SLLI .x9 .x9 2
  0x0093d3b3, -- .SRL .x7 .x7 .x9
  0x00920233, -- .ADD .x4 .x4 .x9
  0x03e39493, -- .SLLI .x9 .x7 62
  0x0014b493, -- .SLTIU .x9 .x9 1
  0x00149493, -- .SLLI .x9 .x9 1
  0x0093d3b3, -- .SRL .x7 .x7 .x9
  0x00920233, -- .ADD .x4 .x4 .x9
  0x03f39493, -- .SLLI .x9 .x7 63
  0x0014b493, -- .SLTIU .x9 .x9 1
  0x0093d3b3, -- .SRL .x7 .x7 .x9
  0x00920233, -- .ADD .x4 .x4 .x9
  0x40c30433, -- .SUB .x8 .x6 .x12
  0x00371713, -- .SLLI .x14 .x14 3
  0x00c70733, -- .ADD .x14 .x14 .x12
  0x01070713, -- .ADDI .x14 .x14 16
  0x00369693, -- .SLLI .x13 .x13 3
  0x00b686b3, -- .ADD .x13 .x13 .x11
  0x01068693, -- .ADDI .x13 .x13 16
  0x5b50106f, -- jal 0 3324
  0x00860633, -- .ADD .x12 .x12 .x8
  0x00858333, -- .ADD .x6 .x11 .x8
  0x00068393, -- .ADDI .x7 .x13 0
  0x00850493, -- addi 9 10 8
  0x00848493, -- addi 9 9 8
  0x00f485b3, -- .ADD .x11 .x9 .x15
  0x649002ef, -- .JAL .x5 3656
  0x6440006f, -- jal x0,hcol_1832
  0x00070393, -- .ADDI .x7 .x14 0
  0x002194b7, -- .LUI .x9 537
  0x01048493, -- .ADDI .x9 .x9 16
  0x000016b7, -- .LUI .x13 1
  0x00d585b3, -- .ADD .x11 .x11 .x13
  0x0f8002ef, -- .JAL .x5 248
  0x002194b7, -- .LUI .x9 537
  0x0104b303, -- .LD .x6 .x9 16
  0x00030393, -- .ADDI .x7 .x6 0
  0x02730433, -- .MUL .x8 .x6 .x7
  0x40800433, -- .SUB .x8 .x0 .x8
  0x00240413, -- .ADDI .x8 .x8 2
  0x028383b3, -- .MUL .x7 .x7 .x8
  0x02730433, -- .MUL .x8 .x6 .x7
  0x40800433, -- .SUB .x8 .x0 .x8
  0x00240413, -- .ADDI .x8 .x8 2
  0x028383b3, -- .MUL .x7 .x7 .x8
  0x02730433, -- .MUL .x8 .x6 .x7
  0x40800433, -- .SUB .x8 .x0 .x8
  0x00240413, -- .ADDI .x8 .x8 2
  0x028383b3, -- .MUL .x7 .x7 .x8
  0x02730433, -- .MUL .x8 .x6 .x7
  0x40800433, -- .SUB .x8 .x0 .x8
  0x00240413, -- .ADDI .x8 .x8 2
  0x028383b3, -- .MUL .x7 .x7 .x8
  0x6110006f, -- jal 0 cache_2357
  0x40d585b3, -- .SUB .x11 .x11 .x13
  0x00218637, -- .LUI .x12 536
  0x01060613, -- .ADDI .x12 .x12 16
  0x01050713, -- .ADDI .x14 .x10 16
  0x00063683, -- .LD .x13 .x12 0
  0x027682b3, -- .MUL .x5 .x13 .x7
  0x0032f2b3, -- .AND .x5 .x5 .x3
  0x00573023, -- .SD .x14 .x5 0
  0x00870713, -- .ADDI .x14 .x14 8
  0x00060313, -- .ADDI .x6 .x12 0
  0x00219437, -- .LUI .x8 537
  0x01040413, -- .ADDI .x8 .x8 16
  0x00000213, -- .ADDI .x4 .x0 0
  0x00043683, -- .LD .x13 .x8 0
  0x02d286b3, -- .MUL .x13 .x5 .x13
  0x004686b3, -- .ADD .x13 .x13 .x4
  0x0036f7b3, -- .AND .x15 .x13 .x3
  0x0206d213, -- .SRLI .x4 .x13 32
  0x00033683, -- .LD .x13 .x6 0
  0x00f6b4b3, -- .SLTU .x9 .x13 .x15
  0x00920233, -- .ADD .x4 .x4 .x9
  0x40f686b3, -- .SUB .x13 .x13 .x15
  0x0036f6b3, -- .AND .x13 .x13 .x3
  0x00d33023, -- .SD .x6 .x13 0
  0x00830313, -- .ADDI .x6 .x6 8
  0x00840413, -- .ADDI .x8 .x8 8
  0xfcb316e3, -- .BNE .x6 .x11 (BitVec.ofInt 13 (-52))
  0x00860613, -- .ADDI .x12 .x12 8
  0xfab610e3, -- .BNE .x12 .x11 (BitVec.ofInt 13 (-96))
  0xff873683, -- .LD .x13 .x14 (BitVec.ofInt 12 (-8))
  0x00069663, -- .BNE .x13 .x0 12
  0xff870713, -- .ADDI .x14 .x14 (BitVec.ofInt 12 (-8))
  0xff5ff06f, -- .JAL .x0 (BitVec.ofInt 21 (-12))
  0x40a706b3, -- .SUB .x13 .x14 .x10
  0xff068693, -- .ADDI .x13 .x13 (BitVec.ofInt 12 (-16))
  0x0036d693, -- .SRLI .x13 .x13 3
  0x00d53423, -- .SD .x10 .x13 8
  0x00008067, -- .JALR .x0 .x1 0
  0x00053023, -- .SD .x10 .x0 0
  0x00053423, -- .SD .x10 .x0 8
  0x00008067, -- .JALR .x0 .x1 0
  0x00033403, -- .LD .x8 .x6 0
  0x007336b3, -- .SLTU .x13 .x6 .x7
  0x40d006b3, -- .SUB .x13 .x0 .x13
  0x00d47433, -- .AND .x8 .x8 .x13
  0x00830793, -- .ADDI .x15 .x6 8
  0x00833683, -- .LD .x13 .x6 8
  0x0077b7b3, -- .SLTU .x15 .x15 .x7
  0x40f007b3, -- .SUB .x15 .x0 .x15
  0x00f6f6b3, -- .AND .x13 .x13 .x15
  0x02069693, -- .SLLI .x13 .x13 32
  0x00d40433, -- .ADD .x8 .x8 .x13
  0x00445433, -- .SRL .x8 .x8 .x4
  0x00347433, -- .AND .x8 .x8 .x3
  0x0084b023, -- .SD .x9 .x8 0
  0x00830313, -- .ADDI .x6 .x6 8
  0x00848493, -- .ADDI .x9 .x9 8
  0xfcb490e3, -- .BNE .x9 .x11 (BitVec.ofInt 13 (-64))
  0x00028067, -- .JALR .x0 .x5 0
  -- axpy_nu (fused coefficient update):
  0x00399513, -- slli 10 19 3
  0x01550533, -- add 10 10 21
  0x00c51513, -- slli 10 10 12
  0x001407b7, -- lui 15 320
  0x00f50533, -- add 10 10 15
  0x003a1593, -- slli 11 20 3
  0x015585b3, -- add 11 11 21
  0x00c59593, -- slli 11 11 12
  0x00f585b3, -- add 11 11 15
  0x000010b7, -- lui 1 1
  0x42408093, -- addi 1 1 1060
  0x02c0006f, -- jal 0 axpy_q
  -- axpy_pivot:
  0x00399513, -- slli 10 19 3
  0x01450533, -- add 10 10 20
  0x00c51513, -- slli 10 10 12
  0x001407b7, -- lui 15 320
  0x00f50533, -- add 10 10 15
  0x00cc1593, -- slli 11 24 12
  0x001c07b7, -- lui 15 448
  0x00f585b3, -- add 11 11 15
  0x000010b7, -- lui 1 1
  0x48008093, -- addi 1 1 1152
  -- axpy_q:
  0x002102b7, -- lui 5 528
  0x0002b303, -- ld 6 5 0
  0x0082b383, -- ld 7 5 8
  0x0102b483, -- ld 9 5 16
  0x407003b3, -- sub 7 0 7
  0x0074f4b3, -- and 9 9 7
  0x40600333, -- sub 6 0 6
  0x0064c4b3, -- xor 9 9 6
  0x406484b3, -- sub 9 9 6
  -- axpy:
  0x00053283, -- ld 5 10 0
  0x0005b303, -- ld 6 11 0
  0x0062c3b3, -- xor 7 5 6
  0xfff38393, -- addi 7 7 -1
  0x0074c4b3, -- xor 9 9 7
  0x407484b3, -- sub 9 9 7
  0x00853603, -- ld 12 10 8
  0x0085b683, -- ld 13 11 8
  0x7c00006f, -- jal x0,ax2s_2052
  0x00c6b7b3, -- sltu 15 13 12
  0x40f007b3, -- sub 15 0 15
  0x00f77733, -- and 14 14 15
  0x00d70733, -- add 14 14 13
  0x00173793, -- sltiu 15 14 1
  0x00f70733, -- add 14 14 15
  0x00361613, -- slli 12 12 3
  0x00a60633, -- add 12 12 10
  0x01060613, -- addi 12 12 16
  0x00369693, -- slli 13 13 3
  0x00b686b3, -- add 13 13 11
  0x01068693, -- addi 13 13 16
  0x00371713, -- slli 14 14 3
  0x00a70733, -- add 14 14 10
  0x01070713, -- addi 14 14 16
  0x01050313, -- addi 6 10 16
  0x01058393, -- addi 7 11 16
  0x00000213, -- addi 4 0 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  -- ax_p1:
  0x00033403, -- ld 8 6 0
  0x00c337b3, -- sltu 15 6 12
  0x40f007b3, -- sub 15 0 15
  0x00f47433, -- and 8 8 15
  0x0003b583, -- ld 11 7 0
  0x00d3b7b3, -- sltu 15 7 13
  0x40f007b3, -- sub 15 0 15
  0x00f5f5b3, -- and 11 11 15
  0x02b485b3, -- mul 11 9 11
  0x00b40433, -- add 8 8 11
  0x00440433, -- add 8 8 4
  0x003475b3, -- and 11 8 3
  0x00b33023, -- sd 6 11 0
  0x42045213, -- srai 4 8 32
  0x00830313, -- addi 6 6 8
  0x00838393, -- addi 7 7 8
  0xfce310e3, -- bne 6 14 ax_p1
  0x43f25793, -- srai 15 4 63
  0x00f24233, -- xor 4 4 15
  0x40f20233, -- sub 4 4 15
  0x01050313, -- addi 6 10 16
  0x00000413, -- addi 8 0 0
  -- ax_p2:
  0x00033583, -- ld 11 6 0
  0x00f5c5b3, -- xor 11 11 15
  0x40f585b3, -- sub 11 11 15
  0x008585b3, -- add 11 11 8
  0x0035f6b3, -- and 13 11 3
  0x00d33023, -- sd 6 13 0
  0x4205d413, -- srai 8 11 32
  0x00830313, -- addi 6 6 8
  0xfee310e3, -- bne 6 14 ax_p2
  0x00820233, -- add 4 4 8
  0x00473023, -- sd 14 4 0
  0x00870713, -- addi 14 14 8
  0x01050613, -- addi 12 10 16
  -- ax_trim:
  0x00c70a63, -- beq 14 12 ax_len
  0xff873683, -- ld 13 14 -8
  0x00069663, -- bne 13 0 ax_len
  0xff870713, -- addi 14 14 -8
  0xff1ff06f, -- jal 0 ax_trim
  -- ax_len:
  0x40c706b3, -- sub 13 14 12
  0x0036d693, -- srli 13 13 3
  0x00d53423, -- sd 10 13 8
  0x03f7d793, -- srli 15 15 63
  0x00f2c2b3, -- xor 5 5 15
  0x00d036b3, -- sltu 13 0 13
  0x00d2f2b3, -- and 5 5 13
  0x00553023, -- sd 10 5 0
  0x00008067, -- jalr 0 1 0
  -- mul64 (64-bit word schoolbook multiplication):
  0x4a90006f, -- jal x0,mf_2436
  0x00863703, -- ld 14 12 8
  0x14068263, -- beq 13 0 mz
  0x14070063, -- beq 14 0 mz
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c2b3, -- xor 5 5 6
  0x00553023, -- sd 10 5 0
  0x00371413, -- slli 8 14 3
  0x00c40433, -- add 8 8 12
  0x01040413, -- addi 8 8 16
  0x01060313, -- addi 6 12 16
  0x01850393, -- addi 7 10 24
  -- pb:
  0x00033783, -- ld 15 6 0
  0x00833483, -- ld 9 6 8
  0x01030313, -- addi 6 6 16
  0x006431b3, -- sltu 3 8 6
  0xfff18193, -- addi 3 3 -1
  0x0034f4b3, -- and 9 9 3
  0x02049493, -- slli 9 9 32
  0x0097e7b3, -- or 15 15 9
  0x00f3b023, -- sd 7 15 0
  0x01038393, -- addi 7 7 16
  0xfc836ce3, -- bltu 6 8 pb
  0x00038413, -- addi 8 7 0
  0x1390006f, -- jal x0,fr_2241
  -- cl:
  0x0003b023, -- sd 7 0 0
  0x01038393, -- addi 7 7 16
  0xfe83ece3, -- bltu 7 8 cl
  0x00e68733, -- add 14 13 14
  0x00e53423, -- sd 10 14 8
  0x00369613, -- slli 12 13 3
  0x00b60633, -- add 12 12 11
  0x01060613, -- addi 12 12 16
  0x01058593, -- addi 11 11 16
  0x01050393, -- addi 7 10 16
  -- row:
  0x0005b283, -- ld 5 11 0
  0x0085b783, -- ld 15 11 8
  0x01058593, -- addi 11 11 16
  0x00b631b3, -- sltu 3 12 11
  0xfff18193, -- addi 3 3 -1
  0x0037f7b3, -- and 15 15 3
  0x02079793, -- slli 15 15 32
  0x00f2e2b3, -- or 5 5 15
  0x01850313, -- addi 6 10 24
  0x00000493, -- addi 9 0 0
  0x00038693, -- addi 13 7 0
  -- inner:
  0x00033703, -- ld 14 6 0
  0x02e2b7b3, -- mulhu 15 5 14
  0x02e28733, -- mul 14 5 14
  0x0006b183, -- ld 3 13 0
  0x00370733, -- add 14 14 3
  0x00373233, -- sltu 4 14 3
  0x00970733, -- add 14 14 9
  0x009731b3, -- sltu 3 14 9
  0x004787b3, -- add 15 15 4
  0x003784b3, -- add 9 15 3
  0x00e6b023, -- sd 13 14 0
  0x01030313, -- addi 6 6 16
  0x01068693, -- addi 13 13 16
  0xfc8316e3, -- bne 6 8 inner
  0x0096b023, -- sd 13 9 0
  0x01038393, -- addi 7 7 16
  0xf8c5eae3, -- bltu 11 12 row
  0x01068413, -- addi 8 13 16
  0x01050313, -- addi 6 10 16
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  -- up:
  0x00033703, -- ld 14 6 0
  0x003777b3, -- and 15 14 3
  0x00f33023, -- sd 6 15 0
  0x02075713, -- srli 14 14 32
  0x00e33423, -- sd 6 14 8
  0x01030313, -- addi 6 6 16
  0xfe8314e3, -- bne 6 8 up
  0x00853683, -- ld 13 10 8
  0x00369713, -- slli 14 13 3
  0x00a70733, -- add 14 14 10
  0x00873783, -- ld 15 14 8
  0x0017b793, -- sltiu 15 15 1
  0x40f686b3, -- sub 13 13 15
  0x00d53423, -- sd 10 13 8
  0x00008067, -- jalr 0 1 0
  -- mz:
  0x00053023, -- sd 10 0 0
  0x00053423, -- sd 10 0 8
  0x00008067, -- jalr 0 1 0
  -- addsub64 (frame-free signed addition and subtraction):
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x00d34333, -- xor 6 6 13
  0x0085b383, -- ld 7 11 8
  0x00863403, -- ld 8 12 8
  0x0a629e63, -- bne 5 6 sub
  0x0883ee63, -- bltu 7 8 aswap
  -- ago:
  0x00553023, -- sd 10 5 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x00341493, -- slli 9 8 3
  0x00c484b3, -- add 9 9 12
  0x01048493, -- addi 9 9 16
  0x00339793, -- slli 15 7 3
  0x00b787b3, -- add 15 15 11
  0x01078793, -- addi 15 15 16
  0x01058593, -- addi 11 11 16
  0x01060613, -- addi 12 12 16
  0x01050713, -- addi 14 10 16
  0x00000213, -- addi 4 0 0
  0x02960863, -- beq 12 9 atail
  -- acom:
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x006282b3, -- add 5 5 6
  0x004282b3, -- add 5 5 4
  0x0202d213, -- srli 4 5 32
  0x0032f2b3, -- and 5 5 3
  0x00573023, -- sd 14 5 0
  0x00858593, -- addi 11 11 8
  0x00860613, -- addi 12 12 8
  0x00870713, -- addi 14 14 8
  0xfc961ce3, -- bne 12 9 acom
  -- atail:
  0x02f58263, -- beq 11 15 afin
  -- atl:
  0x0005b283, -- ld 5 11 0
  0x004282b3, -- add 5 5 4
  0x0202d213, -- srli 4 5 32
  0x0032f2b3, -- and 5 5 3
  0x00573023, -- sd 14 5 0
  0x00858593, -- addi 11 11 8
  0x00870713, -- addi 14 14 8
  0xfef592e3, -- bne 11 15 atl
  -- afin:
  0x00473023, -- sd 14 4 0
  0x004383b3, -- add 7 7 4
  0x00753423, -- sd 10 7 8
  0x00008067, -- jalr 0 1 0
  -- aswap:
  0x00058493, -- addi 9 11 0
  0x00060593, -- addi 11 12 0
  0x00048613, -- addi 12 9 0
  0x00038493, -- addi 9 7 0
  0x00040393, -- addi 7 8 0
  0x00048413, -- addi 8 9 0
  0xf51ff06f, -- jal 0 ago
  -- sub:
  0x0e83e263, -- bltu 7 8 sswap
  0x02746e63, -- bltu 8 7 sgo
  0x00339493, -- slli 9 7 3
  0x00b48733, -- add 14 9 11
  0x00c487b3, -- add 15 9 12
  -- scmp:
  0x0eb70863, -- beq 14 11 szero
  0x00873203, -- ld 4 14 8
  0x0087b483, -- ld 9 15 8
  0xff870713, -- addi 14 14 -8
  0xff878793, -- addi 15 15 -8
  0xfe9206e3, -- beq 4 9 scmp
  0x40b703b3, -- sub 7 14 11
  0x0033d393, -- srli 7 7 3
  0x00138393, -- addi 7 7 1
  0x00038413, -- addi 8 7 0
  0x0a926463, -- bltu 4 9 sswap
  -- sgo:
  0x00553023, -- sd 10 5 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x00341493, -- slli 9 8 3
  0x00c484b3, -- add 9 9 12
  0x01048493, -- addi 9 9 16
  0x00339793, -- slli 15 7 3
  0x00b787b3, -- add 15 15 11
  0x01078793, -- addi 15 15 16
  0x01058593, -- addi 11 11 16
  0x01060613, -- addi 12 12 16
  0x01050713, -- addi 14 10 16
  0x00000213, -- addi 4 0 0
  0x02960863, -- beq 12 9 stail
  -- scom:
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x406282b3, -- sub 5 5 6
  0x404282b3, -- sub 5 5 4
  0x03f2d213, -- srli 4 5 63
  0x0032f2b3, -- and 5 5 3
  0x00573023, -- sd 14 5 0
  0x00858593, -- addi 11 11 8
  0x00860613, -- addi 12 12 8
  0x00870713, -- addi 14 14 8
  0xfc961ce3, -- bne 12 9 scom
  -- stail:
  0x02f58263, -- beq 11 15 strim
  -- stl:
  0x0005b283, -- ld 5 11 0
  0x404282b3, -- sub 5 5 4
  0x03f2d213, -- srli 4 5 63
  0x0032f2b3, -- and 5 5 3
  0x00573023, -- sd 14 5 0
  0x00858593, -- addi 11 11 8
  0x00870713, -- addi 14 14 8
  0xfef592e3, -- bne 11 15 stl
  -- strim:
  0xff873283, -- ld 5 14 -8
  0xff870713, -- addi 14 14 -8
  0xfe028ce3, -- beq 5 0 t
  0x40a703b3, -- sub 7 14 10
  0x0033d393, -- srli 7 7 3
  -- sfin:
  0xfff38393, -- addi 7 7 -1
  0xefdff06f, -- jal 0 1755
  -- sswap:
  0x00058493, -- addi 9 11 0
  0x00060593, -- addi 11 12 0
  0x00048613, -- addi 12 9 0
  0x00038493, -- addi 9 7 0
  0x00040393, -- addi 7 8 0
  0x00048413, -- addi 8 9 0
  0x00030293, -- addi 5 6 0
  0xf41ff06f, -- jal 0 sgo
  -- szero:
  0x00053023, -- sd 10 0 0
  0x00053423, -- sd 10 0 8
  0x00008067, -- jalr 0 1 0
  -- hcol (exact division: short divisor extraction and column Hensel loop):
  0x00060313, -- addi 6 12 0
  0x00070393, -- addi 7 14 0
  0x40c706b3, -- sub 13 14 12
  0x00058713, -- addi 14 11 0
  0x002194b7, -- lui 9 537
  0x01048493, -- addi 9 9 16
  0x00d485b3, -- add 11 9 13
  0x7e4002ef, -- jal 5 ext_2344
  0x9b9ff06f, -- jal 0 ('abs', 1438)
  -- hs:
  0x00218337, -- lui 6 536
  0x00133023, -- sd 6 1 0
  0x00070093, -- addi 1 14 0
  0x00058613, -- addi 12 11 0
  0x002194b7, -- lui 9 537
  0x0104b583, -- ld 11 9 16
  0x01848493, -- addi 9 9 24
  0x01050713, -- addi 14 10 16
  0x5240106f, -- jal 0 +5412 (h64: 64-bit column hensel loop)
  0x00000793, -- addi 15 0 0
  -- hcol:
  0xff870293, -- addi 5 14 -8
  0x00219437, -- lui 8 537
  0x01840413, -- addi 8 8 24
  0x02940463, -- beq 8 9 hz
  0x0002b683, -- ld 13 5 0
  -- hin:
  0x00043303, -- ld 6 8 0
  0x026686b3, -- mul 13 13 6
  0x00d20233, -- add 4 4 13
  0x00d236b3, -- sltu 13 4 13
  0x00d787b3, -- add 15 15 13
  0xff828293, -- addi 5 5 -8
  0x00840413, -- addi 8 8 8
  0xfe9410e3, -- bne 8 9 hin
  0x00073683, -- ld 13 14 0
  -- hz:
  0x404686b3, -- sub 13 13 4
  0x027686b3, -- mul 13 13 7
  0x0036f6b3, -- and 13 13 3
  0x00d73023, -- sd 14 13 0
  0x02b686b3, -- mul 13 13 11
  0x00d20233, -- add 4 4 13
  0x00d236b3, -- sltu 13 4 13
  0x00d787b3, -- add 15 15 13
  0x02025213, -- srli 4 4 32
  0x02079793, -- slli 15 15 32
  0x00f20233, -- add 4 4 15
  0x00870713, -- addi 14 14 8
  0x00c48463, -- beq 9 12 hn
  0x00848493, -- addi 9 9 8
  0xf81716e3, -- bne 14 1 hcol
  0x00218337, -- lui 6 536
  0x00033083, -- ld 1 6 0
  0x9d5ff06f, -- jal 0 ('abs', 1487)
  -- hn:
  0x00218337, -- lui 6 536
  0x00033303, -- ld 6 6 0
  0xf6671ce3, -- bne 14 6 hcol
  0x9c5ff06f, -- jal 0 ('abs', 1487)
  -- nq (nearest quotient of size reduction: top-word DIVU estimate and one borrow chain):
  0x00200537, -- .lui .x10 512
  0x00cc1593, -- .slli .x11 .x24 12
  0x001c07b7, -- .lui .x15 448
  0x00f585b3, -- .add .x11 .x11 .x15
  0x00853183, -- .ld .x3 .x10 8
  0x0085b203, -- .ld .x4 .x11 8
  0x1441ec63, -- .bltu .x3 .x4 344
  0x00321293, -- .slli .x5 .x4 3
  0x00b28333, -- .add .x6 .x5 .x11
  0x00a283b3, -- .add .x7 .x5 .x10
  0x00833403, -- .ld .x8 .x6 8
  0x00033483, -- .ld .x9 .x6 0
  0x0103b603, -- .ld .x12 .x7 16
  0x0083b683, -- .ld .x13 .x7 8
  0x0003b703, -- .ld .x14 .x7 0
  0x00223793, -- .sltiu .x15 .x4 2
  0xfff78793, -- .addi .x15 .x15 (bitvec.ofint 12 (-1))
  0x00f4f4b3, -- .and .x9 .x9 .x15
  0x00f77733, -- .and .x14 .x14 .x15
  0x003231b3, -- .sltu .x3 .x4 .x3
  0x403001b3, -- .sub .x3 .x0 .x3
  0x00367633, -- .and .x12 .x12 .x3
  0x02061613, -- .slli .x12 .x12 32
  0x00d60633, -- .add .x12 .x12 .x13
  0x00000293, -- .addi .x5 .x0 0
  -- stages:
  0x01045693, -- .srli .x13 .x8 16
  0x0016b693, -- .sltiu .x13 .x13 1
  0x00469693, -- .slli .x13 .x13 4
  0x00d41433, -- .sll .x8 .x8 .x13
  0x00d282b3, -- .add .x5 .x5 .x13
  0x01845693, -- .srli .x13 .x8 24
  0x0016b693, -- .sltiu .x13 .x13 1
  0x00369693, -- .slli .x13 .x13 3
  0x00d41433, -- .sll .x8 .x8 .x13
  0x00d282b3, -- .add .x5 .x5 .x13
  0x01c45693, -- .srli .x13 .x8 28
  0x0016b693, -- .sltiu .x13 .x13 1
  0x00269693, -- .slli .x13 .x13 2
  0x00d41433, -- .sll .x8 .x8 .x13
  0x00d282b3, -- .add .x5 .x5 .x13
  0x01e45693, -- .srli .x13 .x8 30
  0x0016b693, -- .sltiu .x13 .x13 1
  0x00169693, -- .slli .x13 .x13 1
  0x00d41433, -- .sll .x8 .x8 .x13
  0x00d282b3, -- .add .x5 .x5 .x13
  0x0140006f, -- jal 0 1937
  0x0016b693, -- .sltiu .x13 .x13 1
  0x00069693, -- .slli .x13 .x13 0
  0x00d41433, -- .sll .x8 .x8 .x13
  0x00d282b3, -- .add .x5 .x5 .x13
  0x02000693, -- .addi .x13 .x0 32
  0x405686b3, -- .sub .x13 .x13 .x5
  0x00d4d4b3, -- .srl .x9 .x9 .x13
  0x00940433, -- .add .x8 .x8 .x9
  0x00561633, -- .sll .x12 .x12 .x5
  0x00d75733, -- .srl .x14 .x14 .x13
  0x00e60633, -- .add .x12 .x12 .x14
  0x02865633, -- .divu .x12 .x12 .x8
  0x00053783, -- .ld .x15 .x10 0
  0x00078293, -- .addi .x5 .x15 0
  0x01050313, -- .addi .x6 .x10 16
  0x01058393, -- .addi .x7 .x11 16
  0x00321493, -- .slli .x9 .x4 3
  0x006484b3, -- .add .x9 .x9 .x6
  0x00000693, -- .addi .x13 .x0 0
  0xfff00093, -- .addi .x1 .x0 (bitvec.ofint 12 (-1))
  0x0200d093, -- .srli .x1 .x1 32
  -- loop:
  0x0003b703, -- .ld .x14 .x7 0
  0x02c70733, -- .mul .x14 .x14 .x12
  0x00d70733, -- .add .x14 .x14 .x13
  0x02075693, -- .srli .x13 .x14 32
  0x00177733, -- .and .x14 .x14 .x1
  0x00f70733, -- .add .x14 .x14 .x15
  0x00033403, -- .ld .x8 .x6 0
  0x00e437b3, -- .sltu .x15 .x8 .x14
  0x00830313, -- .addi .x6 .x6 8
  0x00838393, -- .addi .x7 .x7 8
  0xfc931ce3, -- .bne .x6 .x9 (bitvec.ofint 13 (-40))
  0x00033403, -- .ld .x8 .x6 0
  0x00347433, -- .and .x8 .x8 .x3
  0x00f68733, -- .add .x14 .x13 .x15
  0x00e43733, -- .sltu .x14 .x8 .x14
  0x40e60633, -- .sub .x12 .x12 .x14
  0x00160393, -- addi 7 12 1
  0x0013d613, -- srli 12 7 1
  0x00c03733, -- .sltu .x14 .x0 .x12
  0x00e2f2b3, -- .and .x5 .x5 .x14
  0x00210537, -- .lui .x10 528
  0x00553023, -- .sd .x10 .x5 0
  0x00e53423, -- .sd .x10 .x14 8
  0x00c53823, -- .sd .x10 .x12 16
  0xc6cfe06f, -- jal 0 213
  -- zero:
  0x00000613, -- addi 12 0 0
  0xc64fe06f, -- jal 0 213
  0x00053423, -- .sd .x10 .x0 8
  0xc60fe06f, -- .jal .x0 (bitvec.ofint 21 (-7072))
  -- brow (size reduction of one basis row: quotient decoded once, 44 cycles per coordinate):
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x00000013, -- addi 0 0 0
  0x002103b7, -- lui 7 528
  0x0103b483, -- ld 9 7 16
  0x0003b403, -- ld 8 7 0
  0x40800433, -- sub 8 0 8
  0x0084c4b3, -- xor 9 9 8
  0x40848833, -- sub 16 9 8
  0x6400206f, -- jal 0 4442
  0x001007b7, -- lui 15 256
  0x00f282b3, -- add 5 5 15
  0x00f99513, -- slli 10 19 15
  0x00f50533, -- add 10 10 15
  0x00001237, -- lui 4 1
  0x00c91193, -- slli 3 18 12
  0x005181b3, -- add 3 3 5
  -- loop:
  0x0002b303, -- ld 6 5 0  (shadow brow loop)
  0x03030333, -- mul 6 6 16
  0x00053603, -- ld 12 10 0
  0x40660633, -- sub 12 12 6
  0x00c53023, -- sd 10 12 0
  0x004282b3, -- add 5 5 4
  0x00450533, -- add 10 10 4
  0xfe3292e3, -- bne 5 3 brow_loop
  0x00090a93, -- addi 21 18 0
  0xc54fe06f, -- jal 0 ('abs', 240)
  0x01053603, -- .ld .x12 .x10 16
  0x01853683, -- .ld .x13 .x10 24
  0x00b03733, -- .sltu .x14 .x0 .x11
  0x40e00733, -- .sub .x14 .x0 .x14
  0x00e67633, -- .and .x12 .x12 .x14
  0x0025b713, -- .sltiu .x14 .x11 2
  0xfff70713, -- .addi .x14 .x14 (bitvec.ofint 12 (-1))
  0x00e6f6b3, -- .and .x13 .x13 .x14
  0x02069693, -- .slli .x13 .x13 32
  0x00d60633, -- .add .x12 .x12 .x13
  0x00053583, -- .ld .x11 .x10 0
  0x40b005b3, -- .sub .x11 .x0 .x11
  0x00b64633, -- .xor .x12 .x12 .x11
  0x40b60633, -- .sub .x12 .x12 .x11
  0x40660633, -- .sub .x12 .x12 .x6
  0x000625b3, -- .slt .x11 .x12 .x0
  0x40b006b3, -- .sub .x13 .x0 .x11
  0x00d64633, -- .xor .x12 .x12 .x13
  0x40d60633, -- .sub .x12 .x12 .x13
  0x02065693, -- .srli .x13 .x12 32
  0x00d03733, -- .sltu .x14 .x0 .x13
  0x00c03433, -- .sltu .x8 .x0 .x12
  0x00870733, -- .add .x14 .x14 .x8
  0x00167433, -- .and .x8 .x12 .x1
  0x00b53023, -- .sd .x10 .x11 0
  0x00e53423, -- .sd .x10 .x14 8
  0x00853823, -- .sd .x10 .x8 16
  0x00d53c23, -- .sd .x10 .x13 24
  0x004282b3, -- .add .x5 .x5 .x4
  0x00450533, -- .add .x10 .x10 .x4
  0xf63290e3, -- .bne .x5 .x3 (bitvec.ofint 13 (-160))
  0x00090a93, -- .addi .x21 .x18 0
  0xbd0fe06f, -- .jal .x0 (bitvec.ofint 21 (-7216))
  -- ax2 (axpy core v2: unmasked common, T-only and S-only first-pass loops; second pass tracks the last nonzero limb):
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00361613, -- slli 12 12 3
  0x00369693, -- slli 13 13 3
  0x40d60733, -- sub 14 12 13
  0x00c6b7b3, -- sltu 15 13 12
  0x40f007b3, -- sub 15 0 15
  0x00f77733, -- and 14 14 15
  0x40e607b3, -- sub 15 12 14
  0x00d70733, -- add 14 14 13
  0x01050313, -- addi 6 10 16
  0x01058393, -- addi 7 11 16
  0x00660633, -- add 12 12 6
  0x007686b3, -- add 13 13 7
  0x00670733, -- add 14 14 6
  0x006787b3, -- add 15 15 6
  0x00000213, -- addi 4 0 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x02f30863, -- beq 6 15 ax2_cdone
  -- ax2_c:
  0x00033403, -- ld 8 6 0
  0x0003b583, -- ld 11 7 0
  0x02b485b3, -- mul 11 9 11
  0x00b40433, -- add 8 8 11
  0x00440433, -- add 8 8 4
  0x003475b3, -- and 11 8 3
  0x00b33023, -- sd 6 11 0
  0x42045213, -- srai 4 8 32
  0x00830313, -- addi 6 6 8
  0x00838393, -- addi 7 7 8
  0xfcf31ce3, -- bne 6 15 ax2_c
  -- ax2_cdone:
  0x02c30063, -- beq 6 12 ax2_tdone
  -- ax2_t:
  0x00033403, -- ld 8 6 0
  0x00440433, -- add 8 8 4
  0x003475b3, -- and 11 8 3
  0x00b33023, -- sd 6 11 0
  0x42045213, -- srai 4 8 32
  0x00830313, -- addi 6 6 8
  0xfec314e3, -- bne 6 12 ax2_t
  -- ax2_tdone:
  0x02d38463, -- beq 7 13 ax2_sdone
  -- ax2_s:
  0x0003b583, -- ld 11 7 0
  0x02b485b3, -- mul 11 9 11
  0x00458433, -- add 8 11 4
  0x003475b3, -- and 11 8 3
  0x00b33023, -- sd 6 11 0
  0x42045213, -- srai 4 8 32
  0x00830313, -- addi 6 6 8
  0x00838393, -- addi 7 7 8
  0xfed390e3, -- bne 7 13 ax2_s
  -- ax2_sdone:
  0x43f25793, -- srai 15 4 63
  0x00f24233, -- xor 4 4 15
  0x40f20233, -- sub 4 4 15
  0x01050313, -- addi 6 10 16
  0x00000413, -- addi 8 0 0
  0x00070613, -- addi 12 14 0
  0x01050713, -- addi 14 10 16
  0x02c30863, -- beq 6 12 ax2_p2done
  -- ax2_p2:
  0x00033583, -- ld 11 6 0
  0x00f5c5b3, -- xor 11 11 15
  0x40f585b3, -- sub 11 11 15
  0x008585b3, -- add 11 11 8
  0x0035f6b3, -- and 13 11 3
  0x00d33023, -- sd 6 13 0
  0x4205d413, -- srai 8 11 32
  0x00830313, -- addi 6 6 8
  0x00068463, -- beq 13 0 ax2_p2skip
  0x00030713, -- addi 14 6 0
  -- ax2_p2skip:
  0xfcc31ce3, -- bne 6 12 ax2_p2
  -- ax2_p2done:
  0x00820233, -- add 4 4 8
  0x00463023, -- sd 12 4 0
  0x00020463, -- beq 4 0 ax2_len
  0x00860713, -- addi 14 12 8
  -- ax2_len:
  0x01050613, -- addi 12 10 16
  0x40c706b3, -- sub 13 14 12
  0x0036d693, -- srli 13 13 3
  0x00d53423, -- sd 10 13 8
  0x03f7d793, -- srli 15 15 63
  0x00f2c2b3, -- xor 5 5 15
  0x00d036b3, -- sltu 13 0 13
  0x00d2f2b3, -- and 5 5 13
  0x00553023, -- sd 10 5 0
  0x00008067, -- jalr 0 1 0
  -- lc (fused Lovász test: sign of 96*N - p_k*d_k^2 by one signed-carry pass, no products stored):
  0x00399293, -- slli 5 19 3
  0x303f44b7, -- lui 9 197620
  0x34a48493, -- addi 9 9 842
  0x02049493, -- slli 9 9 32
  0x4e546337, -- lui 6 320838
  0x90030313, -- addi 6 6 -1792
  0x006484b3, -- add 9 9 6
  0x0054d4b3, -- srl 9 9 5
  0x0ff4f493, -- andi 9 9 255
  0x00216537, -- lui 10 534
  0x00000013, -- nop
  0x00853683, -- ld 13 10 8
  0x00863703, -- ld 14 12 8
  0x40e683b3, -- sub 7 13 14
  0x00e6b7b3, -- sltu 15 13 14
  0x40f007b3, -- sub 15 0 15
  0x00f3f3b3, -- and 7 7 15
  0x00e383b3, -- add 7 7 14
  0x00369693, -- slli 13 13 3
  0x00a686b3, -- add 13 13 10
  0x01068693, -- addi 13 13 16
  0x00371713, -- slli 14 14 3
  0x00c70733, -- add 14 14 12
  0x01070713, -- addi 14 14 16
  0x00339393, -- slli 7 7 3
  0x00a383b3, -- add 7 7 10
  0x01038393, -- addi 7 7 16
  0x01050513, -- addi 10 10 16
  0x01060613, -- addi 12 12 16
  0x00000213, -- addi 4 0 0
  0x02750a63, -- beq 10 7 lc_cdone
  -- lc_c:
  0x00053283, -- ld 5 10 0
  0x00063303, -- ld 6 12 0
  0x00629413, -- slli 8 5 6
  0x00529293, -- slli 5 5 5
  0x008282b3, -- add 5 5 8
  0x02930333, -- mul 6 6 9
  0x406282b3, -- sub 5 5 6
  0x004282b3, -- add 5 5 4
  0x4202d213, -- srai 4 5 32
  0x00850513, -- addi 10 10 8
  0x00860613, -- addi 12 12 8
  0xfc751ae3, -- bne 10 7 lc_c
  -- lc_cdone:
  0x02d50263, -- beq 10 13 lc_xdone
  -- lc_x:
  0x00053283, -- ld 5 10 0
  0x00629413, -- slli 8 5 6
  0x00529293, -- slli 5 5 5
  0x008282b3, -- add 5 5 8
  0x004282b3, -- add 5 5 4
  0x4202d213, -- srai 4 5 32
  0x00850513, -- addi 10 10 8
  0xfed512e3, -- bne 10 13 lc_x
  -- lc_xdone:
  0x00e60e63, -- beq 12 14 lc_ydone
  -- lc_y:
  0x00063303, -- ld 6 12 0
  0x02930333, -- mul 6 6 9
  0x406202b3, -- sub 5 4 6
  0x4202d213, -- srai 4 5 32
  0x00860613, -- addi 12 12 8
  0xfee616e3, -- bne 12 14 lc_y
  -- lc_ydone:
  0x00024463, -- blt 4 0 lc_swap
  0xb04fe06f, -- jal 0 ('abs', 337)
  -- lc_swap:
  0xb08fe06f, -- jal 0 ('abs', 339)
  -- pb (inline size-reduction probe: store 2a, then compare 2|a| with d by length and top-down limbs):
  0x00399513, -- slli 10 19 3
  0x01450533, -- add 10 10 20
  0x00c51513, -- slli 10 10 12
  0x001407b7, -- lui 15 320
  0x00f50533, -- add 10 10 15
  0x00cc1593, -- slli 11 24 12
  0x001c07b7, -- lui 15 448
  0x00f585b3, -- add 11 11 15
  0x00853183, -- ld 3 10 8
  0x0085b203, -- ld 4 11 8
  0x00319293, -- slli 5 3 3
  0x00a282b3, -- add 5 5 10
  0x0002b823, -- sd 5 0 16
  0x0002bc23, -- sd 5 0 24
  0x00118193, -- addi 3 3 1
  0x6000206f, -- jal 0 4641
  0x00000213, -- addi 4 0 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x02e30463, -- beq 6 14 pb_ddone
  -- pb_d:
  0x00033283, -- ld 5 6 0
  0x00129413, -- slli 8 5 1
  0x00347433, -- and 8 8 3
  0x00446433, -- or 8 8 4
  0x0083b023, -- sd 7 8 0
  0x01f2d213, -- srli 4 5 31
  0x00830313, -- addi 6 6 8
  0x00838393, -- addi 7 7 8
  0xfee310e3, -- bne 6 14 pb_d
  -- pb_ddone:
  0x0043b023, -- sd 7 4 0
  0x004681b3, -- add 3 13 4
  0x00363423, -- sd 12 3 8
  0x0085b203, -- ld 4 11 8
  0x00060513, -- addi 10 12 0
  0xac5ff06f, -- jal 0 1893
  0x00369713, -- slli 14 13 3
  0x00e60333, -- add 6 12 14
  0x00e583b3, -- add 7 11 14
  -- pb_c:
  0x00c30e63, -- beq 6 12 pb_skip
  0xff830313, -- addi 6 6 -8
  0xff838393, -- addi 7 7 -8
  0x01033283, -- ld 5 6 16
  0x0103b403, -- ld 8 7 16
  0xfe8286e3, -- beq 5 8 pb_c
  0x00546463, -- bltu 8 5 pb_reduce
  -- pb_skip:
  0x984fe06f, -- jal 0 ('abs', 288)
  -- pb_reduce:
  0x810fe06f, -- jal 0 ('abs', 196)
  -- fr (mul64 first row: store-only products, no clearing pass):
  0x00e68733, -- add 14 13 14
  0x00e53423, -- sd 10 14 8
  0x00369613, -- slli 12 13 3
  0x00b60633, -- add 12 12 11
  0x01060613, -- addi 12 12 16
  0x01058593, -- addi 11 11 16
  0x01050393, -- addi 7 10 16
  0x0005b283, -- ld 5 11 0
  0x0085b783, -- ld 15 11 8
  0x01058593, -- addi 11 11 16
  0x00b631b3, -- sltu 3 12 11
  0xfff18193, -- addi 3 3 -1
  0x0037f7b3, -- and 15 15 3
  0x02079793, -- slli 15 15 32
  0x00f2e2b3, -- or 5 5 15
  0x01850313, -- addi 6 10 24
  0x00000493, -- addi 9 0 0
  0x00038693, -- addi 13 7 0
  -- fr_in:
  0x00033703, -- ld 14 6 0
  0x02e2b7b3, -- mulhu 15 5 14
  0x02e28733, -- mul 14 5 14
  0x00970733, -- add 14 14 9
  0x009731b3, -- sltu 3 14 9
  0x003784b3, -- add 9 15 3
  0x00e6b023, -- sd 13 14 0
  0x01030313, -- addi 6 6 16
  0x01068693, -- addi 13 13 16
  0xfc831ee3, -- bne 6 8 fr_in
  0x0096b023, -- sd 13 9 0
  0x01038393, -- addi 7 7 16
  0xe6c5ee63, -- bltu 11 12 ('abs', 1662)
  0xee8ff06f, -- jal 0 ('abs', 1690)
  -- swp (row exchange: word swaps of basis cells and coefficient prefixes):
  0x00fa1293, -- slli 5 20 15
  0x00100337, -- lui 6 256
  0x006282b3, -- add 5 5 6
  0x000083b7, -- lui 7 8
  0x00728333, -- add 6 5 7
  0x00c91413, -- slli 8 18 12
  0x00540433, -- add 8 8 5
  0x000014b7, -- lui 9 1
  -- swp_b:
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0xfe8294e3, -- bne 5 8 2281
  0x0200006f, -- jal 0 2296
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x00000013, -- nop
  0x0a0a0c63, -- beq 20 0 swp_done
  0x00fa1293, -- slli 5 20 15
  0x00140337, -- lui 6 320
  0x006282b3, -- add 5 5 6
  0x00728333, -- add 6 5 7
  0x00ca1413, -- slli 8 20 12
  0x00540433, -- add 8 8 5
  -- swp_c:
  0x5490106f, -- jal 0 4177
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x0202b503, -- ld 10 5 32
  0x02033583, -- ld 11 6 32
  0x02b2b023, -- sd 5 11 32
  0x02a33023, -- sd 6 10 32
  0x0282b503, -- ld 10 5 40
  0x02833583, -- ld 11 6 40
  0x02b2b423, -- sd 5 11 40
  0x02a33423, -- sd 6 10 40
  0x0302b503, -- ld 10 5 48
  0x03033583, -- ld 11 6 48
  0x02b2b823, -- sd 5 11 48
  0x02a33823, -- sd 6 10 48
  0x0382b503, -- ld 10 5 56
  0x03833583, -- ld 11 6 56
  0x02b2bc23, -- sd 5 11 56
  0x02a33c23, -- sd 6 10 56
  0x0402b503, -- ld 10 5 64
  0x04033583, -- ld 11 6 64
  0x04b2b023, -- sd 5 11 64
  0x04a33023, -- sd 6 10 64
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0xf68294e3, -- bne 5 8 swp_c
  -- swp_done:
  0x000a0a93, -- addi 21 20 0
  0x9e8fe06f, -- jal 0 ('abs', 417)
  -- ext (unmasked extraction loop for all but the last limb):
  0xff858793, -- addi 15 11 -8
  0x02f48663, -- beq 9 15 ext_last
  -- ext_loop:
  0x00033403, -- ld 8 6 0
  0x00833683, -- ld 13 6 8
  0x02069693, -- slli 13 13 32
  0x00d40433, -- add 8 8 13
  0x00445433, -- srl 8 8 4
  0x00347433, -- and 8 8 3
  0x0084b023, -- sd 9 8 0
  0x00830313, -- addi 6 6 8
  0x00848493, -- addi 9 9 8
  0xfcf49ee3, -- bne 9 15 ext_loop
  -- ext_last:
  0xa9cff06f, -- jal 0 ('abs', 1499)
  -- cache (store the prepared divisor data of a full exact division in slot 281):
  0x0021a6b7, -- lui 13 538
  0xfe46bc23, -- sd 13 4 -8
  0xfec6b823, -- sd 13 12 -16
  0xfe76b423, -- sd 13 7 -24
  0xfeb6b023, -- sd 13 11 -32
  0x5350006f, -- jal 0 +3380 (cpk: pack the divisor, cache the 64-bit inverse)
  -- pre:
  0x0085b683, -- ld 13 11 8
  0xa6068863, -- beq 13 0 ('abs', 1496)
  0x0005b283, -- ld 5 11 0
  0x00553023, -- sd 10 5 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x00863703, -- ld 14 12 8
  0x40e687b3, -- sub 15 13 14
  0x00178793, -- addi 15 15 1
  0x0021a437, -- lui 8 538
  0xff843203, -- ld 4 8 -8
  0xff043303, -- ld 6 8 -16
  0x40c30333, -- sub 6 6 12
  0x00b30333, -- add 6 6 11
  0x00369693, -- slli 13 13 3
  0x00b686b3, -- add 13 13 11
  0x01068393, -- addi 7 13 16
  0x00379793, -- slli 15 15 3
  0x00850493, -- addi 9 10 8
  0x00848493, -- addi 9 9 8
  0x00f485b3, -- add 11 9 15
  0xf61ff2ef, -- jal 5 ('abs', 2344)
  0x00058713, -- addi 14 11 0
  0x0021a437, -- lui 8 538
  0xfe843383, -- ld 7 8 -24
  0xfe043583, -- ld 11 8 -32
  0xf70ff06f, -- jal 0 ('abs', 1841)
  -- shadow_in:
  0x001002b7, -- lui 5 256
  0x00f91193, -- slli 3 18 15
  0x005181b3, -- add 3 3 5
  0x00c91213, -- slli 4 18 12
  0x000013b7, -- lui 7 1
  -- in_row:
  0x00428333, -- add 6 5 4
  0x00028513, -- addi 10 5 0
  -- in_cell:
  0x00853403, -- ld 8 10 8
  0x01053483, -- ld 9 10 16
  0x40800433, -- sub 8 0 8
  0x0084f4b3, -- and 9 9 8
  0x00053403, -- ld 8 10 0
  0x40800433, -- sub 8 0 8
  0x0084c4b3, -- xor 9 9 8
  0x408484b3, -- sub 9 9 8
  0x00953023, -- sd 10 9 0
  0x00750533, -- add 10 10 7
  0xfc651ce3, -- bne 10 6 in_cell
  0x00008437, -- lui 8 8
  0x008282b3, -- add 5 5 8
  0xfc3292e3, -- bne 5 3 in_row
  0xd68b8b93, -- addi 23 23 -664
  0x4180206f, -- jal 0 4722
  -- shadow_out:
  0x001002b7, -- lui 5 256
  0x00c91193, -- slli 3 18 12
  0x005181b3, -- add 3 3 5
  0x000013b7, -- lui 7 1
  0xfff00093, -- addi 1 0 -1
  0x0200d093, -- srli 1 1 32
  -- out_cell:
  0x0002b603, -- ld 12 5 0
  0x000625b3, -- slt 11 12 0
  0x40b006b3, -- sub 13 0 11
  0x00d64633, -- xor 12 12 13
  0x40d60633, -- sub 12 12 13
  0x02065693, -- srli 13 12 32
  0x00d03733, -- sltu 14 0 13
  0x00c03433, -- sltu 8 0 12
  0x00870733, -- add 14 14 8
  0x00167433, -- and 8 12 1
  0x00b2b023, -- sd 5 11 0
  0x00e2b423, -- sd 5 14 8
  0x0082b823, -- sd 5 8 16
  0x00d2bc23, -- sd 5 13 24
  0x007282b3, -- add 5 5 7
  0xfc3292e3, -- bne 5 3 out_cell
  0x998fe06f, -- jal 0 ('abs', 489)
  -- mf (mul64 fast path for one-word operands):
  0x0085b683, -- ld 13 11 8
  0x00863703, -- ld 14 12 8
  0x0036b193, -- sltiu 3 13 3
  0x00373213, -- sltiu 4 14 3
  0x0041f1b3, -- and 3 3 4
  0x0a018663, -- beq 3 0 mw
  0xc8068663, -- beq 13 0 ('abs', 1709)
  0xc8070463, -- beq 14 0 ('abs', 1709)
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c2b3, -- xor 5 5 6
  0x0105b383, -- ld 7 11 16
  0x0185b403, -- ld 8 11 24
  0x0026b193, -- sltiu 3 13 2
  0xfff18193, -- addi 3 3 -1
  0x00347433, -- and 8 8 3
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x01063403, -- ld 8 12 16
  0x01863483, -- ld 9 12 24
  0x00273193, -- sltiu 3 14 2
  0xfff18193, -- addi 3 3 -1
  0x0034f4b3, -- and 9 9 3
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  0x00553023, -- sd 10 5 0
  0x028384b3, -- mul 9 7 8
  0x0283b7b3, -- mulhu 15 7 8
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x0034f233, -- and 4 9 3
  0x00453823, -- sd 10 4 16
  0x0204d213, -- srli 4 9 32
  0x00453c23, -- sd 10 4 24
  0x0037f233, -- and 4 15 3
  0x02453023, -- sd 10 4 32
  0x0207d313, -- srli 6 15 32
  0x02653423, -- sd 10 6 40
  0x0204d213, -- srli 4 9 32
  0x00f26233, -- or 4 4 15
  0x00403233, -- sltu 4 0 4
  0x00f032b3, -- sltu 5 0 15
  0x00603333, -- sltu 6 0 6
  0x00520233, -- add 4 4 5
  0x00620233, -- add 4 4 6
  0x00120213, -- addi 4 4 1
  0x00453423, -- sd 10 4 8
  0x00008067, -- jalr 0 1 0
  -- mw (mul64 fast path, one word times two words):
  0x0056b193, -- sltiu 3 13 5
  0x00573213, -- sltiu 4 14 5
  0x0041f1b3, -- and 3 3 4
  0x22018a63, -- beq 3 0 big
  0x0036b193, -- sltiu 3 13 3
  0x02019263, -- bne 3 0 ns
  0x00373193, -- sltiu 3 14 3
  0x0e018a63, -- beq 3 0 dd
  0x000582b3, -- add 5 11 0
  0x000605b3, -- add 11 12 0
  0x00028633, -- add 12 5 0
  0x000682b3, -- add 5 13 0
  0x000706b3, -- add 13 14 0
  0x00028733, -- add 14 5 0
  -- ns:
  0xba068663, -- beq 13 0 ('abs', 1709)
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c2b3, -- xor 5 5 6
  0x0105b383, -- ld 7 11 16
  0x0185b403, -- ld 8 11 24
  0x0026b193, -- sltiu 3 13 2
  0xfff18193, -- addi 3 3 -1
  0x00347433, -- and 8 8 3
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x01063403, -- ld 8 12 16
  0x01863483, -- ld 9 12 24
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  0x02063483, -- ld 9 12 32
  0x02863303, -- ld 6 12 40
  0x00473193, -- sltiu 3 14 4
  0xfff18193, -- addi 3 3 -1
  0x00337333, -- and 6 6 3
  0x02031313, -- slli 6 6 32
  0x009304b3, -- add 9 6 9
  0x00553023, -- sd 10 5 0
  0x028382b3, -- mul 5 7 8
  0x0283b333, -- mulhu 6 7 8
  0x02938433, -- mul 8 7 9
  0x0293b4b3, -- mulhu 9 7 9
  0x00830333, -- add 6 6 8
  0x00833433, -- sltu 8 6 8
  0x008484b3, -- add 9 9 8
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x0032f233, -- and 4 5 3
  0x00453823, -- sd 10 4 16
  0x0202d213, -- srli 4 5 32
  0x00453c23, -- sd 10 4 24
  0x00337233, -- and 4 6 3
  0x02453023, -- sd 10 4 32
  0x02035213, -- srli 4 6 32
  0x02453423, -- sd 10 4 40
  0x0034f233, -- and 4 9 3
  0x02453823, -- sd 10 4 48
  0x0204d793, -- srli 15 9 32
  0x02f53c23, -- sd 10 15 56
  0x02035213, -- srli 4 6 32
  0x00926233, -- or 4 4 9
  0x00403233, -- sltu 4 0 4
  0x009032b3, -- sltu 5 0 9
  0x00f03333, -- sltu 6 0 15
  0x00520233, -- add 4 4 5
  0x00620233, -- add 4 4 6
  0x00320213, -- addi 4 4 3
  0x00453423, -- sd 10 4 8
  0x00008067, -- jalr 0 1 0
  -- dd (mul64 fast path, two words times two words):
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c7b3, -- xor 15 5 6
  0x0105b283, -- ld 5 11 16
  0x0185b303, -- ld 6 11 24
  0x02031313, -- slli 6 6 32
  0x005302b3, -- add 5 6 5
  0x0205b303, -- ld 6 11 32
  0x0285b383, -- ld 7 11 40
  0x0046b193, -- sltiu 3 13 4
  0xfff18193, -- addi 3 3 -1
  0x0033f3b3, -- and 7 7 3
  0x02039393, -- slli 7 7 32
  0x00638333, -- add 6 7 6
  0x01063383, -- ld 7 12 16
  0x01863403, -- ld 8 12 24
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x02063403, -- ld 8 12 32
  0x02863483, -- ld 9 12 40
  0x00473193, -- sltiu 3 14 4
  0xfff18193, -- addi 3 3 -1
  0x0034f4b3, -- and 9 9 3
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  0x00f53023, -- sd 10 15 0
  0x027284b3, -- mul 9 5 7
  0x0272b5b3, -- mulhu 11 5 7
  0x02828633, -- mul 12 5 8
  0x0282b6b3, -- mulhu 13 5 8
  0x00c585b3, -- add 11 11 12
  0x00c5b733, -- sltu 14 11 12
  0x02730633, -- mul 12 6 7
  0x027337b3, -- mulhu 15 6 7
  0x00c585b3, -- add 11 11 12
  0x00c5b633, -- sltu 12 11 12
  0x00c70733, -- add 14 14 12
  0x00e686b3, -- add 13 13 14
  0x00e6b733, -- sltu 14 13 14
  0x00f686b3, -- add 13 13 15
  0x00f6b7b3, -- sltu 15 13 15
  0x00f70733, -- add 14 14 15
  0x028307b3, -- mul 15 6 8
  0x028333b3, -- mulhu 7 6 8
  0x00f686b3, -- add 13 13 15
  0x00f6b7b3, -- sltu 15 13 15
  0x00f70733, -- add 14 14 15
  0x00e383b3, -- add 7 7 14
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x0034f233, -- and 4 9 3
  0x00453823, -- sd 10 4 16
  0x0204d213, -- srli 4 9 32
  0x00453c23, -- sd 10 4 24
  0x0035f233, -- and 4 11 3
  0x02453023, -- sd 10 4 32
  0x0205d213, -- srli 4 11 32
  0x02453423, -- sd 10 4 40
  0x0036f233, -- and 4 13 3
  0x02453823, -- sd 10 4 48
  0x0206d213, -- srli 4 13 32
  0x02453c23, -- sd 10 4 56
  0x0033f233, -- and 4 7 3
  0x04453023, -- sd 10 4 64
  0x0203d793, -- srli 15 7 32
  0x04f53423, -- sd 10 15 72
  0x0206d213, -- srli 4 13 32
  0x00726233, -- or 4 4 7
  0x00403233, -- sltu 4 0 4
  0x007032b3, -- sltu 5 0 7
  0x00f03333, -- sltu 6 0 15
  0x00520233, -- add 4 4 5
  0x00620233, -- add 4 4 6
  0x00520213, -- addi 4 4 5
  0x00453423, -- sd 10 4 8
  0x00008067, -- jalr 0 1 0
  -- big (mul64: dispatch above four limbs) and dt (two words times three words):
  0x0076b193, -- sltiu 3 13 7
  0x00773213, -- sltiu 4 14 7
  0x0041f1b3, -- and 3 3 4
  0x3e018c63, -- beq 3 0 b8
  0x84068863, -- beq 13 0 ('abs', 1628)
  0x84070663, -- beq 14 0 ('abs', 1628)
  0x0056b193, -- sltiu 3 13 5
  0x02019263, -- bne 3 0 dt
  0x00573193, -- sltiu 3 14 5
  0x1c018e63, -- beq 3 0 tt
  0x000582b3, -- add 5 11 0
  0x000605b3, -- add 11 12 0
  0x00028633, -- add 12 5 0
  0x000682b3, -- add 5 13 0
  0x000706b3, -- add 13 14 0
  0x00028733, -- add 14 5 0
  -- dt:
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c7b3, -- xor 15 5 6
  0x0105b283, -- ld 5 11 16
  0x0185b303, -- ld 6 11 24
  0x0026b193, -- sltiu 3 13 2
  0xfff18193, -- addi 3 3 -1
  0x00337333, -- and 6 6 3
  0x02031313, -- slli 6 6 32
  0x005302b3, -- add 5 6 5
  0x0205b303, -- ld 6 11 32
  0x0036b193, -- sltiu 3 13 3
  0xfff18193, -- addi 3 3 -1
  0x00337333, -- and 6 6 3
  0x0285b383, -- ld 7 11 40
  0x0046b193, -- sltiu 3 13 4
  0xfff18193, -- addi 3 3 -1
  0x0033f3b3, -- and 7 7 3
  0x02039393, -- slli 7 7 32
  0x00638333, -- add 6 7 6
  0x01063383, -- ld 7 12 16
  0x01863403, -- ld 8 12 24
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x02063403, -- ld 8 12 32
  0x02863483, -- ld 9 12 40
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  0x03063483, -- ld 9 12 48
  0x03863183, -- ld 3 12 56
  0x00673213, -- sltiu 4 14 6
  0xfff20213, -- addi 4 4 -1
  0x0041f1b3, -- and 3 3 4
  0x02019193, -- slli 3 3 32
  0x009184b3, -- add 9 3 9
  0x00f53023, -- sd 10 15 0
  0x027285b3, -- mul 11 5 7
  0x0272b6b3, -- mulhu 13 5 7
  0x02828633, -- mul 12 5 8
  0x00c686b3, -- add 13 13 12
  0x00c6b733, -- sltu 14 13 12
  0x02730633, -- mul 12 6 7
  0x00c686b3, -- add 13 13 12
  0x00c6b633, -- sltu 12 13 12
  0x00c70733, -- add 14 14 12
  0x0282b633, -- mulhu 12 5 8
  0x00c70733, -- add 14 14 12
  0x00c737b3, -- sltu 15 14 12
  0x02733633, -- mulhu 12 6 7
  0x00c70733, -- add 14 14 12
  0x00c73633, -- sltu 12 14 12
  0x00c787b3, -- add 15 15 12
  0x02928633, -- mul 12 5 9
  0x00c70733, -- add 14 14 12
  0x00c73633, -- sltu 12 14 12
  0x00c787b3, -- add 15 15 12
  0x02830633, -- mul 12 6 8
  0x00c70733, -- add 14 14 12
  0x00c73633, -- sltu 12 14 12
  0x00c787b3, -- add 15 15 12
  0x0292b633, -- mulhu 12 5 9
  0x00c787b3, -- add 15 15 12
  0x00c7b1b3, -- sltu 3 15 12
  0x02833633, -- mulhu 12 6 8
  0x00c787b3, -- add 15 15 12
  0x00c7b633, -- sltu 12 15 12
  0x00c181b3, -- add 3 3 12
  0x02930633, -- mul 12 6 9
  0x00c787b3, -- add 15 15 12
  0x00c7b633, -- sltu 12 15 12
  0x00c181b3, -- add 3 3 12
  0x02933633, -- mulhu 12 6 9
  0x00c181b3, -- add 3 3 12
  0xfff00293, -- addi 5 0 -1
  0x0202d293, -- srli 5 5 32
  0x0055f233, -- and 4 11 5
  0x00453823, -- sd 10 4 16
  0x0205d213, -- srli 4 11 32
  0x00453c23, -- sd 10 4 24
  0x0056f233, -- and 4 13 5
  0x02453023, -- sd 10 4 32
  0x0206d213, -- srli 4 13 32
  0x02453423, -- sd 10 4 40
  0x00577233, -- and 4 14 5
  0x02453823, -- sd 10 4 48
  0x02075213, -- srli 4 14 32
  0x02453c23, -- sd 10 4 56
  0x0057f233, -- and 4 15 5
  0x04453023, -- sd 10 4 64
  0x0207d213, -- srli 4 15 32
  0x04453423, -- sd 10 4 72
  0x0051f233, -- and 4 3 5
  0x04453823, -- sd 10 4 80
  0x0201d313, -- srli 6 3 32
  0x04653c23, -- sd 10 6 88
  0x0037e3b3, -- or 7 15 3
  0x02075213, -- srli 4 14 32
  0x00726233, -- or 4 4 7
  0x00403233, -- sltu 4 0 4
  0x007033b3, -- sltu 7 0 7
  0x0207d413, -- srli 8 15 32
  0x00346433, -- or 8 8 3
  0x00803433, -- sltu 8 0 8
  0x003034b3, -- sltu 9 0 3
  0x00603333, -- sltu 6 0 6
  0x00720233, -- add 4 4 7
  0x00820233, -- add 4 4 8
  0x00920233, -- add 4 4 9
  0x00620233, -- add 4 4 6
  0x00520213, -- addi 4 4 5
  0x00453423, -- sd 10 4 8
  0x00008067, -- jalr 0 1 0
  -- tt (mul64: three words times three words):
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c7b3, -- xor 15 5 6
  0x0105b183, -- ld 3 11 16
  0x0185b203, -- ld 4 11 24
  0x02021213, -- slli 4 4 32
  0x003201b3, -- add 3 4 3
  0x0205b203, -- ld 4 11 32
  0x0285b283, -- ld 5 11 40
  0x02029293, -- slli 5 5 32
  0x00428233, -- add 4 5 4
  0x0305b283, -- ld 5 11 48
  0x0385b303, -- ld 6 11 56
  0x0066b393, -- sltiu 7 13 6
  0xfff38393, -- addi 7 7 -1
  0x00737333, -- and 6 6 7
  0x02031313, -- slli 6 6 32
  0x005302b3, -- add 5 6 5
  0x01063303, -- ld 6 12 16
  0x01863383, -- ld 7 12 24
  0x02039393, -- slli 7 7 32
  0x00638333, -- add 6 7 6
  0x02063383, -- ld 7 12 32
  0x02863403, -- ld 8 12 40
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x03063403, -- ld 8 12 48
  0x03863483, -- ld 9 12 56
  0x00673593, -- sltiu 11 14 6
  0xfff58593, -- addi 11 11 -1
  0x00b4f4b3, -- and 9 9 11
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  -- tq:
  0x00f53023, -- sd 10 15 0
  0xfff00793, -- addi 15 0 -1
  0x0207d793, -- srli 15 15 32
  0x026184b3, -- mul 9 3 6
  0x00f4f633, -- and 12 9 15
  0x00c53823, -- sd 10 12 16
  0x0204d613, -- srli 12 9 32
  0x00c53c23, -- sd 10 12 24
  0x0261b4b3, -- mulhu 9 3 6
  0x02718633, -- mul 12 3 7
  0x00c484b3, -- add 9 9 12
  0x00c4b5b3, -- sltu 11 9 12
  0x02620633, -- mul 12 4 6
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x00f4f633, -- and 12 9 15
  0x02c53023, -- sd 10 12 32
  0x0204d613, -- srli 12 9 32
  0x02c53423, -- sd 10 12 40
  0x0271b4b3, -- mulhu 9 3 7
  0x00b484b3, -- add 9 9 11
  0x00b4b5b3, -- sltu 11 9 11
  0x02623633, -- mulhu 12 4 6
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x02818633, -- mul 12 3 8
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x02720633, -- mul 12 4 7
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x02628633, -- mul 12 5 6
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x00f4f633, -- and 12 9 15
  0x02c53823, -- sd 10 12 48
  0x0204d613, -- srli 12 9 32
  0x02c53c23, -- sd 10 12 56
  -- tr:
  0x0281b4b3, -- mulhu 9 3 8
  0x00b484b3, -- add 9 9 11
  0x00b4b5b3, -- sltu 11 9 11
  0x02723633, -- mulhu 12 4 7
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x0262b633, -- mulhu 12 5 6
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x02820633, -- mul 12 4 8
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x02728633, -- mul 12 5 7
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x00f4f633, -- and 12 9 15
  0x04c53023, -- sd 10 12 64
  0x0204d613, -- srli 12 9 32
  0x04c53423, -- sd 10 12 72
  0x028234b3, -- mulhu 9 4 8
  0x00b484b3, -- add 9 9 11
  0x00b4b5b3, -- sltu 11 9 11
  0x0272b633, -- mulhu 12 5 7
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x02828633, -- mul 12 5 8
  0x00c484b3, -- add 9 9 12
  0x00c4b6b3, -- sltu 13 9 12
  0x00d585b3, -- add 11 11 13
  0x00f4f633, -- and 12 9 15
  0x04c53823, -- sd 10 12 80
  0x0204d713, -- srli 14 9 32
  0x04e53c23, -- sd 10 14 88
  0x0282b4b3, -- mulhu 9 5 8
  0x00b484b3, -- add 9 9 11
  0x00f4f633, -- and 12 9 15
  0x06c53023, -- sd 10 12 96
  0x0204d693, -- srli 13 9 32
  0x06d53423, -- sd 10 13 104
  0x00976733, -- or 14 14 9
  0x00e03733, -- sltu 14 0 14
  0x00903633, -- sltu 12 0 9
  0x00d036b3, -- sltu 13 0 13
  0x00c70733, -- add 14 14 12
  0x00d70733, -- add 14 14 13
  0x00970713, -- addi 14 14 9
  0x00e53423, -- sd 10 14 8
  0x00008067, -- jalr 0 1 0
  -- b8 (mul64: dispatch above six limbs), tf (three words times four words), df (two words times four words):
  0x0096b193, -- sltiu 3 13 9
  0x00973213, -- sltiu 4 14 9
  0x0041f1b3, -- and 3 3 4
  0x2c018463, -- beq 3 0 gen
  0x2c068263, -- beq 13 0 gen
  0x2c070063, -- beq 14 0 gen
  0x0076b193, -- sltiu 3 13 7
  0x28018663, -- beq 3 0 b8l
  0x0056b193, -- sltiu 3 13 5
  0x2a019a63, -- bne 3 0 df
  -- tf:
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c7b3, -- xor 15 5 6
  0x0105b183, -- ld 3 11 16
  0x0185b203, -- ld 4 11 24
  0x02021213, -- slli 4 4 32
  0x003201b3, -- add 3 4 3
  0x0205b203, -- ld 4 11 32
  0x0285b283, -- ld 5 11 40
  0x02029293, -- slli 5 5 32
  0x00428233, -- add 4 5 4
  0x0305b283, -- ld 5 11 48
  0x0385b303, -- ld 6 11 56
  0x0066b393, -- sltiu 7 13 6
  0xfff38393, -- addi 7 7 -1
  0x00737333, -- and 6 6 7
  0x02031313, -- slli 6 6 32
  0x005302b3, -- add 5 6 5
  0x01063303, -- ld 6 12 16
  0x01863383, -- ld 7 12 24
  0x02039393, -- slli 7 7 32
  0x00638333, -- add 6 7 6
  0x02063383, -- ld 7 12 32
  0x02863403, -- ld 8 12 40
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x03063403, -- ld 8 12 48
  0x03863483, -- ld 9 12 56
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  0x04063483, -- ld 9 12 64
  0x04863583, -- ld 11 12 72
  0x00873693, -- sltiu 13 14 8
  0xfff68693, -- addi 13 13 -1
  0x00d5f5b3, -- and 11 11 13
  0x02059593, -- slli 11 11 32
  0x009584b3, -- add 9 11 9
  -- tfq:
  0x00f53023, -- sd 10 15 0
  0xfff00793, -- addi 15 0 -1
  0x0207d793, -- srli 15 15 32
  0x02618633, -- mul 12 3 6
  0x00f676b3, -- and 13 12 15
  0x00d53823, -- sd 10 13 16
  0x02065693, -- srli 13 12 32
  0x00d53c23, -- sd 10 13 24
  0x0261b633, -- mulhu 12 3 6
  0x027186b3, -- mul 13 3 7
  0x00d60633, -- add 12 12 13
  0x00d635b3, -- sltu 11 12 13
  0x026206b3, -- mul 13 4 6
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x02d53023, -- sd 10 13 32
  0x02065693, -- srli 13 12 32
  0x02d53423, -- sd 10 13 40
  0x0271b633, -- mulhu 12 3 7
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x026236b3, -- mulhu 13 4 6
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x028186b3, -- mul 13 3 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x027206b3, -- mul 13 4 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x026286b3, -- mul 13 5 6
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x02d53823, -- sd 10 13 48
  0x02065693, -- srli 13 12 32
  0x02d53c23, -- sd 10 13 56
  -- tfr:
  0x0281b633, -- mulhu 12 3 8
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x027236b3, -- mulhu 13 4 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x0262b6b3, -- mulhu 13 5 6
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x029186b3, -- mul 13 3 9
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x028206b3, -- mul 13 4 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x027286b3, -- mul 13 5 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x04d53023, -- sd 10 13 64
  0x02065693, -- srli 13 12 32
  0x04d53423, -- sd 10 13 72
  0x0291b633, -- mulhu 12 3 9
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x028236b3, -- mulhu 13 4 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x0272b6b3, -- mulhu 13 5 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x029206b3, -- mul 13 4 9
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x028286b3, -- mul 13 5 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x04d53823, -- sd 10 13 80
  0x02065693, -- srli 13 12 32
  0x04d53c23, -- sd 10 13 88
  0x02923633, -- mulhu 12 4 9
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x0282b6b3, -- mulhu 13 5 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x029286b3, -- mul 13 5 9
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x06d53023, -- sd 10 13 96
  0x02065193, -- srli 3 12 32
  0x06353423, -- sd 10 3 104
  0x0292b633, -- mulhu 12 5 9
  0x00b60633, -- add 12 12 11
  0x00f676b3, -- and 13 12 15
  0x06d53823, -- sd 10 13 112
  0x02065213, -- srli 4 12 32
  0x06453c23, -- sd 10 4 120
  0x00c1e1b3, -- or 3 3 12
  0x003031b3, -- sltu 3 0 3
  0x00c036b3, -- sltu 13 0 12
  0x00403233, -- sltu 4 0 4
  0x00d181b3, -- add 3 3 13
  0x004181b3, -- add 3 3 4
  0x00b18193, -- addi 3 3 11
  0x00353423, -- sd 10 3 8
  0x00008067, -- jalr 0 1 0
  -- b8l:
  0x00773193, -- sltiu 3 14 7
  0x44018463, -- beq 3 0 3330
  0x000582b3, -- add 5 11 0
  0x000605b3, -- add 11 12 0
  0x00028633, -- add 12 5 0
  0x000682b3, -- add 5 13 0
  0x000706b3, -- add 13 14 0
  0x00028733, -- add 14 5 0
  0x0056b193, -- sltiu 3 13 5
  0x00019663, -- bne 3 0 df
  0xd59ff06f, -- jal 0 tf
  -- gen:
  0x989fe06f, -- jal 0 ('abs', 1628)
  -- df:
  0x0005b283, -- ld 5 11 0
  0x00063303, -- ld 6 12 0
  0x0062c7b3, -- xor 15 5 6
  0x0105b183, -- ld 3 11 16
  0x0185b203, -- ld 4 11 24
  0x0026b293, -- sltiu 5 13 2
  0xfff28293, -- addi 5 5 -1
  0x00527233, -- and 4 4 5
  0x02021213, -- slli 4 4 32
  0x003201b3, -- add 3 4 3
  0x0205b203, -- ld 4 11 32
  0x0036b293, -- sltiu 5 13 3
  0xfff28293, -- addi 5 5 -1
  0x00527233, -- and 4 4 5
  0x0285b283, -- ld 5 11 40
  0x0046b313, -- sltiu 6 13 4
  0xfff30313, -- addi 6 6 -1
  0x0062f2b3, -- and 5 5 6
  0x02029293, -- slli 5 5 32
  0x00428233, -- add 4 5 4
  0x01063283, -- ld 5 12 16
  0x01863303, -- ld 6 12 24
  0x02031313, -- slli 6 6 32
  0x005302b3, -- add 5 6 5
  0x02063303, -- ld 6 12 32
  0x02863383, -- ld 7 12 40
  0x02039393, -- slli 7 7 32
  0x00638333, -- add 6 7 6
  0x03063383, -- ld 7 12 48
  0x03863403, -- ld 8 12 56
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x04063403, -- ld 8 12 64
  0x04863483, -- ld 9 12 72
  0x00873593, -- sltiu 11 14 8
  0xfff58593, -- addi 11 11 -1
  0x00b4f4b3, -- and 9 9 11
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  -- dfq:
  0x00f53023, -- sd 10 15 0
  0xfff00793, -- addi 15 0 -1
  0x0207d793, -- srli 15 15 32
  0x02518633, -- mul 12 3 5
  0x00f676b3, -- and 13 12 15
  0x00d53823, -- sd 10 13 16
  0x02065693, -- srli 13 12 32
  0x00d53c23, -- sd 10 13 24
  0x0251b633, -- mulhu 12 3 5
  0x026186b3, -- mul 13 3 6
  0x00d60633, -- add 12 12 13
  0x00d635b3, -- sltu 11 12 13
  0x025206b3, -- mul 13 4 5
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x02d53023, -- sd 10 13 32
  0x02065693, -- srli 13 12 32
  0x02d53423, -- sd 10 13 40
  0x0261b633, -- mulhu 12 3 6
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x025236b3, -- mulhu 13 4 5
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x027186b3, -- mul 13 3 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x026206b3, -- mul 13 4 6
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x02d53823, -- sd 10 13 48
  0x02065693, -- srli 13 12 32
  0x02d53c23, -- sd 10 13 56
  0x0271b633, -- mulhu 12 3 7
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x026236b3, -- mulhu 13 4 6
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x028186b3, -- mul 13 3 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x027206b3, -- mul 13 4 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x04d53023, -- sd 10 13 64
  0x02065493, -- srli 9 12 32
  0x04953423, -- sd 10 9 72
  -- dfr:
  0x0281b633, -- mulhu 12 3 8
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x027236b3, -- mulhu 13 4 7
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x028206b3, -- mul 13 4 8
  0x00d60633, -- add 12 12 13
  0x00d63733, -- sltu 14 12 13
  0x00e585b3, -- add 11 11 14
  0x00f676b3, -- and 13 12 15
  0x04d53823, -- sd 10 13 80
  0x02065293, -- srli 5 12 32
  0x04553c23, -- sd 10 5 88
  0x00c4e333, -- or 6 9 12
  0x000603b3, -- add 7 12 0
  0x02823633, -- mulhu 12 4 8
  0x00b60633, -- add 12 12 11
  0x00f676b3, -- and 13 12 15
  0x06d53023, -- sd 10 13 96
  0x02065193, -- srli 3 12 32
  0x06353423, -- sd 10 3 104
  0x00c36333, -- or 6 6 12
  0x00603333, -- sltu 6 0 6
  0x00c3e3b3, -- or 7 7 12
  0x007033b3, -- sltu 7 0 7
  0x00c2e2b3, -- or 5 5 12
  0x005032b3, -- sltu 5 0 5
  0x00c036b3, -- sltu 13 0 12
  0x003031b3, -- sltu 3 0 3
  0x00730333, -- add 6 6 7
  0x00530333, -- add 6 6 5
  0x00d30333, -- add 6 6 13
  0x00330333, -- add 6 6 3
  0x00730313, -- addi 6 6 7
  0x00653423, -- sd 10 6 8
  0x00008067, -- jalr 0 1 0
  -- h64 (exact division: packed 64-bit column hensel loop; cpk packs the divisor once):
  0x00000213, -- addi 4 0 0
  0x40e086b3, -- sub 13 1 14
  0x0106b693, -- sltiu 13 13 16
  0x04068863, -- beq 13 0 go
  0xad1fe06f, -- jal 0 ('abs', 1850)
  -- cpk:
  0x002194b7, -- lui 9 537
  0x01048493, -- addi 9 9 16
  0x81068413, -- addi 8 13 -2032
  0x00058613, -- addi 12 11 0
  -- pk:
  0x0004b683, -- ld 13 9 0
  0x0084b783, -- ld 15 9 8
  0x00848293, -- addi 5 9 8
  0x00c2b2b3, -- sltu 5 5 12
  0x405002b3, -- sub 5 0 5
  0x0057f7b3, -- and 15 15 5
  0x02079793, -- slli 15 15 32
  0x00f686b3, -- add 13 13 15
  0x00d43023, -- sd 8 13 0
  0x00840413, -- addi 8 8 8
  0x01048493, -- addi 9 9 16
  0xfcc4eae3, -- bltu 9 12 pk
  0x0021a6b7, -- lui 13 538
  0x0ec0006f, -- jal 0 pinv
  -- go:
  0x0021a437, -- lui 8 538
  0xfd843383, -- ld 7 8 -40
  0x00218337, -- lui 6 536
  0x00a33423, -- sd 6 10 8
  0xfd043503, -- ld 10 8 -48
  0x81840493, -- addi 9 8 -2024
  0x41030313, -- addi 6 6 1040
  0x00000793, -- addi 15 0 0
  -- hcol:
  0x00000613, -- addi 12 0 0
  0xff830293, -- addi 5 6 -8
  0x0021a437, -- lui 8 538
  0x81840413, -- addi 8 8 -2024
  0x02940c63, -- beq 8 9 hz
  -- hin:
  0x0002b683, -- ld 13 5 0
  0x00043183, -- ld 3 8 0
  0x023685b3, -- mul 11 13 3
  0x0236b6b3, -- mulhu 13 13 3
  0x00b20233, -- add 4 4 11
  0x00b235b3, -- sltu 11 4 11
  0x00b686b3, -- add 13 13 11
  0x00d787b3, -- add 15 15 13
  0x00d7b6b3, -- sltu 13 15 13
  0x00d60633, -- add 12 12 13
  0xff828293, -- addi 5 5 -8
  0x00840413, -- addi 8 8 8
  0xfc9418e3, -- bne 8 9 hin
  -- hz:
  0x00073683, -- ld 13 14 0
  0x00873183, -- ld 3 14 8
  0x02019193, -- slli 3 3 32
  0x003686b3, -- add 13 13 3
  0x0046b5b3, -- sltu 11 13 4
  0x404681b3, -- sub 3 13 4
  0x027181b3, -- mul 3 3 7
  0x00333023, -- sd 6 3 0
  0x02019693, -- slli 13 3 32
  0x0206d693, -- srli 13 13 32
  0x00d73023, -- sd 14 13 0
  0x0201d693, -- srli 13 3 32
  0x00d73423, -- sd 14 13 8
  0x0021a6b7, -- lui 13 538
  0x8106b683, -- ld 13 13 -2032
  0x02d1b1b3, -- mulhu 3 3 13
  0x00b181b3, -- add 3 3 11
  0x00378233, -- add 4 15 3
  0x003231b3, -- sltu 3 4 3
  0x003607b3, -- add 15 12 3
  0x01070713, -- addi 14 14 16
  0x00830313, -- addi 6 6 8
  0x00a48463, -- beq 9 10 hn
  0x00848493, -- addi 9 9 8
  -- hn:
  0xf4176ce3, -- bltu 14 1 hcol
  -- hx:
  0x00008733, -- add 14 1 0
  0x002186b7, -- lui 13 536
  0x0006b083, -- ld 1 13 0
  0x0086b503, -- ld 10 13 8
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0xbf4fe06f, -- jal 0 ('abs', 1487)
  -- pinv:
  0x8106b283, -- ld 5 13 -2032
  0x027287b3, -- mul 15 5 7
  0x40f007b3, -- sub 15 0 15
  0x00278793, -- addi 15 15 2
  0x02f387b3, -- mul 15 7 15
  0xfcf6bc23, -- sd 13 15 -40
  0xfc86b823, -- sd 13 8 -48
  0x95dfe06f, -- jal 0 ('abs', 1841)
  0x0085b683, -- ld 13 11 8
  0x00069463, -- bne 13 0 3294
  0xbecfe06f, -- jal 0 1496
  0x0005b283, -- ld 5 11 0
  0x00553023, -- sd 10 5 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x00863703, -- ld 14 12 8
  0x40e687b3, -- sub 15 13 14
  0x00178793, -- addi 15 15 1
  0x0021a437, -- lui 8 538
  0xff843203, -- ld 4 8 -8
  0xff043303, -- ld 6 8 -16
  0x40c30333, -- sub 6 6 12
  0x00b30333, -- add 6 6 11
  0x00369693, -- slli 13 13 3
  0x00b686b3, -- add 13 13 11
  0x01068393, -- addi 7 13 16
  0x00371493, -- slli 9 14 3
  0x00c484b3, -- add 9 9 12
  0x0084b483, -- ld 9 9 8
  0x0086b403, -- ld 8 13 8
  0x00943433, -- sltu 8 8 9
  0x408787b3, -- sub 15 15 8
  0x00379793, -- slli 15 15 3
  0x0117b413, -- sltiu 8 15 17
  0x34041863, -- bne 8 0 3529
  0x3bc0006f, -- jal 0 3557
  0x00058713, -- addi 14 11 0
  0x0021a437, -- lui 8 538
  0xfe843383, -- ld 7 8 -24
  0xfe043583, -- ld 11 8 -32
  0x8d9fe06f, -- jal 0 1841
  0xff873283, -- ld 5 14 -8
  0xff86b383, -- ld 7 13 -8
  0x0053b3b3, -- sltu 7 7 5
  0x407787b3, -- sub 15 15 7
  0x00379793, -- slli 15 15 3
  0xa3cfe06f, -- jal 0 1424
  0x0105b183, -- ld 3 11 16
  0x0185b203, -- ld 4 11 24
  0x02021213, -- slli 4 4 32
  0x003201b3, -- add 3 4 3
  0x0205b203, -- ld 4 11 32
  0x0285b283, -- ld 5 11 40
  0x02029293, -- slli 5 5 32
  0x00428233, -- add 4 5 4
  0x0305b283, -- ld 5 11 48
  0x0385b303, -- ld 6 11 56
  0x02031313, -- slli 6 6 32
  0x005302b3, -- add 5 6 5
  0x0405b303, -- ld 6 11 64
  0x0485b783, -- ld 15 11 72
  0x0086b693, -- sltiu 13 13 8
  0xfff68693, -- addi 13 13 -1
  0x00d7f7b3, -- and 15 15 13
  0x02079793, -- slli 15 15 32
  0x00678333, -- add 6 15 6
  0x01063383, -- ld 7 12 16
  0x01863403, -- ld 8 12 24
  0x02041413, -- slli 8 8 32
  0x007403b3, -- add 7 8 7
  0x02063403, -- ld 8 12 32
  0x02863483, -- ld 9 12 40
  0x02049493, -- slli 9 9 32
  0x00848433, -- add 8 9 8
  0x03063483, -- ld 9 12 48
  0x03863683, -- ld 13 12 56
  0x02069693, -- slli 13 13 32
  0x009684b3, -- add 9 13 9
  0x04863683, -- ld 13 12 72
  0x00873713, -- sltiu 14 14 8
  0xfff70713, -- addi 14 14 -1
  0x00e6f6b3, -- and 13 13 14
  0x02069693, -- slli 13 13 32
  0x04063703, -- ld 14 12 64
  0x00e68733, -- add 14 13 14
  0x0005b783, -- ld 15 11 0
  0x00063683, -- ld 13 12 0
  0x00d7c7b3, -- xor 15 15 13
  0x00f53023, -- sd 10 15 0
  0xfff00793, -- addi 15 0 -1
  0x0207d793, -- srli 15 15 32
  0x02718633, -- mul 12 3 7
  0x00f676b3, -- and 13 12 15
  0x00d53823, -- sd 10 13 16
  0x02065693, -- srli 13 12 32
  0x00d53c23, -- sd 10 13 24
  0x0271b633, -- mulhu 12 3 7
  0x028186b3, -- mul 13 3 8
  0x00d60633, -- add 12 12 13
  0x00d635b3, -- sltu 11 12 13
  0x027206b3, -- mul 13 4 7
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x00f676b3, -- and 13 12 15
  0x02d53023, -- sd 10 13 32
  0x02065693, -- srli 13 12 32
  0x02d53423, -- sd 10 13 40
  0x0281b633, -- mulhu 12 3 8
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x027236b3, -- mulhu 13 4 7
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x029186b3, -- mul 13 3 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x028206b3, -- mul 13 4 8
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x027286b3, -- mul 13 5 7
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x00f676b3, -- and 13 12 15
  0x02d53823, -- sd 10 13 48
  0x02065693, -- srli 13 12 32
  0x02d53c23, -- sd 10 13 56
  0x0291b633, -- mulhu 12 3 9
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x028236b3, -- mulhu 13 4 8
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x0272b6b3, -- mulhu 13 5 7
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x02e186b3, -- mul 13 3 14
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x029206b3, -- mul 13 4 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x028286b3, -- mul 13 5 8
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x027306b3, -- mul 13 6 7
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x00f676b3, -- and 13 12 15
  0x04d53023, -- sd 10 13 64
  0x02065693, -- srli 13 12 32
  0x04d53423, -- sd 10 13 72
  0x02e1b633, -- mulhu 12 3 14
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x029236b3, -- mulhu 13 4 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x0282b6b3, -- mulhu 13 5 8
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x027336b3, -- mulhu 13 6 7
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x02e206b3, -- mul 13 4 14
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x029286b3, -- mul 13 5 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x028306b3, -- mul 13 6 8
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x00f676b3, -- and 13 12 15
  0x04d53823, -- sd 10 13 80
  0x02065693, -- srli 13 12 32
  0x04d53c23, -- sd 10 13 88
  0x02e23633, -- mulhu 12 4 14
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x0292b6b3, -- mulhu 13 5 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x028336b3, -- mulhu 13 6 8
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x02e286b3, -- mul 13 5 14
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x029306b3, -- mul 13 6 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x00f676b3, -- and 13 12 15
  0x06d53023, -- sd 10 13 96
  0x02065693, -- srli 13 12 32
  0x06d53423, -- sd 10 13 104
  0x02e2b633, -- mulhu 12 5 14
  0x00b60633, -- add 12 12 11
  0x00b635b3, -- sltu 11 12 11
  0x029336b3, -- mulhu 13 6 9
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x02e306b3, -- mul 13 6 14
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d585b3, -- add 11 11 13
  0x00f676b3, -- and 13 12 15
  0x06d53823, -- sd 10 13 112
  0x02065193, -- srli 3 12 32
  0x06353c23, -- sd 10 3 120
  0x02e33633, -- mulhu 12 6 14
  0x00b60633, -- add 12 12 11
  0x00f676b3, -- and 13 12 15
  0x08d53023, -- sd 10 13 128
  0x02065213, -- srli 4 12 32
  0x08453423, -- sd 10 4 136
  0x00c1e1b3, -- or 3 3 12
  0x003031b3, -- sltu 3 0 3
  0x00c036b3, -- sltu 13 0 12
  0x00403233, -- sltu 4 0 4
  0x00d181b3, -- add 3 3 13
  0x004181b3, -- add 3 3 4
  0x00d18193, -- addi 3 3 13
  0x00353423, -- sd 10 3 8
  0x00008067, -- jalr 0 1 0
  0x00033403, -- ld 8 6 0
  0x00833703, -- ld 14 6 8
  0x406386b3, -- sub 13 7 6
  0x0096b493, -- sltiu 9 13 9
  0xfff48493, -- addi 9 9 -1
  0x00977733, -- and 14 14 9
  0x02071713, -- slli 14 14 32
  0x00e40433, -- add 8 8 14
  0x00445433, -- srl 8 8 4
  0x01033703, -- ld 14 6 16
  0x0116b493, -- sltiu 9 13 17
  0xfff48493, -- addi 9 9 -1
  0x00977733, -- and 14 14 9
  0x00171713, -- slli 14 14 1
  0x03f24693, -- xori 13 4 63
  0x00d71733, -- sll 14 14 13
  0x00e40433, -- add 8 8 14
  0x0021a6b7, -- lui 13 538
  0xfd86b683, -- ld 13 13 -40
  0x02d40433, -- mul 8 8 13
  0x003476b3, -- and 13 8 3
  0x00d53823, -- sd 10 13 16
  0x02045713, -- srli 14 8 32
  0x00e53c23, -- sd 10 14 24
  0x00e03733, -- sltu 14 0 14
  0x00170713, -- addi 14 14 1
  0x00e53423, -- sd 10 14 8
  0x00008067, -- jalr 0 1 0
  0x01050493, -- addi 9 10 16
  0x00f485b3, -- add 11 9 15
  0xd05fe2ef, -- jal 5 2344
  0x00058713, -- addi 14 11 0
  0x0021a437, -- lui 8 538
  0xfe843383, -- ld 7 8 -24
  0xfe043583, -- ld 11 8 -32
  0xd14fe06f, -- jal 0 1841
  0x002126b7, -- lui 13 530
  0x00211737, -- lui 14 529
  0x008cb183, -- ld 3 25 8
  0x008d3203, -- ld 4 26 8
  0x0086b283, -- ld 5 13 8
  0x008db303, -- ld 6 27 8
  0x008e3383, -- ld 7 28 8
  0x00873403, -- ld 8 14 8
  0x0031b593, -- sltiu 11 3 3
  0x00323613, -- sltiu 12 4 3
  0x00c5f5b3, -- and 11 11 12
  0x0032b613, -- sltiu 12 5 3
  0x00c5f5b3, -- and 11 11 12
  0x00333613, -- sltiu 12 6 3
  0x00c5f5b3, -- and 11 11 12
  0x0033b613, -- sltiu 12 7 3
  0x00c5f5b3, -- and 11 11 12
  0x00343613, -- sltiu 12 8 3
  0x00c5f5b3, -- and 11 11 12
  0x32058a63, -- beq 11 0 d2
  0x00218537, -- lui 10 536
  0x0021a4b7, -- lui 9 538
  0x002187b7, -- lui 15 536
  0x010cb583, -- ld 11 25 16
  0x018cb603, -- ld 12 25 24
  0x0011d093, -- srli 1 3 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x003030b3, -- sltu 1 0 3
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00c5e1b3, -- or 3 11 12
  0x010d3583, -- ld 11 26 16
  0x018d3603, -- ld 12 26 24
  0x00125093, -- srli 1 4 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x004030b3, -- sltu 1 0 4
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00c5e233, -- or 4 11 12
  0x0106b583, -- ld 11 13 16
  0x0186b603, -- ld 12 13 24
  0x0012d093, -- srli 1 5 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x005030b3, -- sltu 1 0 5
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00c5e2b3, -- or 5 11 12
  0x010db583, -- ld 11 27 16
  0x018db603, -- ld 12 27 24
  0x00135093, -- srli 1 6 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x006030b3, -- sltu 1 0 6
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00c5e333, -- or 6 11 12
  0x010e3583, -- ld 11 28 16
  0x018e3603, -- ld 12 28 24
  0x0013d093, -- srli 1 7 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x007030b3, -- sltu 1 0 7
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00c5e3b3, -- or 7 11 12
  0x01073583, -- ld 11 14 16
  0x01873603, -- ld 12 14 24
  0x00145093, -- srli 1 8 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e433, -- or 8 11 12
  0x00353023, -- sd 10 3 0
  0x00653423, -- sd 10 6 8
  0x00553823, -- sd 10 5 16
  0x00753c23, -- sd 10 7 24
  0x02453023, -- sd 10 4 32
  0x04853023, -- sd 10 8 64
  0xff84b583, -- ld 11 9 -8
  0xff04b603, -- ld 12 9 -16
  0xfd84b083, -- ld 1 9 -40
  0x04153c23, -- sd 10 1 88
  0x40e60633, -- sub 12 12 14
  0xff060613, -- addi 12 12 -16
  0x00261613, -- slli 12 12 2
  0x00c585b3, -- add 11 11 12
  0x04b53423, -- sd 10 11 72
  0x03f5c593, -- xori 11 11 63
  0x04b53823, -- sd 10 11 80
  0x000cb183, -- ld 3 25 0
  0x000d3203, -- ld 4 26 0
  0x0006b283, -- ld 5 13 0
  0x000db303, -- ld 6 27 0
  0x000e3383, -- ld 7 28 0
  0x0062c433, -- xor 8 5 6
  0x00144413, -- xori 8 8 1
  0x02853423, -- sd 10 8 40
  0x0043c433, -- xor 8 7 4
  0x02853823, -- sd 10 8 48
  0x0072c433, -- xor 8 5 7
  0x0061c3b3, -- xor 7 3 6
  0x000e0493, -- addi 9 28 0
  0x034000ef, -- jal 1 r
  0x02853383, -- ld 7 10 40
  0x03053403, -- ld 8 10 48
  0x00850513, -- addi 10 10 8
  0x000d8493, -- addi 9 27 0
  0x002187b7, -- lui 15 536
  0x01c000ef, -- jal 1 r
  0xdfdfc06f, -- jal 0 481
  0x00200537, -- lui 10 512
  0x000c8593, -- addi 11 25 0
  0x000d8613, -- addi 12 27 0
  0xc79fe0ef, -- jal 1 2436
  0xd71fc06f, -- jal 0 451
  0x00053183, -- ld 3 10 0
  0x00853203, -- ld 4 10 8
  0x01053283, -- ld 5 10 16
  0x01853303, -- ld 6 10 24
  0x024185b3, -- mul 11 3 4
  0x0241b1b3, -- mulhu 3 3 4
  0x02628633, -- mul 12 5 6
  0x0262b2b3, -- mulhu 5 5 6
  0x02839263, -- bne 7 8 diff
  0x00c585b3, -- add 11 11 12
  0x00c5b633, -- sltu 12 11 12
  0x005181b3, -- add 3 3 5
  0x0051b2b3, -- sltu 5 3 5
  0x00c181b3, -- add 3 3 12
  0x00c1b633, -- sltu 12 3 12
  0x00c2e2b3, -- or 5 5 12
  0x03c0006f, -- jal 0 num
  0x00c5b6b3, -- sltu 13 11 12
  0x40c585b3, -- sub 11 11 12
  0x0051b633, -- sltu 12 3 5
  0x405181b3, -- sub 3 3 5
  0x00d1b2b3, -- sltu 5 3 13
  0x40d181b3, -- sub 3 3 13
  0x00c2e2b3, -- or 5 5 12
  0x00028e63, -- beq 5 0 num
  0x40b005b3, -- sub 11 0 11
  0x0015b613, -- sltiu 12 11 1
  0xfff1c193, -- xori 3 3 -1
  0x00c181b3, -- add 3 3 12
  0x00040393, -- addi 7 8 0
  0x00000293, -- addi 5 0 0
  0x0407b603, -- ld 12 15 64
  0x0487b683, -- ld 13 15 72
  0x0507b703, -- ld 14 15 80
  0x0587b783, -- ld 15 15 88
  0x00029463, -- bne 5 0 long
  0x0cc1e063, -- bltu 3 12 short
  0x00d5d5b3, -- srl 11 11 13
  0x00119213, -- slli 4 3 1
  0x00e21233, -- sll 4 4 14
  0x004585b3, -- add 11 11 4
  0x00d1d1b3, -- srl 3 3 13
  0x00129213, -- slli 4 5 1
  0x00e21233, -- sll 4 4 14
  0x004181b3, -- add 3 3 4
  0x00d2d2b3, -- srl 5 5 13
  0x00d65633, -- srl 12 12 13
  0x02f585b3, -- mul 11 11 15
  0x02c5b233, -- mulhu 4 11 12
  0x0041b333, -- sltu 6 3 4
  0x404181b3, -- sub 3 3 4
  0x406282b3, -- sub 5 5 6
  0x02f181b3, -- mul 3 3 15
  0x02c1b233, -- mulhu 4 3 12
  0x404282b3, -- sub 5 5 4
  0x02f282b3, -- mul 5 5 15
  0x0201d213, -- srli 4 3 32
  0x0042e333, -- or 6 5 4
  0x005036b3, -- sltu 13 0 5
  0x00603733, -- sltu 14 0 6
  0x00e686b3, -- add 13 13 14
  0x00336333, -- or 6 6 3
  0x00603733, -- sltu 14 0 6
  0x00e686b3, -- add 13 13 14
  0x0205d613, -- srli 12 11 32
  0x00c36333, -- or 6 6 12
  0x00603733, -- sltu 14 0 6
  0x00e686b3, -- add 13 13 14
  0x00b36333, -- or 6 6 11
  0x00603733, -- sltu 14 0 6
  0x00e686b3, -- add 13 13 14
  0x00e3f3b3, -- and 7 7 14
  0x0074b023, -- sd 9 7 0
  0x00d4b423, -- sd 9 13 8
  0x00c4bc23, -- sd 9 12 24
  0x0244b423, -- sd 9 4 40
  0x0254b823, -- sd 9 5 48
  0x02059593, -- slli 11 11 32
  0x0205d593, -- srli 11 11 32
  0x00b4b823, -- sd 9 11 16
  0x02019193, -- slli 3 3 32
  0x0201d193, -- srli 3 3 32
  0x0234b023, -- sd 9 3 32
  0x00008067, -- jalr 0 1 0
  0x00d5d5b3, -- srl 11 11 13
  0x00119193, -- slli 3 3 1
  0x00e191b3, -- sll 3 3 14
  0x003585b3, -- add 11 11 3
  0x02f585b3, -- mul 11 11 15
  0x0205d193, -- srli 3 11 32
  0x02059613, -- slli 12 11 32
  0x02065613, -- srli 12 12 32
  0x00b036b3, -- sltu 13 0 11
  0x00303733, -- sltu 14 0 3
  0x00d70733, -- add 14 14 13
  0x00d3f3b3, -- and 7 7 13
  0x0074b023, -- sd 9 7 0
  0x00e4b423, -- sd 9 14 8
  0x00c4b823, -- sd 9 12 16
  0x0034bc23, -- sd 9 3 24
  0x00008067, -- jalr 0 1 0
  0x0051b593, -- sltiu 11 3 5
  0x00523613, -- sltiu 12 4 5
  0x00c5f5b3, -- and 11 11 12
  0x00533613, -- sltiu 12 6 5
  0x00c5f5b3, -- and 11 11 12
  0x0053b613, -- sltiu 12 7 5
  0x00c5f5b3, -- and 11 11 12
  0x0032b613, -- sltiu 12 5 3
  0x00c5f5b3, -- and 11 11 12
  0x00343613, -- sltiu 12 8 3
  0x00c5f5b3, -- and 11 11 12
  0x68058ce3, -- beq 11 0 4734
  0x00218537, -- lui 10 536
  0x0021a4b7, -- lui 9 538
  0x010cb583, -- ld 11 25 16
  0x018cb603, -- ld 12 25 24
  0x003030b3, -- sltu 1 0 3
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x0021b093, -- sltiu 1 3 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53023, -- sd 10 11 0
  0x020cb583, -- ld 11 25 32
  0x028cb603, -- ld 12 25 40
  0x0031b093, -- sltiu 1 3 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0021d093, -- srli 1 3 2
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53423, -- sd 10 11 8
  0x010db583, -- ld 11 27 16
  0x018db603, -- ld 12 27 24
  0x006030b3, -- sltu 1 0 6
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00233093, -- sltiu 1 6 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53823, -- sd 10 11 16
  0x020db583, -- ld 11 27 32
  0x028db603, -- ld 12 27 40
  0x00333093, -- sltiu 1 6 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00235093, -- srli 1 6 2
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53c23, -- sd 10 11 24
  0x010e3583, -- ld 11 28 16
  0x018e3603, -- ld 12 28 24
  0x007030b3, -- sltu 1 0 7
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x0023b093, -- sltiu 1 7 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x02b53823, -- sd 10 11 48
  0x020e3583, -- ld 11 28 32
  0x028e3603, -- ld 12 28 40
  0x0033b093, -- sltiu 1 7 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0023d093, -- srli 1 7 2
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x02b53c23, -- sd 10 11 56
  0x010d3583, -- ld 11 26 16
  0x018d3603, -- ld 12 26 24
  0x004030b3, -- sltu 1 0 4
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00223093, -- sltiu 1 4 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x04b53023, -- sd 10 11 64
  0x020d3583, -- ld 11 26 32
  0x028d3603, -- ld 12 26 40
  0x00323093, -- sltiu 1 4 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00225093, -- srli 1 4 2
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x04b53423, -- sd 10 11 72
  0x0106b583, -- ld 11 13 16
  0x0186b603, -- ld 12 13 24
  0x0012d093, -- srli 1 5 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x005030b3, -- sltu 1 0 5
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00c5e2b3, -- or 5 11 12
  0x02553023, -- sd 10 5 32
  0x02053423, -- sd 10 0 40
  0x01073583, -- ld 11 14 16
  0x01873603, -- ld 12 14 24
  0x00145093, -- srli 1 8 1
  0x401000b3, -- sub 1 0 1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e433, -- or 8 11 12
  0x06853023, -- sd 10 8 96
  0xff84b583, -- ld 11 9 -8
  0xff04b603, -- ld 12 9 -16
  0xfd84b083, -- ld 1 9 -40
  0x06153c23, -- sd 10 1 120
  0x40e60633, -- sub 12 12 14
  0xff060613, -- addi 12 12 -16
  0x00261613, -- slli 12 12 2
  0x00c585b3, -- add 11 11 12
  0x06b53423, -- sd 10 11 104
  0x03f5c593, -- xori 11 11 63
  0x06b53823, -- sd 10 11 112
  0x000cb183, -- ld 3 25 0
  0x000d3203, -- ld 4 26 0
  0x0006b283, -- ld 5 13 0
  0x000db303, -- ld 6 27 0
  0x000e3383, -- ld 7 28 0
  0x0062c433, -- xor 8 5 6
  0x00144413, -- xori 8 8 1
  0x08853023, -- sd 10 8 128
  0x0043c433, -- xor 8 7 4
  0x08853423, -- sd 10 8 136
  0x0072c433, -- xor 8 5 7
  0x0061c3b3, -- xor 7 3 6
  0x000e0493, -- addi 9 28 0
  0x002187b7, -- lui 15 536
  0x020000ef, -- jal 1 r4
  0x08053383, -- ld 7 10 128
  0x08853403, -- ld 8 10 136
  0x01050513, -- addi 10 10 16
  0x000d8493, -- addi 9 27 0
  0x002187b7, -- lui 15 536
  0x008000ef, -- jal 1 r4
  0x9e9fc06f, -- jal 0 481
  0x00053183, -- ld 3 10 0
  0x00853203, -- ld 4 10 8
  0x01053283, -- ld 5 10 16
  0x01853303, -- ld 6 10 24
  0x025185b3, -- mul 11 3 5
  0x0251b633, -- mulhu 12 3 5
  0x026186b3, -- mul 13 3 6
  0x0261b733, -- mulhu 14 3 6
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d70733, -- add 14 14 13
  0x025206b3, -- mul 13 4 5
  0x025231b3, -- mulhu 3 4 5
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d181b3, -- add 3 3 13
  0x00370733, -- add 14 14 3
  0x003731b3, -- sltu 3 14 3
  0x026206b3, -- mul 13 4 6
  0x02623233, -- mulhu 4 4 6
  0x00d70733, -- add 14 14 13
  0x00d736b3, -- sltu 13 14 13
  0x00320233, -- add 4 4 3
  0x00d20233, -- add 4 4 13
  0x08b7b823, -- sd 15 11 144
  0x08c7bc23, -- sd 15 12 152
  0x0ae7b023, -- sd 15 14 160
  0x0a47b423, -- sd 15 4 168
  0x02053183, -- ld 3 10 32
  0x02853203, -- ld 4 10 40
  0x03053283, -- ld 5 10 48
  0x03853303, -- ld 6 10 56
  0x025185b3, -- mul 11 3 5
  0x0251b633, -- mulhu 12 3 5
  0x026186b3, -- mul 13 3 6
  0x0261b733, -- mulhu 14 3 6
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d70733, -- add 14 14 13
  0x025206b3, -- mul 13 4 5
  0x025231b3, -- mulhu 3 4 5
  0x00d60633, -- add 12 12 13
  0x00d636b3, -- sltu 13 12 13
  0x00d181b3, -- add 3 3 13
  0x00370733, -- add 14 14 3
  0x003731b3, -- sltu 3 14 3
  0x026206b3, -- mul 13 4 6
  0x02623233, -- mulhu 4 4 6
  0x00d70733, -- add 14 14 13
  0x00d736b3, -- sltu 13 14 13
  0x00320233, -- add 4 4 3
  0x00d20233, -- add 4 4 13
  0x0907b183, -- ld 3 15 144
  0x0987b283, -- ld 5 15 152
  0x0a07b303, -- ld 6 15 160
  0x0a87b683, -- ld 13 15 168
  0x04839663, -- bne 7 8 diff4
  0x00b181b3, -- add 3 3 11
  0x00b1b5b3, -- sltu 11 3 11
  0x00c282b3, -- add 5 5 12
  0x00c2b633, -- sltu 12 5 12
  0x00b282b3, -- add 5 5 11
  0x00b2b5b3, -- sltu 11 5 11
  0x00c5e5b3, -- or 11 11 12
  0x00e30333, -- add 6 6 14
  0x00e33633, -- sltu 12 6 14
  0x00b30333, -- add 6 6 11
  0x00b335b3, -- sltu 11 6 11
  0x00c5e5b3, -- or 11 11 12
  0x004686b3, -- add 13 13 4
  0x0046b633, -- sltu 12 13 4
  0x00b686b3, -- add 13 13 11
  0x00b6b5b3, -- sltu 11 13 11
  0x00c5e433, -- or 8 11 12
  0x07c0006f, -- jal 0 num4
  0x00b1b7b3, -- sltu 15 3 11
  0x40b181b3, -- sub 3 3 11
  0x00c2b5b3, -- sltu 11 5 12
  0x40c282b3, -- sub 5 5 12
  0x00f2b633, -- sltu 12 5 15
  0x40f282b3, -- sub 5 5 15
  0x00c5e7b3, -- or 15 11 12
  0x00e335b3, -- sltu 11 6 14
  0x40e30333, -- sub 6 6 14
  0x00f33633, -- sltu 12 6 15
  0x40f30333, -- sub 6 6 15
  0x00c5e7b3, -- or 15 11 12
  0x0046b5b3, -- sltu 11 13 4
  0x404686b3, -- sub 13 13 4
  0x00f6b633, -- sltu 12 13 15
  0x40f686b3, -- sub 13 13 15
  0x00c5e7b3, -- or 15 11 12
  0x02078863, -- beq 15 0 numd
  0x403001b3, -- sub 3 0 3
  0x0011b593, -- sltiu 11 3 1
  0xfff2c293, -- xori 5 5 -1
  0x00b282b3, -- add 5 5 11
  0x00b2b5b3, -- sltu 11 5 11
  0xfff34313, -- xori 6 6 -1
  0x00b30333, -- add 6 6 11
  0x00b335b3, -- sltu 11 6 11
  0xfff6c693, -- xori 13 13 -1
  0x00b686b3, -- add 13 13 11
  0x00040393, -- addi 7 8 0
  0x00000413, -- addi 8 0 0
  0x002187b7, -- lui 15 536
  0x0607b603, -- ld 12 15 96
  0x0687b703, -- ld 14 15 104
  0x0707b583, -- ld 11 15 112
  0x0787b203, -- ld 4 15 120
  0x00e1d1b3, -- srl 3 3 14
  0x00129793, -- slli 15 5 1
  0x00b797b3, -- sll 15 15 11
  0x00f181b3, -- add 3 3 15
  0x00e2d2b3, -- srl 5 5 14
  0x00131793, -- slli 15 6 1
  0x00b797b3, -- sll 15 15 11
  0x00f282b3, -- add 5 5 15
  0x00e35333, -- srl 6 6 14
  0x00169793, -- slli 15 13 1
  0x00b797b3, -- sll 15 15 11
  0x00f30333, -- add 6 6 15
  0x00e6d6b3, -- srl 13 13 14
  0x00141793, -- slli 15 8 1
  0x00b797b3, -- sll 15 15 11
  0x00f686b3, -- add 13 13 15
  0x00e45433, -- srl 8 8 14
  0x00e65633, -- srl 12 12 14
  0x0086e7b3, -- or 15 13 8
  0x06079a63, -- bne 15 0 long4
  0x06c37863, -- bgeu 6 12 long4
  0x024181b3, -- mul 3 3 4
  0x02c1b5b3, -- mulhu 11 3 12
  0x40b282b3, -- sub 5 5 11
  0x024282b3, -- mul 5 5 4
  0x0202d693, -- srli 13 5 32
  0x00d03733, -- sltu 14 0 13
  0x005037b3, -- sltu 15 0 5
  0x00f70733, -- add 14 14 15
  0x0201d313, -- srli 6 3 32
  0x0062e7b3, -- or 15 5 6
  0x00f037b3, -- sltu 15 0 15
  0x00f70733, -- add 14 14 15
  0x0037e7b3, -- or 15 15 3
  0x00f037b3, -- sltu 15 0 15
  0x00f70733, -- add 14 14 15
  0x00f3f3b3, -- and 7 7 15
  0x0074b023, -- sd 9 7 0
  0x00e4b423, -- sd 9 14 8
  0x0064bc23, -- sd 9 6 24
  0x02d4b423, -- sd 9 13 40
  0x02019193, -- slli 3 3 32
  0x0201d193, -- srli 3 3 32
  0x0034b823, -- sd 9 3 16
  0x02029293, -- slli 5 5 32
  0x0202d293, -- srli 5 5 32
  0x0254b023, -- sd 9 5 32
  0x00008067, -- jalr 0 1 0
  0x024181b3, -- mul 3 3 4
  0x02c1b5b3, -- mulhu 11 3 12
  0x00b2b733, -- sltu 14 5 11
  0x40b282b3, -- sub 5 5 11
  0x00e337b3, -- sltu 15 6 14
  0x40e30333, -- sub 6 6 14
  0x00f6b733, -- sltu 14 13 15
  0x40f686b3, -- sub 13 13 15
  0x40e40433, -- sub 8 8 14
  0x024282b3, -- mul 5 5 4
  0x02c2b5b3, -- mulhu 11 5 12
  0x00b33733, -- sltu 14 6 11
  0x40b30333, -- sub 6 6 11
  0x00e6b7b3, -- sltu 15 13 14
  0x40e686b3, -- sub 13 13 14
  0x40f40433, -- sub 8 8 15
  0x02430333, -- mul 6 6 4
  0x02c335b3, -- mulhu 11 6 12
  0x00b6b733, -- sltu 14 13 11
  0x40b686b3, -- sub 13 13 11
  0x40e40433, -- sub 8 8 14
  0x024686b3, -- mul 13 13 4
  0x02c6b5b3, -- mulhu 11 13 12
  0x40b40433, -- sub 8 8 11
  0x02440433, -- mul 8 8 4
  0x00803733, -- sltu 14 0 8
  0x0484b823, -- sd 9 8 80
  0x0206d613, -- srli 12 13 32
  0x04c4b423, -- sd 9 12 72
  0x00c467b3, -- or 15 8 12
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x00d7e7b3, -- or 15 15 13
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x02035613, -- srli 12 6 32
  0x02c4bc23, -- sd 9 12 56
  0x00c7e7b3, -- or 15 15 12
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x0067e7b3, -- or 15 15 6
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x0202d613, -- srli 12 5 32
  0x02c4b423, -- sd 9 12 40
  0x00c7e7b3, -- or 15 15 12
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x0057e7b3, -- or 15 15 5
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x0201d613, -- srli 12 3 32
  0x00c4bc23, -- sd 9 12 24
  0x00c7e7b3, -- or 15 15 12
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x0037e7b3, -- or 15 15 3
  0x00f035b3, -- sltu 11 0 15
  0x00b70733, -- add 14 14 11
  0x00b3f3b3, -- and 7 7 11
  0x0074b023, -- sd 9 7 0
  0x00e4b423, -- sd 9 14 8
  0x02019193, -- slli 3 3 32
  0x0201d193, -- srli 3 3 32
  0x0034b823, -- sd 9 3 16
  0x02029293, -- slli 5 5 32
  0x0202d293, -- srli 5 5 32
  0x0254b023, -- sd 9 5 32
  0x02031313, -- slli 6 6 32
  0x02035313, -- srli 6 6 32
  0x0264b823, -- sd 9 6 48
  0x02069693, -- slli 13 13 32
  0x0206d693, -- srli 13 13 32
  0x04d4b023, -- sd 9 13 64
  0x00008067, -- jalr 0 1 0
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0x00829463, -- bne 5 8 b1
  0xb08fe06f, -- jal 0 2342
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x0202b503, -- ld 10 5 32
  0x02033583, -- ld 11 6 32
  0x02b2b023, -- sd 5 11 32
  0x02a33023, -- sd 6 10 32
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0x00829463, -- bne 5 8 b2
  0xaa8fe06f, -- jal 0 2342
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x0202b503, -- ld 10 5 32
  0x02033583, -- ld 11 6 32
  0x02b2b023, -- sd 5 11 32
  0x02a33023, -- sd 6 10 32
  0x0282b503, -- ld 10 5 40
  0x02833583, -- ld 11 6 40
  0x02b2b423, -- sd 5 11 40
  0x02a33423, -- sd 6 10 40
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0x00829463, -- bne 5 8 b3
  0xa38fe06f, -- jal 0 2342
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x0202b503, -- ld 10 5 32
  0x02033583, -- ld 11 6 32
  0x02b2b023, -- sd 5 11 32
  0x02a33023, -- sd 6 10 32
  0x0282b503, -- ld 10 5 40
  0x02833583, -- ld 11 6 40
  0x02b2b423, -- sd 5 11 40
  0x02a33423, -- sd 6 10 40
  0x0302b503, -- ld 10 5 48
  0x03033583, -- ld 11 6 48
  0x02b2b823, -- sd 5 11 48
  0x02a33823, -- sd 6 10 48
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0x00829463, -- bne 5 8 b4
  0x9b8fe06f, -- jal 0 2342
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x0202b503, -- ld 10 5 32
  0x02033583, -- ld 11 6 32
  0x02b2b023, -- sd 5 11 32
  0x02a33023, -- sd 6 10 32
  0x0282b503, -- ld 10 5 40
  0x02833583, -- ld 11 6 40
  0x02b2b423, -- sd 5 11 40
  0x02a33423, -- sd 6 10 40
  0x0302b503, -- ld 10 5 48
  0x03033583, -- ld 11 6 48
  0x02b2b823, -- sd 5 11 48
  0x02a33823, -- sd 6 10 48
  0x0382b503, -- ld 10 5 56
  0x03833583, -- ld 11 6 56
  0x02b2bc23, -- sd 5 11 56
  0x02a33c23, -- sd 6 10 56
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0x00829463, -- bne 5 8 b5
  0x928fe06f, -- jal 0 2342
  0x0002b503, -- ld 10 5 0
  0x00033583, -- ld 11 6 0
  0x00b2b023, -- sd 5 11 0
  0x00a33023, -- sd 6 10 0
  0x0082b503, -- ld 10 5 8
  0x00833583, -- ld 11 6 8
  0x00b2b423, -- sd 5 11 8
  0x00a33423, -- sd 6 10 8
  0x0102b503, -- ld 10 5 16
  0x01033583, -- ld 11 6 16
  0x00b2b823, -- sd 5 11 16
  0x00a33823, -- sd 6 10 16
  0x0182b503, -- ld 10 5 24
  0x01833583, -- ld 11 6 24
  0x00b2bc23, -- sd 5 11 24
  0x00a33c23, -- sd 6 10 24
  0x0202b503, -- ld 10 5 32
  0x02033583, -- ld 11 6 32
  0x02b2b023, -- sd 5 11 32
  0x02a33023, -- sd 6 10 32
  0x0282b503, -- ld 10 5 40
  0x02833583, -- ld 11 6 40
  0x02b2b423, -- sd 5 11 40
  0x02a33423, -- sd 6 10 40
  0x0302b503, -- ld 10 5 48
  0x03033583, -- ld 11 6 48
  0x02b2b823, -- sd 5 11 48
  0x02a33823, -- sd 6 10 48
  0x0382b503, -- ld 10 5 56
  0x03833583, -- ld 11 6 56
  0x02b2bc23, -- sd 5 11 56
  0x02a33c23, -- sd 6 10 56
  0x0402b503, -- ld 10 5 64
  0x04033583, -- ld 11 6 64
  0x04b2b023, -- sd 5 11 64
  0x04a33023, -- sd 6 10 64
  0x009282b3, -- add 5 5 9
  0x00930333, -- add 6 6 9
  0x00829463, -- bne 5 8 b6
  0x888fe06f, -- jal 0 2342
  0x00399513, -- slli 10 19 3
  0x01450533, -- add 10 10 20
  0x00c51513, -- slli 10 10 12
  0x001406b7, -- lui 13 320
  0x00d50533, -- add 10 10 13
  0x00853683, -- ld 13 10 8
  0x0046b6b3, -- sltu 13 13 4
  0xfff68693, -- addi 13 13 -1
  0x01050313, -- addi 6 10 16
  0x01058793, -- addi 15 11 16
  0x00321193, -- slli 3 4 3
  0x006181b3, -- add 3 3 6
  0xff818193, -- addi 3 3 -8
  0x00000713, -- addi 14 0 0
  0x01050293, -- addi 5 10 16
  0x0013f393, -- andi 7 7 1
  0x0013c393, -- xori 7 7 1
  0x06039663, -- bne 7 0 odd
  0x02330c63, -- beq 6 3 ef
  0x00033403, -- ld 8 6 0
  0x0007b483, -- ld 9 15 0
  0x02c484b3, -- mul 9 9 12
  0x40940433, -- sub 8 8 9
  0x00e40433, -- add 8 8 14
  0x001474b3, -- and 9 8 1
  0x00933023, -- sd 6 9 0
  0x42045713, -- srai 14 8 32
  0x00830313, -- addi 6 6 8
  0x00878793, -- addi 15 15 8
  0x00048463, -- beq 9 0 eln
  0x00030293, -- addi 5 6 0
  0xfc3318e3, -- bne 6 3 el
  0x00033403, -- ld 8 6 0
  0x00d47433, -- and 8 8 13
  0x0007b483, -- ld 9 15 0
  0x02c484b3, -- mul 9 9 12
  0x40940433, -- sub 8 8 9
  0x00e40433, -- add 8 8 14
  0x001474b3, -- and 9 8 1
  0x00933023, -- sd 6 9 0
  0x00830313, -- addi 6 6 8
  0x00048463, -- beq 9 0 efn
  0x00030293, -- addi 5 6 0
  0x06c0006f, -- jal 0 epi
  0x02330c63, -- beq 6 3 of
  0x00033403, -- ld 8 6 0
  0x0007b483, -- ld 9 15 0
  0x02c484b3, -- mul 9 9 12
  0x40848433, -- sub 8 9 8
  0x00e40433, -- add 8 8 14
  0x001474b3, -- and 9 8 1
  0x00933023, -- sd 6 9 0
  0x42045713, -- srai 14 8 32
  0x00830313, -- addi 6 6 8
  0x00878793, -- addi 15 15 8
  0x00048463, -- beq 9 0 oln
  0x00030293, -- addi 5 6 0
  0xfc3318e3, -- bne 6 3 ol
  0x00033403, -- ld 8 6 0
  0x00d47433, -- and 8 8 13
  0x0007b483, -- ld 9 15 0
  0x02c484b3, -- mul 9 9 12
  0x40848433, -- sub 8 9 8
  0x00e40433, -- add 8 8 14
  0x001474b3, -- and 9 8 1
  0x00933023, -- sd 6 9 0
  0x00830313, -- addi 6 6 8
  0x00048463, -- beq 9 0 ofn
  0x00030293, -- addi 5 6 0
  0x0040006f, -- jal 0 epi
  0x01050493, -- addi 9 10 16
  0x40928433, -- sub 8 5 9
  0x00345413, -- srli 8 8 3
  0x00853423, -- sd 10 8 8
  0x00053483, -- ld 9 10 0
  0x0074c4b3, -- xor 9 9 7
  0x00803433, -- sltu 8 0 8
  0x0084f4b3, -- and 9 9 8
  0x00953023, -- sd 10 9 0
  0x9c1fd06f, -- jal 0 1988
  0xfff98a13, -- addi 20 19 -1
  0x0020e7b7, -- lui 15 526
  0x0007b023, -- sd 15 0 0
  0x001a0c13, -- addi 24 20 1
  0xce5fd06f, -- jal 0 2194
  0x0020e7b7, -- lui 15 526
  0x0007b683, -- ld 13 15 0
  0x00168593, -- addi 11 13 1
  0x00b7b023, -- sd 15 11 0
  0x00469713, -- slli 14 13 4
  0x00f70733, -- add 14 14 15
  0x41000633, -- sub 12 0 16
  0x00c73823, -- sd 14 12 16
  0x00fa1613, -- slli 12 20 15
  0x001405b7, -- lui 11 320
  0x00b60633, -- add 12 12 11
  0x00c73c23, -- sd 14 12 24
  0xee9fb06f, -- jal 0 288
  0x0020e837, -- lui 16 526
  0x00083883, -- ld 17 16 0
  0x1a088463, -- beq 17 0 out
  0x00489893, -- slli 17 17 4
  0x010888b3, -- add 17 17 16
  0x01080813, -- addi 16 16 16
  0x01088893, -- addi 17 17 16
  0x00ca1b13, -- slli 22 20 12
  0x00f99513, -- slli 10 19 15
  0x01650533, -- add 10 10 22
  0x001407b7, -- lui 15 320
  0x00f50533, -- add 10 10 15
  0x00053283, -- ld 5 10 0
  0x00853603, -- ld 12 10 8
  0x005a1693, -- slli 13 20 5
  0x014686b3, -- add 13 13 20
  0x001a1713, -- slli 14 20 1
  0x00e686b3, -- add 13 13 14
  0x05e68693, -- addi 13 13 94
  0x0056d693, -- srli 13 13 5
  0x01050313, -- addi 6 10 16
  0x00369693, -- slli 13 13 3
  0x00d30733, -- add 14 6 13
  0x00361613, -- slli 12 12 3
  0x00c30633, -- add 12 6 12
  0x00e60863, -- beq 12 14 zd
  0x00063023, -- sd 12 0 0
  0x00860613, -- addi 12 12 8
  0xfee61ce3, -- bne 12 14 zf
  0x00083483, -- ld 9 16 0
  0x00883583, -- ld 11 16 8
  0x016585b3, -- add 11 11 22
  0x0005b383, -- ld 7 11 0
  0x0085b683, -- ld 13 11 8
  0x0053c3b3, -- xor 7 7 5
  0x407003b3, -- sub 7 0 7
  0x0074c4b3, -- xor 9 9 7
  0x407484b3, -- sub 9 9 7
  0x40a587b3, -- sub 15 11 10
  0x01050313, -- addi 6 10 16
  0x00369693, -- slli 13 13 3
  0x006686b3, -- add 13 13 6
  0x02d30263, -- beq 6 13 tn
  0x00033403, -- ld 8 6 0
  0x00f30233, -- add 4 6 15
  0x00023203, -- ld 4 4 0
  0x02448233, -- mul 4 9 4
  0x00440433, -- add 8 8 4
  0x00833023, -- sd 6 8 0
  0x00830313, -- addi 6 6 8
  0xfed312e3, -- bne 6 13 rl
  0x01080813, -- addi 16 16 16
  0xfb1812e3, -- bne 16 17 tl
  0x01050313, -- addi 6 10 16
  0x00000213, -- addi 4 0 0
  0xfff00193, -- addi 3 0 -1
  0x0201d193, -- srli 3 3 32
  0x00033403, -- ld 8 6 0
  0x00440433, -- add 8 8 4
  0x003475b3, -- and 11 8 3
  0x00b33023, -- sd 6 11 0
  0x42045213, -- srai 4 8 32
  0x00830313, -- addi 6 6 8
  0xfee314e3, -- bne 6 14 nl
  0x000227b3, -- slt 15 4 0
  0x01050313, -- addi 6 10 16
  0x02079463, -- bne 15 0 neg
  0x00473023, -- sd 14 4 0
  0x00870613, -- addi 12 14 8
  0x06021e63, -- bne 4 0 len
  0x00070613, -- addi 12 14 0
  0xff863583, -- ld 11 12 -8
  0x06059863, -- bne 11 0 len
  0xff860613, -- addi 12 12 -8
  0xfe661ae3, -- bne 12 6 sc
  0x0640006f, -- jal 0 len
  0x00033583, -- ld 11 6 0
  0x00830313, -- addi 6 6 8
  0x00059c63, -- bne 11 0 fnd
  0xfee31ae3, -- bne 6 14 zs
  0x40400233, -- sub 4 0 4
  0x00473023, -- sd 14 4 0
  0x00870613, -- addi 12 14 8
  0x0440006f, -- jal 0 len
  0x40b185b3, -- sub 11 3 11
  0x00158593, -- addi 11 11 1
  0xfeb33c23, -- sd 6 11 -8
  0x00030613, -- addi 12 6 0
  0x02e30063, -- beq 6 14 top
  0x00033583, -- ld 11 6 0
  0x40b185b3, -- sub 11 3 11
  0x00b33023, -- sd 6 11 0
  0x00830313, -- addi 6 6 8
  0x00058463, -- beq 11 0 cln
  0x00030613, -- addi 12 6 0
  0xfee314e3, -- bne 6 14 cl
  0xfff24213, -- xori 4 4 -1
  0x00473023, -- sd 14 4 0
  0x00020463, -- beq 4 0 len
  0x00870613, -- addi 12 14 8
  0x01050313, -- addi 6 10 16
  0x406606b3, -- sub 13 12 6
  0x0036d693, -- srli 13 13 3
  0x00d53423, -- sd 10 13 8
  0x00f2c2b3, -- xor 5 5 15
  0x00d036b3, -- sltu 13 0 13
  0x00d2f2b3, -- and 5 5 13
  0x00553023, -- sd 10 5 0
  0xafdfd06f, -- jal 0 2194
  0x0020e837, -- lui 16 526
  0x00083883, -- ld 17 16 0
  0x12088463, -- beq 17 0 out
  0x00489893, -- slli 17 17 4
  0x010888b3, -- add 17 17 16
  0x00f99513, -- slli 10 19 15
  0x001007b7, -- lui 15 256
  0x00f50533, -- add 10 10 15
  0x00001b37, -- lui 22 1
  0x000400b7, -- lui 1 64
  0x00053183, -- ld 3 10 0
  0x01650733, -- add 14 10 22
  0x00073203, -- ld 4 14 0
  0x01670733, -- add 14 14 22
  0x00073283, -- ld 5 14 0
  0x01670733, -- add 14 14 22
  0x00073303, -- ld 6 14 0
  0x01670733, -- add 14 14 22
  0x00073383, -- ld 7 14 0
  0x01670733, -- add 14 14 22
  0x00073403, -- ld 8 14 0
  0x01670733, -- add 14 14 22
  0x00073483, -- ld 9 14 0
  0x01670733, -- add 14 14 22
  0x00073583, -- ld 11 14 0
  0x01080813, -- addi 16 16 16
  0x00083603, -- ld 12 16 0
  0x00883683, -- ld 13 16 8
  0x401686b3, -- sub 13 13 1
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f181b3, -- add 3 3 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f20233, -- add 4 4 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f282b3, -- add 5 5 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f30333, -- add 6 6 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f383b3, -- add 7 7 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f40433, -- add 8 8 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f484b3, -- add 9 9 15
  0x016686b3, -- add 13 13 22
  0x0006b783, -- ld 15 13 0
  0x02c787b3, -- mul 15 15 12
  0x00f585b3, -- add 11 11 15
  0xf7181ae3, -- bne 16 17 tl
  0x00353023, -- sd 10 3 0
  0x01650533, -- add 10 10 22
  0x00453023, -- sd 10 4 0
  0x01650533, -- add 10 10 22
  0x00553023, -- sd 10 5 0
  0x01650533, -- add 10 10 22
  0x00653023, -- sd 10 6 0
  0x01650533, -- add 10 10 22
  0x00753023, -- sd 10 7 0
  0x01650533, -- add 10 10 22
  0x00853023, -- sd 10 8 0
  0x01650533, -- add 10 10 22
  0x00953023, -- sd 10 9 0
  0x01650533, -- add 10 10 22
  0x00b53023, -- sd 10 11 0
  0xc0dfb06f, -- jal 0 291
  0x1241ee63, -- bltu 3 4 zero
  0x00321293, -- slli 5 4 3
  0x00b28333, -- add 6 5 11
  0x00a283b3, -- add 7 5 10
  0x00833403, -- ld 8 6 8
  0x00033483, -- ld 9 6 0
  0x0103b603, -- ld 12 7 16
  0x0083b683, -- ld 13 7 8
  0x0003b703, -- ld 14 7 0
  0x00223793, -- sltiu 15 4 2
  0xfff78793, -- addi 15 15 -1
  0x00f4f4b3, -- and 9 9 15
  0x00f77733, -- and 14 14 15
  0x02061613, -- slli 12 12 32
  0x00d60633, -- add 12 12 13
  0x00000293, -- addi 5 0 0
  0x01045693, -- srli 13 8 16
  0x0016b693, -- sltiu 13 13 1
  0x00469693, -- slli 13 13 4
  0x00d41433, -- sll 8 8 13
  0x00d282b3, -- add 5 5 13
  0x01845693, -- srli 13 8 24
  0x0016b693, -- sltiu 13 13 1
  0x00369693, -- slli 13 13 3
  0x00d41433, -- sll 8 8 13
  0x00d282b3, -- add 5 5 13
  0x01c45693, -- srli 13 8 28
  0x0016b693, -- sltiu 13 13 1
  0x00269693, -- slli 13 13 2
  0x00d41433, -- sll 8 8 13
  0x00d282b3, -- add 5 5 13
  0x01e45693, -- srli 13 8 30
  0x0016b693, -- sltiu 13 13 1
  0x00169693, -- slli 13 13 1
  0x00d41433, -- sll 8 8 13
  0x00d282b3, -- add 5 5 13
  0x02000693, -- addi 13 0 32
  0x405686b3, -- sub 13 13 5
  0x00d4d4b3, -- srl 9 9 13
  0x00940433, -- add 8 8 9
  0x00128293, -- addi 5 5 1
  0xfff68693, -- addi 13 13 -1
  0x00561633, -- sll 12 12 5
  0x00d75733, -- srl 14 14 13
  0x00e60633, -- add 12 12 14
  0x02865633, -- divu 12 12 8
  0x00053783, -- ld 15 10 0
  0x00078293, -- addi 5 15 0
  0x01050313, -- addi 6 10 16
  0x01058393, -- addi 7 11 16
  0x00321493, -- slli 9 4 3
  0x006484b3, -- add 9 9 6
  0x40f006b3, -- sub 13 0 15
  0xfff00093, -- addi 1 0 -1
  0x0200d093, -- srli 1 1 32
  0x0003b703, -- ld 14 7 0
  0x02c70733, -- mul 14 14 12
  0x00033403, -- ld 8 6 0
  0x00141413, -- slli 8 8 1
  0x40e40433, -- sub 8 8 14
  0x00d40433, -- add 8 8 13
  0x42045693, -- srai 13 8 32
  0x00830313, -- addi 6 6 8
  0x00838393, -- addi 7 7 8
  0xfc931ee3, -- bne 6 9 lp
  0x00033403, -- ld 8 6 0
  0x00141413, -- slli 8 8 1
  0x00d40433, -- add 8 8 13
  0x00042733, -- slt 14 8 0
  0x40e60633, -- sub 12 12 14
  0x00160393, -- addi 7 12 1
  0x0013d613, -- srli 12 7 1
  0x00c03733, -- sltu 14 0 12
  0x00e2f2b3, -- and 5 5 14
  0x00210537, -- lui 10 528
  0x00553023, -- sd 10 5 0
  0x00e53423, -- sd 10 14 8
  0x00c53823, -- sd 10 12 16
  0x999fb06f, -- jal 0 213
  0x00000613, -- addi 12 0 0
  0x991fb06f, -- jal 0 213
  0x00000c13, -- addi 24 0 0
  0x00cc1513, -- slli 10 24 12
  0x001d27b7, -- lui 15 466
  0x00f50533, -- add 10 10 15
  0x00cc1593, -- slli 11 24 12
  0x001c07b7, -- lui 15 448
  0x00f585b3, -- add 11 11 15
  0x00058613, -- addi 12 11 0
  0x924fc0ef, -- jal 1 707
  0x001c0c13, -- addi 24 24 1
  0xfd2c1ee3, -- bne 24 18 l
  0x8bdfb06f, -- jal 0 172
  0x0071b593, -- sltiu 11 3 7
  0x00723613, -- sltiu 12 4 7
  0x00c5f5b3, -- and 11 11 12
  0x00733613, -- sltiu 12 6 7
  0x00c5f5b3, -- and 11 11 12
  0x0073b613, -- sltiu 12 7 7
  0x00c5f5b3, -- and 11 11 12
  0x0052b613, -- sltiu 12 5 5
  0x00c5f5b3, -- and 11 11 12
  0x00543613, -- sltiu 12 8 5
  0x00c5f5b3, -- and 11 11 12
  0x00059463, -- bne 11 0 wl
  0xf65fe06f, -- jal 0 3683
  0x00218537, -- lui 10 536
  0x010cb583, -- ld 11 25 16
  0x018cb603, -- ld 12 25 24
  0x003030b3, -- sltu 1 0 3
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x0021b093, -- sltiu 1 3 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53023, -- sd 10 11 0
  0x020cb583, -- ld 11 25 32
  0x028cb603, -- ld 12 25 40
  0x0031b093, -- sltiu 1 3 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0041b093, -- sltiu 1 3 4
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53423, -- sd 10 11 8
  0x030cb583, -- ld 11 25 48
  0x038cb603, -- ld 12 25 56
  0x0051b093, -- sltiu 1 3 5
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0061b093, -- sltiu 1 3 6
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53823, -- sd 10 11 16
  0x010db583, -- ld 11 27 16
  0x018db603, -- ld 12 27 24
  0x006030b3, -- sltu 1 0 6
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00233093, -- sltiu 1 6 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x00b53c23, -- sd 10 11 24
  0x020db583, -- ld 11 27 32
  0x028db603, -- ld 12 27 40
  0x00333093, -- sltiu 1 6 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00433093, -- sltiu 1 6 4
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x02b53023, -- sd 10 11 32
  0x030db583, -- ld 11 27 48
  0x038db603, -- ld 12 27 56
  0x00533093, -- sltiu 1 6 5
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00633093, -- sltiu 1 6 6
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x02b53423, -- sd 10 11 40
  0x010e3583, -- ld 11 28 16
  0x018e3603, -- ld 12 28 24
  0x007030b3, -- sltu 1 0 7
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x0023b093, -- sltiu 1 7 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x02b53823, -- sd 10 11 48
  0x020e3583, -- ld 11 28 32
  0x028e3603, -- ld 12 28 40
  0x0033b093, -- sltiu 1 7 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0043b093, -- sltiu 1 7 4
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x02b53c23, -- sd 10 11 56
  0x030e3583, -- ld 11 28 48
  0x038e3603, -- ld 12 28 56
  0x0053b093, -- sltiu 1 7 5
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0063b093, -- sltiu 1 7 6
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x04b53023, -- sd 10 11 64
  0x010d3583, -- ld 11 26 16
  0x018d3603, -- ld 12 26 24
  0x004030b3, -- sltu 1 0 4
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00223093, -- sltiu 1 4 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x04b53423, -- sd 10 11 72
  0x020d3583, -- ld 11 26 32
  0x028d3603, -- ld 12 26 40
  0x00323093, -- sltiu 1 4 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00423093, -- sltiu 1 4 4
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x04b53823, -- sd 10 11 80
  0x030d3583, -- ld 11 26 48
  0x038d3603, -- ld 12 26 56
  0x00523093, -- sltiu 1 4 5
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00623093, -- sltiu 1 4 6
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x04b53c23, -- sd 10 11 88
  0x0106b583, -- ld 11 13 16
  0x0186b603, -- ld 12 13 24
  0x005030b3, -- sltu 1 0 5
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x0022b093, -- sltiu 1 5 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x06b53023, -- sd 10 11 96
  0x0206b583, -- ld 11 13 32
  0x0286b603, -- ld 12 13 40
  0x0032b093, -- sltiu 1 5 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x0042b093, -- sltiu 1 5 4
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x06b53423, -- sd 10 11 104
  0x01073583, -- ld 11 14 16
  0x01873603, -- ld 12 14 24
  0x008030b3, -- sltu 1 0 8
  0x401000b3, -- sub 1 0 1
  0x0015f5b3, -- and 11 11 1
  0x00243093, -- sltiu 1 8 2
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x06b53823, -- sd 10 11 112
  0x02073583, -- ld 11 14 32
  0x02873603, -- ld 12 14 40
  0x00343093, -- sltiu 1 8 3
  0xfff08093, -- addi 1 1 -1
  0x0015f5b3, -- and 11 11 1
  0x00443093, -- sltiu 1 8 4
  0xfff08093, -- addi 1 1 -1
  0x00167633, -- and 12 12 1
  0x02061613, -- slli 12 12 32
  0x00c5e5b3, -- or 11 11 12
  0x06b53c23, -- sd 10 11 120
  0x08053023, -- sd 10 0 128
  0x000cb183, -- ld 3 25 0
  0x000d3203, -- ld 4 26 0
  0x0006b283, -- ld 5 13 0
  0x000db303, -- ld 6 27 0
  0x000e3383, -- ld 7 28 0
  0x0061c433, -- xor 8 3 6
  0x0072c5b3, -- xor 11 5 7
  0x0085c5b3, -- xor 11 11 8
  0x00159593, -- slli 11 11 1
  0x00b46433, -- or 8 8 11
  0x12853823, -- sd 10 8 304
  0x00724633, -- xor 12 4 7
  0x0062c5b3, -- xor 11 5 6
  0x0015c593, -- xori 11 11 1
  0x00c5c5b3, -- xor 11 11 12
  0x00159593, -- slli 11 11 1
  0x00b66633, -- or 12 12 11
  0x12c53c23, -- sd 10 12 312
  0x0021a4b7, -- lui 9 538
  0xff84b583, -- ld 11 9 -8
  0xff04b603, -- ld 12 9 -16
  0xfd84b683, -- ld 13 9 -40
  0x0ad53023, -- sd 10 13 160
  0x40e60633, -- sub 12 12 14
  0xff060613, -- addi 12 12 -16
  0x00261613, -- slli 12 12 2
  0x00c585b3, -- add 11 11 12
  0x0065d613, -- srli 12 11 6
  0x00361613, -- slli 12 12 3
  0x08c53423, -- sd 10 12 136
  0x03f5f693, -- andi 13 11 63
  0x08d53823, -- sd 10 13 144
  0x03f6c713, -- xori 14 13 63
  0x08e53c23, -- sd 10 14 152
  0x00c507b3, -- add 15 10 12
  0x0707b183, -- ld 3 15 112
  0x0787b203, -- ld 4 15 120
  0x00d1d1b3, -- srl 3 3 13
  0x00121293, -- slli 5 4 1
  0x00e292b3, -- sll 5 5 14
  0x0051e1b3, -- or 3 3 5
  0x00d25233, -- srl 4 4 13
  0x0a353423, -- sd 10 3 168
  0x0a453823, -- sd 10 4 176
  0x13053403, -- ld 8 10 304
  0x00050193, -- addi 3 10 0
  0x01850213, -- addi 4 10 24
  0x03050293, -- addi 5 10 48
  0x000e0493, -- addi 9 28 0
  0x024000ef, -- jal 1 rw
  0x00218537, -- lui 10 536
  0x13853403, -- ld 8 10 312
  0x04850193, -- addi 3 10 72
  0x03050213, -- addi 4 10 48
  0x01850293, -- addi 5 10 24
  0x000d8493, -- addi 9 27 0
  0x008000ef, -- jal 1 rw
  0x9adfb06f, -- jal 0 481
  0x002187b7, -- lui 15 536
  0x1487b023, -- sd 15 8 320
  0x0001b303, -- ld 6 3 0
  0x0081b383, -- ld 7 3 8
  0x0101b503, -- ld 10 3 16
  0x00023583, -- ld 11 4 0
  0x00823603, -- ld 12 4 8
  0x01023683, -- ld 13 4 16
  0x02b301b3, -- mul 3 6 11
  0x0a37bc23, -- sd 15 3 184
  0x02b331b3, -- mulhu 3 6 11
  0x02c30733, -- mul 14 6 12
  0x00e181b3, -- add 3 3 14
  0x00e1b233, -- sltu 4 3 14
  0x02b38733, -- mul 14 7 11
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x0c37b023, -- sd 15 3 192
  0x02c33733, -- mulhu 14 6 12
  0x00e201b3, -- add 3 4 14
  0x00e1b233, -- sltu 4 3 14
  0x02b3b733, -- mulhu 14 7 11
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02d30733, -- mul 14 6 13
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02c38733, -- mul 14 7 12
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02b50733, -- mul 14 10 11
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x0c37b423, -- sd 15 3 200
  0x02d33733, -- mulhu 14 6 13
  0x00e201b3, -- add 3 4 14
  0x00e1b233, -- sltu 4 3 14
  0x02c3b733, -- mulhu 14 7 12
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02b53733, -- mulhu 14 10 11
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02d38733, -- mul 14 7 13
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02c50733, -- mul 14 10 12
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x0c37b823, -- sd 15 3 208
  0x02d3b733, -- mulhu 14 7 13
  0x00e201b3, -- add 3 4 14
  0x02c53733, -- mulhu 14 10 12
  0x00e181b3, -- add 3 3 14
  0x02d50733, -- mul 14 10 13
  0x00e181b3, -- add 3 3 14
  0x0c37bc23, -- sd 15 3 216
  0x0607b303, -- ld 6 15 96
  0x0687b383, -- ld 7 15 104
  0x0002b503, -- ld 10 5 0
  0x0082b583, -- ld 11 5 8
  0x0102b603, -- ld 12 5 16
  0x02a301b3, -- mul 3 6 10
  0x0e37b023, -- sd 15 3 224
  0x02a331b3, -- mulhu 3 6 10
  0x02b30733, -- mul 14 6 11
  0x00e181b3, -- add 3 3 14
  0x00e1b233, -- sltu 4 3 14
  0x02a38733, -- mul 14 7 10
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x0e37b423, -- sd 15 3 232
  0x02b33733, -- mulhu 14 6 11
  0x00e201b3, -- add 3 4 14
  0x00e1b233, -- sltu 4 3 14
  0x02a3b733, -- mulhu 14 7 10
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02c30733, -- mul 14 6 12
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02b38733, -- mul 14 7 11
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x0e37b823, -- sd 15 3 240
  0x02c33733, -- mulhu 14 6 12
  0x00e201b3, -- add 3 4 14
  0x00e1b233, -- sltu 4 3 14
  0x02b3b733, -- mulhu 14 7 11
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x02c38733, -- mul 14 7 12
  0x00e181b3, -- add 3 3 14
  0x00e1b433, -- sltu 8 3 14
  0x00820233, -- add 4 4 8
  0x0e37bc23, -- sd 15 3 248
  0x02c3b733, -- mulhu 14 7 12
  0x00e201b3, -- add 3 4 14
  0x1037b023, -- sd 15 3 256
  0x1407b403, -- ld 8 15 320
  0x00247693, -- andi 13 8 2
  0x08069863, -- bne 13 0 subr
  0x0b87b183, -- ld 3 15 184
  0x0e07b203, -- ld 4 15 224
  0x004181b3, -- add 3 3 4
  0x0041b2b3, -- sltu 5 3 4
  0x1037b423, -- sd 15 3 264
  0x0c07b183, -- ld 3 15 192
  0x0e87b203, -- ld 4 15 232
  0x004181b3, -- add 3 3 4
  0x0041b333, -- sltu 6 3 4
  0x005181b3, -- add 3 3 5
  0x0051b3b3, -- sltu 7 3 5
  0x007362b3, -- or 5 6 7
  0x1037b823, -- sd 15 3 272
  0x0c87b183, -- ld 3 15 200
  0x0f07b203, -- ld 4 15 240
  0x004181b3, -- add 3 3 4
  0x0041b333, -- sltu 6 3 4
  0x005181b3, -- add 3 3 5
  0x0051b3b3, -- sltu 7 3 5
  0x007362b3, -- or 5 6 7
  0x1037bc23, -- sd 15 3 280
  0x0d07b183, -- ld 3 15 208
  0x0f87b203, -- ld 4 15 248
  0x004181b3, -- add 3 3 4
  0x0041b333, -- sltu 6 3 4
  0x005181b3, -- add 3 3 5
  0x0051b3b3, -- sltu 7 3 5
  0x007362b3, -- or 5 6 7
  0x1237b023, -- sd 15 3 288
  0x0d87b183, -- ld 3 15 216
  0x1007b203, -- ld 4 15 256
  0x004181b3, -- add 3 3 4
  0x005181b3, -- add 3 3 5
  0x1237b423, -- sd 15 3 296
  0x08c0006f, -- jal 0 sh
  0x0b87b183, -- ld 3 15 184
  0x0e07b203, -- ld 4 15 224
  0x0041b2b3, -- sltu 5 3 4
  0x404181b3, -- sub 3 3 4
  0x1037b423, -- sd 15 3 264
  0x0c07b183, -- ld 3 15 192
  0x0e87b203, -- ld 4 15 232
  0x0041b333, -- sltu 6 3 4
  0x404181b3, -- sub 3 3 4
  0x0051b3b3, -- sltu 7 3 5
  0x405181b3, -- sub 3 3 5
  0x007362b3, -- or 5 6 7
  0x1037b823, -- sd 15 3 272
  0x0c87b183, -- ld 3 15 200
  0x0f07b203, -- ld 4 15 240
  0x0041b333, -- sltu 6 3 4
  0x404181b3, -- sub 3 3 4
  0x0051b3b3, -- sltu 7 3 5
  0x405181b3, -- sub 3 3 5
  0x007362b3, -- or 5 6 7
  0x1037bc23, -- sd 15 3 280
  0x0d07b183, -- ld 3 15 208
  0x0f87b203, -- ld 4 15 248
  0x0041b333, -- sltu 6 3 4
  0x404181b3, -- sub 3 3 4
  0x0051b3b3, -- sltu 7 3 5
  0x405181b3, -- sub 3 3 5
  0x007362b3, -- or 5 6 7
  0x1237b023, -- sd 15 3 288
  0x0d87b183, -- ld 3 15 216
  0x1007b203, -- ld 4 15 256
  0x404181b3, -- sub 3 3 4
  0x405181b3, -- sub 3 3 5
  0x1237b423, -- sd 15 3 296
  0x0887b603, -- ld 12 15 136
  0x0907b683, -- ld 13 15 144
  0x0987b703, -- ld 14 15 152
  0x00f60633, -- add 12 12 15
  0x10863183, -- ld 3 12 264
  0x11063203, -- ld 4 12 272
  0x11863283, -- ld 5 12 280
  0x12063303, -- ld 6 12 288
  0x00d1d1b3, -- srl 3 3 13
  0x00121393, -- slli 7 4 1
  0x00e393b3, -- sll 7 7 14
  0x0071e1b3, -- or 3 3 7
  0x00d25233, -- srl 4 4 13
  0x00129393, -- slli 7 5 1
  0x00e393b3, -- sll 7 7 14
  0x00726233, -- or 4 4 7
  0x00d2d2b3, -- srl 5 5 13
  0x00131393, -- slli 7 6 1
  0x00e393b3, -- sll 7 7 14
  0x0072e2b3, -- or 5 5 7
  0x0a07b503, -- ld 10 15 160
  0x0a87b583, -- ld 11 15 168
  0x0b07b603, -- ld 12 15 176
  0x02a181b3, -- mul 3 3 10
  0x02b1b333, -- mulhu 6 3 11
  0x02c183b3, -- mul 7 3 12
  0x02c1b6b3, -- mulhu 13 3 12
  0x00623733, -- sltu 14 4 6
  0x40620233, -- sub 4 4 6
  0x00723333, -- sltu 6 4 7
  0x40720233, -- sub 4 4 7
  0x00670733, -- add 14 14 6
  0x00d70733, -- add 14 14 13
  0x40e282b3, -- sub 5 5 14
  0x02a20233, -- mul 4 4 10
  0x02b23333, -- mulhu 6 4 11
  0x02c203b3, -- mul 7 4 12
  0x00730333, -- add 6 6 7
  0x406282b3, -- sub 5 5 6
  0x02a282b3, -- mul 5 5 10
  0x43f2d313, -- srai 6 5 63
  0x0061c1b3, -- xor 3 3 6
  0x00624233, -- xor 4 4 6
  0x0062c2b3, -- xor 5 5 6
  0x406003b3, -- sub 7 0 6
  0x007181b3, -- add 3 3 7
  0x0071b6b3, -- sltu 13 3 7
  0x00d20233, -- add 4 4 13
  0x00d236b3, -- sltu 13 4 13
  0x00d282b3, -- add 5 5 13
  0x00147413, -- andi 8 8 1
  0x00744433, -- xor 8 8 7
  0x0202d313, -- srli 6 5 32
  0x00603733, -- sltu 14 0 6
  0x0264bc23, -- sd 9 6 56
  0x005036b3, -- sltu 13 0 5
  0x00d70733, -- add 14 14 13
  0x02025313, -- srli 6 4 32
  0x0062e3b3, -- or 7 5 6
  0x007036b3, -- sltu 13 0 7
  0x00d70733, -- add 14 14 13
  0x0264b423, -- sd 9 6 40
  0x0042e3b3, -- or 7 5 4
  0x007036b3, -- sltu 13 0 7
  0x00d70733, -- add 14 14 13
  0x0201d313, -- srli 6 3 32
  0x0063e3b3, -- or 7 7 6
  0x007036b3, -- sltu 13 0 7
  0x00d70733, -- add 14 14 13
  0x0064bc23, -- sd 9 6 24
  0x0033e3b3, -- or 7 7 3
  0x007036b3, -- sltu 13 0 7
  0x00d70733, -- add 14 14 13
  0x00d47433, -- and 8 8 13
  0x0084b023, -- sd 9 8 0
  0x00e4b423, -- sd 9 14 8
  0x02019193, -- slli 3 3 32
  0x0201d193, -- srli 3 3 32
  0x0034b823, -- sd 9 3 16
  0x02021213, -- slli 4 4 32
  0x02025213, -- srli 4 4 32
  0x0244b023, -- sd 9 4 32
  0x02029293, -- slli 5 5 32
  0x0202d293, -- srli 5 5 32
  0x0254b823, -- sd 9 5 48
  0x00008067 -- jalr 0 1 0
]

def image : Image := ⟨code, []⟩

def dimension_oneIndex : Nat := 3
def mainIndex : Nat := 8
def lll_outerIndex : Nat := 172
def outputIndex : Nat := 489
def failureIndex : Nat := 514
def copyIndex : Nat := 520
def normalizeIndex : Nat := 552
def compare_absIndex : Nat := 566
def signed_addIndex : Nat := 590
def mulIndex : Nat := 707
def limb_row_blockIndex : Nat := 756
def shift_oneIndex : Nat := 798
def limb_shift_blockIndex : Nat := 812
def divIndex : Nat := 836

theorem image_valid : image.Valid riscvBuffers := by decide

theorem code_decodes : code.all (fun word => (decodeInstruction word).isSome) = true := by decide

end HermiteSVP.RiscvCandidate.Program
