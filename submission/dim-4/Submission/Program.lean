import RiscvMachine

namespace HermiteSVP.Dim4.Prog

open HermiteSVP.Riscv RiscvZkvm.Rv64

/-! Auto-generated v3 hyper-fast 4D Bareiss-LLL (delta=1/2) RV64IM image (`710` instructions, `512` B scratch). -/

def OFF_B : Nat := 0
def OFF_M : Nat := 128
def OFF_TMP0 : Nat := 448
def OFF_TMP1 : Nat := 480
def OFF_BEST : Nat := 128
def OFF_W : Nat := 160
def SCRATCH_BYTES : Nat := 512

def L_load_r : Nat := 5
def L_load_c : Nat := 8
def L_lll_loop : Nat := 19
def L_gram_r : Nat := 21
def L_gram_c : Nat := 22
def L_bar_p : Nat := 52
def L_bar_r : Nat := 57
def L_bar_c : Nat := 63
def L_bar_gen : Nat := 86
def L_bar_c_next : Nat := 104
def L_sr_l : Nat := 112
def L_sr_m_loop : Nat := 158
def L_sr_next : Nat := 170
def L_lov_mul_dm1 : Nat := 187
def L_lov_add_nu2 : Nat := 194
def L_swap_loop : Nat := 264
def L_lov_pass : Nat := 277
def L_k1_out : Nat := 279
def L_write_ptr_out : Nat := 280
def L_out_loop : Nat := 281
def L_tri_ptr : Nat := 290
def L_i256_add : Nat := 298
def L_i256_sub : Nat := 325
def L_i256_lt : Nat := 352
def L_lt_lo : Nat := 357
def L_lt_loop : Nat := 360
def L_lt_diff : Nat := 369
def L_i256_mul : Nat := 371
def L_udiv248_r31 : Nat := 429
def L_ud_tier2 : Nat := 435
def L_ud_r26_6 : Nat := 452
def L_ud_r26_start : Nat := 461
def L_ud_r26_loop : Nat := 462
def L_ud_tier3 : Nat := 482
def L_ud_s32 : Nat := 488
def L_ud_s64 : Nat := 493
def L_ud_norm : Nat := 495
def L_ud_n_48 : Nat := 499
def L_ud_n_40 : Nat := 503
def L_ud_n_36 : Nat := 507
def L_ud_n_34 : Nat := 511
def L_ud_n_33 : Nat := 515
def L_ud_n_32 : Nat := 519
def L_ud_chk4 : Nat := 531
def L_ud_chk7 : Nat := 543
def L_ud_8dig : Nat := 557
def L_ud_init_r : Nat := 568
def L_ud_loop : Nat := 571
def L_ud_rhi_sh : Nat := 598
def L_ud_qhat : Nat := 603
def L_ud_mul_p : Nat := 609
def L_ud_store_q : Nat := 639
def L_i256_div_exact : Nat := 643
def L_i256_round_div : Nat := 645
def L_i256_sdiv : Nat := 646
def L_sdiv_abs_done : Nat := 666
def L_sdiv_call : Nat := 691
def L_sdiv_store : Nat := 704

def CODE_LEN : Nat := 710

def chunk_0 : List (BitVec 32) := [
  0x00078413#32, --   0: ADDI ('s0', 'a5', 0)
  0x00060493#32, --   1: ADDI ('s1', 'a2', 0)
  0x00058913#32, --   2: ADDI ('s2', 'a1', 0)
  0x00850293#32, --   3: ADDI ('t0', 'a0', 8)
  0x00000313#32, --   4: ADDI ('t1', 'zero', 0)
  0x00000393#32, --   5: ADDI ('t2', 'zero', 0) [load_r]
  0x00331e13#32, --   6: SLLI ('t3', 't1', 3)
  0x01c40e33#32, --   7: ADD ('t3', 's0', 't3')
  0x0002be83#32, --   8: LD ('t4', 't0', 0) [load_c]
  0x01de3023#32, --   9: SD ('t4', 't3', 0)
  0x00828293#32, --  10: ADDI ('t0', 't0', 8)
  0x020e0e13#32, --  11: ADDI ('t3', 't3', 32)
  0x00138393#32, --  12: ADDI ('t2', 't2', 1)
  0xfe93c6e3#32, --  13: BLT ('t2', 's1', 'load_c')
  0x00130313#32, --  14: ADDI ('t1', 't1', 1)
  0xfc934ce3#32, --  15: BLT ('t1', 's1', 'load_r')
  0x00100293#32, --  16: ADDI ('t0', 'zero', 1)
  0x40548c63#32, --  17: BEQ ('s1', 't0', 'k1_out')
  0x00100993#32, --  18: ADDI ('s3', 'zero', 1)
  0x08040f13#32, --  19: ADDI ('t5', 's0', 128) [lll_loop]
  0x00000a13#32, --  20: ADDI ('s4', 'zero', 0)
  0x00000a93#32, --  21: ADDI ('s5', 'zero', 0) [gram_r]
  0x005a1293#32, --  22: SLLI ('t0', 's4', 5) [gram_c]
  0x005402b3#32, --  23: ADD ('t0', 's0', 't0')
  0x005a9313#32, --  24: SLLI ('t1', 's5', 5)
  0x00640333#32, --  25: ADD ('t1', 's0', 't1')
  0x0002be03#32, --  26: LD ('t3', 't0', 0)
  0x00033e83#32, --  27: LD ('t4', 't1', 0)
  0x03de03b3#32, --  28: MUL ('t2', 't3', 't4')
  0x0082be03#32, --  29: LD ('t3', 't0', 8)
  0x00833e83#32, --  30: LD ('t4', 't1', 8)
  0x03de0e33#32, --  31: MUL ('t3', 't3', 't4')
  0x01c383b3#32, --  32: ADD ('t2', 't2', 't3')
  0x0102be03#32, --  33: LD ('t3', 't0', 16)
  0x01033e83#32, --  34: LD ('t4', 't1', 16)
  0x03de0e33#32, --  35: MUL ('t3', 't3', 't4')
  0x01c383b3#32, --  36: ADD ('t2', 't2', 't3')
  0x0182be03#32, --  37: LD ('t3', 't0', 24)
  0x01833e83#32, --  38: LD ('t4', 't1', 24)
  0x03de0e33#32, --  39: MUL ('t3', 't3', 't4')
  0x01c383b3#32, --  40: ADD ('t2', 't2', 't3')
  0x007f3023#32, --  41: SD ('t2', 't5', 0)
  0x43f3de13#32, --  42: SRAI ('t3', 't2', 63)
  0x01cf3423#32, --  43: SD ('t3', 't5', 8)
  0x01cf3823#32, --  44: SD ('t3', 't5', 16)
  0x01cf3c23#32, --  45: SD ('t3', 't5', 24)
  0x020f0f13#32, --  46: ADDI ('t5', 't5', 32)
  0x001a8a93#32, --  47: ADDI ('s5', 's5', 1)
  0xf95a5ce3#32, --  48: BGE ('s4', 's5', 'gram_c')
  0x001a0a13#32, --  49: ADDI ('s4', 's4', 1)
  0xf949d6e3#32, --  50: BGE ('s3', 's4', 'gram_r')
  0x00000a13#32, --  51: ADDI ('s4', 'zero', 0)
  0x000a0513#32, --  52: ADDI ('a0', 's4', 0) [bar_p]
  0x000a0593#32, --  53: ADDI ('a1', 's4', 0)
  0x3b0000ef#32, --  54: JAL ('ra', 'tri_ptr')
  0x00050b93#32, --  55: ADDI ('s7', 'a0', 0)
  0x001a0a93#32, --  56: ADDI ('s5', 's4', 1)
  0x000a8513#32, --  57: ADDI ('a0', 's5', 0) [bar_r]
  0x000a0593#32, --  58: ADDI ('a1', 's4', 0)
  0x39c000ef#32, --  59: JAL ('ra', 'tri_ptr')
  0x00050c93#32, --  60: ADDI ('s9', 'a0', 0)
  0x020c8c13#32, --  61: ADDI ('s8', 's9', 32)
  0x001a0b13#32, --  62: ADDI ('s6', 's4', 1)
  0x000b0513#32 --  63: ADDI ('a0', 's6', 0) [bar_c]
]

def chunk_1 : List (BitVec 32) := [
  0x000a0593#32, --  64: ADDI ('a1', 's4', 0)
  0x384000ef#32, --  65: JAL ('ra', 'tri_ptr')
  0x00050613#32, --  66: ADDI ('a2', 'a0', 0)
  0x040a1663#32, --  67: BNE ('s4', 'zero', 'bar_gen')
  0x000bb283#32, --  68: LD ('t0', 's7', 0)
  0x000c3303#32, --  69: LD ('t1', 's8', 0)
  0x026283b3#32, --  70: MUL ('t2', 't0', 't1')
  0x02629e33#32, --  71: MULH ('t3', 't0', 't1')
  0x000cb283#32, --  72: LD ('t0', 's9', 0)
  0x00063303#32, --  73: LD ('t1', 'a2', 0)
  0x02628eb3#32, --  74: MUL ('t4', 't0', 't1')
  0x02629f33#32, --  75: MULH ('t5', 't0', 't1')
  0x01d3bfb3#32, --  76: SLTU ('t6', 't2', 't4')
  0x41d383b3#32, --  77: SUB ('t2', 't2', 't4')
  0x41ee0e33#32, --  78: SUB ('t3', 't3', 't5')
  0x41fe0e33#32, --  79: SUB ('t3', 't3', 't6')
  0x43fe5e93#32, --  80: SRAI ('t4', 't3', 63)
  0x007c3023#32, --  81: SD ('t2', 's8', 0)
  0x01cc3423#32, --  82: SD ('t3', 's8', 8)
  0x01dc3823#32, --  83: SD ('t4', 's8', 16)
  0x01dc3c23#32, --  84: SD ('t4', 's8', 24)
  0x04c0006f#32, --  85: JAL ('zero', 'bar_c_next')
  0x1e040513#32, --  86: ADDI ('a0', 's0', 480) [bar_gen]
  0x000c8593#32, --  87: ADDI ('a1', 's9', 0)
  0x46c000ef#32, --  88: JAL ('ra', 'i256_mul')
  0x1c040513#32, --  89: ADDI ('a0', 's0', 448)
  0x000b8593#32, --  90: ADDI ('a1', 's7', 0)
  0x000c0613#32, --  91: ADDI ('a2', 's8', 0)
  0x45c000ef#32, --  92: JAL ('ra', 'i256_mul')
  0x1c040513#32, --  93: ADDI ('a0', 's0', 448)
  0x1c040593#32, --  94: ADDI ('a1', 's0', 448)
  0x1e040613#32, --  95: ADDI ('a2', 's0', 480)
  0x394000ef#32, --  96: JAL ('ra', 'i256_sub')
  0xfffa0513#32, --  97: ADDI ('a0', 's4', -1)
  0xfffa0593#32, --  98: ADDI ('a1', 's4', -1)
  0x2fc000ef#32, --  99: JAL ('ra', 'tri_ptr')
  0x00050613#32, -- 100: ADDI ('a2', 'a0', 0)
  0x000c0513#32, -- 101: ADDI ('a0', 's8', 0)
  0x1c040593#32, -- 102: ADDI ('a1', 's0', 448)
  0x071000ef#32, -- 103: JAL ('ra', 'i256_div_exact')
  0x020c0c13#32, -- 104: ADDI ('s8', 's8', 32) [bar_c_next]
  0x001b0b13#32, -- 105: ADDI ('s6', 's6', 1)
  0xf56adae3#32, -- 106: BGE ('s5', 's6', 'bar_c')
  0x001a8a93#32, -- 107: ADDI ('s5', 's5', 1)
  0xf359dae3#32, -- 108: BGE ('s3', 's5', 'bar_r')
  0x001a0a13#32, -- 109: ADDI ('s4', 's4', 1)
  0xf13a4ce3#32, -- 110: BLT ('s4', 's3', 'bar_p')
  0xfff98a13#32, -- 111: ADDI ('s4', 's3', -1)
  0x00098513#32, -- 112: ADDI ('a0', 's3', 0) [sr_l]
  0x000a0593#32, -- 113: ADDI ('a1', 's4', 0)
  0x2c0000ef#32, -- 114: JAL ('ra', 'tri_ptr')
  0x00050b93#32, -- 115: ADDI ('s7', 'a0', 0)
  0x000a0513#32, -- 116: ADDI ('a0', 's4', 0)
  0x000a0593#32, -- 117: ADDI ('a1', 's4', 0)
  0x2b0000ef#32, -- 118: JAL ('ra', 'tri_ptr')
  0x00050613#32, -- 119: ADDI ('a2', 'a0', 0)
  0x1c040513#32, -- 120: ADDI ('a0', 's0', 448)
  0x000b8593#32, -- 121: ADDI ('a1', 's7', 0)
  0x02d000ef#32, -- 122: JAL ('ra', 'i256_round_div')
  0x0a050e63#32, -- 123: BEQ ('a0', 'zero', 'sr_next')
  0x00050a93#32, -- 124: ADDI ('s5', 'a0', 0)
  0x00599293#32, -- 125: SLLI ('t0', 's3', 5)
  0x005402b3#32, -- 126: ADD ('t0', 's0', 't0')
  0x005a1313#32 -- 127: SLLI ('t1', 's4', 5)
]

def chunk_2 : List (BitVec 32) := [
  0x00640333#32, -- 128: ADD ('t1', 's0', 't1')
  0x0002be03#32, -- 129: LD ('t3', 't0', 0)
  0x00033e83#32, -- 130: LD ('t4', 't1', 0)
  0x03da8eb3#32, -- 131: MUL ('t4', 's5', 't4')
  0x41de0e33#32, -- 132: SUB ('t3', 't3', 't4')
  0x01c2b023#32, -- 133: SD ('t3', 't0', 0)
  0x0082be03#32, -- 134: LD ('t3', 't0', 8)
  0x00833e83#32, -- 135: LD ('t4', 't1', 8)
  0x03da8eb3#32, -- 136: MUL ('t4', 's5', 't4')
  0x41de0e33#32, -- 137: SUB ('t3', 't3', 't4')
  0x01c2b423#32, -- 138: SD ('t3', 't0', 8)
  0x0102be03#32, -- 139: LD ('t3', 't0', 16)
  0x01033e83#32, -- 140: LD ('t4', 't1', 16)
  0x03da8eb3#32, -- 141: MUL ('t4', 's5', 't4')
  0x41de0e33#32, -- 142: SUB ('t3', 't3', 't4')
  0x01c2b823#32, -- 143: SD ('t3', 't0', 16)
  0x0182be03#32, -- 144: LD ('t3', 't0', 24)
  0x01833e83#32, -- 145: LD ('t4', 't1', 24)
  0x03da8eb3#32, -- 146: MUL ('t4', 's5', 't4')
  0x41de0e33#32, -- 147: SUB ('t3', 't3', 't4')
  0x01c2bc23#32, -- 148: SD ('t3', 't0', 24)
  0x00098513#32, -- 149: ADDI ('a0', 's3', 0)
  0x00000593#32, -- 150: ADDI ('a1', 'zero', 0)
  0x22c000ef#32, -- 151: JAL ('ra', 'tri_ptr')
  0x00050b93#32, -- 152: ADDI ('s7', 'a0', 0)
  0x000a0513#32, -- 153: ADDI ('a0', 's4', 0)
  0x00000593#32, -- 154: ADDI ('a1', 'zero', 0)
  0x21c000ef#32, -- 155: JAL ('ra', 'tri_ptr')
  0x00050c13#32, -- 156: ADDI ('s8', 'a0', 0)
  0x00000b13#32, -- 157: ADDI ('s6', 'zero', 0)
  0x1e040513#32, -- 158: ADDI ('a0', 's0', 480) [sr_m_loop]
  0x1c040593#32, -- 159: ADDI ('a1', 's0', 448)
  0x000c0613#32, -- 160: ADDI ('a2', 's8', 0)
  0x348000ef#32, -- 161: JAL ('ra', 'i256_mul')
  0x000b8513#32, -- 162: ADDI ('a0', 's7', 0)
  0x000b8593#32, -- 163: ADDI ('a1', 's7', 0)
  0x1e040613#32, -- 164: ADDI ('a2', 's0', 480)
  0x280000ef#32, -- 165: JAL ('ra', 'i256_sub')
  0x020b8b93#32, -- 166: ADDI ('s7', 's7', 32)
  0x020c0c13#32, -- 167: ADDI ('s8', 's8', 32)
  0x001b0b13#32, -- 168: ADDI ('s6', 's6', 1)
  0xfd6a5ae3#32, -- 169: BGE ('s4', 's6', 'sr_m_loop')
  0xfffa0a13#32, -- 170: ADDI ('s4', 's4', -1) [sr_next]
  0xf00a5ae3#32, -- 171: BGE ('s4', 'zero', 'sr_l')
  0x00098513#32, -- 172: ADDI ('a0', 's3', 0)
  0x00098593#32, -- 173: ADDI ('a1', 's3', 0)
  0x1d0000ef#32, -- 174: JAL ('ra', 'tri_ptr')
  0x00050b93#32, -- 175: ADDI ('s7', 'a0', 0)
  0x00100293#32, -- 176: ADDI ('t0', 'zero', 1)
  0x02599463#32, -- 177: BNE ('s3', 't0', 'lov_mul_dm1')
  0x000bb283#32, -- 178: LD ('t0', 's7', 0)
  0x1c543023#32, -- 179: SD ('t0', 's0', 448)
  0x008bb283#32, -- 180: LD ('t0', 's7', 8)
  0x1c543423#32, -- 181: SD ('t0', 's0', 456)
  0x010bb283#32, -- 182: LD ('t0', 's7', 16)
  0x1c543823#32, -- 183: SD ('t0', 's0', 464)
  0x018bb283#32, -- 184: LD ('t0', 's7', 24)
  0x1c543c23#32, -- 185: SD ('t0', 's0', 472)
  0x0200006f#32, -- 186: JAL ('zero', 'lov_add_nu2')
  0xffe98513#32, -- 187: ADDI ('a0', 's3', -2) [lov_mul_dm1]
  0xffe98593#32, -- 188: ADDI ('a1', 's3', -2)
  0x194000ef#32, -- 189: JAL ('ra', 'tri_ptr')
  0x00050613#32, -- 190: ADDI ('a2', 'a0', 0)
  0x1c040513#32 -- 191: ADDI ('a0', 's0', 448)
]

def chunk_3 : List (BitVec 32) := [
  0x000b8593#32, -- 192: ADDI ('a1', 's7', 0)
  0x2c8000ef#32, -- 193: JAL ('ra', 'i256_mul')
  0x00098513#32, -- 194: ADDI ('a0', 's3', 0) [lov_add_nu2]
  0xfff98593#32, -- 195: ADDI ('a1', 's3', -1)
  0x178000ef#32, -- 196: JAL ('ra', 'tri_ptr')
  0x00050b93#32, -- 197: ADDI ('s7', 'a0', 0)
  0x1e040513#32, -- 198: ADDI ('a0', 's0', 480)
  0x000b8593#32, -- 199: ADDI ('a1', 's7', 0)
  0x000b8613#32, -- 200: ADDI ('a2', 's7', 0)
  0x2a8000ef#32, -- 201: JAL ('ra', 'i256_mul')
  0x1c040513#32, -- 202: ADDI ('a0', 's0', 448)
  0x1c040593#32, -- 203: ADDI ('a1', 's0', 448)
  0x1e040613#32, -- 204: ADDI ('a2', 's0', 480)
  0x174000ef#32, -- 205: JAL ('ra', 'i256_add')
  0x1c043283#32, -- 206: LD ('t0', 's0', 448)
  0x1c843303#32, -- 207: LD ('t1', 's0', 456)
  0x1d043383#32, -- 208: LD ('t2', 's0', 464)
  0x1d843e03#32, -- 209: LD ('t3', 's0', 472)
  0x008e1e13#32, -- 210: SLLI ('t3', 't3', 8)
  0x0383de93#32, -- 211: SRLI ('t4', 't2', 56)
  0x01de6e33#32, -- 212: OR ('t3', 't3', 't4')
  0x1dc43c23#32, -- 213: SD ('t3', 's0', 472)
  0x00839393#32, -- 214: SLLI ('t2', 't2', 8)
  0x03835e93#32, -- 215: SRLI ('t4', 't1', 56)
  0x01d3e3b3#32, -- 216: OR ('t2', 't2', 't4')
  0x1c743823#32, -- 217: SD ('t2', 's0', 464)
  0x00831313#32, -- 218: SLLI ('t1', 't1', 8)
  0x0382de93#32, -- 219: SRLI ('t4', 't0', 56)
  0x01d36333#32, -- 220: OR ('t1', 't1', 't4')
  0x1c643423#32, -- 221: SD ('t1', 's0', 456)
  0x00829293#32, -- 222: SLLI ('t0', 't0', 8)
  0x1c543023#32, -- 223: SD ('t0', 's0', 448)
  0xfff98513#32, -- 224: ADDI ('a0', 's3', -1)
  0xfff98593#32, -- 225: ADDI ('a1', 's3', -1)
  0x100000ef#32, -- 226: JAL ('ra', 'tri_ptr')
  0x00050b93#32, -- 227: ADDI ('s7', 'a0', 0)
  0x1e040513#32, -- 228: ADDI ('a0', 's0', 480)
  0x000b8593#32, -- 229: ADDI ('a1', 's7', 0)
  0x000b8613#32, -- 230: ADDI ('a2', 's7', 0)
  0x230000ef#32, -- 231: JAL ('ra', 'i256_mul')
  0x1e043283#32, -- 232: LD ('t0', 's0', 480)
  0x1e843303#32, -- 233: LD ('t1', 's0', 488)
  0x1f043383#32, -- 234: LD ('t2', 's0', 496)
  0x1f843e03#32, -- 235: LD ('t3', 's0', 504)
  0x006e1e13#32, -- 236: SLLI ('t3', 't3', 6)
  0x03a3de93#32, -- 237: SRLI ('t4', 't2', 58)
  0x01de6e33#32, -- 238: OR ('t3', 't3', 't4')
  0x09c43c23#32, -- 239: SD ('t3', 's0', 152)
  0x00639393#32, -- 240: SLLI ('t2', 't2', 6)
  0x03a35e93#32, -- 241: SRLI ('t4', 't1', 58)
  0x01d3e3b3#32, -- 242: OR ('t2', 't2', 't4')
  0x08743823#32, -- 243: SD ('t2', 's0', 144)
  0x00631313#32, -- 244: SLLI ('t1', 't1', 6)
  0x03a2de93#32, -- 245: SRLI ('t4', 't0', 58)
  0x01d36333#32, -- 246: OR ('t1', 't1', 't4')
  0x08643423#32, -- 247: SD ('t1', 's0', 136)
  0x00629293#32, -- 248: SLLI ('t0', 't0', 6)
  0x08543023#32, -- 249: SD ('t0', 's0', 128)
  0x1e040513#32, -- 250: ADDI ('a0', 's0', 480)
  0x1e040593#32, -- 251: ADDI ('a1', 's0', 480)
  0x08040613#32, -- 252: ADDI ('a2', 's0', 128)
  0x0b4000ef#32, -- 253: JAL ('ra', 'i256_add')
  0x1c040513#32, -- 254: ADDI ('a0', 's0', 448)
  0x1e040593#32 -- 255: ADDI ('a1', 's0', 480)
]

def chunk_4 : List (BitVec 32) := [
  0x180000ef#32, -- 256: JAL ('ra', 'i256_lt')
  0x04050863#32, -- 257: BEQ ('a0', 'zero', 'lov_pass')
  0xfff98293#32, -- 258: ADDI ('t0', 's3', -1)
  0x00529293#32, -- 259: SLLI ('t0', 't0', 5)
  0x005402b3#32, -- 260: ADD ('t0', 's0', 't0')
  0x00599313#32, -- 261: SLLI ('t1', 's3', 5)
  0x00640333#32, -- 262: ADD ('t1', 's0', 't1')
  0x00400393#32, -- 263: ADDI ('t2', 'zero', 4)
  0x0002be03#32, -- 264: LD ('t3', 't0', 0) [swap_loop]
  0x00033e83#32, -- 265: LD ('t4', 't1', 0)
  0x01d2b023#32, -- 266: SD ('t4', 't0', 0)
  0x01c33023#32, -- 267: SD ('t3', 't1', 0)
  0x00828293#32, -- 268: ADDI ('t0', 't0', 8)
  0x00830313#32, -- 269: ADDI ('t1', 't1', 8)
  0xfff38393#32, -- 270: ADDI ('t2', 't2', -1)
  0xfe0392e3#32, -- 271: BNE ('t2', 'zero', 'swap_loop')
  0xfff98993#32, -- 272: ADDI ('s3', 's3', -1)
  0x00100293#32, -- 273: ADDI ('t0', 'zero', 1)
  0xc059d2e3#32, -- 274: BGE ('s3', 't0', 'lll_loop')
  0x00100993#32, -- 275: ADDI ('s3', 'zero', 1)
  0xbfdff06f#32, -- 276: JAL ('zero', 'lll_loop')
  0x00198993#32, -- 277: ADDI ('s3', 's3', 1) [lov_pass]
  0xbe99cae3#32, -- 278: BLT ('s3', 's1', 'lll_loop')
  0x00040293#32, -- 279: ADDI ('t0', 's0', 0) [k1_out]
  0x00000313#32, -- 280: ADDI ('t1', 'zero', 0) [write_ptr_out]
  0x0002b383#32, -- 281: LD ('t2', 't0', 0) [out_loop]
  0x00793023#32, -- 282: SD ('t2', 's2', 0)
  0x00828293#32, -- 283: ADDI ('t0', 't0', 8)
  0x00890913#32, -- 284: ADDI ('s2', 's2', 8)
  0x00130313#32, -- 285: ADDI ('t1', 't1', 1)
  0xfe9346e3#32, -- 286: BLT ('t1', 's1', 'out_loop')
  0x00100293#32, -- 287: ADDI ('t0', 'zero', 1)
  0x00000513#32, -- 288: ADDI ('a0', 'zero', 0)
  0x00000073#32, -- 289: ECALL ()
  0x00150293#32, -- 290: ADDI ('t0', 'a0', 1) [tri_ptr]
  0x02a282b3#32, -- 291: MUL ('t0', 't0', 'a0')
  0x0012d293#32, -- 292: SRLI ('t0', 't0', 1)
  0x00b282b3#32, -- 293: ADD ('t0', 't0', 'a1')
  0x00529293#32, -- 294: SLLI ('t0', 't0', 5)
  0x08028293#32, -- 295: ADDI ('t0', 't0', 128)
  0x00540533#32, -- 296: ADD ('a0', 's0', 't0')
  0x00008067#32, -- 297: JALR ('zero', 'ra', 0)
  0x0005b283#32, -- 298: LD ('t0', 'a1', 0) [i256_add]
  0x00063303#32, -- 299: LD ('t1', 'a2', 0)
  0x006283b3#32, -- 300: ADD ('t2', 't0', 't1')
  0x0053be33#32, -- 301: SLTU ('t3', 't2', 't0')
  0x00753023#32, -- 302: SD ('t2', 'a0', 0)
  0x0085b283#32, -- 303: LD ('t0', 'a1', 8)
  0x00863303#32, -- 304: LD ('t1', 'a2', 8)
  0x006283b3#32, -- 305: ADD ('t2', 't0', 't1')
  0x0053beb3#32, -- 306: SLTU ('t4', 't2', 't0')
  0x01c38f33#32, -- 307: ADD ('t5', 't2', 't3')
  0x007f3e33#32, -- 308: SLTU ('t3', 't5', 't2')
  0x01de6e33#32, -- 309: OR ('t3', 't3', 't4')
  0x01e53423#32, -- 310: SD ('t5', 'a0', 8)
  0x0105b283#32, -- 311: LD ('t0', 'a1', 16)
  0x01063303#32, -- 312: LD ('t1', 'a2', 16)
  0x006283b3#32, -- 313: ADD ('t2', 't0', 't1')
  0x0053beb3#32, -- 314: SLTU ('t4', 't2', 't0')
  0x01c38f33#32, -- 315: ADD ('t5', 't2', 't3')
  0x007f3e33#32, -- 316: SLTU ('t3', 't5', 't2')
  0x01de6e33#32, -- 317: OR ('t3', 't3', 't4')
  0x01e53823#32, -- 318: SD ('t5', 'a0', 16)
  0x0185b283#32 -- 319: LD ('t0', 'a1', 24)
]

def chunk_5 : List (BitVec 32) := [
  0x01863303#32, -- 320: LD ('t1', 'a2', 24)
  0x006283b3#32, -- 321: ADD ('t2', 't0', 't1')
  0x01c383b3#32, -- 322: ADD ('t2', 't2', 't3')
  0x00753c23#32, -- 323: SD ('t2', 'a0', 24)
  0x00008067#32, -- 324: JALR ('zero', 'ra', 0)
  0x0005b283#32, -- 325: LD ('t0', 'a1', 0) [i256_sub]
  0x00063303#32, -- 326: LD ('t1', 'a2', 0)
  0x406283b3#32, -- 327: SUB ('t2', 't0', 't1')
  0x0062be33#32, -- 328: SLTU ('t3', 't0', 't1')
  0x00753023#32, -- 329: SD ('t2', 'a0', 0)
  0x0085b283#32, -- 330: LD ('t0', 'a1', 8)
  0x00863303#32, -- 331: LD ('t1', 'a2', 8)
  0x406283b3#32, -- 332: SUB ('t2', 't0', 't1')
  0x0062beb3#32, -- 333: SLTU ('t4', 't0', 't1')
  0x01c3bf33#32, -- 334: SLTU ('t5', 't2', 't3')
  0x41c383b3#32, -- 335: SUB ('t2', 't2', 't3')
  0x01eeee33#32, -- 336: OR ('t3', 't4', 't5')
  0x00753423#32, -- 337: SD ('t2', 'a0', 8)
  0x0105b283#32, -- 338: LD ('t0', 'a1', 16)
  0x01063303#32, -- 339: LD ('t1', 'a2', 16)
  0x406283b3#32, -- 340: SUB ('t2', 't0', 't1')
  0x0062beb3#32, -- 341: SLTU ('t4', 't0', 't1')
  0x01c3bf33#32, -- 342: SLTU ('t5', 't2', 't3')
  0x41c383b3#32, -- 343: SUB ('t2', 't2', 't3')
  0x01eeee33#32, -- 344: OR ('t3', 't4', 't5')
  0x00753823#32, -- 345: SD ('t2', 'a0', 16)
  0x0185b283#32, -- 346: LD ('t0', 'a1', 24)
  0x01863303#32, -- 347: LD ('t1', 'a2', 24)
  0x406283b3#32, -- 348: SUB ('t2', 't0', 't1')
  0x41c383b3#32, -- 349: SUB ('t2', 't2', 't3')
  0x00753c23#32, -- 350: SD ('t2', 'a0', 24)
  0x00008067#32, -- 351: JALR ('zero', 'ra', 0)
  0x01853283#32, -- 352: LD ('t0', 'a0', 24) [i256_lt]
  0x0185b303#32, -- 353: LD ('t1', 'a1', 24)
  0x00628663#32, -- 354: BEQ ('t0', 't1', 'lt_lo')
  0x0062a533#32, -- 355: SLT ('a0', 't0', 't1')
  0x00008067#32, -- 356: JALR ('zero', 'ra', 0)
  0x00300393#32, -- 357: ADDI ('t2', 'zero', 3) [lt_lo]
  0x01050513#32, -- 358: ADDI ('a0', 'a0', 16)
  0x01058593#32, -- 359: ADDI ('a1', 'a1', 16)
  0x00053283#32, -- 360: LD ('t0', 'a0', 0) [lt_loop]
  0x0005b303#32, -- 361: LD ('t1', 'a1', 0)
  0x00629e63#32, -- 362: BNE ('t0', 't1', 'lt_diff')
  0xff850513#32, -- 363: ADDI ('a0', 'a0', -8)
  0xff858593#32, -- 364: ADDI ('a1', 'a1', -8)
  0xfff38393#32, -- 365: ADDI ('t2', 't2', -1)
  0xfe0394e3#32, -- 366: BNE ('t2', 'zero', 'lt_loop')
  0x00000513#32, -- 367: ADDI ('a0', 'zero', 0)
  0x00008067#32, -- 368: JALR ('zero', 'ra', 0)
  0x0062b533#32, -- 369: SLTU ('a0', 't0', 't1') [lt_diff]
  0x00008067#32, -- 370: JALR ('zero', 'ra', 0)
  0x0005b283#32, -- 371: LD ('t0', 'a1', 0) [i256_mul]
  0x0085b303#32, -- 372: LD ('t1', 'a1', 8)
  0x0105b383#32, -- 373: LD ('t2', 'a1', 16)
  0x0185be03#32, -- 374: LD ('t3', 'a1', 24)
  0x00063683#32, -- 375: LD ('a3', 'a2', 0)
  0x00863703#32, -- 376: LD ('a4', 'a2', 8)
  0x01063783#32, -- 377: LD ('a5', 'a2', 16)
  0x01863803#32, -- 378: LD ('a6', 'a2', 24)
  0x02d288b3#32, -- 379: MUL ('a7', 't0', 'a3')
  0x01153023#32, -- 380: SD ('a7', 'a0', 0)
  0x02d2beb3#32, -- 381: MULHU ('t4', 't0', 'a3')
  0x00000f13#32, -- 382: ADDI ('t5', 'zero', 0)
  0x00000f93#32 -- 383: ADDI ('t6', 'zero', 0)
]

def chunk_6 : List (BitVec 32) := [
  0x02e285b3#32, -- 384: MUL ('a1', 't0', 'a4')
  0x02e2b633#32, -- 385: MULHU ('a2', 't0', 'a4')
  0x00be8eb3#32, -- 386: ADD ('t4', 't4', 'a1')
  0x00beb1b3#32, -- 387: SLTU ('gp', 't4', 'a1')
  0x00cf0f33#32, -- 388: ADD ('t5', 't5', 'a2')
  0x003f0f33#32, -- 389: ADD ('t5', 't5', 'gp')
  0x02d305b3#32, -- 390: MUL ('a1', 't1', 'a3')
  0x02d33633#32, -- 391: MULHU ('a2', 't1', 'a3')
  0x00be8eb3#32, -- 392: ADD ('t4', 't4', 'a1')
  0x00beb1b3#32, -- 393: SLTU ('gp', 't4', 'a1')
  0x01d53423#32, -- 394: SD ('t4', 'a0', 8)
  0x00cf0f33#32, -- 395: ADD ('t5', 't5', 'a2')
  0x00cf3233#32, -- 396: SLTU ('tp', 't5', 'a2')
  0x003f0f33#32, -- 397: ADD ('t5', 't5', 'gp')
  0x003f3eb3#32, -- 398: SLTU ('t4', 't5', 'gp')
  0x01d20fb3#32, -- 399: ADD ('t6', 'tp', 't4')
  0x02f285b3#32, -- 400: MUL ('a1', 't0', 'a5')
  0x02f2b633#32, -- 401: MULHU ('a2', 't0', 'a5')
  0x00bf0f33#32, -- 402: ADD ('t5', 't5', 'a1')
  0x00bf31b3#32, -- 403: SLTU ('gp', 't5', 'a1')
  0x00cf8fb3#32, -- 404: ADD ('t6', 't6', 'a2')
  0x003f8fb3#32, -- 405: ADD ('t6', 't6', 'gp')
  0x02e305b3#32, -- 406: MUL ('a1', 't1', 'a4')
  0x02e33633#32, -- 407: MULHU ('a2', 't1', 'a4')
  0x00bf0f33#32, -- 408: ADD ('t5', 't5', 'a1')
  0x00bf31b3#32, -- 409: SLTU ('gp', 't5', 'a1')
  0x00cf8fb3#32, -- 410: ADD ('t6', 't6', 'a2')
  0x003f8fb3#32, -- 411: ADD ('t6', 't6', 'gp')
  0x02d385b3#32, -- 412: MUL ('a1', 't2', 'a3')
  0x02d3b633#32, -- 413: MULHU ('a2', 't2', 'a3')
  0x00bf0f33#32, -- 414: ADD ('t5', 't5', 'a1')
  0x00bf31b3#32, -- 415: SLTU ('gp', 't5', 'a1')
  0x00cf8fb3#32, -- 416: ADD ('t6', 't6', 'a2')
  0x003f8fb3#32, -- 417: ADD ('t6', 't6', 'gp')
  0x01e53823#32, -- 418: SD ('t5', 'a0', 16)
  0x030285b3#32, -- 419: MUL ('a1', 't0', 'a6')
  0x00bf8fb3#32, -- 420: ADD ('t6', 't6', 'a1')
  0x02f305b3#32, -- 421: MUL ('a1', 't1', 'a5')
  0x00bf8fb3#32, -- 422: ADD ('t6', 't6', 'a1')
  0x02e385b3#32, -- 423: MUL ('a1', 't2', 'a4')
  0x00bf8fb3#32, -- 424: ADD ('t6', 't6', 'a1')
  0x02de05b3#32, -- 425: MUL ('a1', 't3', 'a3')
  0x00bf8fb3#32, -- 426: ADD ('t6', 't6', 'a1')
  0x01f53c23#32, -- 427: SD ('t6', 'a0', 24)
  0x00008067#32, -- 428: JALR ('zero', 'ra', 0)
  0x00f762b3#32, -- 429: OR ('t0', 'a4', 'a5') [udiv248_r31]
  0x00b2e2b3#32, -- 430: OR ('t0', 't0', 'a1')
  0x0042e2b3#32, -- 431: OR ('t0', 't0', 'tp')
  0x00029663#32, -- 432: BNE ('t0', 'zero', 'ud_tier2')
  0x0236d6b3#32, -- 433: DIVU ('a3', 'a3', 'gp')
  0x00008067#32, -- 434: JALR ('zero', 'ra', 0)
  0x0261d293#32, -- 435: SRLI ('t0', 'gp', 38) [ud_tier2]
  0x0042e2b3#32, -- 436: OR ('t0', 't0', 'tp')
  0x0a029a63#32, -- 437: BNE ('t0', 'zero', 'ud_tier3')
  0x01c7d293#32, -- 438: SRLI ('t0', 'a5', 28)
  0x00b2e2b3#32, -- 439: OR ('t0', 't0', 'a1')
  0x0a029463#32, -- 440: BNE ('t0', 'zero', 'ud_tier3')
  0x02875293#32, -- 441: SRLI ('t0', 'a4', 40)
  0x00f2e2b3#32, -- 442: OR ('t0', 't0', 'a5')
  0x02029263#32, -- 443: BNE ('t0', 'zero', 'ud_r26_6')
  0x01871593#32, -- 444: SLLI ('a1', 'a4', 24)
  0x0286d293#32, -- 445: SRLI ('t0', 'a3', 40)
  0x0055e5b3#32, -- 446: OR ('a1', 'a1', 't0')
  0x01869793#32 -- 447: SLLI ('a5', 'a3', 24)
]

def chunk_7 : List (BitVec 32) := [
  0x00000713#32, -- 448: ADDI ('a4', 'zero', 0)
  0x00000693#32, -- 449: ADDI ('a3', 'zero', 0)
  0x00400113#32, -- 450: ADDI ('sp', 'zero', 4)
  0x0280006f#32, -- 451: JAL ('zero', 'ud_r26_start')
  0x02479593#32, -- 452: SLLI ('a1', 'a5', 36) [ud_r26_6]
  0x01c75293#32, -- 453: SRLI ('t0', 'a4', 28)
  0x0055e5b3#32, -- 454: OR ('a1', 'a1', 't0')
  0x02471793#32, -- 455: SLLI ('a5', 'a4', 36)
  0x01c6d293#32, -- 456: SRLI ('t0', 'a3', 28)
  0x0057e7b3#32, -- 457: OR ('a5', 'a5', 't0')
  0x02469713#32, -- 458: SLLI ('a4', 'a3', 36)
  0x00000693#32, -- 459: ADDI ('a3', 'zero', 0)
  0x00600113#32, -- 460: ADDI ('sp', 'zero', 6)
  0x00000293#32, -- 461: ADDI ('t0', 'zero', 0) [ud_r26_start]
  0x01a29293#32, -- 462: SLLI ('t0', 't0', 26) [ud_r26_loop]
  0x0265d313#32, -- 463: SRLI ('t1', 'a1', 38)
  0x0062e2b3#32, -- 464: OR ('t0', 't0', 't1')
  0x01a59593#32, -- 465: SLLI ('a1', 'a1', 26)
  0x0267d313#32, -- 466: SRLI ('t1', 'a5', 38)
  0x0065e5b3#32, -- 467: OR ('a1', 'a1', 't1')
  0x01a79793#32, -- 468: SLLI ('a5', 'a5', 26)
  0x02675313#32, -- 469: SRLI ('t1', 'a4', 38)
  0x0067e7b3#32, -- 470: OR ('a5', 'a5', 't1')
  0x01a71713#32, -- 471: SLLI ('a4', 'a4', 26)
  0x0266d313#32, -- 472: SRLI ('t1', 'a3', 38)
  0x00676733#32, -- 473: OR ('a4', 'a4', 't1')
  0x01a69693#32, -- 474: SLLI ('a3', 'a3', 26)
  0x0232d3b3#32, -- 475: DIVU ('t2', 't0', 'gp')
  0x02338e33#32, -- 476: MUL ('t3', 't2', 'gp')
  0x41c282b3#32, -- 477: SUB ('t0', 't0', 't3')
  0x0076e6b3#32, -- 478: OR ('a3', 'a3', 't2')
  0xfff10113#32, -- 479: ADDI ('sp', 'sp', -1)
  0xfa011ce3#32, -- 480: BNE ('sp', 'zero', 'ud_r26_loop')
  0x00008067#32, -- 481: JALR ('zero', 'ra', 0)
  0x02025293#32, -- 482: SRLI ('t0', 'tp', 32) [ud_tier3]
  0x02029463#32, -- 483: BNE ('t0', 'zero', 'ud_s64')
  0x00021863#32, -- 484: BNE ('tp', 'zero', 'ud_s32')
  0x00000813#32, -- 485: ADDI ('a6', 'zero', 0)
  0x00018893#32, -- 486: ADDI ('a7', 'gp', 0)
  0x0200006f#32, -- 487: JAL ('zero', 'ud_norm')
  0x02000813#32, -- 488: ADDI ('a6', 'zero', 32) [ud_s32]
  0x02021293#32, -- 489: SLLI ('t0', 'tp', 32)
  0x0201d313#32, -- 490: SRLI ('t1', 'gp', 32)
  0x0062e8b3#32, -- 491: OR ('a7', 't0', 't1')
  0x00c0006f#32, -- 492: JAL ('zero', 'ud_norm')
  0x04000813#32, -- 493: ADDI ('a6', 'zero', 64) [ud_s64]
  0x00020893#32, -- 494: ADDI ('a7', 'tp', 0)
  0x0308d293#32, -- 495: SRLI ('t0', 'a7', 48) [ud_norm]
  0x00028663#32, -- 496: BEQ ('t0', 'zero', 'ud_n_48')
  0x0108d893#32, -- 497: SRLI ('a7', 'a7', 16)
  0x01080813#32, -- 498: ADDI ('a6', 'a6', 16)
  0x0288d293#32, -- 499: SRLI ('t0', 'a7', 40) [ud_n_48]
  0x00028663#32, -- 500: BEQ ('t0', 'zero', 'ud_n_40')
  0x0088d893#32, -- 501: SRLI ('a7', 'a7', 8)
  0x00880813#32, -- 502: ADDI ('a6', 'a6', 8)
  0x0248d293#32, -- 503: SRLI ('t0', 'a7', 36) [ud_n_40]
  0x00028663#32, -- 504: BEQ ('t0', 'zero', 'ud_n_36')
  0x0048d893#32, -- 505: SRLI ('a7', 'a7', 4)
  0x00480813#32, -- 506: ADDI ('a6', 'a6', 4)
  0x0228d293#32, -- 507: SRLI ('t0', 'a7', 34) [ud_n_36]
  0x00028663#32, -- 508: BEQ ('t0', 'zero', 'ud_n_34')
  0x0028d893#32, -- 509: SRLI ('a7', 'a7', 2)
  0x00280813#32, -- 510: ADDI ('a6', 'a6', 2)
  0x0218d293#32 -- 511: SRLI ('t0', 'a7', 33) [ud_n_34]
]

def chunk_8 : List (BitVec 32) := [
  0x00028663#32, -- 512: BEQ ('t0', 'zero', 'ud_n_33')
  0x0018d893#32, -- 513: SRLI ('a7', 'a7', 1)
  0x00180813#32, -- 514: ADDI ('a6', 'a6', 1)
  0x0208d293#32, -- 515: SRLI ('t0', 'a7', 32) [ud_n_33]
  0x00028663#32, -- 516: BEQ ('t0', 'zero', 'ud_n_32')
  0x0018d893#32, -- 517: SRLI ('a7', 'a7', 1)
  0x00180813#32, -- 518: ADDI ('a6', 'a6', 1)
  0x00f5e2b3#32, -- 519: OR ('t0', 'a1', 'a5') [ud_n_32]
  0x01d75313#32, -- 520: SRLI ('t1', 'a4', 29)
  0x0062e2b3#32, -- 521: OR ('t0', 't0', 't1')
  0x02029263#32, -- 522: BNE ('t0', 'zero', 'ud_chk4')
  0x02371593#32, -- 523: SLLI ('a1', 'a4', 35)
  0x01d6d293#32, -- 524: SRLI ('t0', 'a3', 29)
  0x0055e5b3#32, -- 525: OR ('a1', 'a1', 't0')
  0x02369793#32, -- 526: SLLI ('a5', 'a3', 35)
  0x00000713#32, -- 527: ADDI ('a4', 'zero', 0)
  0x00000693#32, -- 528: ADDI ('a3', 'zero', 0)
  0x00300113#32, -- 529: ADDI ('sp', 'zero', 3)
  0x0980006f#32, -- 530: JAL ('zero', 'ud_init_r')
  0x00f5e2b3#32, -- 531: OR ('t0', 'a1', 'a5') [ud_chk4]
  0x03c75313#32, -- 532: SRLI ('t1', 'a4', 60)
  0x0062e2b3#32, -- 533: OR ('t0', 't0', 't1')
  0x02029263#32, -- 534: BNE ('t0', 'zero', 'ud_chk7')
  0x00471593#32, -- 535: SLLI ('a1', 'a4', 4)
  0x03c6d293#32, -- 536: SRLI ('t0', 'a3', 60)
  0x0055e5b3#32, -- 537: OR ('a1', 'a1', 't0')
  0x00469793#32, -- 538: SLLI ('a5', 'a3', 4)
  0x00000713#32, -- 539: ADDI ('a4', 'zero', 0)
  0x00000693#32, -- 540: ADDI ('a3', 'zero', 0)
  0x00400113#32, -- 541: ADDI ('sp', 'zero', 4)
  0x0680006f#32, -- 542: JAL ('zero', 'ud_init_r')
  0x0195d293#32, -- 543: SRLI ('t0', 'a1', 25) [ud_chk7]
  0x02029a63#32, -- 544: BNE ('t0', 'zero', 'ud_8dig')
  0x02759593#32, -- 545: SLLI ('a1', 'a1', 39)
  0x0197d293#32, -- 546: SRLI ('t0', 'a5', 25)
  0x0055e5b3#32, -- 547: OR ('a1', 'a1', 't0')
  0x02779793#32, -- 548: SLLI ('a5', 'a5', 39)
  0x01975293#32, -- 549: SRLI ('t0', 'a4', 25)
  0x0057e7b3#32, -- 550: OR ('a5', 'a5', 't0')
  0x02771713#32, -- 551: SLLI ('a4', 'a4', 39)
  0x0196d293#32, -- 552: SRLI ('t0', 'a3', 25)
  0x00576733#32, -- 553: OR ('a4', 'a4', 't0')
  0x02769693#32, -- 554: SLLI ('a3', 'a3', 39)
  0x00700113#32, -- 555: ADDI ('sp', 'zero', 7)
  0x0300006f#32, -- 556: JAL ('zero', 'ud_init_r')
  0x00859593#32, -- 557: SLLI ('a1', 'a1', 8) [ud_8dig]
  0x0387d293#32, -- 558: SRLI ('t0', 'a5', 56)
  0x0055e5b3#32, -- 559: OR ('a1', 'a1', 't0')
  0x00879793#32, -- 560: SLLI ('a5', 'a5', 8)
  0x03875293#32, -- 561: SRLI ('t0', 'a4', 56)
  0x0057e7b3#32, -- 562: OR ('a5', 'a5', 't0')
  0x00871713#32, -- 563: SLLI ('a4', 'a4', 8)
  0x0386d293#32, -- 564: SRLI ('t0', 'a3', 56)
  0x00576733#32, -- 565: OR ('a4', 'a4', 't0')
  0x00869693#32, -- 566: SLLI ('a3', 'a3', 8)
  0x00800113#32, -- 567: ADDI ('sp', 'zero', 8)
  0x00000293#32, -- 568: ADDI ('t0', 'zero', 0) [ud_init_r]
  0x00000313#32, -- 569: ADDI ('t1', 'zero', 0)
  0x00000393#32, -- 570: ADDI ('t2', 'zero', 0)
  0x01f39393#32, -- 571: SLLI ('t2', 't2', 31) [ud_loop]
  0x02135e13#32, -- 572: SRLI ('t3', 't1', 33)
  0x01c3e3b3#32, -- 573: OR ('t2', 't2', 't3')
  0x01f31313#32, -- 574: SLLI ('t1', 't1', 31)
  0x0212de13#32 -- 575: SRLI ('t3', 't0', 33)
]

def chunk_9 : List (BitVec 32) := [
  0x01c36333#32, -- 576: OR ('t1', 't1', 't3')
  0x01f29293#32, -- 577: SLLI ('t0', 't0', 31)
  0x0215de13#32, -- 578: SRLI ('t3', 'a1', 33)
  0x01c2e2b3#32, -- 579: OR ('t0', 't0', 't3')
  0x01f59593#32, -- 580: SLLI ('a1', 'a1', 31)
  0x0217de13#32, -- 581: SRLI ('t3', 'a5', 33)
  0x01c5e5b3#32, -- 582: OR ('a1', 'a1', 't3')
  0x01f79793#32, -- 583: SLLI ('a5', 'a5', 31)
  0x02175e13#32, -- 584: SRLI ('t3', 'a4', 33)
  0x01c7e7b3#32, -- 585: OR ('a5', 'a5', 't3')
  0x01f71713#32, -- 586: SLLI ('a4', 'a4', 31)
  0x0216de13#32, -- 587: SRLI ('t3', 'a3', 33)
  0x01c76733#32, -- 588: OR ('a4', 'a4', 't3')
  0x01f69693#32, -- 589: SLLI ('a3', 'a3', 31)
  0x00028e13#32, -- 590: ADDI ('t3', 't0', 0)
  0x00030f13#32, -- 591: ADDI ('t5', 't1', 0)
  0x00080e93#32, -- 592: ADDI ('t4', 'a6', 0)
  0x04000613#32, -- 593: ADDI ('a2', 'zero', 64)
  0x00c84863#32, -- 594: BLT ('a6', 'a2', 'ud_rhi_sh')
  0x00030e13#32, -- 595: ADDI ('t3', 't1', 0)
  0x00038f13#32, -- 596: ADDI ('t5', 't2', 0)
  0x40c80eb3#32, -- 597: SUB ('t4', 'a6', 'a2')
  0x000e8a63#32, -- 598: BEQ ('t4', 'zero', 'ud_qhat') [ud_rhi_sh]
  0x01de5e33#32, -- 599: SRL ('t3', 't3', 't4')
  0x41d60633#32, -- 600: SUB ('a2', 'a2', 't4')
  0x00cf1f33#32, -- 601: SLL ('t5', 't5', 'a2')
  0x01ee6e33#32, -- 602: OR ('t3', 't3', 't5')
  0x031e5e33#32, -- 603: DIVU ('t3', 't3', 'a7') [ud_qhat]
  0x01fe5e93#32, -- 604: SRLI ('t4', 't3', 31)
  0x000e8863#32, -- 605: BEQ ('t4', 'zero', 'ud_mul_p')
  0x00100e13#32, -- 606: ADDI ('t3', 'zero', 1)
  0x01fe1e13#32, -- 607: SLLI ('t3', 't3', 31)
  0xfffe0e13#32, -- 608: ADDI ('t3', 't3', -1)
  0x023e0eb3#32, -- 609: MUL ('t4', 't3', 'gp') [ud_mul_p]
  0x023e3f33#32, -- 610: MULHU ('t5', 't3', 'gp')
  0x024e0633#32, -- 611: MUL ('a2', 't3', 'tp')
  0x024e3fb3#32, -- 612: MULHU ('t6', 't3', 'tp')
  0x00cf0f33#32, -- 613: ADD ('t5', 't5', 'a2')
  0x00cf3633#32, -- 614: SLTU ('a2', 't5', 'a2')
  0x00cf8fb3#32, -- 615: ADD ('t6', 't6', 'a2')
  0x01d2b633#32, -- 616: SLTU ('a2', 't0', 't4')
  0x41d282b3#32, -- 617: SUB ('t0', 't0', 't4')
  0x41e30eb3#32, -- 618: SUB ('t4', 't1', 't5')
  0x01e33f33#32, -- 619: SLTU ('t5', 't1', 't5')
  0x40ce8333#32, -- 620: SUB ('t1', 't4', 'a2')
  0x00ceb633#32, -- 621: SLTU ('a2', 't4', 'a2')
  0x00cf6633#32, -- 622: OR ('a2', 't5', 'a2')
  0x41f38eb3#32, -- 623: SUB ('t4', 't2', 't6')
  0x01f3bf33#32, -- 624: SLTU ('t5', 't2', 't6')
  0x40ce83b3#32, -- 625: SUB ('t2', 't4', 'a2')
  0x00ceb633#32, -- 626: SLTU ('a2', 't4', 'a2')
  0x00cf6633#32, -- 627: OR ('a2', 't5', 'a2')
  0x02060663#32, -- 628: BEQ ('a2', 'zero', 'ud_store_q')
  0xfffe0e13#32, -- 629: ADDI ('t3', 't3', -1)
  0x00328eb3#32, -- 630: ADD ('t4', 't0', 'gp')
  0x005eb633#32, -- 631: SLTU ('a2', 't4', 't0')
  0x000e8293#32, -- 632: ADDI ('t0', 't4', 0)
  0x00430eb3#32, -- 633: ADD ('t4', 't1', 'tp')
  0x006ebf33#32, -- 634: SLTU ('t5', 't4', 't1')
  0x00ce8333#32, -- 635: ADD ('t1', 't4', 'a2')
  0x01d33633#32, -- 636: SLTU ('a2', 't1', 't4')
  0x01e383b3#32, -- 637: ADD ('t2', 't2', 't5')
  0x00c383b3#32, -- 638: ADD ('t2', 't2', 'a2')
  0x01c6e6b3#32 -- 639: OR ('a3', 'a3', 't3') [ud_store_q]
]

def chunk_10 : List (BitVec 32) := [
  0xfff10113#32, -- 640: ADDI ('sp', 'sp', -1)
  0xee0114e3#32, -- 641: BNE ('sp', 'zero', 'ud_loop')
  0x00008067#32, -- 642: JALR ('zero', 'ra', 0)
  0x00000f93#32, -- 643: ADDI ('t6', 'zero', 0) [i256_div_exact]
  0x0080006f#32, -- 644: JAL ('zero', 'i256_sdiv')
  0x00100f93#32, -- 645: ADDI ('t6', 'zero', 1) [i256_round_div]
  0x00008d93#32, -- 646: ADDI ('s11', 'ra', 0) [i256_sdiv]
  0x0005b683#32, -- 647: LD ('a3', 'a1', 0)
  0x0085b703#32, -- 648: LD ('a4', 'a1', 8)
  0x0105b783#32, -- 649: LD ('a5', 'a1', 16)
  0x0185b583#32, -- 650: LD ('a1', 'a1', 24)
  0x00063183#32, -- 651: LD ('gp', 'a2', 0)
  0x00863203#32, -- 652: LD ('tp', 'a2', 8)
  0x0005ad33#32, -- 653: SLT ('s10', 'a1', 'zero')
  0x020d0863#32, -- 654: BEQ ('s10', 'zero', 'sdiv_abs_done')
  0xfff6c693#32, -- 655: XORI ('a3', 'a3', -1)
  0xfff74713#32, -- 656: XORI ('a4', 'a4', -1)
  0xfff7c793#32, -- 657: XORI ('a5', 'a5', -1)
  0xfff5c593#32, -- 658: XORI ('a1', 'a1', -1)
  0x00168693#32, -- 659: ADDI ('a3', 'a3', 1)
  0x0016b293#32, -- 660: SLTIU ('t0', 'a3', 1)
  0x00570733#32, -- 661: ADD ('a4', 'a4', 't0')
  0x005732b3#32, -- 662: SLTU ('t0', 'a4', 't0')
  0x005787b3#32, -- 663: ADD ('a5', 'a5', 't0')
  0x0057b2b3#32, -- 664: SLTU ('t0', 'a5', 't0')
  0x005585b3#32, -- 665: ADD ('a1', 'a1', 't0')
  0x060f8263#32, -- 666: BEQ ('t6', 'zero', 'sdiv_call') [sdiv_abs_done]
  0x00159593#32, -- 667: SLLI ('a1', 'a1', 1)
  0x03f7d293#32, -- 668: SRLI ('t0', 'a5', 63)
  0x0055e5b3#32, -- 669: OR ('a1', 'a1', 't0')
  0x00179793#32, -- 670: SLLI ('a5', 'a5', 1)
  0x03f75293#32, -- 671: SRLI ('t0', 'a4', 63)
  0x0057e7b3#32, -- 672: OR ('a5', 'a5', 't0')
  0x00171713#32, -- 673: SLLI ('a4', 'a4', 1)
  0x03f6d293#32, -- 674: SRLI ('t0', 'a3', 63)
  0x00576733#32, -- 675: OR ('a4', 'a4', 't0')
  0x00169693#32, -- 676: SLLI ('a3', 'a3', 1)
  0x003686b3#32, -- 677: ADD ('a3', 'a3', 'gp')
  0x0036b2b3#32, -- 678: SLTU ('t0', 'a3', 'gp')
  0x00470333#32, -- 679: ADD ('t1', 'a4', 'tp')
  0x00e333b3#32, -- 680: SLTU ('t2', 't1', 'a4')
  0x00530733#32, -- 681: ADD ('a4', 't1', 't0')
  0x006732b3#32, -- 682: SLTU ('t0', 'a4', 't1')
  0x007282b3#32, -- 683: ADD ('t0', 't0', 't2')
  0x005787b3#32, -- 684: ADD ('a5', 'a5', 't0')
  0x0057b2b3#32, -- 685: SLTU ('t0', 'a5', 't0')
  0x005585b3#32, -- 686: ADD ('a1', 'a1', 't0')
  0x00121213#32, -- 687: SLLI ('tp', 'tp', 1)
  0x03f1d293#32, -- 688: SRLI ('t0', 'gp', 63)
  0x00526233#32, -- 689: OR ('tp', 'tp', 't0')
  0x00119193#32, -- 690: SLLI ('gp', 'gp', 1)
  0xbe9ff0ef#32, -- 691: JAL ('ra', 'udiv248_r31') [sdiv_call]
  0x020d0863#32, -- 692: BEQ ('s10', 'zero', 'sdiv_store')
  0xfff6c693#32, -- 693: XORI ('a3', 'a3', -1)
  0xfff74713#32, -- 694: XORI ('a4', 'a4', -1)
  0xfff7c793#32, -- 695: XORI ('a5', 'a5', -1)
  0xfff5c593#32, -- 696: XORI ('a1', 'a1', -1)
  0x00168693#32, -- 697: ADDI ('a3', 'a3', 1)
  0x0016b313#32, -- 698: SLTIU ('t1', 'a3', 1)
  0x00670733#32, -- 699: ADD ('a4', 'a4', 't1')
  0x00673333#32, -- 700: SLTU ('t1', 'a4', 't1')
  0x006787b3#32, -- 701: ADD ('a5', 'a5', 't1')
  0x0067b333#32, -- 702: SLTU ('t1', 'a5', 't1')
  0x006585b3#32 -- 703: ADD ('a1', 'a1', 't1')
]

def chunk_11 : List (BitVec 32) := [
  0x00d53023#32, -- 704: SD ('a3', 'a0', 0) [sdiv_store]
  0x00e53423#32, -- 705: SD ('a4', 'a0', 8)
  0x00f53823#32, -- 706: SD ('a5', 'a0', 16)
  0x00b53c23#32, -- 707: SD ('a1', 'a0', 24)
  0x00068513#32, -- 708: ADDI ('a0', 'a3', 0)
  0x000d8067#32 -- 709: JALR ('zero', 's11', 0)
]

def tail_11 : List (BitVec 32) := chunk_11
def tail_10 : List (BitVec 32) := chunk_10 ++ tail_11
def tail_9 : List (BitVec 32) := chunk_9 ++ tail_10
def tail_8 : List (BitVec 32) := chunk_8 ++ tail_9
def tail_7 : List (BitVec 32) := chunk_7 ++ tail_8
def tail_6 : List (BitVec 32) := chunk_6 ++ tail_7
def tail_5 : List (BitVec 32) := chunk_5 ++ tail_6
def tail_4 : List (BitVec 32) := chunk_4 ++ tail_5
def tail_3 : List (BitVec 32) := chunk_3 ++ tail_4
def tail_2 : List (BitVec 32) := chunk_2 ++ tail_3
def tail_1 : List (BitVec 32) := chunk_1 ++ tail_2
def tail_0 : List (BitVec 32) := chunk_0 ++ tail_1

def code : List (BitVec 32) := tail_0
def image : Image := { code := code, data := [] }

private theorem chunk_0_len : chunk_0.length = 64 := rfl
private theorem chunk_1_len : chunk_1.length = 64 := rfl
private theorem chunk_2_len : chunk_2.length = 64 := rfl
private theorem chunk_3_len : chunk_3.length = 64 := rfl
private theorem chunk_4_len : chunk_4.length = 64 := rfl
private theorem chunk_5_len : chunk_5.length = 64 := rfl
private theorem chunk_6_len : chunk_6.length = 64 := rfl
private theorem chunk_7_len : chunk_7.length = 64 := rfl
private theorem chunk_8_len : chunk_8.length = 64 := rfl
private theorem chunk_9_len : chunk_9.length = 64 := rfl
private theorem chunk_10_len : chunk_10.length = 64 := rfl
private theorem chunk_11_len : chunk_11.length = 6 := rfl

theorem image_code_length : image.code.length = CODE_LEN := by
  change tail_0.length = CODE_LEN
  rw [show tail_0 = chunk_0 ++ tail_1 from rfl, List.length_append, chunk_0_len]
  rw [show tail_1 = chunk_1 ++ tail_2 from rfl, List.length_append, chunk_1_len]
  rw [show tail_2 = chunk_2 ++ tail_3 from rfl, List.length_append, chunk_2_len]
  rw [show tail_3 = chunk_3 ++ tail_4 from rfl, List.length_append, chunk_3_len]
  rw [show tail_4 = chunk_4 ++ tail_5 from rfl, List.length_append, chunk_4_len]
  rw [show tail_5 = chunk_5 ++ tail_6 from rfl, List.length_append, chunk_5_len]
  rw [show tail_6 = chunk_6 ++ tail_7 from rfl, List.length_append, chunk_6_len]
  rw [show tail_7 = chunk_7 ++ tail_8 from rfl, List.length_append, chunk_7_len]
  rw [show tail_8 = chunk_8 ++ tail_9 from rfl, List.length_append, chunk_8_len]
  rw [show tail_9 = chunk_9 ++ tail_10 from rfl, List.length_append, chunk_9_len]
  rw [show tail_10 = chunk_10 ++ tail_11 from rfl, List.length_append, chunk_10_len]
  rw [show tail_11 = chunk_11 from rfl, chunk_11_len]
  rfl

theorem image_byteSize : image.byteSize = 4 * CODE_LEN := by
  unfold Image.byteSize; rw [image_code_length]; rfl

private theorem getElem?_append_right_of_len {α : Type} (a b : List α) (n i : Nat)
    (ha : a.length = n) : (a ++ b)[n + i]? = b[i]? := by
  rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]

private theorem getElem?_append_left_of_len {α : Type} (a b : List α) (n i : Nat)
    (ha : a.length = n) (hi : i < n) : (a ++ b)[i]? = a[i]? := by
  rw [List.getElem?_append_left (by omega)]

private theorem code_get_0 (r : Nat) : code[r]? = tail_0[r]? := rfl
private theorem code_get_1 (r : Nat) : code[64 + r]? = tail_1[r]? := by
  rw [code_get_0]
  exact getElem?_append_right_of_len chunk_0 tail_1 64 r chunk_0_len
private theorem code_get_2 (r : Nat) : code[128 + r]? = tail_2[r]? := by
  rw [show 128 + r = 64 + (64 + r) by omega, code_get_1]
  exact getElem?_append_right_of_len chunk_1 tail_2 64 r chunk_1_len
private theorem code_get_3 (r : Nat) : code[192 + r]? = tail_3[r]? := by
  rw [show 192 + r = 128 + (64 + r) by omega, code_get_2]
  exact getElem?_append_right_of_len chunk_2 tail_3 64 r chunk_2_len
private theorem code_get_4 (r : Nat) : code[256 + r]? = tail_4[r]? := by
  rw [show 256 + r = 192 + (64 + r) by omega, code_get_3]
  exact getElem?_append_right_of_len chunk_3 tail_4 64 r chunk_3_len
private theorem code_get_5 (r : Nat) : code[320 + r]? = tail_5[r]? := by
  rw [show 320 + r = 256 + (64 + r) by omega, code_get_4]
  exact getElem?_append_right_of_len chunk_4 tail_5 64 r chunk_4_len
private theorem code_get_6 (r : Nat) : code[384 + r]? = tail_6[r]? := by
  rw [show 384 + r = 320 + (64 + r) by omega, code_get_5]
  exact getElem?_append_right_of_len chunk_5 tail_6 64 r chunk_5_len
private theorem code_get_7 (r : Nat) : code[448 + r]? = tail_7[r]? := by
  rw [show 448 + r = 384 + (64 + r) by omega, code_get_6]
  exact getElem?_append_right_of_len chunk_6 tail_7 64 r chunk_6_len
private theorem code_get_8 (r : Nat) : code[512 + r]? = tail_8[r]? := by
  rw [show 512 + r = 448 + (64 + r) by omega, code_get_7]
  exact getElem?_append_right_of_len chunk_7 tail_8 64 r chunk_7_len
private theorem code_get_9 (r : Nat) : code[576 + r]? = tail_9[r]? := by
  rw [show 576 + r = 512 + (64 + r) by omega, code_get_8]
  exact getElem?_append_right_of_len chunk_8 tail_9 64 r chunk_8_len
private theorem code_get_10 (r : Nat) : code[640 + r]? = tail_10[r]? := by
  rw [show 640 + r = 576 + (64 + r) by omega, code_get_9]
  exact getElem?_append_right_of_len chunk_9 tail_10 64 r chunk_9_len
private theorem code_get_11 (r : Nat) : code[704 + r]? = tail_11[r]? := by
  rw [show 704 + r = 640 + (64 + r) by omega, code_get_10]
  exact getElem?_append_right_of_len chunk_10 tail_11 64 r chunk_10_len

theorem fetch_at (idx : Nat) (word : BitVec 32) (instr : Instruction) (s : State)
    (hidx : idx < CODE_LEN)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hcode : code[idx]? = some word)
    (hdec : decodeInstruction word = some instr) :
    fetch image s = some instr := by
  unfold fetch
  have htoNat : s.pc.toNat = 0x1000 + 4 * idx := by
    rw [hpc, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold CODE_LEN at hidx; omega)
  have hcond : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := by omega
  have hdiv : (s.pc.toNat - 0x1000) / 4 = idx := by omega
  rw [if_pos hcond, hdiv]
  change (match code[idx]? with | some w => decodeInstruction w | none => none) = some instr
  rw [hcode]; exact hdec

theorem f_0 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 0)) : fetch image s = some (.base (.ADDI .x8 .x15 (0#12))) := fetch_at 0 0x00078413#32 (.base (.ADDI .x8 .x15 (0#12))) s (by decide) hpc ((code_get_0 0).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 0 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_1 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 1)) : fetch image s = some (.base (.ADDI .x9 .x12 (0#12))) := fetch_at 1 0x00060493#32 (.base (.ADDI .x9 .x12 (0#12))) s (by decide) hpc ((code_get_0 1).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 1 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_2 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 2)) : fetch image s = some (.base (.ADDI .x18 .x11 (0#12))) := fetch_at 2 0x00058913#32 (.base (.ADDI .x18 .x11 (0#12))) s (by decide) hpc ((code_get_0 2).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 2 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_3 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 3)) : fetch image s = some (.base (.ADDI .x5 .x10 (8#12))) := fetch_at 3 0x00850293#32 (.base (.ADDI .x5 .x10 (8#12))) s (by decide) hpc ((code_get_0 3).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 3 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_4 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 4)) : fetch image s = some (.base (.ADDI .x6 .x0 (0#12))) := fetch_at 4 0x00000313#32 (.base (.ADDI .x6 .x0 (0#12))) s (by decide) hpc ((code_get_0 4).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 4 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_5 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 5)) : fetch image s = some (.base (.ADDI .x7 .x0 (0#12))) := fetch_at 5 0x00000393#32 (.base (.ADDI .x7 .x0 (0#12))) s (by decide) hpc ((code_get_0 5).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 5 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_6 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 6)) : fetch image s = some (.base (.SLLI .x28 .x6 (3#6))) := fetch_at 6 0x00331e13#32 (.base (.SLLI .x28 .x6 (3#6))) s (by decide) hpc ((code_get_0 6).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 6 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_7 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 7)) : fetch image s = some (.base (.ADD .x28 .x8 .x28)) := fetch_at 7 0x01c40e33#32 (.base (.ADD .x28 .x8 .x28)) s (by decide) hpc ((code_get_0 7).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 7 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_8 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 8)) : fetch image s = some (.base (.LD .x29 .x5 (0#12))) := fetch_at 8 0x0002be83#32 (.base (.LD .x29 .x5 (0#12))) s (by decide) hpc ((code_get_0 8).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 8 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_9 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 9)) : fetch image s = some (.base (.SD .x28 .x29 (0#12))) := fetch_at 9 0x01de3023#32 (.base (.SD .x28 .x29 (0#12))) s (by decide) hpc ((code_get_0 9).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 9 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_10 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 10)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 10 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_0 10).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 10 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_11 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 11)) : fetch image s = some (.base (.ADDI .x28 .x28 (32#12))) := fetch_at 11 0x020e0e13#32 (.base (.ADDI .x28 .x28 (32#12))) s (by decide) hpc ((code_get_0 11).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 11 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_12 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 12)) : fetch image s = some (.base (.ADDI .x7 .x7 (1#12))) := fetch_at 12 0x00138393#32 (.base (.ADDI .x7 .x7 (1#12))) s (by decide) hpc ((code_get_0 12).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 12 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_13 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 13)) : fetch image s = some (.base (.BLT .x7 .x9 (8172#13))) := fetch_at 13 0xfe93c6e3#32 (.base (.BLT .x7 .x9 (8172#13))) s (by decide) hpc ((code_get_0 13).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 13 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_14 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 14)) : fetch image s = some (.base (.ADDI .x6 .x6 (1#12))) := fetch_at 14 0x00130313#32 (.base (.ADDI .x6 .x6 (1#12))) s (by decide) hpc ((code_get_0 14).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 14 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_15 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 15)) : fetch image s = some (.base (.BLT .x6 .x9 (8152#13))) := fetch_at 15 0xfc934ce3#32 (.base (.BLT .x6 .x9 (8152#13))) s (by decide) hpc ((code_get_0 15).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 15 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_16 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 16)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 16 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_0 16).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 16 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_17 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 17)) : fetch image s = some (.base (.BEQ .x9 .x5 (1048#13))) := fetch_at 17 0x40548c63#32 (.base (.BEQ .x9 .x5 (1048#13))) s (by decide) hpc ((code_get_0 17).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 17 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_18 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 18)) : fetch image s = some (.base (.ADDI .x19 .x0 (1#12))) := fetch_at 18 0x00100993#32 (.base (.ADDI .x19 .x0 (1#12))) s (by decide) hpc ((code_get_0 18).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 18 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_19 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 19)) : fetch image s = some (.base (.ADDI .x30 .x8 (128#12))) := fetch_at 19 0x08040f13#32 (.base (.ADDI .x30 .x8 (128#12))) s (by decide) hpc ((code_get_0 19).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 19 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_20 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 20)) : fetch image s = some (.base (.ADDI .x20 .x0 (0#12))) := fetch_at 20 0x00000a13#32 (.base (.ADDI .x20 .x0 (0#12))) s (by decide) hpc ((code_get_0 20).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 20 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_21 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 21)) : fetch image s = some (.base (.ADDI .x21 .x0 (0#12))) := fetch_at 21 0x00000a93#32 (.base (.ADDI .x21 .x0 (0#12))) s (by decide) hpc ((code_get_0 21).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 21 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_22 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 22)) : fetch image s = some (.base (.SLLI .x5 .x20 (5#6))) := fetch_at 22 0x005a1293#32 (.base (.SLLI .x5 .x20 (5#6))) s (by decide) hpc ((code_get_0 22).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 22 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_23 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 23)) : fetch image s = some (.base (.ADD .x5 .x8 .x5)) := fetch_at 23 0x005402b3#32 (.base (.ADD .x5 .x8 .x5)) s (by decide) hpc ((code_get_0 23).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 23 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_24 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 24)) : fetch image s = some (.base (.SLLI .x6 .x21 (5#6))) := fetch_at 24 0x005a9313#32 (.base (.SLLI .x6 .x21 (5#6))) s (by decide) hpc ((code_get_0 24).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 24 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_25 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 25)) : fetch image s = some (.base (.ADD .x6 .x8 .x6)) := fetch_at 25 0x00640333#32 (.base (.ADD .x6 .x8 .x6)) s (by decide) hpc ((code_get_0 25).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 25 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_26 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 26)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 26 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_0 26).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 26 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_27 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 27)) : fetch image s = some (.base (.LD .x29 .x6 (0#12))) := fetch_at 27 0x00033e83#32 (.base (.LD .x29 .x6 (0#12))) s (by decide) hpc ((code_get_0 27).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 27 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_28 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 28)) : fetch image s = some (.base (.MUL .x7 .x28 .x29)) := fetch_at 28 0x03de03b3#32 (.base (.MUL .x7 .x28 .x29)) s (by decide) hpc ((code_get_0 28).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 28 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_29 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 29)) : fetch image s = some (.base (.LD .x28 .x5 (8#12))) := fetch_at 29 0x0082be03#32 (.base (.LD .x28 .x5 (8#12))) s (by decide) hpc ((code_get_0 29).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 29 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_30 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 30)) : fetch image s = some (.base (.LD .x29 .x6 (8#12))) := fetch_at 30 0x00833e83#32 (.base (.LD .x29 .x6 (8#12))) s (by decide) hpc ((code_get_0 30).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 30 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_31 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 31)) : fetch image s = some (.base (.MUL .x28 .x28 .x29)) := fetch_at 31 0x03de0e33#32 (.base (.MUL .x28 .x28 .x29)) s (by decide) hpc ((code_get_0 31).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 31 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_32 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 32)) : fetch image s = some (.base (.ADD .x7 .x7 .x28)) := fetch_at 32 0x01c383b3#32 (.base (.ADD .x7 .x7 .x28)) s (by decide) hpc ((code_get_0 32).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 32 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_33 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 33)) : fetch image s = some (.base (.LD .x28 .x5 (16#12))) := fetch_at 33 0x0102be03#32 (.base (.LD .x28 .x5 (16#12))) s (by decide) hpc ((code_get_0 33).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 33 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_34 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 34)) : fetch image s = some (.base (.LD .x29 .x6 (16#12))) := fetch_at 34 0x01033e83#32 (.base (.LD .x29 .x6 (16#12))) s (by decide) hpc ((code_get_0 34).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 34 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_35 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 35)) : fetch image s = some (.base (.MUL .x28 .x28 .x29)) := fetch_at 35 0x03de0e33#32 (.base (.MUL .x28 .x28 .x29)) s (by decide) hpc ((code_get_0 35).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 35 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_36 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 36)) : fetch image s = some (.base (.ADD .x7 .x7 .x28)) := fetch_at 36 0x01c383b3#32 (.base (.ADD .x7 .x7 .x28)) s (by decide) hpc ((code_get_0 36).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 36 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_37 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 37)) : fetch image s = some (.base (.LD .x28 .x5 (24#12))) := fetch_at 37 0x0182be03#32 (.base (.LD .x28 .x5 (24#12))) s (by decide) hpc ((code_get_0 37).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 37 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_38 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 38)) : fetch image s = some (.base (.LD .x29 .x6 (24#12))) := fetch_at 38 0x01833e83#32 (.base (.LD .x29 .x6 (24#12))) s (by decide) hpc ((code_get_0 38).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 38 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_39 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 39)) : fetch image s = some (.base (.MUL .x28 .x28 .x29)) := fetch_at 39 0x03de0e33#32 (.base (.MUL .x28 .x28 .x29)) s (by decide) hpc ((code_get_0 39).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 39 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_40 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 40)) : fetch image s = some (.base (.ADD .x7 .x7 .x28)) := fetch_at 40 0x01c383b3#32 (.base (.ADD .x7 .x7 .x28)) s (by decide) hpc ((code_get_0 40).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 40 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_41 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 41)) : fetch image s = some (.base (.SD .x30 .x7 (0#12))) := fetch_at 41 0x007f3023#32 (.base (.SD .x30 .x7 (0#12))) s (by decide) hpc ((code_get_0 41).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 41 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_42 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 42)) : fetch image s = some (.base (.SRAI .x28 .x7 (63#6))) := fetch_at 42 0x43f3de13#32 (.base (.SRAI .x28 .x7 (63#6))) s (by decide) hpc ((code_get_0 42).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 42 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_43 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 43)) : fetch image s = some (.base (.SD .x30 .x28 (8#12))) := fetch_at 43 0x01cf3423#32 (.base (.SD .x30 .x28 (8#12))) s (by decide) hpc ((code_get_0 43).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 43 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_44 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 44)) : fetch image s = some (.base (.SD .x30 .x28 (16#12))) := fetch_at 44 0x01cf3823#32 (.base (.SD .x30 .x28 (16#12))) s (by decide) hpc ((code_get_0 44).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 44 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_45 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 45)) : fetch image s = some (.base (.SD .x30 .x28 (24#12))) := fetch_at 45 0x01cf3c23#32 (.base (.SD .x30 .x28 (24#12))) s (by decide) hpc ((code_get_0 45).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 45 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_46 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 46)) : fetch image s = some (.base (.ADDI .x30 .x30 (32#12))) := fetch_at 46 0x020f0f13#32 (.base (.ADDI .x30 .x30 (32#12))) s (by decide) hpc ((code_get_0 46).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 46 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_47 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 47)) : fetch image s = some (.base (.ADDI .x21 .x21 (1#12))) := fetch_at 47 0x001a8a93#32 (.base (.ADDI .x21 .x21 (1#12))) s (by decide) hpc ((code_get_0 47).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 47 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_48 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 48)) : fetch image s = some (.base (.BGE .x20 .x21 (8088#13))) := fetch_at 48 0xf95a5ce3#32 (.base (.BGE .x20 .x21 (8088#13))) s (by decide) hpc ((code_get_0 48).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 48 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_49 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 49)) : fetch image s = some (.base (.ADDI .x20 .x20 (1#12))) := fetch_at 49 0x001a0a13#32 (.base (.ADDI .x20 .x20 (1#12))) s (by decide) hpc ((code_get_0 49).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 49 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_50 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 50)) : fetch image s = some (.base (.BGE .x19 .x20 (8076#13))) := fetch_at 50 0xf949d6e3#32 (.base (.BGE .x19 .x20 (8076#13))) s (by decide) hpc ((code_get_0 50).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 50 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_51 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 51)) : fetch image s = some (.base (.ADDI .x20 .x0 (0#12))) := fetch_at 51 0x00000a13#32 (.base (.ADDI .x20 .x0 (0#12))) s (by decide) hpc ((code_get_0 51).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 51 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_52 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 52)) : fetch image s = some (.base (.ADDI .x10 .x20 (0#12))) := fetch_at 52 0x000a0513#32 (.base (.ADDI .x10 .x20 (0#12))) s (by decide) hpc ((code_get_0 52).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 52 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_53 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 53)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 53 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_0 53).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 53 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_54 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 54)) : fetch image s = some (.base (.JAL .x1 (944#21))) := fetch_at 54 0x3b0000ef#32 (.base (.JAL .x1 (944#21))) s (by decide) hpc ((code_get_0 54).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 54 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_55 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 55)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 55 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_0 55).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 55 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_56 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 56)) : fetch image s = some (.base (.ADDI .x21 .x20 (1#12))) := fetch_at 56 0x001a0a93#32 (.base (.ADDI .x21 .x20 (1#12))) s (by decide) hpc ((code_get_0 56).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 56 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_57 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 57)) : fetch image s = some (.base (.ADDI .x10 .x21 (0#12))) := fetch_at 57 0x000a8513#32 (.base (.ADDI .x10 .x21 (0#12))) s (by decide) hpc ((code_get_0 57).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 57 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_58 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 58)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 58 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_0 58).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 58 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_59 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 59)) : fetch image s = some (.base (.JAL .x1 (924#21))) := fetch_at 59 0x39c000ef#32 (.base (.JAL .x1 (924#21))) s (by decide) hpc ((code_get_0 59).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 59 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_60 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 60)) : fetch image s = some (.base (.ADDI .x25 .x10 (0#12))) := fetch_at 60 0x00050c93#32 (.base (.ADDI .x25 .x10 (0#12))) s (by decide) hpc ((code_get_0 60).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 60 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_61 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 61)) : fetch image s = some (.base (.ADDI .x24 .x25 (32#12))) := fetch_at 61 0x020c8c13#32 (.base (.ADDI .x24 .x25 (32#12))) s (by decide) hpc ((code_get_0 61).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 61 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_62 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 62)) : fetch image s = some (.base (.ADDI .x22 .x20 (1#12))) := fetch_at 62 0x001a0b13#32 (.base (.ADDI .x22 .x20 (1#12))) s (by decide) hpc ((code_get_0 62).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 62 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_63 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 63)) : fetch image s = some (.base (.ADDI .x10 .x22 (0#12))) := fetch_at 63 0x000b0513#32 (.base (.ADDI .x10 .x22 (0#12))) s (by decide) hpc ((code_get_0 63).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 63 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_64 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 64)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 64 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_1 0).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 0 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_65 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 65)) : fetch image s = some (.base (.JAL .x1 (900#21))) := fetch_at 65 0x384000ef#32 (.base (.JAL .x1 (900#21))) s (by decide) hpc ((code_get_1 1).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 1 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_66 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 66)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 66 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_1 2).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 2 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_67 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 67)) : fetch image s = some (.base (.BNE .x20 .x0 (76#13))) := fetch_at 67 0x040a1663#32 (.base (.BNE .x20 .x0 (76#13))) s (by decide) hpc ((code_get_1 3).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 3 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_68 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 68)) : fetch image s = some (.base (.LD .x5 .x23 (0#12))) := fetch_at 68 0x000bb283#32 (.base (.LD .x5 .x23 (0#12))) s (by decide) hpc ((code_get_1 4).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 4 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_69 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 69)) : fetch image s = some (.base (.LD .x6 .x24 (0#12))) := fetch_at 69 0x000c3303#32 (.base (.LD .x6 .x24 (0#12))) s (by decide) hpc ((code_get_1 5).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 5 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_70 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 70)) : fetch image s = some (.base (.MUL .x7 .x5 .x6)) := fetch_at 70 0x026283b3#32 (.base (.MUL .x7 .x5 .x6)) s (by decide) hpc ((code_get_1 6).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 6 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_71 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 71)) : fetch image s = some (.base (.MULH .x28 .x5 .x6)) := fetch_at 71 0x02629e33#32 (.base (.MULH .x28 .x5 .x6)) s (by decide) hpc ((code_get_1 7).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 7 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_72 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 72)) : fetch image s = some (.base (.LD .x5 .x25 (0#12))) := fetch_at 72 0x000cb283#32 (.base (.LD .x5 .x25 (0#12))) s (by decide) hpc ((code_get_1 8).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 8 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_73 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 73)) : fetch image s = some (.base (.LD .x6 .x12 (0#12))) := fetch_at 73 0x00063303#32 (.base (.LD .x6 .x12 (0#12))) s (by decide) hpc ((code_get_1 9).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 9 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_74 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 74)) : fetch image s = some (.base (.MUL .x29 .x5 .x6)) := fetch_at 74 0x02628eb3#32 (.base (.MUL .x29 .x5 .x6)) s (by decide) hpc ((code_get_1 10).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 10 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_75 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 75)) : fetch image s = some (.base (.MULH .x30 .x5 .x6)) := fetch_at 75 0x02629f33#32 (.base (.MULH .x30 .x5 .x6)) s (by decide) hpc ((code_get_1 11).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 11 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_76 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 76)) : fetch image s = some (.base (.SLTU .x31 .x7 .x29)) := fetch_at 76 0x01d3bfb3#32 (.base (.SLTU .x31 .x7 .x29)) s (by decide) hpc ((code_get_1 12).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 12 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_77 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 77)) : fetch image s = some (.base (.SUB .x7 .x7 .x29)) := fetch_at 77 0x41d383b3#32 (.base (.SUB .x7 .x7 .x29)) s (by decide) hpc ((code_get_1 13).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 13 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_78 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 78)) : fetch image s = some (.base (.SUB .x28 .x28 .x30)) := fetch_at 78 0x41ee0e33#32 (.base (.SUB .x28 .x28 .x30)) s (by decide) hpc ((code_get_1 14).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 14 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_79 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 79)) : fetch image s = some (.base (.SUB .x28 .x28 .x31)) := fetch_at 79 0x41fe0e33#32 (.base (.SUB .x28 .x28 .x31)) s (by decide) hpc ((code_get_1 15).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 15 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_80 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 80)) : fetch image s = some (.base (.SRAI .x29 .x28 (63#6))) := fetch_at 80 0x43fe5e93#32 (.base (.SRAI .x29 .x28 (63#6))) s (by decide) hpc ((code_get_1 16).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 16 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_81 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 81)) : fetch image s = some (.base (.SD .x24 .x7 (0#12))) := fetch_at 81 0x007c3023#32 (.base (.SD .x24 .x7 (0#12))) s (by decide) hpc ((code_get_1 17).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 17 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_82 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 82)) : fetch image s = some (.base (.SD .x24 .x28 (8#12))) := fetch_at 82 0x01cc3423#32 (.base (.SD .x24 .x28 (8#12))) s (by decide) hpc ((code_get_1 18).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 18 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_83 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 83)) : fetch image s = some (.base (.SD .x24 .x29 (16#12))) := fetch_at 83 0x01dc3823#32 (.base (.SD .x24 .x29 (16#12))) s (by decide) hpc ((code_get_1 19).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 19 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_84 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 84)) : fetch image s = some (.base (.SD .x24 .x29 (24#12))) := fetch_at 84 0x01dc3c23#32 (.base (.SD .x24 .x29 (24#12))) s (by decide) hpc ((code_get_1 20).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 20 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_85 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 85)) : fetch image s = some (.base (.JAL .x0 (76#21))) := fetch_at 85 0x04c0006f#32 (.base (.JAL .x0 (76#21))) s (by decide) hpc ((code_get_1 21).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 21 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_86 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 86)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 86 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_1 22).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 22 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_87 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 87)) : fetch image s = some (.base (.ADDI .x11 .x25 (0#12))) := fetch_at 87 0x000c8593#32 (.base (.ADDI .x11 .x25 (0#12))) s (by decide) hpc ((code_get_1 23).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 23 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_88 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 88)) : fetch image s = some (.base (.JAL .x1 (1132#21))) := fetch_at 88 0x46c000ef#32 (.base (.JAL .x1 (1132#21))) s (by decide) hpc ((code_get_1 24).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 24 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_89 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 89)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 89 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_1 25).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 25 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_90 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 90)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 90 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_1 26).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 26 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_91 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 91)) : fetch image s = some (.base (.ADDI .x12 .x24 (0#12))) := fetch_at 91 0x000c0613#32 (.base (.ADDI .x12 .x24 (0#12))) s (by decide) hpc ((code_get_1 27).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 27 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_92 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 92)) : fetch image s = some (.base (.JAL .x1 (1116#21))) := fetch_at 92 0x45c000ef#32 (.base (.JAL .x1 (1116#21))) s (by decide) hpc ((code_get_1 28).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 28 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_93 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 93)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 93 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_1 29).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 29 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_94 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 94)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 94 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_1 30).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 30 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_95 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 95)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 95 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_1 31).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 31 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_96 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 96)) : fetch image s = some (.base (.JAL .x1 (916#21))) := fetch_at 96 0x394000ef#32 (.base (.JAL .x1 (916#21))) s (by decide) hpc ((code_get_1 32).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 32 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_97 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 97)) : fetch image s = some (.base (.ADDI .x10 .x20 (4095#12))) := fetch_at 97 0xfffa0513#32 (.base (.ADDI .x10 .x20 (4095#12))) s (by decide) hpc ((code_get_1 33).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 33 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_98 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 98)) : fetch image s = some (.base (.ADDI .x11 .x20 (4095#12))) := fetch_at 98 0xfffa0593#32 (.base (.ADDI .x11 .x20 (4095#12))) s (by decide) hpc ((code_get_1 34).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 34 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_99 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 99)) : fetch image s = some (.base (.JAL .x1 (764#21))) := fetch_at 99 0x2fc000ef#32 (.base (.JAL .x1 (764#21))) s (by decide) hpc ((code_get_1 35).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 35 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_100 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 100)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 100 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_1 36).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 36 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_101 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 101)) : fetch image s = some (.base (.ADDI .x10 .x24 (0#12))) := fetch_at 101 0x000c0513#32 (.base (.ADDI .x10 .x24 (0#12))) s (by decide) hpc ((code_get_1 37).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 37 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_102 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 102)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 102 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_1 38).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 38 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_103 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 103)) : fetch image s = some (.base (.JAL .x1 (2160#21))) := fetch_at 103 0x071000ef#32 (.base (.JAL .x1 (2160#21))) s (by decide) hpc ((code_get_1 39).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 39 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_104 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 104)) : fetch image s = some (.base (.ADDI .x24 .x24 (32#12))) := fetch_at 104 0x020c0c13#32 (.base (.ADDI .x24 .x24 (32#12))) s (by decide) hpc ((code_get_1 40).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 40 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_105 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 105)) : fetch image s = some (.base (.ADDI .x22 .x22 (1#12))) := fetch_at 105 0x001b0b13#32 (.base (.ADDI .x22 .x22 (1#12))) s (by decide) hpc ((code_get_1 41).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 41 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_106 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 106)) : fetch image s = some (.base (.BGE .x21 .x22 (8020#13))) := fetch_at 106 0xf56adae3#32 (.base (.BGE .x21 .x22 (8020#13))) s (by decide) hpc ((code_get_1 42).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 42 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_107 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 107)) : fetch image s = some (.base (.ADDI .x21 .x21 (1#12))) := fetch_at 107 0x001a8a93#32 (.base (.ADDI .x21 .x21 (1#12))) s (by decide) hpc ((code_get_1 43).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 43 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_108 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 108)) : fetch image s = some (.base (.BGE .x19 .x21 (7988#13))) := fetch_at 108 0xf359dae3#32 (.base (.BGE .x19 .x21 (7988#13))) s (by decide) hpc ((code_get_1 44).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 44 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_109 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 109)) : fetch image s = some (.base (.ADDI .x20 .x20 (1#12))) := fetch_at 109 0x001a0a13#32 (.base (.ADDI .x20 .x20 (1#12))) s (by decide) hpc ((code_get_1 45).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 45 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_110 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 110)) : fetch image s = some (.base (.BLT .x20 .x19 (7960#13))) := fetch_at 110 0xf13a4ce3#32 (.base (.BLT .x20 .x19 (7960#13))) s (by decide) hpc ((code_get_1 46).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 46 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_111 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 111)) : fetch image s = some (.base (.ADDI .x20 .x19 (4095#12))) := fetch_at 111 0xfff98a13#32 (.base (.ADDI .x20 .x19 (4095#12))) s (by decide) hpc ((code_get_1 47).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 47 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_112 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 112)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 112 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_1 48).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 48 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_113 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 113)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 113 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_1 49).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 49 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_114 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 114)) : fetch image s = some (.base (.JAL .x1 (704#21))) := fetch_at 114 0x2c0000ef#32 (.base (.JAL .x1 (704#21))) s (by decide) hpc ((code_get_1 50).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 50 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_115 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 115)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 115 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_1 51).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 51 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_116 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 116)) : fetch image s = some (.base (.ADDI .x10 .x20 (0#12))) := fetch_at 116 0x000a0513#32 (.base (.ADDI .x10 .x20 (0#12))) s (by decide) hpc ((code_get_1 52).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 52 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_117 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 117)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 117 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_1 53).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 53 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_118 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 118)) : fetch image s = some (.base (.JAL .x1 (688#21))) := fetch_at 118 0x2b0000ef#32 (.base (.JAL .x1 (688#21))) s (by decide) hpc ((code_get_1 54).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 54 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_119 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 119)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 119 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_1 55).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 55 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_120 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 120)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 120 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_1 56).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 56 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_121 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 121)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 121 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_1 57).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 57 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_122 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 122)) : fetch image s = some (.base (.JAL .x1 (2092#21))) := fetch_at 122 0x02d000ef#32 (.base (.JAL .x1 (2092#21))) s (by decide) hpc ((code_get_1 58).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 58 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_123 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 123)) : fetch image s = some (.base (.BEQ .x10 .x0 (188#13))) := fetch_at 123 0x0a050e63#32 (.base (.BEQ .x10 .x0 (188#13))) s (by decide) hpc ((code_get_1 59).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 59 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_124 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 124)) : fetch image s = some (.base (.ADDI .x21 .x10 (0#12))) := fetch_at 124 0x00050a93#32 (.base (.ADDI .x21 .x10 (0#12))) s (by decide) hpc ((code_get_1 60).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 60 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_125 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 125)) : fetch image s = some (.base (.SLLI .x5 .x19 (5#6))) := fetch_at 125 0x00599293#32 (.base (.SLLI .x5 .x19 (5#6))) s (by decide) hpc ((code_get_1 61).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 61 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_126 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 126)) : fetch image s = some (.base (.ADD .x5 .x8 .x5)) := fetch_at 126 0x005402b3#32 (.base (.ADD .x5 .x8 .x5)) s (by decide) hpc ((code_get_1 62).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 62 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_127 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 127)) : fetch image s = some (.base (.SLLI .x6 .x20 (5#6))) := fetch_at 127 0x005a1313#32 (.base (.SLLI .x6 .x20 (5#6))) s (by decide) hpc ((code_get_1 63).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 63 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_128 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 128)) : fetch image s = some (.base (.ADD .x6 .x8 .x6)) := fetch_at 128 0x00640333#32 (.base (.ADD .x6 .x8 .x6)) s (by decide) hpc ((code_get_2 0).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 0 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_129 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 129)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 129 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_2 1).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 1 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_130 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 130)) : fetch image s = some (.base (.LD .x29 .x6 (0#12))) := fetch_at 130 0x00033e83#32 (.base (.LD .x29 .x6 (0#12))) s (by decide) hpc ((code_get_2 2).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 2 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_131 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 131)) : fetch image s = some (.base (.MUL .x29 .x21 .x29)) := fetch_at 131 0x03da8eb3#32 (.base (.MUL .x29 .x21 .x29)) s (by decide) hpc ((code_get_2 3).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 3 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_132 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 132)) : fetch image s = some (.base (.SUB .x28 .x28 .x29)) := fetch_at 132 0x41de0e33#32 (.base (.SUB .x28 .x28 .x29)) s (by decide) hpc ((code_get_2 4).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 4 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_133 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 133)) : fetch image s = some (.base (.SD .x5 .x28 (0#12))) := fetch_at 133 0x01c2b023#32 (.base (.SD .x5 .x28 (0#12))) s (by decide) hpc ((code_get_2 5).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 5 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_134 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 134)) : fetch image s = some (.base (.LD .x28 .x5 (8#12))) := fetch_at 134 0x0082be03#32 (.base (.LD .x28 .x5 (8#12))) s (by decide) hpc ((code_get_2 6).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 6 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_135 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 135)) : fetch image s = some (.base (.LD .x29 .x6 (8#12))) := fetch_at 135 0x00833e83#32 (.base (.LD .x29 .x6 (8#12))) s (by decide) hpc ((code_get_2 7).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 7 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_136 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 136)) : fetch image s = some (.base (.MUL .x29 .x21 .x29)) := fetch_at 136 0x03da8eb3#32 (.base (.MUL .x29 .x21 .x29)) s (by decide) hpc ((code_get_2 8).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 8 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_137 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 137)) : fetch image s = some (.base (.SUB .x28 .x28 .x29)) := fetch_at 137 0x41de0e33#32 (.base (.SUB .x28 .x28 .x29)) s (by decide) hpc ((code_get_2 9).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 9 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_138 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 138)) : fetch image s = some (.base (.SD .x5 .x28 (8#12))) := fetch_at 138 0x01c2b423#32 (.base (.SD .x5 .x28 (8#12))) s (by decide) hpc ((code_get_2 10).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 10 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_139 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 139)) : fetch image s = some (.base (.LD .x28 .x5 (16#12))) := fetch_at 139 0x0102be03#32 (.base (.LD .x28 .x5 (16#12))) s (by decide) hpc ((code_get_2 11).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 11 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_140 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 140)) : fetch image s = some (.base (.LD .x29 .x6 (16#12))) := fetch_at 140 0x01033e83#32 (.base (.LD .x29 .x6 (16#12))) s (by decide) hpc ((code_get_2 12).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 12 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_141 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 141)) : fetch image s = some (.base (.MUL .x29 .x21 .x29)) := fetch_at 141 0x03da8eb3#32 (.base (.MUL .x29 .x21 .x29)) s (by decide) hpc ((code_get_2 13).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 13 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_142 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 142)) : fetch image s = some (.base (.SUB .x28 .x28 .x29)) := fetch_at 142 0x41de0e33#32 (.base (.SUB .x28 .x28 .x29)) s (by decide) hpc ((code_get_2 14).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 14 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_143 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 143)) : fetch image s = some (.base (.SD .x5 .x28 (16#12))) := fetch_at 143 0x01c2b823#32 (.base (.SD .x5 .x28 (16#12))) s (by decide) hpc ((code_get_2 15).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 15 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_144 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 144)) : fetch image s = some (.base (.LD .x28 .x5 (24#12))) := fetch_at 144 0x0182be03#32 (.base (.LD .x28 .x5 (24#12))) s (by decide) hpc ((code_get_2 16).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 16 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_145 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 145)) : fetch image s = some (.base (.LD .x29 .x6 (24#12))) := fetch_at 145 0x01833e83#32 (.base (.LD .x29 .x6 (24#12))) s (by decide) hpc ((code_get_2 17).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 17 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_146 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 146)) : fetch image s = some (.base (.MUL .x29 .x21 .x29)) := fetch_at 146 0x03da8eb3#32 (.base (.MUL .x29 .x21 .x29)) s (by decide) hpc ((code_get_2 18).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 18 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_147 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 147)) : fetch image s = some (.base (.SUB .x28 .x28 .x29)) := fetch_at 147 0x41de0e33#32 (.base (.SUB .x28 .x28 .x29)) s (by decide) hpc ((code_get_2 19).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 19 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_148 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 148)) : fetch image s = some (.base (.SD .x5 .x28 (24#12))) := fetch_at 148 0x01c2bc23#32 (.base (.SD .x5 .x28 (24#12))) s (by decide) hpc ((code_get_2 20).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 20 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_149 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 149)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 149 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_2 21).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 21 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_150 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 150)) : fetch image s = some (.base (.ADDI .x11 .x0 (0#12))) := fetch_at 150 0x00000593#32 (.base (.ADDI .x11 .x0 (0#12))) s (by decide) hpc ((code_get_2 22).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 22 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_151 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 151)) : fetch image s = some (.base (.JAL .x1 (556#21))) := fetch_at 151 0x22c000ef#32 (.base (.JAL .x1 (556#21))) s (by decide) hpc ((code_get_2 23).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 23 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_152 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 152)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 152 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_2 24).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 24 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_153 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 153)) : fetch image s = some (.base (.ADDI .x10 .x20 (0#12))) := fetch_at 153 0x000a0513#32 (.base (.ADDI .x10 .x20 (0#12))) s (by decide) hpc ((code_get_2 25).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 25 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_154 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 154)) : fetch image s = some (.base (.ADDI .x11 .x0 (0#12))) := fetch_at 154 0x00000593#32 (.base (.ADDI .x11 .x0 (0#12))) s (by decide) hpc ((code_get_2 26).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 26 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_155 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 155)) : fetch image s = some (.base (.JAL .x1 (540#21))) := fetch_at 155 0x21c000ef#32 (.base (.JAL .x1 (540#21))) s (by decide) hpc ((code_get_2 27).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 27 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_156 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 156)) : fetch image s = some (.base (.ADDI .x24 .x10 (0#12))) := fetch_at 156 0x00050c13#32 (.base (.ADDI .x24 .x10 (0#12))) s (by decide) hpc ((code_get_2 28).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 28 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_157 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 157)) : fetch image s = some (.base (.ADDI .x22 .x0 (0#12))) := fetch_at 157 0x00000b13#32 (.base (.ADDI .x22 .x0 (0#12))) s (by decide) hpc ((code_get_2 29).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 29 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_158 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 158)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 158 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_2 30).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 30 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_159 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 159)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 159 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_2 31).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 31 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_160 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 160)) : fetch image s = some (.base (.ADDI .x12 .x24 (0#12))) := fetch_at 160 0x000c0613#32 (.base (.ADDI .x12 .x24 (0#12))) s (by decide) hpc ((code_get_2 32).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 32 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_161 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 161)) : fetch image s = some (.base (.JAL .x1 (840#21))) := fetch_at 161 0x348000ef#32 (.base (.JAL .x1 (840#21))) s (by decide) hpc ((code_get_2 33).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 33 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_162 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 162)) : fetch image s = some (.base (.ADDI .x10 .x23 (0#12))) := fetch_at 162 0x000b8513#32 (.base (.ADDI .x10 .x23 (0#12))) s (by decide) hpc ((code_get_2 34).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 34 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_163 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 163)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 163 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_2 35).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 35 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_164 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 164)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 164 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_2 36).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 36 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_165 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 165)) : fetch image s = some (.base (.JAL .x1 (640#21))) := fetch_at 165 0x280000ef#32 (.base (.JAL .x1 (640#21))) s (by decide) hpc ((code_get_2 37).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 37 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_166 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 166)) : fetch image s = some (.base (.ADDI .x23 .x23 (32#12))) := fetch_at 166 0x020b8b93#32 (.base (.ADDI .x23 .x23 (32#12))) s (by decide) hpc ((code_get_2 38).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 38 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_167 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 167)) : fetch image s = some (.base (.ADDI .x24 .x24 (32#12))) := fetch_at 167 0x020c0c13#32 (.base (.ADDI .x24 .x24 (32#12))) s (by decide) hpc ((code_get_2 39).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 39 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_168 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 168)) : fetch image s = some (.base (.ADDI .x22 .x22 (1#12))) := fetch_at 168 0x001b0b13#32 (.base (.ADDI .x22 .x22 (1#12))) s (by decide) hpc ((code_get_2 40).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 40 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_169 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 169)) : fetch image s = some (.base (.BGE .x20 .x22 (8148#13))) := fetch_at 169 0xfd6a5ae3#32 (.base (.BGE .x20 .x22 (8148#13))) s (by decide) hpc ((code_get_2 41).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 41 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_170 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 170)) : fetch image s = some (.base (.ADDI .x20 .x20 (4095#12))) := fetch_at 170 0xfffa0a13#32 (.base (.ADDI .x20 .x20 (4095#12))) s (by decide) hpc ((code_get_2 42).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 42 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_171 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 171)) : fetch image s = some (.base (.BGE .x20 .x0 (7956#13))) := fetch_at 171 0xf00a5ae3#32 (.base (.BGE .x20 .x0 (7956#13))) s (by decide) hpc ((code_get_2 43).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 43 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_172 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 172)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 172 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_2 44).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 44 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_173 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 173)) : fetch image s = some (.base (.ADDI .x11 .x19 (0#12))) := fetch_at 173 0x00098593#32 (.base (.ADDI .x11 .x19 (0#12))) s (by decide) hpc ((code_get_2 45).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 45 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_174 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 174)) : fetch image s = some (.base (.JAL .x1 (464#21))) := fetch_at 174 0x1d0000ef#32 (.base (.JAL .x1 (464#21))) s (by decide) hpc ((code_get_2 46).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 46 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_175 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 175)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 175 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_2 47).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 47 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_176 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 176)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 176 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_2 48).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 48 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_177 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 177)) : fetch image s = some (.base (.BNE .x19 .x5 (40#13))) := fetch_at 177 0x02599463#32 (.base (.BNE .x19 .x5 (40#13))) s (by decide) hpc ((code_get_2 49).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 49 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_178 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 178)) : fetch image s = some (.base (.LD .x5 .x23 (0#12))) := fetch_at 178 0x000bb283#32 (.base (.LD .x5 .x23 (0#12))) s (by decide) hpc ((code_get_2 50).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 50 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_179 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 179)) : fetch image s = some (.base (.SD .x8 .x5 (448#12))) := fetch_at 179 0x1c543023#32 (.base (.SD .x8 .x5 (448#12))) s (by decide) hpc ((code_get_2 51).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 51 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_180 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 180)) : fetch image s = some (.base (.LD .x5 .x23 (8#12))) := fetch_at 180 0x008bb283#32 (.base (.LD .x5 .x23 (8#12))) s (by decide) hpc ((code_get_2 52).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 52 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_181 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 181)) : fetch image s = some (.base (.SD .x8 .x5 (456#12))) := fetch_at 181 0x1c543423#32 (.base (.SD .x8 .x5 (456#12))) s (by decide) hpc ((code_get_2 53).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 53 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_182 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 182)) : fetch image s = some (.base (.LD .x5 .x23 (16#12))) := fetch_at 182 0x010bb283#32 (.base (.LD .x5 .x23 (16#12))) s (by decide) hpc ((code_get_2 54).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 54 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_183 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 183)) : fetch image s = some (.base (.SD .x8 .x5 (464#12))) := fetch_at 183 0x1c543823#32 (.base (.SD .x8 .x5 (464#12))) s (by decide) hpc ((code_get_2 55).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 55 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_184 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 184)) : fetch image s = some (.base (.LD .x5 .x23 (24#12))) := fetch_at 184 0x018bb283#32 (.base (.LD .x5 .x23 (24#12))) s (by decide) hpc ((code_get_2 56).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 56 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_185 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 185)) : fetch image s = some (.base (.SD .x8 .x5 (472#12))) := fetch_at 185 0x1c543c23#32 (.base (.SD .x8 .x5 (472#12))) s (by decide) hpc ((code_get_2 57).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 57 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_186 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 186)) : fetch image s = some (.base (.JAL .x0 (32#21))) := fetch_at 186 0x0200006f#32 (.base (.JAL .x0 (32#21))) s (by decide) hpc ((code_get_2 58).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 58 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_187 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 187)) : fetch image s = some (.base (.ADDI .x10 .x19 (4094#12))) := fetch_at 187 0xffe98513#32 (.base (.ADDI .x10 .x19 (4094#12))) s (by decide) hpc ((code_get_2 59).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 59 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_188 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 188)) : fetch image s = some (.base (.ADDI .x11 .x19 (4094#12))) := fetch_at 188 0xffe98593#32 (.base (.ADDI .x11 .x19 (4094#12))) s (by decide) hpc ((code_get_2 60).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 60 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_189 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 189)) : fetch image s = some (.base (.JAL .x1 (404#21))) := fetch_at 189 0x194000ef#32 (.base (.JAL .x1 (404#21))) s (by decide) hpc ((code_get_2 61).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 61 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_190 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 190)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 190 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_2 62).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 62 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_191 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 191)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 191 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_2 63).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 63 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_192 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 192)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 192 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_3 0).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 0 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_193 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 193)) : fetch image s = some (.base (.JAL .x1 (712#21))) := fetch_at 193 0x2c8000ef#32 (.base (.JAL .x1 (712#21))) s (by decide) hpc ((code_get_3 1).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 1 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_194 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 194)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 194 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_3 2).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 2 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_195 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 195)) : fetch image s = some (.base (.ADDI .x11 .x19 (4095#12))) := fetch_at 195 0xfff98593#32 (.base (.ADDI .x11 .x19 (4095#12))) s (by decide) hpc ((code_get_3 3).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 3 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_196 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 196)) : fetch image s = some (.base (.JAL .x1 (376#21))) := fetch_at 196 0x178000ef#32 (.base (.JAL .x1 (376#21))) s (by decide) hpc ((code_get_3 4).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 4 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_197 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 197)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 197 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_3 5).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 5 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_198 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 198)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 198 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_3 6).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 6 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_199 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 199)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 199 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_3 7).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 7 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_200 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 200)) : fetch image s = some (.base (.ADDI .x12 .x23 (0#12))) := fetch_at 200 0x000b8613#32 (.base (.ADDI .x12 .x23 (0#12))) s (by decide) hpc ((code_get_3 8).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 8 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_201 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 201)) : fetch image s = some (.base (.JAL .x1 (680#21))) := fetch_at 201 0x2a8000ef#32 (.base (.JAL .x1 (680#21))) s (by decide) hpc ((code_get_3 9).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 9 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_202 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 202)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 202 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_3 10).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 10 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_203 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 203)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 203 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_3 11).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 11 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_204 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 204)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 204 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_3 12).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 12 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_205 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 205)) : fetch image s = some (.base (.JAL .x1 (372#21))) := fetch_at 205 0x174000ef#32 (.base (.JAL .x1 (372#21))) s (by decide) hpc ((code_get_3 13).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 13 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_206 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 206)) : fetch image s = some (.base (.LD .x5 .x8 (448#12))) := fetch_at 206 0x1c043283#32 (.base (.LD .x5 .x8 (448#12))) s (by decide) hpc ((code_get_3 14).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 14 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_207 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 207)) : fetch image s = some (.base (.LD .x6 .x8 (456#12))) := fetch_at 207 0x1c843303#32 (.base (.LD .x6 .x8 (456#12))) s (by decide) hpc ((code_get_3 15).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 15 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_208 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 208)) : fetch image s = some (.base (.LD .x7 .x8 (464#12))) := fetch_at 208 0x1d043383#32 (.base (.LD .x7 .x8 (464#12))) s (by decide) hpc ((code_get_3 16).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 16 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_209 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 209)) : fetch image s = some (.base (.LD .x28 .x8 (472#12))) := fetch_at 209 0x1d843e03#32 (.base (.LD .x28 .x8 (472#12))) s (by decide) hpc ((code_get_3 17).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 17 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_210 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 210)) : fetch image s = some (.base (.SLLI .x28 .x28 (8#6))) := fetch_at 210 0x008e1e13#32 (.base (.SLLI .x28 .x28 (8#6))) s (by decide) hpc ((code_get_3 18).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 18 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_211 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 211)) : fetch image s = some (.base (.SRLI .x29 .x7 (56#6))) := fetch_at 211 0x0383de93#32 (.base (.SRLI .x29 .x7 (56#6))) s (by decide) hpc ((code_get_3 19).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 19 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_212 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 212)) : fetch image s = some (.base (.OR .x28 .x28 .x29)) := fetch_at 212 0x01de6e33#32 (.base (.OR .x28 .x28 .x29)) s (by decide) hpc ((code_get_3 20).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 20 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_213 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 213)) : fetch image s = some (.base (.SD .x8 .x28 (472#12))) := fetch_at 213 0x1dc43c23#32 (.base (.SD .x8 .x28 (472#12))) s (by decide) hpc ((code_get_3 21).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 21 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_214 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 214)) : fetch image s = some (.base (.SLLI .x7 .x7 (8#6))) := fetch_at 214 0x00839393#32 (.base (.SLLI .x7 .x7 (8#6))) s (by decide) hpc ((code_get_3 22).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 22 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_215 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 215)) : fetch image s = some (.base (.SRLI .x29 .x6 (56#6))) := fetch_at 215 0x03835e93#32 (.base (.SRLI .x29 .x6 (56#6))) s (by decide) hpc ((code_get_3 23).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 23 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_216 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 216)) : fetch image s = some (.base (.OR .x7 .x7 .x29)) := fetch_at 216 0x01d3e3b3#32 (.base (.OR .x7 .x7 .x29)) s (by decide) hpc ((code_get_3 24).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 24 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_217 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 217)) : fetch image s = some (.base (.SD .x8 .x7 (464#12))) := fetch_at 217 0x1c743823#32 (.base (.SD .x8 .x7 (464#12))) s (by decide) hpc ((code_get_3 25).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 25 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_218 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 218)) : fetch image s = some (.base (.SLLI .x6 .x6 (8#6))) := fetch_at 218 0x00831313#32 (.base (.SLLI .x6 .x6 (8#6))) s (by decide) hpc ((code_get_3 26).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 26 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_219 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 219)) : fetch image s = some (.base (.SRLI .x29 .x5 (56#6))) := fetch_at 219 0x0382de93#32 (.base (.SRLI .x29 .x5 (56#6))) s (by decide) hpc ((code_get_3 27).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 27 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_220 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 220)) : fetch image s = some (.base (.OR .x6 .x6 .x29)) := fetch_at 220 0x01d36333#32 (.base (.OR .x6 .x6 .x29)) s (by decide) hpc ((code_get_3 28).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 28 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_221 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 221)) : fetch image s = some (.base (.SD .x8 .x6 (456#12))) := fetch_at 221 0x1c643423#32 (.base (.SD .x8 .x6 (456#12))) s (by decide) hpc ((code_get_3 29).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 29 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_222 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 222)) : fetch image s = some (.base (.SLLI .x5 .x5 (8#6))) := fetch_at 222 0x00829293#32 (.base (.SLLI .x5 .x5 (8#6))) s (by decide) hpc ((code_get_3 30).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 30 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_223 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 223)) : fetch image s = some (.base (.SD .x8 .x5 (448#12))) := fetch_at 223 0x1c543023#32 (.base (.SD .x8 .x5 (448#12))) s (by decide) hpc ((code_get_3 31).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 31 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_224 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 224)) : fetch image s = some (.base (.ADDI .x10 .x19 (4095#12))) := fetch_at 224 0xfff98513#32 (.base (.ADDI .x10 .x19 (4095#12))) s (by decide) hpc ((code_get_3 32).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 32 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_225 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 225)) : fetch image s = some (.base (.ADDI .x11 .x19 (4095#12))) := fetch_at 225 0xfff98593#32 (.base (.ADDI .x11 .x19 (4095#12))) s (by decide) hpc ((code_get_3 33).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 33 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_226 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 226)) : fetch image s = some (.base (.JAL .x1 (256#21))) := fetch_at 226 0x100000ef#32 (.base (.JAL .x1 (256#21))) s (by decide) hpc ((code_get_3 34).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 34 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_227 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 227)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 227 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_3 35).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 35 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_228 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 228)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 228 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_3 36).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 36 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_229 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 229)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 229 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_3 37).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 37 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_230 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 230)) : fetch image s = some (.base (.ADDI .x12 .x23 (0#12))) := fetch_at 230 0x000b8613#32 (.base (.ADDI .x12 .x23 (0#12))) s (by decide) hpc ((code_get_3 38).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 38 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_231 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 231)) : fetch image s = some (.base (.JAL .x1 (560#21))) := fetch_at 231 0x230000ef#32 (.base (.JAL .x1 (560#21))) s (by decide) hpc ((code_get_3 39).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 39 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_232 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 232)) : fetch image s = some (.base (.LD .x5 .x8 (480#12))) := fetch_at 232 0x1e043283#32 (.base (.LD .x5 .x8 (480#12))) s (by decide) hpc ((code_get_3 40).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 40 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_233 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 233)) : fetch image s = some (.base (.LD .x6 .x8 (488#12))) := fetch_at 233 0x1e843303#32 (.base (.LD .x6 .x8 (488#12))) s (by decide) hpc ((code_get_3 41).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 41 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_234 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 234)) : fetch image s = some (.base (.LD .x7 .x8 (496#12))) := fetch_at 234 0x1f043383#32 (.base (.LD .x7 .x8 (496#12))) s (by decide) hpc ((code_get_3 42).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 42 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_235 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 235)) : fetch image s = some (.base (.LD .x28 .x8 (504#12))) := fetch_at 235 0x1f843e03#32 (.base (.LD .x28 .x8 (504#12))) s (by decide) hpc ((code_get_3 43).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 43 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_236 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 236)) : fetch image s = some (.base (.SLLI .x28 .x28 (6#6))) := fetch_at 236 0x006e1e13#32 (.base (.SLLI .x28 .x28 (6#6))) s (by decide) hpc ((code_get_3 44).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 44 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_237 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 237)) : fetch image s = some (.base (.SRLI .x29 .x7 (58#6))) := fetch_at 237 0x03a3de93#32 (.base (.SRLI .x29 .x7 (58#6))) s (by decide) hpc ((code_get_3 45).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 45 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_238 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 238)) : fetch image s = some (.base (.OR .x28 .x28 .x29)) := fetch_at 238 0x01de6e33#32 (.base (.OR .x28 .x28 .x29)) s (by decide) hpc ((code_get_3 46).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 46 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_239 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 239)) : fetch image s = some (.base (.SD .x8 .x28 (152#12))) := fetch_at 239 0x09c43c23#32 (.base (.SD .x8 .x28 (152#12))) s (by decide) hpc ((code_get_3 47).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 47 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_240 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 240)) : fetch image s = some (.base (.SLLI .x7 .x7 (6#6))) := fetch_at 240 0x00639393#32 (.base (.SLLI .x7 .x7 (6#6))) s (by decide) hpc ((code_get_3 48).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 48 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_241 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 241)) : fetch image s = some (.base (.SRLI .x29 .x6 (58#6))) := fetch_at 241 0x03a35e93#32 (.base (.SRLI .x29 .x6 (58#6))) s (by decide) hpc ((code_get_3 49).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 49 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_242 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 242)) : fetch image s = some (.base (.OR .x7 .x7 .x29)) := fetch_at 242 0x01d3e3b3#32 (.base (.OR .x7 .x7 .x29)) s (by decide) hpc ((code_get_3 50).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 50 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_243 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 243)) : fetch image s = some (.base (.SD .x8 .x7 (144#12))) := fetch_at 243 0x08743823#32 (.base (.SD .x8 .x7 (144#12))) s (by decide) hpc ((code_get_3 51).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 51 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_244 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 244)) : fetch image s = some (.base (.SLLI .x6 .x6 (6#6))) := fetch_at 244 0x00631313#32 (.base (.SLLI .x6 .x6 (6#6))) s (by decide) hpc ((code_get_3 52).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 52 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_245 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 245)) : fetch image s = some (.base (.SRLI .x29 .x5 (58#6))) := fetch_at 245 0x03a2de93#32 (.base (.SRLI .x29 .x5 (58#6))) s (by decide) hpc ((code_get_3 53).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 53 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_246 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 246)) : fetch image s = some (.base (.OR .x6 .x6 .x29)) := fetch_at 246 0x01d36333#32 (.base (.OR .x6 .x6 .x29)) s (by decide) hpc ((code_get_3 54).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 54 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_247 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 247)) : fetch image s = some (.base (.SD .x8 .x6 (136#12))) := fetch_at 247 0x08643423#32 (.base (.SD .x8 .x6 (136#12))) s (by decide) hpc ((code_get_3 55).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 55 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_248 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 248)) : fetch image s = some (.base (.SLLI .x5 .x5 (6#6))) := fetch_at 248 0x00629293#32 (.base (.SLLI .x5 .x5 (6#6))) s (by decide) hpc ((code_get_3 56).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 56 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_249 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 249)) : fetch image s = some (.base (.SD .x8 .x5 (128#12))) := fetch_at 249 0x08543023#32 (.base (.SD .x8 .x5 (128#12))) s (by decide) hpc ((code_get_3 57).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 57 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_250 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 250)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 250 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_3 58).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 58 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_251 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 251)) : fetch image s = some (.base (.ADDI .x11 .x8 (480#12))) := fetch_at 251 0x1e040593#32 (.base (.ADDI .x11 .x8 (480#12))) s (by decide) hpc ((code_get_3 59).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 59 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_252 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 252)) : fetch image s = some (.base (.ADDI .x12 .x8 (128#12))) := fetch_at 252 0x08040613#32 (.base (.ADDI .x12 .x8 (128#12))) s (by decide) hpc ((code_get_3 60).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 60 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_253 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 253)) : fetch image s = some (.base (.JAL .x1 (180#21))) := fetch_at 253 0x0b4000ef#32 (.base (.JAL .x1 (180#21))) s (by decide) hpc ((code_get_3 61).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 61 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_254 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 254)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 254 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_3 62).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 62 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_255 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 255)) : fetch image s = some (.base (.ADDI .x11 .x8 (480#12))) := fetch_at 255 0x1e040593#32 (.base (.ADDI .x11 .x8 (480#12))) s (by decide) hpc ((code_get_3 63).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 63 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_256 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 256)) : fetch image s = some (.base (.JAL .x1 (384#21))) := fetch_at 256 0x180000ef#32 (.base (.JAL .x1 (384#21))) s (by decide) hpc ((code_get_4 0).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 0 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_257 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 257)) : fetch image s = some (.base (.BEQ .x10 .x0 (80#13))) := fetch_at 257 0x04050863#32 (.base (.BEQ .x10 .x0 (80#13))) s (by decide) hpc ((code_get_4 1).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 1 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_258 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 258)) : fetch image s = some (.base (.ADDI .x5 .x19 (4095#12))) := fetch_at 258 0xfff98293#32 (.base (.ADDI .x5 .x19 (4095#12))) s (by decide) hpc ((code_get_4 2).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 2 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_259 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 259)) : fetch image s = some (.base (.SLLI .x5 .x5 (5#6))) := fetch_at 259 0x00529293#32 (.base (.SLLI .x5 .x5 (5#6))) s (by decide) hpc ((code_get_4 3).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 3 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_260 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 260)) : fetch image s = some (.base (.ADD .x5 .x8 .x5)) := fetch_at 260 0x005402b3#32 (.base (.ADD .x5 .x8 .x5)) s (by decide) hpc ((code_get_4 4).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 4 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_261 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 261)) : fetch image s = some (.base (.SLLI .x6 .x19 (5#6))) := fetch_at 261 0x00599313#32 (.base (.SLLI .x6 .x19 (5#6))) s (by decide) hpc ((code_get_4 5).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 5 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_262 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 262)) : fetch image s = some (.base (.ADD .x6 .x8 .x6)) := fetch_at 262 0x00640333#32 (.base (.ADD .x6 .x8 .x6)) s (by decide) hpc ((code_get_4 6).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 6 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_263 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 263)) : fetch image s = some (.base (.ADDI .x7 .x0 (4#12))) := fetch_at 263 0x00400393#32 (.base (.ADDI .x7 .x0 (4#12))) s (by decide) hpc ((code_get_4 7).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 7 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_264 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 264)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 264 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_4 8).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 8 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_265 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 265)) : fetch image s = some (.base (.LD .x29 .x6 (0#12))) := fetch_at 265 0x00033e83#32 (.base (.LD .x29 .x6 (0#12))) s (by decide) hpc ((code_get_4 9).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 9 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_266 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 266)) : fetch image s = some (.base (.SD .x5 .x29 (0#12))) := fetch_at 266 0x01d2b023#32 (.base (.SD .x5 .x29 (0#12))) s (by decide) hpc ((code_get_4 10).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 10 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_267 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 267)) : fetch image s = some (.base (.SD .x6 .x28 (0#12))) := fetch_at 267 0x01c33023#32 (.base (.SD .x6 .x28 (0#12))) s (by decide) hpc ((code_get_4 11).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 11 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_268 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 268)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 268 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_4 12).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 12 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_269 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 269)) : fetch image s = some (.base (.ADDI .x6 .x6 (8#12))) := fetch_at 269 0x00830313#32 (.base (.ADDI .x6 .x6 (8#12))) s (by decide) hpc ((code_get_4 13).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 13 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_270 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 270)) : fetch image s = some (.base (.ADDI .x7 .x7 (4095#12))) := fetch_at 270 0xfff38393#32 (.base (.ADDI .x7 .x7 (4095#12))) s (by decide) hpc ((code_get_4 14).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 14 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_271 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 271)) : fetch image s = some (.base (.BNE .x7 .x0 (8164#13))) := fetch_at 271 0xfe0392e3#32 (.base (.BNE .x7 .x0 (8164#13))) s (by decide) hpc ((code_get_4 15).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 15 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_272 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 272)) : fetch image s = some (.base (.ADDI .x19 .x19 (4095#12))) := fetch_at 272 0xfff98993#32 (.base (.ADDI .x19 .x19 (4095#12))) s (by decide) hpc ((code_get_4 16).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 16 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_273 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 273)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 273 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_4 17).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 17 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_274 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 274)) : fetch image s = some (.base (.BGE .x19 .x5 (7172#13))) := fetch_at 274 0xc059d2e3#32 (.base (.BGE .x19 .x5 (7172#13))) s (by decide) hpc ((code_get_4 18).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 18 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_275 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 275)) : fetch image s = some (.base (.ADDI .x19 .x0 (1#12))) := fetch_at 275 0x00100993#32 (.base (.ADDI .x19 .x0 (1#12))) s (by decide) hpc ((code_get_4 19).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 19 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_276 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 276)) : fetch image s = some (.base (.JAL .x0 (2096124#21))) := fetch_at 276 0xbfdff06f#32 (.base (.JAL .x0 (2096124#21))) s (by decide) hpc ((code_get_4 20).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 20 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_277 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 277)) : fetch image s = some (.base (.ADDI .x19 .x19 (1#12))) := fetch_at 277 0x00198993#32 (.base (.ADDI .x19 .x19 (1#12))) s (by decide) hpc ((code_get_4 21).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 21 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_278 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 278)) : fetch image s = some (.base (.BLT .x19 .x9 (7156#13))) := fetch_at 278 0xbe99cae3#32 (.base (.BLT .x19 .x9 (7156#13))) s (by decide) hpc ((code_get_4 22).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 22 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_279 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 279)) : fetch image s = some (.base (.ADDI .x5 .x8 (0#12))) := fetch_at 279 0x00040293#32 (.base (.ADDI .x5 .x8 (0#12))) s (by decide) hpc ((code_get_4 23).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 23 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_280 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 280)) : fetch image s = some (.base (.ADDI .x6 .x0 (0#12))) := fetch_at 280 0x00000313#32 (.base (.ADDI .x6 .x0 (0#12))) s (by decide) hpc ((code_get_4 24).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 24 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_281 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 281)) : fetch image s = some (.base (.LD .x7 .x5 (0#12))) := fetch_at 281 0x0002b383#32 (.base (.LD .x7 .x5 (0#12))) s (by decide) hpc ((code_get_4 25).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 25 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_282 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 282)) : fetch image s = some (.base (.SD .x18 .x7 (0#12))) := fetch_at 282 0x00793023#32 (.base (.SD .x18 .x7 (0#12))) s (by decide) hpc ((code_get_4 26).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 26 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_283 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 283)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 283 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_4 27).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 27 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_284 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 284)) : fetch image s = some (.base (.ADDI .x18 .x18 (8#12))) := fetch_at 284 0x00890913#32 (.base (.ADDI .x18 .x18 (8#12))) s (by decide) hpc ((code_get_4 28).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 28 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_285 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 285)) : fetch image s = some (.base (.ADDI .x6 .x6 (1#12))) := fetch_at 285 0x00130313#32 (.base (.ADDI .x6 .x6 (1#12))) s (by decide) hpc ((code_get_4 29).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 29 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_286 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 286)) : fetch image s = some (.base (.BLT .x6 .x9 (8172#13))) := fetch_at 286 0xfe9346e3#32 (.base (.BLT .x6 .x9 (8172#13))) s (by decide) hpc ((code_get_4 30).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 30 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_287 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 287)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 287 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_4 31).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 31 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_288 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 288)) : fetch image s = some (.base (.ADDI .x10 .x0 (0#12))) := fetch_at 288 0x00000513#32 (.base (.ADDI .x10 .x0 (0#12))) s (by decide) hpc ((code_get_4 32).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 32 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_289 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 289)) : fetch image s = some (.base .ECALL) := fetch_at 289 0x00000073#32 (.base .ECALL) s (by decide) hpc ((code_get_4 33).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 33 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_290 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 290)) : fetch image s = some (.base (.ADDI .x5 .x10 (1#12))) := fetch_at 290 0x00150293#32 (.base (.ADDI .x5 .x10 (1#12))) s (by decide) hpc ((code_get_4 34).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 34 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_291 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 291)) : fetch image s = some (.base (.MUL .x5 .x5 .x10)) := fetch_at 291 0x02a282b3#32 (.base (.MUL .x5 .x5 .x10)) s (by decide) hpc ((code_get_4 35).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 35 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_292 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 292)) : fetch image s = some (.base (.SRLI .x5 .x5 (1#6))) := fetch_at 292 0x0012d293#32 (.base (.SRLI .x5 .x5 (1#6))) s (by decide) hpc ((code_get_4 36).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 36 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_293 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 293)) : fetch image s = some (.base (.ADD .x5 .x5 .x11)) := fetch_at 293 0x00b282b3#32 (.base (.ADD .x5 .x5 .x11)) s (by decide) hpc ((code_get_4 37).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 37 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_294 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 294)) : fetch image s = some (.base (.SLLI .x5 .x5 (5#6))) := fetch_at 294 0x00529293#32 (.base (.SLLI .x5 .x5 (5#6))) s (by decide) hpc ((code_get_4 38).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 38 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_295 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 295)) : fetch image s = some (.base (.ADDI .x5 .x5 (128#12))) := fetch_at 295 0x08028293#32 (.base (.ADDI .x5 .x5 (128#12))) s (by decide) hpc ((code_get_4 39).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 39 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_296 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 296)) : fetch image s = some (.base (.ADD .x10 .x8 .x5)) := fetch_at 296 0x00540533#32 (.base (.ADD .x10 .x8 .x5)) s (by decide) hpc ((code_get_4 40).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 40 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_297 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 297)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 297 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_4 41).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 41 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_298 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 298)) : fetch image s = some (.base (.LD .x5 .x11 (0#12))) := fetch_at 298 0x0005b283#32 (.base (.LD .x5 .x11 (0#12))) s (by decide) hpc ((code_get_4 42).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 42 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_299 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 299)) : fetch image s = some (.base (.LD .x6 .x12 (0#12))) := fetch_at 299 0x00063303#32 (.base (.LD .x6 .x12 (0#12))) s (by decide) hpc ((code_get_4 43).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 43 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_300 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 300)) : fetch image s = some (.base (.ADD .x7 .x5 .x6)) := fetch_at 300 0x006283b3#32 (.base (.ADD .x7 .x5 .x6)) s (by decide) hpc ((code_get_4 44).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 44 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_301 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 301)) : fetch image s = some (.base (.SLTU .x28 .x7 .x5)) := fetch_at 301 0x0053be33#32 (.base (.SLTU .x28 .x7 .x5)) s (by decide) hpc ((code_get_4 45).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 45 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_302 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 302)) : fetch image s = some (.base (.SD .x10 .x7 (0#12))) := fetch_at 302 0x00753023#32 (.base (.SD .x10 .x7 (0#12))) s (by decide) hpc ((code_get_4 46).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 46 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_303 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 303)) : fetch image s = some (.base (.LD .x5 .x11 (8#12))) := fetch_at 303 0x0085b283#32 (.base (.LD .x5 .x11 (8#12))) s (by decide) hpc ((code_get_4 47).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 47 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_304 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 304)) : fetch image s = some (.base (.LD .x6 .x12 (8#12))) := fetch_at 304 0x00863303#32 (.base (.LD .x6 .x12 (8#12))) s (by decide) hpc ((code_get_4 48).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 48 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_305 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 305)) : fetch image s = some (.base (.ADD .x7 .x5 .x6)) := fetch_at 305 0x006283b3#32 (.base (.ADD .x7 .x5 .x6)) s (by decide) hpc ((code_get_4 49).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 49 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_306 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 306)) : fetch image s = some (.base (.SLTU .x29 .x7 .x5)) := fetch_at 306 0x0053beb3#32 (.base (.SLTU .x29 .x7 .x5)) s (by decide) hpc ((code_get_4 50).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 50 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_307 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 307)) : fetch image s = some (.base (.ADD .x30 .x7 .x28)) := fetch_at 307 0x01c38f33#32 (.base (.ADD .x30 .x7 .x28)) s (by decide) hpc ((code_get_4 51).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 51 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_308 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 308)) : fetch image s = some (.base (.SLTU .x28 .x30 .x7)) := fetch_at 308 0x007f3e33#32 (.base (.SLTU .x28 .x30 .x7)) s (by decide) hpc ((code_get_4 52).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 52 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_309 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 309)) : fetch image s = some (.base (.OR .x28 .x28 .x29)) := fetch_at 309 0x01de6e33#32 (.base (.OR .x28 .x28 .x29)) s (by decide) hpc ((code_get_4 53).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 53 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_310 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 310)) : fetch image s = some (.base (.SD .x10 .x30 (8#12))) := fetch_at 310 0x01e53423#32 (.base (.SD .x10 .x30 (8#12))) s (by decide) hpc ((code_get_4 54).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 54 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_311 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 311)) : fetch image s = some (.base (.LD .x5 .x11 (16#12))) := fetch_at 311 0x0105b283#32 (.base (.LD .x5 .x11 (16#12))) s (by decide) hpc ((code_get_4 55).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 55 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_312 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 312)) : fetch image s = some (.base (.LD .x6 .x12 (16#12))) := fetch_at 312 0x01063303#32 (.base (.LD .x6 .x12 (16#12))) s (by decide) hpc ((code_get_4 56).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 56 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_313 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 313)) : fetch image s = some (.base (.ADD .x7 .x5 .x6)) := fetch_at 313 0x006283b3#32 (.base (.ADD .x7 .x5 .x6)) s (by decide) hpc ((code_get_4 57).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 57 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_314 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 314)) : fetch image s = some (.base (.SLTU .x29 .x7 .x5)) := fetch_at 314 0x0053beb3#32 (.base (.SLTU .x29 .x7 .x5)) s (by decide) hpc ((code_get_4 58).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 58 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_315 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 315)) : fetch image s = some (.base (.ADD .x30 .x7 .x28)) := fetch_at 315 0x01c38f33#32 (.base (.ADD .x30 .x7 .x28)) s (by decide) hpc ((code_get_4 59).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 59 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_316 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 316)) : fetch image s = some (.base (.SLTU .x28 .x30 .x7)) := fetch_at 316 0x007f3e33#32 (.base (.SLTU .x28 .x30 .x7)) s (by decide) hpc ((code_get_4 60).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 60 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_317 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 317)) : fetch image s = some (.base (.OR .x28 .x28 .x29)) := fetch_at 317 0x01de6e33#32 (.base (.OR .x28 .x28 .x29)) s (by decide) hpc ((code_get_4 61).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 61 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_318 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 318)) : fetch image s = some (.base (.SD .x10 .x30 (16#12))) := fetch_at 318 0x01e53823#32 (.base (.SD .x10 .x30 (16#12))) s (by decide) hpc ((code_get_4 62).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 62 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_319 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 319)) : fetch image s = some (.base (.LD .x5 .x11 (24#12))) := fetch_at 319 0x0185b283#32 (.base (.LD .x5 .x11 (24#12))) s (by decide) hpc ((code_get_4 63).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 63 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_320 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 320)) : fetch image s = some (.base (.LD .x6 .x12 (24#12))) := fetch_at 320 0x01863303#32 (.base (.LD .x6 .x12 (24#12))) s (by decide) hpc ((code_get_5 0).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 0 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_321 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 321)) : fetch image s = some (.base (.ADD .x7 .x5 .x6)) := fetch_at 321 0x006283b3#32 (.base (.ADD .x7 .x5 .x6)) s (by decide) hpc ((code_get_5 1).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 1 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_322 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 322)) : fetch image s = some (.base (.ADD .x7 .x7 .x28)) := fetch_at 322 0x01c383b3#32 (.base (.ADD .x7 .x7 .x28)) s (by decide) hpc ((code_get_5 2).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 2 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_323 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 323)) : fetch image s = some (.base (.SD .x10 .x7 (24#12))) := fetch_at 323 0x00753c23#32 (.base (.SD .x10 .x7 (24#12))) s (by decide) hpc ((code_get_5 3).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 3 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_324 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 324)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 324 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 4).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 4 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_325 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 325)) : fetch image s = some (.base (.LD .x5 .x11 (0#12))) := fetch_at 325 0x0005b283#32 (.base (.LD .x5 .x11 (0#12))) s (by decide) hpc ((code_get_5 5).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 5 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_326 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 326)) : fetch image s = some (.base (.LD .x6 .x12 (0#12))) := fetch_at 326 0x00063303#32 (.base (.LD .x6 .x12 (0#12))) s (by decide) hpc ((code_get_5 6).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 6 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_327 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 327)) : fetch image s = some (.base (.SUB .x7 .x5 .x6)) := fetch_at 327 0x406283b3#32 (.base (.SUB .x7 .x5 .x6)) s (by decide) hpc ((code_get_5 7).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 7 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_328 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 328)) : fetch image s = some (.base (.SLTU .x28 .x5 .x6)) := fetch_at 328 0x0062be33#32 (.base (.SLTU .x28 .x5 .x6)) s (by decide) hpc ((code_get_5 8).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 8 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_329 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 329)) : fetch image s = some (.base (.SD .x10 .x7 (0#12))) := fetch_at 329 0x00753023#32 (.base (.SD .x10 .x7 (0#12))) s (by decide) hpc ((code_get_5 9).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 9 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_330 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 330)) : fetch image s = some (.base (.LD .x5 .x11 (8#12))) := fetch_at 330 0x0085b283#32 (.base (.LD .x5 .x11 (8#12))) s (by decide) hpc ((code_get_5 10).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 10 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_331 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 331)) : fetch image s = some (.base (.LD .x6 .x12 (8#12))) := fetch_at 331 0x00863303#32 (.base (.LD .x6 .x12 (8#12))) s (by decide) hpc ((code_get_5 11).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 11 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_332 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 332)) : fetch image s = some (.base (.SUB .x7 .x5 .x6)) := fetch_at 332 0x406283b3#32 (.base (.SUB .x7 .x5 .x6)) s (by decide) hpc ((code_get_5 12).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 12 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_333 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 333)) : fetch image s = some (.base (.SLTU .x29 .x5 .x6)) := fetch_at 333 0x0062beb3#32 (.base (.SLTU .x29 .x5 .x6)) s (by decide) hpc ((code_get_5 13).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 13 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_334 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 334)) : fetch image s = some (.base (.SLTU .x30 .x7 .x28)) := fetch_at 334 0x01c3bf33#32 (.base (.SLTU .x30 .x7 .x28)) s (by decide) hpc ((code_get_5 14).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 14 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_335 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 335)) : fetch image s = some (.base (.SUB .x7 .x7 .x28)) := fetch_at 335 0x41c383b3#32 (.base (.SUB .x7 .x7 .x28)) s (by decide) hpc ((code_get_5 15).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 15 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_336 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 336)) : fetch image s = some (.base (.OR .x28 .x29 .x30)) := fetch_at 336 0x01eeee33#32 (.base (.OR .x28 .x29 .x30)) s (by decide) hpc ((code_get_5 16).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 16 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_337 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 337)) : fetch image s = some (.base (.SD .x10 .x7 (8#12))) := fetch_at 337 0x00753423#32 (.base (.SD .x10 .x7 (8#12))) s (by decide) hpc ((code_get_5 17).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 17 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_338 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 338)) : fetch image s = some (.base (.LD .x5 .x11 (16#12))) := fetch_at 338 0x0105b283#32 (.base (.LD .x5 .x11 (16#12))) s (by decide) hpc ((code_get_5 18).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 18 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_339 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 339)) : fetch image s = some (.base (.LD .x6 .x12 (16#12))) := fetch_at 339 0x01063303#32 (.base (.LD .x6 .x12 (16#12))) s (by decide) hpc ((code_get_5 19).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 19 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_340 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 340)) : fetch image s = some (.base (.SUB .x7 .x5 .x6)) := fetch_at 340 0x406283b3#32 (.base (.SUB .x7 .x5 .x6)) s (by decide) hpc ((code_get_5 20).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 20 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_341 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 341)) : fetch image s = some (.base (.SLTU .x29 .x5 .x6)) := fetch_at 341 0x0062beb3#32 (.base (.SLTU .x29 .x5 .x6)) s (by decide) hpc ((code_get_5 21).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 21 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_342 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 342)) : fetch image s = some (.base (.SLTU .x30 .x7 .x28)) := fetch_at 342 0x01c3bf33#32 (.base (.SLTU .x30 .x7 .x28)) s (by decide) hpc ((code_get_5 22).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 22 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_343 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 343)) : fetch image s = some (.base (.SUB .x7 .x7 .x28)) := fetch_at 343 0x41c383b3#32 (.base (.SUB .x7 .x7 .x28)) s (by decide) hpc ((code_get_5 23).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 23 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_344 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 344)) : fetch image s = some (.base (.OR .x28 .x29 .x30)) := fetch_at 344 0x01eeee33#32 (.base (.OR .x28 .x29 .x30)) s (by decide) hpc ((code_get_5 24).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 24 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_345 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 345)) : fetch image s = some (.base (.SD .x10 .x7 (16#12))) := fetch_at 345 0x00753823#32 (.base (.SD .x10 .x7 (16#12))) s (by decide) hpc ((code_get_5 25).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 25 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_346 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 346)) : fetch image s = some (.base (.LD .x5 .x11 (24#12))) := fetch_at 346 0x0185b283#32 (.base (.LD .x5 .x11 (24#12))) s (by decide) hpc ((code_get_5 26).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 26 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_347 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 347)) : fetch image s = some (.base (.LD .x6 .x12 (24#12))) := fetch_at 347 0x01863303#32 (.base (.LD .x6 .x12 (24#12))) s (by decide) hpc ((code_get_5 27).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 27 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_348 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 348)) : fetch image s = some (.base (.SUB .x7 .x5 .x6)) := fetch_at 348 0x406283b3#32 (.base (.SUB .x7 .x5 .x6)) s (by decide) hpc ((code_get_5 28).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 28 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_349 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 349)) : fetch image s = some (.base (.SUB .x7 .x7 .x28)) := fetch_at 349 0x41c383b3#32 (.base (.SUB .x7 .x7 .x28)) s (by decide) hpc ((code_get_5 29).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 29 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_350 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 350)) : fetch image s = some (.base (.SD .x10 .x7 (24#12))) := fetch_at 350 0x00753c23#32 (.base (.SD .x10 .x7 (24#12))) s (by decide) hpc ((code_get_5 30).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 30 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_351 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 351)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 351 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 31).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 31 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_352 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 352)) : fetch image s = some (.base (.LD .x5 .x10 (24#12))) := fetch_at 352 0x01853283#32 (.base (.LD .x5 .x10 (24#12))) s (by decide) hpc ((code_get_5 32).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 32 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_353 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 353)) : fetch image s = some (.base (.LD .x6 .x11 (24#12))) := fetch_at 353 0x0185b303#32 (.base (.LD .x6 .x11 (24#12))) s (by decide) hpc ((code_get_5 33).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 33 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_354 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 354)) : fetch image s = some (.base (.BEQ .x5 .x6 (12#13))) := fetch_at 354 0x00628663#32 (.base (.BEQ .x5 .x6 (12#13))) s (by decide) hpc ((code_get_5 34).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 34 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_355 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 355)) : fetch image s = some (.base (.SLT .x10 .x5 .x6)) := fetch_at 355 0x0062a533#32 (.base (.SLT .x10 .x5 .x6)) s (by decide) hpc ((code_get_5 35).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 35 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_356 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 356)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 356 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 36).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 36 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_357 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 357)) : fetch image s = some (.base (.ADDI .x7 .x0 (3#12))) := fetch_at 357 0x00300393#32 (.base (.ADDI .x7 .x0 (3#12))) s (by decide) hpc ((code_get_5 37).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 37 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_358 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 358)) : fetch image s = some (.base (.ADDI .x10 .x10 (16#12))) := fetch_at 358 0x01050513#32 (.base (.ADDI .x10 .x10 (16#12))) s (by decide) hpc ((code_get_5 38).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 38 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_359 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 359)) : fetch image s = some (.base (.ADDI .x11 .x11 (16#12))) := fetch_at 359 0x01058593#32 (.base (.ADDI .x11 .x11 (16#12))) s (by decide) hpc ((code_get_5 39).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 39 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_360 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 360)) : fetch image s = some (.base (.LD .x5 .x10 (0#12))) := fetch_at 360 0x00053283#32 (.base (.LD .x5 .x10 (0#12))) s (by decide) hpc ((code_get_5 40).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 40 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_361 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 361)) : fetch image s = some (.base (.LD .x6 .x11 (0#12))) := fetch_at 361 0x0005b303#32 (.base (.LD .x6 .x11 (0#12))) s (by decide) hpc ((code_get_5 41).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 41 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_362 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 362)) : fetch image s = some (.base (.BNE .x5 .x6 (28#13))) := fetch_at 362 0x00629e63#32 (.base (.BNE .x5 .x6 (28#13))) s (by decide) hpc ((code_get_5 42).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 42 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_363 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 363)) : fetch image s = some (.base (.ADDI .x10 .x10 (4088#12))) := fetch_at 363 0xff850513#32 (.base (.ADDI .x10 .x10 (4088#12))) s (by decide) hpc ((code_get_5 43).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 43 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_364 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 364)) : fetch image s = some (.base (.ADDI .x11 .x11 (4088#12))) := fetch_at 364 0xff858593#32 (.base (.ADDI .x11 .x11 (4088#12))) s (by decide) hpc ((code_get_5 44).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 44 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_365 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 365)) : fetch image s = some (.base (.ADDI .x7 .x7 (4095#12))) := fetch_at 365 0xfff38393#32 (.base (.ADDI .x7 .x7 (4095#12))) s (by decide) hpc ((code_get_5 45).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 45 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_366 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 366)) : fetch image s = some (.base (.BNE .x7 .x0 (8168#13))) := fetch_at 366 0xfe0394e3#32 (.base (.BNE .x7 .x0 (8168#13))) s (by decide) hpc ((code_get_5 46).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 46 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_367 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 367)) : fetch image s = some (.base (.ADDI .x10 .x0 (0#12))) := fetch_at 367 0x00000513#32 (.base (.ADDI .x10 .x0 (0#12))) s (by decide) hpc ((code_get_5 47).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 47 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_368 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 368)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 368 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 48).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 48 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_369 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 369)) : fetch image s = some (.base (.SLTU .x10 .x5 .x6)) := fetch_at 369 0x0062b533#32 (.base (.SLTU .x10 .x5 .x6)) s (by decide) hpc ((code_get_5 49).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 49 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_370 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 370)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 370 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 50).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 50 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_371 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 371)) : fetch image s = some (.base (.LD .x5 .x11 (0#12))) := fetch_at 371 0x0005b283#32 (.base (.LD .x5 .x11 (0#12))) s (by decide) hpc ((code_get_5 51).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 51 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_372 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 372)) : fetch image s = some (.base (.LD .x6 .x11 (8#12))) := fetch_at 372 0x0085b303#32 (.base (.LD .x6 .x11 (8#12))) s (by decide) hpc ((code_get_5 52).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 52 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_373 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 373)) : fetch image s = some (.base (.LD .x7 .x11 (16#12))) := fetch_at 373 0x0105b383#32 (.base (.LD .x7 .x11 (16#12))) s (by decide) hpc ((code_get_5 53).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 53 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_374 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 374)) : fetch image s = some (.base (.LD .x28 .x11 (24#12))) := fetch_at 374 0x0185be03#32 (.base (.LD .x28 .x11 (24#12))) s (by decide) hpc ((code_get_5 54).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 54 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_375 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 375)) : fetch image s = some (.base (.LD .x13 .x12 (0#12))) := fetch_at 375 0x00063683#32 (.base (.LD .x13 .x12 (0#12))) s (by decide) hpc ((code_get_5 55).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 55 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_376 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 376)) : fetch image s = some (.base (.LD .x14 .x12 (8#12))) := fetch_at 376 0x00863703#32 (.base (.LD .x14 .x12 (8#12))) s (by decide) hpc ((code_get_5 56).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 56 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_377 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 377)) : fetch image s = some (.base (.LD .x15 .x12 (16#12))) := fetch_at 377 0x01063783#32 (.base (.LD .x15 .x12 (16#12))) s (by decide) hpc ((code_get_5 57).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 57 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_378 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 378)) : fetch image s = some (.base (.LD .x16 .x12 (24#12))) := fetch_at 378 0x01863803#32 (.base (.LD .x16 .x12 (24#12))) s (by decide) hpc ((code_get_5 58).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 58 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_379 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 379)) : fetch image s = some (.base (.MUL .x17 .x5 .x13)) := fetch_at 379 0x02d288b3#32 (.base (.MUL .x17 .x5 .x13)) s (by decide) hpc ((code_get_5 59).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 59 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_380 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 380)) : fetch image s = some (.base (.SD .x10 .x17 (0#12))) := fetch_at 380 0x01153023#32 (.base (.SD .x10 .x17 (0#12))) s (by decide) hpc ((code_get_5 60).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 60 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_381 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 381)) : fetch image s = some (.base (.MULHU .x29 .x5 .x13)) := fetch_at 381 0x02d2beb3#32 (.base (.MULHU .x29 .x5 .x13)) s (by decide) hpc ((code_get_5 61).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 61 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_382 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 382)) : fetch image s = some (.base (.ADDI .x30 .x0 (0#12))) := fetch_at 382 0x00000f13#32 (.base (.ADDI .x30 .x0 (0#12))) s (by decide) hpc ((code_get_5 62).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 62 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_383 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 383)) : fetch image s = some (.base (.ADDI .x31 .x0 (0#12))) := fetch_at 383 0x00000f93#32 (.base (.ADDI .x31 .x0 (0#12))) s (by decide) hpc ((code_get_5 63).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 63 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_384 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 384)) : fetch image s = some (.base (.MUL .x11 .x5 .x14)) := fetch_at 384 0x02e285b3#32 (.base (.MUL .x11 .x5 .x14)) s (by decide) hpc ((code_get_6 0).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 0 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_385 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 385)) : fetch image s = some (.base (.MULHU .x12 .x5 .x14)) := fetch_at 385 0x02e2b633#32 (.base (.MULHU .x12 .x5 .x14)) s (by decide) hpc ((code_get_6 1).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 1 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_386 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 386)) : fetch image s = some (.base (.ADD .x29 .x29 .x11)) := fetch_at 386 0x00be8eb3#32 (.base (.ADD .x29 .x29 .x11)) s (by decide) hpc ((code_get_6 2).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 2 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_387 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 387)) : fetch image s = some (.base (.SLTU .x3 .x29 .x11)) := fetch_at 387 0x00beb1b3#32 (.base (.SLTU .x3 .x29 .x11)) s (by decide) hpc ((code_get_6 3).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 3 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_388 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 388)) : fetch image s = some (.base (.ADD .x30 .x30 .x12)) := fetch_at 388 0x00cf0f33#32 (.base (.ADD .x30 .x30 .x12)) s (by decide) hpc ((code_get_6 4).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 4 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_389 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 389)) : fetch image s = some (.base (.ADD .x30 .x30 .x3)) := fetch_at 389 0x003f0f33#32 (.base (.ADD .x30 .x30 .x3)) s (by decide) hpc ((code_get_6 5).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 5 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_390 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 390)) : fetch image s = some (.base (.MUL .x11 .x6 .x13)) := fetch_at 390 0x02d305b3#32 (.base (.MUL .x11 .x6 .x13)) s (by decide) hpc ((code_get_6 6).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 6 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_391 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 391)) : fetch image s = some (.base (.MULHU .x12 .x6 .x13)) := fetch_at 391 0x02d33633#32 (.base (.MULHU .x12 .x6 .x13)) s (by decide) hpc ((code_get_6 7).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 7 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_392 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 392)) : fetch image s = some (.base (.ADD .x29 .x29 .x11)) := fetch_at 392 0x00be8eb3#32 (.base (.ADD .x29 .x29 .x11)) s (by decide) hpc ((code_get_6 8).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 8 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_393 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 393)) : fetch image s = some (.base (.SLTU .x3 .x29 .x11)) := fetch_at 393 0x00beb1b3#32 (.base (.SLTU .x3 .x29 .x11)) s (by decide) hpc ((code_get_6 9).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 9 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_394 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 394)) : fetch image s = some (.base (.SD .x10 .x29 (8#12))) := fetch_at 394 0x01d53423#32 (.base (.SD .x10 .x29 (8#12))) s (by decide) hpc ((code_get_6 10).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 10 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_395 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 395)) : fetch image s = some (.base (.ADD .x30 .x30 .x12)) := fetch_at 395 0x00cf0f33#32 (.base (.ADD .x30 .x30 .x12)) s (by decide) hpc ((code_get_6 11).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 11 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_396 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 396)) : fetch image s = some (.base (.SLTU .x4 .x30 .x12)) := fetch_at 396 0x00cf3233#32 (.base (.SLTU .x4 .x30 .x12)) s (by decide) hpc ((code_get_6 12).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 12 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_397 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 397)) : fetch image s = some (.base (.ADD .x30 .x30 .x3)) := fetch_at 397 0x003f0f33#32 (.base (.ADD .x30 .x30 .x3)) s (by decide) hpc ((code_get_6 13).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 13 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_398 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 398)) : fetch image s = some (.base (.SLTU .x29 .x30 .x3)) := fetch_at 398 0x003f3eb3#32 (.base (.SLTU .x29 .x30 .x3)) s (by decide) hpc ((code_get_6 14).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 14 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_399 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 399)) : fetch image s = some (.base (.ADD .x31 .x4 .x29)) := fetch_at 399 0x01d20fb3#32 (.base (.ADD .x31 .x4 .x29)) s (by decide) hpc ((code_get_6 15).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 15 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_400 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 400)) : fetch image s = some (.base (.MUL .x11 .x5 .x15)) := fetch_at 400 0x02f285b3#32 (.base (.MUL .x11 .x5 .x15)) s (by decide) hpc ((code_get_6 16).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 16 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_401 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 401)) : fetch image s = some (.base (.MULHU .x12 .x5 .x15)) := fetch_at 401 0x02f2b633#32 (.base (.MULHU .x12 .x5 .x15)) s (by decide) hpc ((code_get_6 17).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 17 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_402 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 402)) : fetch image s = some (.base (.ADD .x30 .x30 .x11)) := fetch_at 402 0x00bf0f33#32 (.base (.ADD .x30 .x30 .x11)) s (by decide) hpc ((code_get_6 18).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 18 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_403 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 403)) : fetch image s = some (.base (.SLTU .x3 .x30 .x11)) := fetch_at 403 0x00bf31b3#32 (.base (.SLTU .x3 .x30 .x11)) s (by decide) hpc ((code_get_6 19).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 19 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_404 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 404)) : fetch image s = some (.base (.ADD .x31 .x31 .x12)) := fetch_at 404 0x00cf8fb3#32 (.base (.ADD .x31 .x31 .x12)) s (by decide) hpc ((code_get_6 20).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 20 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_405 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 405)) : fetch image s = some (.base (.ADD .x31 .x31 .x3)) := fetch_at 405 0x003f8fb3#32 (.base (.ADD .x31 .x31 .x3)) s (by decide) hpc ((code_get_6 21).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 21 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_406 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 406)) : fetch image s = some (.base (.MUL .x11 .x6 .x14)) := fetch_at 406 0x02e305b3#32 (.base (.MUL .x11 .x6 .x14)) s (by decide) hpc ((code_get_6 22).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 22 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_407 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 407)) : fetch image s = some (.base (.MULHU .x12 .x6 .x14)) := fetch_at 407 0x02e33633#32 (.base (.MULHU .x12 .x6 .x14)) s (by decide) hpc ((code_get_6 23).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 23 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_408 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 408)) : fetch image s = some (.base (.ADD .x30 .x30 .x11)) := fetch_at 408 0x00bf0f33#32 (.base (.ADD .x30 .x30 .x11)) s (by decide) hpc ((code_get_6 24).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 24 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_409 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 409)) : fetch image s = some (.base (.SLTU .x3 .x30 .x11)) := fetch_at 409 0x00bf31b3#32 (.base (.SLTU .x3 .x30 .x11)) s (by decide) hpc ((code_get_6 25).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 25 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_410 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 410)) : fetch image s = some (.base (.ADD .x31 .x31 .x12)) := fetch_at 410 0x00cf8fb3#32 (.base (.ADD .x31 .x31 .x12)) s (by decide) hpc ((code_get_6 26).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 26 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_411 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 411)) : fetch image s = some (.base (.ADD .x31 .x31 .x3)) := fetch_at 411 0x003f8fb3#32 (.base (.ADD .x31 .x31 .x3)) s (by decide) hpc ((code_get_6 27).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 27 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_412 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 412)) : fetch image s = some (.base (.MUL .x11 .x7 .x13)) := fetch_at 412 0x02d385b3#32 (.base (.MUL .x11 .x7 .x13)) s (by decide) hpc ((code_get_6 28).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 28 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_413 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 413)) : fetch image s = some (.base (.MULHU .x12 .x7 .x13)) := fetch_at 413 0x02d3b633#32 (.base (.MULHU .x12 .x7 .x13)) s (by decide) hpc ((code_get_6 29).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 29 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_414 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 414)) : fetch image s = some (.base (.ADD .x30 .x30 .x11)) := fetch_at 414 0x00bf0f33#32 (.base (.ADD .x30 .x30 .x11)) s (by decide) hpc ((code_get_6 30).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 30 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_415 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 415)) : fetch image s = some (.base (.SLTU .x3 .x30 .x11)) := fetch_at 415 0x00bf31b3#32 (.base (.SLTU .x3 .x30 .x11)) s (by decide) hpc ((code_get_6 31).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 31 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_416 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 416)) : fetch image s = some (.base (.ADD .x31 .x31 .x12)) := fetch_at 416 0x00cf8fb3#32 (.base (.ADD .x31 .x31 .x12)) s (by decide) hpc ((code_get_6 32).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 32 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_417 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 417)) : fetch image s = some (.base (.ADD .x31 .x31 .x3)) := fetch_at 417 0x003f8fb3#32 (.base (.ADD .x31 .x31 .x3)) s (by decide) hpc ((code_get_6 33).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 33 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_418 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 418)) : fetch image s = some (.base (.SD .x10 .x30 (16#12))) := fetch_at 418 0x01e53823#32 (.base (.SD .x10 .x30 (16#12))) s (by decide) hpc ((code_get_6 34).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 34 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_419 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 419)) : fetch image s = some (.base (.MUL .x11 .x5 .x16)) := fetch_at 419 0x030285b3#32 (.base (.MUL .x11 .x5 .x16)) s (by decide) hpc ((code_get_6 35).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 35 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_420 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 420)) : fetch image s = some (.base (.ADD .x31 .x31 .x11)) := fetch_at 420 0x00bf8fb3#32 (.base (.ADD .x31 .x31 .x11)) s (by decide) hpc ((code_get_6 36).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 36 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_421 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 421)) : fetch image s = some (.base (.MUL .x11 .x6 .x15)) := fetch_at 421 0x02f305b3#32 (.base (.MUL .x11 .x6 .x15)) s (by decide) hpc ((code_get_6 37).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 37 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_422 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 422)) : fetch image s = some (.base (.ADD .x31 .x31 .x11)) := fetch_at 422 0x00bf8fb3#32 (.base (.ADD .x31 .x31 .x11)) s (by decide) hpc ((code_get_6 38).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 38 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_423 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 423)) : fetch image s = some (.base (.MUL .x11 .x7 .x14)) := fetch_at 423 0x02e385b3#32 (.base (.MUL .x11 .x7 .x14)) s (by decide) hpc ((code_get_6 39).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 39 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_424 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 424)) : fetch image s = some (.base (.ADD .x31 .x31 .x11)) := fetch_at 424 0x00bf8fb3#32 (.base (.ADD .x31 .x31 .x11)) s (by decide) hpc ((code_get_6 40).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 40 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_425 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 425)) : fetch image s = some (.base (.MUL .x11 .x28 .x13)) := fetch_at 425 0x02de05b3#32 (.base (.MUL .x11 .x28 .x13)) s (by decide) hpc ((code_get_6 41).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 41 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_426 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 426)) : fetch image s = some (.base (.ADD .x31 .x31 .x11)) := fetch_at 426 0x00bf8fb3#32 (.base (.ADD .x31 .x31 .x11)) s (by decide) hpc ((code_get_6 42).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 42 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_427 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 427)) : fetch image s = some (.base (.SD .x10 .x31 (24#12))) := fetch_at 427 0x01f53c23#32 (.base (.SD .x10 .x31 (24#12))) s (by decide) hpc ((code_get_6 43).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 43 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_428 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 428)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 428 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_6 44).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 44 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_429 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 429)) : fetch image s = some (.base (.OR .x5 .x14 .x15)) := fetch_at 429 0x00f762b3#32 (.base (.OR .x5 .x14 .x15)) s (by decide) hpc ((code_get_6 45).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 45 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_430 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 430)) : fetch image s = some (.base (.OR .x5 .x5 .x11)) := fetch_at 430 0x00b2e2b3#32 (.base (.OR .x5 .x5 .x11)) s (by decide) hpc ((code_get_6 46).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 46 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_431 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 431)) : fetch image s = some (.base (.OR .x5 .x5 .x4)) := fetch_at 431 0x0042e2b3#32 (.base (.OR .x5 .x5 .x4)) s (by decide) hpc ((code_get_6 47).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 47 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_432 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 432)) : fetch image s = some (.base (.BNE .x5 .x0 (12#13))) := fetch_at 432 0x00029663#32 (.base (.BNE .x5 .x0 (12#13))) s (by decide) hpc ((code_get_6 48).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 48 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_433 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 433)) : fetch image s = some (.base (.DIVU .x13 .x13 .x3)) := fetch_at 433 0x0236d6b3#32 (.base (.DIVU .x13 .x13 .x3)) s (by decide) hpc ((code_get_6 49).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 49 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_434 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 434)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 434 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_6 50).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 50 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_435 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 435)) : fetch image s = some (.base (.SRLI .x5 .x3 (38#6))) := fetch_at 435 0x0261d293#32 (.base (.SRLI .x5 .x3 (38#6))) s (by decide) hpc ((code_get_6 51).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 51 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_436 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 436)) : fetch image s = some (.base (.OR .x5 .x5 .x4)) := fetch_at 436 0x0042e2b3#32 (.base (.OR .x5 .x5 .x4)) s (by decide) hpc ((code_get_6 52).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 52 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_437 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 437)) : fetch image s = some (.base (.BNE .x5 .x0 (180#13))) := fetch_at 437 0x0a029a63#32 (.base (.BNE .x5 .x0 (180#13))) s (by decide) hpc ((code_get_6 53).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 53 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_438 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 438)) : fetch image s = some (.base (.SRLI .x5 .x15 (28#6))) := fetch_at 438 0x01c7d293#32 (.base (.SRLI .x5 .x15 (28#6))) s (by decide) hpc ((code_get_6 54).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 54 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_439 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 439)) : fetch image s = some (.base (.OR .x5 .x5 .x11)) := fetch_at 439 0x00b2e2b3#32 (.base (.OR .x5 .x5 .x11)) s (by decide) hpc ((code_get_6 55).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 55 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_440 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 440)) : fetch image s = some (.base (.BNE .x5 .x0 (168#13))) := fetch_at 440 0x0a029463#32 (.base (.BNE .x5 .x0 (168#13))) s (by decide) hpc ((code_get_6 56).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 56 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_441 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 441)) : fetch image s = some (.base (.SRLI .x5 .x14 (40#6))) := fetch_at 441 0x02875293#32 (.base (.SRLI .x5 .x14 (40#6))) s (by decide) hpc ((code_get_6 57).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 57 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_442 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 442)) : fetch image s = some (.base (.OR .x5 .x5 .x15)) := fetch_at 442 0x00f2e2b3#32 (.base (.OR .x5 .x5 .x15)) s (by decide) hpc ((code_get_6 58).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 58 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_443 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 443)) : fetch image s = some (.base (.BNE .x5 .x0 (36#13))) := fetch_at 443 0x02029263#32 (.base (.BNE .x5 .x0 (36#13))) s (by decide) hpc ((code_get_6 59).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 59 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_444 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 444)) : fetch image s = some (.base (.SLLI .x11 .x14 (24#6))) := fetch_at 444 0x01871593#32 (.base (.SLLI .x11 .x14 (24#6))) s (by decide) hpc ((code_get_6 60).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 60 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_445 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 445)) : fetch image s = some (.base (.SRLI .x5 .x13 (40#6))) := fetch_at 445 0x0286d293#32 (.base (.SRLI .x5 .x13 (40#6))) s (by decide) hpc ((code_get_6 61).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 61 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_446 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 446)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 446 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_6 62).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 62 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_447 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 447)) : fetch image s = some (.base (.SLLI .x15 .x13 (24#6))) := fetch_at 447 0x01869793#32 (.base (.SLLI .x15 .x13 (24#6))) s (by decide) hpc ((code_get_6 63).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 63 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_448 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 448)) : fetch image s = some (.base (.ADDI .x14 .x0 (0#12))) := fetch_at 448 0x00000713#32 (.base (.ADDI .x14 .x0 (0#12))) s (by decide) hpc ((code_get_7 0).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 0 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_449 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 449)) : fetch image s = some (.base (.ADDI .x13 .x0 (0#12))) := fetch_at 449 0x00000693#32 (.base (.ADDI .x13 .x0 (0#12))) s (by decide) hpc ((code_get_7 1).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 1 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_450 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 450)) : fetch image s = some (.base (.ADDI .x2 .x0 (4#12))) := fetch_at 450 0x00400113#32 (.base (.ADDI .x2 .x0 (4#12))) s (by decide) hpc ((code_get_7 2).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 2 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_451 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 451)) : fetch image s = some (.base (.JAL .x0 (40#21))) := fetch_at 451 0x0280006f#32 (.base (.JAL .x0 (40#21))) s (by decide) hpc ((code_get_7 3).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 3 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_452 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 452)) : fetch image s = some (.base (.SLLI .x11 .x15 (36#6))) := fetch_at 452 0x02479593#32 (.base (.SLLI .x11 .x15 (36#6))) s (by decide) hpc ((code_get_7 4).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 4 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_453 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 453)) : fetch image s = some (.base (.SRLI .x5 .x14 (28#6))) := fetch_at 453 0x01c75293#32 (.base (.SRLI .x5 .x14 (28#6))) s (by decide) hpc ((code_get_7 5).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 5 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_454 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 454)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 454 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_7 6).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 6 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_455 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 455)) : fetch image s = some (.base (.SLLI .x15 .x14 (36#6))) := fetch_at 455 0x02471793#32 (.base (.SLLI .x15 .x14 (36#6))) s (by decide) hpc ((code_get_7 7).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 7 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_456 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 456)) : fetch image s = some (.base (.SRLI .x5 .x13 (28#6))) := fetch_at 456 0x01c6d293#32 (.base (.SRLI .x5 .x13 (28#6))) s (by decide) hpc ((code_get_7 8).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 8 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_457 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 457)) : fetch image s = some (.base (.OR .x15 .x15 .x5)) := fetch_at 457 0x0057e7b3#32 (.base (.OR .x15 .x15 .x5)) s (by decide) hpc ((code_get_7 9).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 9 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_458 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 458)) : fetch image s = some (.base (.SLLI .x14 .x13 (36#6))) := fetch_at 458 0x02469713#32 (.base (.SLLI .x14 .x13 (36#6))) s (by decide) hpc ((code_get_7 10).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 10 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_459 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 459)) : fetch image s = some (.base (.ADDI .x13 .x0 (0#12))) := fetch_at 459 0x00000693#32 (.base (.ADDI .x13 .x0 (0#12))) s (by decide) hpc ((code_get_7 11).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 11 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_460 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 460)) : fetch image s = some (.base (.ADDI .x2 .x0 (6#12))) := fetch_at 460 0x00600113#32 (.base (.ADDI .x2 .x0 (6#12))) s (by decide) hpc ((code_get_7 12).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 12 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_461 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 461)) : fetch image s = some (.base (.ADDI .x5 .x0 (0#12))) := fetch_at 461 0x00000293#32 (.base (.ADDI .x5 .x0 (0#12))) s (by decide) hpc ((code_get_7 13).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 13 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_462 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 462)) : fetch image s = some (.base (.SLLI .x5 .x5 (26#6))) := fetch_at 462 0x01a29293#32 (.base (.SLLI .x5 .x5 (26#6))) s (by decide) hpc ((code_get_7 14).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 14 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_463 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 463)) : fetch image s = some (.base (.SRLI .x6 .x11 (38#6))) := fetch_at 463 0x0265d313#32 (.base (.SRLI .x6 .x11 (38#6))) s (by decide) hpc ((code_get_7 15).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 15 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_464 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 464)) : fetch image s = some (.base (.OR .x5 .x5 .x6)) := fetch_at 464 0x0062e2b3#32 (.base (.OR .x5 .x5 .x6)) s (by decide) hpc ((code_get_7 16).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 16 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_465 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 465)) : fetch image s = some (.base (.SLLI .x11 .x11 (26#6))) := fetch_at 465 0x01a59593#32 (.base (.SLLI .x11 .x11 (26#6))) s (by decide) hpc ((code_get_7 17).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 17 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_466 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 466)) : fetch image s = some (.base (.SRLI .x6 .x15 (38#6))) := fetch_at 466 0x0267d313#32 (.base (.SRLI .x6 .x15 (38#6))) s (by decide) hpc ((code_get_7 18).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 18 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_467 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 467)) : fetch image s = some (.base (.OR .x11 .x11 .x6)) := fetch_at 467 0x0065e5b3#32 (.base (.OR .x11 .x11 .x6)) s (by decide) hpc ((code_get_7 19).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 19 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_468 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 468)) : fetch image s = some (.base (.SLLI .x15 .x15 (26#6))) := fetch_at 468 0x01a79793#32 (.base (.SLLI .x15 .x15 (26#6))) s (by decide) hpc ((code_get_7 20).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 20 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_469 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 469)) : fetch image s = some (.base (.SRLI .x6 .x14 (38#6))) := fetch_at 469 0x02675313#32 (.base (.SRLI .x6 .x14 (38#6))) s (by decide) hpc ((code_get_7 21).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 21 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_470 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 470)) : fetch image s = some (.base (.OR .x15 .x15 .x6)) := fetch_at 470 0x0067e7b3#32 (.base (.OR .x15 .x15 .x6)) s (by decide) hpc ((code_get_7 22).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 22 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_471 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 471)) : fetch image s = some (.base (.SLLI .x14 .x14 (26#6))) := fetch_at 471 0x01a71713#32 (.base (.SLLI .x14 .x14 (26#6))) s (by decide) hpc ((code_get_7 23).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 23 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_472 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 472)) : fetch image s = some (.base (.SRLI .x6 .x13 (38#6))) := fetch_at 472 0x0266d313#32 (.base (.SRLI .x6 .x13 (38#6))) s (by decide) hpc ((code_get_7 24).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 24 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_473 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 473)) : fetch image s = some (.base (.OR .x14 .x14 .x6)) := fetch_at 473 0x00676733#32 (.base (.OR .x14 .x14 .x6)) s (by decide) hpc ((code_get_7 25).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 25 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_474 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 474)) : fetch image s = some (.base (.SLLI .x13 .x13 (26#6))) := fetch_at 474 0x01a69693#32 (.base (.SLLI .x13 .x13 (26#6))) s (by decide) hpc ((code_get_7 26).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 26 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_475 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 475)) : fetch image s = some (.base (.DIVU .x7 .x5 .x3)) := fetch_at 475 0x0232d3b3#32 (.base (.DIVU .x7 .x5 .x3)) s (by decide) hpc ((code_get_7 27).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 27 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_476 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 476)) : fetch image s = some (.base (.MUL .x28 .x7 .x3)) := fetch_at 476 0x02338e33#32 (.base (.MUL .x28 .x7 .x3)) s (by decide) hpc ((code_get_7 28).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 28 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_477 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 477)) : fetch image s = some (.base (.SUB .x5 .x5 .x28)) := fetch_at 477 0x41c282b3#32 (.base (.SUB .x5 .x5 .x28)) s (by decide) hpc ((code_get_7 29).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 29 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_478 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 478)) : fetch image s = some (.base (.OR .x13 .x13 .x7)) := fetch_at 478 0x0076e6b3#32 (.base (.OR .x13 .x13 .x7)) s (by decide) hpc ((code_get_7 30).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 30 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_479 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 479)) : fetch image s = some (.base (.ADDI .x2 .x2 (4095#12))) := fetch_at 479 0xfff10113#32 (.base (.ADDI .x2 .x2 (4095#12))) s (by decide) hpc ((code_get_7 31).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 31 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_480 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 480)) : fetch image s = some (.base (.BNE .x2 .x0 (8120#13))) := fetch_at 480 0xfa011ce3#32 (.base (.BNE .x2 .x0 (8120#13))) s (by decide) hpc ((code_get_7 32).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 32 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_481 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 481)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 481 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_7 33).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 33 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_482 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 482)) : fetch image s = some (.base (.SRLI .x5 .x4 (32#6))) := fetch_at 482 0x02025293#32 (.base (.SRLI .x5 .x4 (32#6))) s (by decide) hpc ((code_get_7 34).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 34 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_483 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 483)) : fetch image s = some (.base (.BNE .x5 .x0 (40#13))) := fetch_at 483 0x02029463#32 (.base (.BNE .x5 .x0 (40#13))) s (by decide) hpc ((code_get_7 35).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 35 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_484 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 484)) : fetch image s = some (.base (.BNE .x4 .x0 (16#13))) := fetch_at 484 0x00021863#32 (.base (.BNE .x4 .x0 (16#13))) s (by decide) hpc ((code_get_7 36).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 36 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_485 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 485)) : fetch image s = some (.base (.ADDI .x16 .x0 (0#12))) := fetch_at 485 0x00000813#32 (.base (.ADDI .x16 .x0 (0#12))) s (by decide) hpc ((code_get_7 37).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 37 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_486 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 486)) : fetch image s = some (.base (.ADDI .x17 .x3 (0#12))) := fetch_at 486 0x00018893#32 (.base (.ADDI .x17 .x3 (0#12))) s (by decide) hpc ((code_get_7 38).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 38 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_487 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 487)) : fetch image s = some (.base (.JAL .x0 (32#21))) := fetch_at 487 0x0200006f#32 (.base (.JAL .x0 (32#21))) s (by decide) hpc ((code_get_7 39).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 39 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_488 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 488)) : fetch image s = some (.base (.ADDI .x16 .x0 (32#12))) := fetch_at 488 0x02000813#32 (.base (.ADDI .x16 .x0 (32#12))) s (by decide) hpc ((code_get_7 40).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 40 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_489 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 489)) : fetch image s = some (.base (.SLLI .x5 .x4 (32#6))) := fetch_at 489 0x02021293#32 (.base (.SLLI .x5 .x4 (32#6))) s (by decide) hpc ((code_get_7 41).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 41 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_490 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 490)) : fetch image s = some (.base (.SRLI .x6 .x3 (32#6))) := fetch_at 490 0x0201d313#32 (.base (.SRLI .x6 .x3 (32#6))) s (by decide) hpc ((code_get_7 42).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 42 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_491 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 491)) : fetch image s = some (.base (.OR .x17 .x5 .x6)) := fetch_at 491 0x0062e8b3#32 (.base (.OR .x17 .x5 .x6)) s (by decide) hpc ((code_get_7 43).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 43 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_492 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 492)) : fetch image s = some (.base (.JAL .x0 (12#21))) := fetch_at 492 0x00c0006f#32 (.base (.JAL .x0 (12#21))) s (by decide) hpc ((code_get_7 44).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 44 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_493 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 493)) : fetch image s = some (.base (.ADDI .x16 .x0 (64#12))) := fetch_at 493 0x04000813#32 (.base (.ADDI .x16 .x0 (64#12))) s (by decide) hpc ((code_get_7 45).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 45 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_494 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 494)) : fetch image s = some (.base (.ADDI .x17 .x4 (0#12))) := fetch_at 494 0x00020893#32 (.base (.ADDI .x17 .x4 (0#12))) s (by decide) hpc ((code_get_7 46).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 46 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_495 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 495)) : fetch image s = some (.base (.SRLI .x5 .x17 (48#6))) := fetch_at 495 0x0308d293#32 (.base (.SRLI .x5 .x17 (48#6))) s (by decide) hpc ((code_get_7 47).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 47 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_496 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 496)) : fetch image s = some (.base (.BEQ .x5 .x0 (12#13))) := fetch_at 496 0x00028663#32 (.base (.BEQ .x5 .x0 (12#13))) s (by decide) hpc ((code_get_7 48).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 48 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_497 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 497)) : fetch image s = some (.base (.SRLI .x17 .x17 (16#6))) := fetch_at 497 0x0108d893#32 (.base (.SRLI .x17 .x17 (16#6))) s (by decide) hpc ((code_get_7 49).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 49 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_498 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 498)) : fetch image s = some (.base (.ADDI .x16 .x16 (16#12))) := fetch_at 498 0x01080813#32 (.base (.ADDI .x16 .x16 (16#12))) s (by decide) hpc ((code_get_7 50).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 50 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_499 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 499)) : fetch image s = some (.base (.SRLI .x5 .x17 (40#6))) := fetch_at 499 0x0288d293#32 (.base (.SRLI .x5 .x17 (40#6))) s (by decide) hpc ((code_get_7 51).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 51 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_500 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 500)) : fetch image s = some (.base (.BEQ .x5 .x0 (12#13))) := fetch_at 500 0x00028663#32 (.base (.BEQ .x5 .x0 (12#13))) s (by decide) hpc ((code_get_7 52).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 52 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_501 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 501)) : fetch image s = some (.base (.SRLI .x17 .x17 (8#6))) := fetch_at 501 0x0088d893#32 (.base (.SRLI .x17 .x17 (8#6))) s (by decide) hpc ((code_get_7 53).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 53 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_502 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 502)) : fetch image s = some (.base (.ADDI .x16 .x16 (8#12))) := fetch_at 502 0x00880813#32 (.base (.ADDI .x16 .x16 (8#12))) s (by decide) hpc ((code_get_7 54).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 54 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_503 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 503)) : fetch image s = some (.base (.SRLI .x5 .x17 (36#6))) := fetch_at 503 0x0248d293#32 (.base (.SRLI .x5 .x17 (36#6))) s (by decide) hpc ((code_get_7 55).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 55 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_504 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 504)) : fetch image s = some (.base (.BEQ .x5 .x0 (12#13))) := fetch_at 504 0x00028663#32 (.base (.BEQ .x5 .x0 (12#13))) s (by decide) hpc ((code_get_7 56).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 56 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_505 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 505)) : fetch image s = some (.base (.SRLI .x17 .x17 (4#6))) := fetch_at 505 0x0048d893#32 (.base (.SRLI .x17 .x17 (4#6))) s (by decide) hpc ((code_get_7 57).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 57 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_506 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 506)) : fetch image s = some (.base (.ADDI .x16 .x16 (4#12))) := fetch_at 506 0x00480813#32 (.base (.ADDI .x16 .x16 (4#12))) s (by decide) hpc ((code_get_7 58).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 58 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_507 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 507)) : fetch image s = some (.base (.SRLI .x5 .x17 (34#6))) := fetch_at 507 0x0228d293#32 (.base (.SRLI .x5 .x17 (34#6))) s (by decide) hpc ((code_get_7 59).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 59 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_508 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 508)) : fetch image s = some (.base (.BEQ .x5 .x0 (12#13))) := fetch_at 508 0x00028663#32 (.base (.BEQ .x5 .x0 (12#13))) s (by decide) hpc ((code_get_7 60).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 60 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_509 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 509)) : fetch image s = some (.base (.SRLI .x17 .x17 (2#6))) := fetch_at 509 0x0028d893#32 (.base (.SRLI .x17 .x17 (2#6))) s (by decide) hpc ((code_get_7 61).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 61 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_510 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 510)) : fetch image s = some (.base (.ADDI .x16 .x16 (2#12))) := fetch_at 510 0x00280813#32 (.base (.ADDI .x16 .x16 (2#12))) s (by decide) hpc ((code_get_7 62).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 62 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_511 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 511)) : fetch image s = some (.base (.SRLI .x5 .x17 (33#6))) := fetch_at 511 0x0218d293#32 (.base (.SRLI .x5 .x17 (33#6))) s (by decide) hpc ((code_get_7 63).trans ((getElem?_append_left_of_len chunk_7 tail_8 64 63 chunk_7_len (by decide)).trans rfl)) rfl
theorem f_512 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 512)) : fetch image s = some (.base (.BEQ .x5 .x0 (12#13))) := fetch_at 512 0x00028663#32 (.base (.BEQ .x5 .x0 (12#13))) s (by decide) hpc ((code_get_8 0).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 0 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_513 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 513)) : fetch image s = some (.base (.SRLI .x17 .x17 (1#6))) := fetch_at 513 0x0018d893#32 (.base (.SRLI .x17 .x17 (1#6))) s (by decide) hpc ((code_get_8 1).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 1 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_514 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 514)) : fetch image s = some (.base (.ADDI .x16 .x16 (1#12))) := fetch_at 514 0x00180813#32 (.base (.ADDI .x16 .x16 (1#12))) s (by decide) hpc ((code_get_8 2).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 2 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_515 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 515)) : fetch image s = some (.base (.SRLI .x5 .x17 (32#6))) := fetch_at 515 0x0208d293#32 (.base (.SRLI .x5 .x17 (32#6))) s (by decide) hpc ((code_get_8 3).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 3 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_516 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 516)) : fetch image s = some (.base (.BEQ .x5 .x0 (12#13))) := fetch_at 516 0x00028663#32 (.base (.BEQ .x5 .x0 (12#13))) s (by decide) hpc ((code_get_8 4).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 4 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_517 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 517)) : fetch image s = some (.base (.SRLI .x17 .x17 (1#6))) := fetch_at 517 0x0018d893#32 (.base (.SRLI .x17 .x17 (1#6))) s (by decide) hpc ((code_get_8 5).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 5 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_518 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 518)) : fetch image s = some (.base (.ADDI .x16 .x16 (1#12))) := fetch_at 518 0x00180813#32 (.base (.ADDI .x16 .x16 (1#12))) s (by decide) hpc ((code_get_8 6).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 6 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_519 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 519)) : fetch image s = some (.base (.OR .x5 .x11 .x15)) := fetch_at 519 0x00f5e2b3#32 (.base (.OR .x5 .x11 .x15)) s (by decide) hpc ((code_get_8 7).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 7 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_520 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 520)) : fetch image s = some (.base (.SRLI .x6 .x14 (29#6))) := fetch_at 520 0x01d75313#32 (.base (.SRLI .x6 .x14 (29#6))) s (by decide) hpc ((code_get_8 8).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 8 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_521 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 521)) : fetch image s = some (.base (.OR .x5 .x5 .x6)) := fetch_at 521 0x0062e2b3#32 (.base (.OR .x5 .x5 .x6)) s (by decide) hpc ((code_get_8 9).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 9 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_522 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 522)) : fetch image s = some (.base (.BNE .x5 .x0 (36#13))) := fetch_at 522 0x02029263#32 (.base (.BNE .x5 .x0 (36#13))) s (by decide) hpc ((code_get_8 10).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 10 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_523 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 523)) : fetch image s = some (.base (.SLLI .x11 .x14 (35#6))) := fetch_at 523 0x02371593#32 (.base (.SLLI .x11 .x14 (35#6))) s (by decide) hpc ((code_get_8 11).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 11 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_524 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 524)) : fetch image s = some (.base (.SRLI .x5 .x13 (29#6))) := fetch_at 524 0x01d6d293#32 (.base (.SRLI .x5 .x13 (29#6))) s (by decide) hpc ((code_get_8 12).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 12 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_525 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 525)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 525 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_8 13).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 13 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_526 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 526)) : fetch image s = some (.base (.SLLI .x15 .x13 (35#6))) := fetch_at 526 0x02369793#32 (.base (.SLLI .x15 .x13 (35#6))) s (by decide) hpc ((code_get_8 14).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 14 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_527 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 527)) : fetch image s = some (.base (.ADDI .x14 .x0 (0#12))) := fetch_at 527 0x00000713#32 (.base (.ADDI .x14 .x0 (0#12))) s (by decide) hpc ((code_get_8 15).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 15 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_528 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 528)) : fetch image s = some (.base (.ADDI .x13 .x0 (0#12))) := fetch_at 528 0x00000693#32 (.base (.ADDI .x13 .x0 (0#12))) s (by decide) hpc ((code_get_8 16).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 16 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_529 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 529)) : fetch image s = some (.base (.ADDI .x2 .x0 (3#12))) := fetch_at 529 0x00300113#32 (.base (.ADDI .x2 .x0 (3#12))) s (by decide) hpc ((code_get_8 17).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 17 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_530 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 530)) : fetch image s = some (.base (.JAL .x0 (152#21))) := fetch_at 530 0x0980006f#32 (.base (.JAL .x0 (152#21))) s (by decide) hpc ((code_get_8 18).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 18 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_531 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 531)) : fetch image s = some (.base (.OR .x5 .x11 .x15)) := fetch_at 531 0x00f5e2b3#32 (.base (.OR .x5 .x11 .x15)) s (by decide) hpc ((code_get_8 19).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 19 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_532 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 532)) : fetch image s = some (.base (.SRLI .x6 .x14 (60#6))) := fetch_at 532 0x03c75313#32 (.base (.SRLI .x6 .x14 (60#6))) s (by decide) hpc ((code_get_8 20).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 20 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_533 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 533)) : fetch image s = some (.base (.OR .x5 .x5 .x6)) := fetch_at 533 0x0062e2b3#32 (.base (.OR .x5 .x5 .x6)) s (by decide) hpc ((code_get_8 21).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 21 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_534 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 534)) : fetch image s = some (.base (.BNE .x5 .x0 (36#13))) := fetch_at 534 0x02029263#32 (.base (.BNE .x5 .x0 (36#13))) s (by decide) hpc ((code_get_8 22).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 22 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_535 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 535)) : fetch image s = some (.base (.SLLI .x11 .x14 (4#6))) := fetch_at 535 0x00471593#32 (.base (.SLLI .x11 .x14 (4#6))) s (by decide) hpc ((code_get_8 23).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 23 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_536 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 536)) : fetch image s = some (.base (.SRLI .x5 .x13 (60#6))) := fetch_at 536 0x03c6d293#32 (.base (.SRLI .x5 .x13 (60#6))) s (by decide) hpc ((code_get_8 24).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 24 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_537 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 537)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 537 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_8 25).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 25 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_538 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 538)) : fetch image s = some (.base (.SLLI .x15 .x13 (4#6))) := fetch_at 538 0x00469793#32 (.base (.SLLI .x15 .x13 (4#6))) s (by decide) hpc ((code_get_8 26).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 26 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_539 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 539)) : fetch image s = some (.base (.ADDI .x14 .x0 (0#12))) := fetch_at 539 0x00000713#32 (.base (.ADDI .x14 .x0 (0#12))) s (by decide) hpc ((code_get_8 27).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 27 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_540 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 540)) : fetch image s = some (.base (.ADDI .x13 .x0 (0#12))) := fetch_at 540 0x00000693#32 (.base (.ADDI .x13 .x0 (0#12))) s (by decide) hpc ((code_get_8 28).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 28 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_541 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 541)) : fetch image s = some (.base (.ADDI .x2 .x0 (4#12))) := fetch_at 541 0x00400113#32 (.base (.ADDI .x2 .x0 (4#12))) s (by decide) hpc ((code_get_8 29).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 29 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_542 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 542)) : fetch image s = some (.base (.JAL .x0 (104#21))) := fetch_at 542 0x0680006f#32 (.base (.JAL .x0 (104#21))) s (by decide) hpc ((code_get_8 30).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 30 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_543 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 543)) : fetch image s = some (.base (.SRLI .x5 .x11 (25#6))) := fetch_at 543 0x0195d293#32 (.base (.SRLI .x5 .x11 (25#6))) s (by decide) hpc ((code_get_8 31).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 31 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_544 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 544)) : fetch image s = some (.base (.BNE .x5 .x0 (52#13))) := fetch_at 544 0x02029a63#32 (.base (.BNE .x5 .x0 (52#13))) s (by decide) hpc ((code_get_8 32).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 32 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_545 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 545)) : fetch image s = some (.base (.SLLI .x11 .x11 (39#6))) := fetch_at 545 0x02759593#32 (.base (.SLLI .x11 .x11 (39#6))) s (by decide) hpc ((code_get_8 33).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 33 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_546 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 546)) : fetch image s = some (.base (.SRLI .x5 .x15 (25#6))) := fetch_at 546 0x0197d293#32 (.base (.SRLI .x5 .x15 (25#6))) s (by decide) hpc ((code_get_8 34).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 34 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_547 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 547)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 547 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_8 35).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 35 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_548 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 548)) : fetch image s = some (.base (.SLLI .x15 .x15 (39#6))) := fetch_at 548 0x02779793#32 (.base (.SLLI .x15 .x15 (39#6))) s (by decide) hpc ((code_get_8 36).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 36 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_549 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 549)) : fetch image s = some (.base (.SRLI .x5 .x14 (25#6))) := fetch_at 549 0x01975293#32 (.base (.SRLI .x5 .x14 (25#6))) s (by decide) hpc ((code_get_8 37).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 37 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_550 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 550)) : fetch image s = some (.base (.OR .x15 .x15 .x5)) := fetch_at 550 0x0057e7b3#32 (.base (.OR .x15 .x15 .x5)) s (by decide) hpc ((code_get_8 38).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 38 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_551 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 551)) : fetch image s = some (.base (.SLLI .x14 .x14 (39#6))) := fetch_at 551 0x02771713#32 (.base (.SLLI .x14 .x14 (39#6))) s (by decide) hpc ((code_get_8 39).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 39 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_552 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 552)) : fetch image s = some (.base (.SRLI .x5 .x13 (25#6))) := fetch_at 552 0x0196d293#32 (.base (.SRLI .x5 .x13 (25#6))) s (by decide) hpc ((code_get_8 40).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 40 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_553 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 553)) : fetch image s = some (.base (.OR .x14 .x14 .x5)) := fetch_at 553 0x00576733#32 (.base (.OR .x14 .x14 .x5)) s (by decide) hpc ((code_get_8 41).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 41 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_554 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 554)) : fetch image s = some (.base (.SLLI .x13 .x13 (39#6))) := fetch_at 554 0x02769693#32 (.base (.SLLI .x13 .x13 (39#6))) s (by decide) hpc ((code_get_8 42).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 42 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_555 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 555)) : fetch image s = some (.base (.ADDI .x2 .x0 (7#12))) := fetch_at 555 0x00700113#32 (.base (.ADDI .x2 .x0 (7#12))) s (by decide) hpc ((code_get_8 43).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 43 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_556 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 556)) : fetch image s = some (.base (.JAL .x0 (48#21))) := fetch_at 556 0x0300006f#32 (.base (.JAL .x0 (48#21))) s (by decide) hpc ((code_get_8 44).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 44 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_557 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 557)) : fetch image s = some (.base (.SLLI .x11 .x11 (8#6))) := fetch_at 557 0x00859593#32 (.base (.SLLI .x11 .x11 (8#6))) s (by decide) hpc ((code_get_8 45).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 45 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_558 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 558)) : fetch image s = some (.base (.SRLI .x5 .x15 (56#6))) := fetch_at 558 0x0387d293#32 (.base (.SRLI .x5 .x15 (56#6))) s (by decide) hpc ((code_get_8 46).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 46 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_559 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 559)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 559 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_8 47).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 47 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_560 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 560)) : fetch image s = some (.base (.SLLI .x15 .x15 (8#6))) := fetch_at 560 0x00879793#32 (.base (.SLLI .x15 .x15 (8#6))) s (by decide) hpc ((code_get_8 48).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 48 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_561 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 561)) : fetch image s = some (.base (.SRLI .x5 .x14 (56#6))) := fetch_at 561 0x03875293#32 (.base (.SRLI .x5 .x14 (56#6))) s (by decide) hpc ((code_get_8 49).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 49 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_562 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 562)) : fetch image s = some (.base (.OR .x15 .x15 .x5)) := fetch_at 562 0x0057e7b3#32 (.base (.OR .x15 .x15 .x5)) s (by decide) hpc ((code_get_8 50).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 50 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_563 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 563)) : fetch image s = some (.base (.SLLI .x14 .x14 (8#6))) := fetch_at 563 0x00871713#32 (.base (.SLLI .x14 .x14 (8#6))) s (by decide) hpc ((code_get_8 51).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 51 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_564 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 564)) : fetch image s = some (.base (.SRLI .x5 .x13 (56#6))) := fetch_at 564 0x0386d293#32 (.base (.SRLI .x5 .x13 (56#6))) s (by decide) hpc ((code_get_8 52).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 52 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_565 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 565)) : fetch image s = some (.base (.OR .x14 .x14 .x5)) := fetch_at 565 0x00576733#32 (.base (.OR .x14 .x14 .x5)) s (by decide) hpc ((code_get_8 53).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 53 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_566 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 566)) : fetch image s = some (.base (.SLLI .x13 .x13 (8#6))) := fetch_at 566 0x00869693#32 (.base (.SLLI .x13 .x13 (8#6))) s (by decide) hpc ((code_get_8 54).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 54 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_567 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 567)) : fetch image s = some (.base (.ADDI .x2 .x0 (8#12))) := fetch_at 567 0x00800113#32 (.base (.ADDI .x2 .x0 (8#12))) s (by decide) hpc ((code_get_8 55).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 55 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_568 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 568)) : fetch image s = some (.base (.ADDI .x5 .x0 (0#12))) := fetch_at 568 0x00000293#32 (.base (.ADDI .x5 .x0 (0#12))) s (by decide) hpc ((code_get_8 56).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 56 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_569 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 569)) : fetch image s = some (.base (.ADDI .x6 .x0 (0#12))) := fetch_at 569 0x00000313#32 (.base (.ADDI .x6 .x0 (0#12))) s (by decide) hpc ((code_get_8 57).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 57 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_570 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 570)) : fetch image s = some (.base (.ADDI .x7 .x0 (0#12))) := fetch_at 570 0x00000393#32 (.base (.ADDI .x7 .x0 (0#12))) s (by decide) hpc ((code_get_8 58).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 58 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_571 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 571)) : fetch image s = some (.base (.SLLI .x7 .x7 (31#6))) := fetch_at 571 0x01f39393#32 (.base (.SLLI .x7 .x7 (31#6))) s (by decide) hpc ((code_get_8 59).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 59 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_572 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 572)) : fetch image s = some (.base (.SRLI .x28 .x6 (33#6))) := fetch_at 572 0x02135e13#32 (.base (.SRLI .x28 .x6 (33#6))) s (by decide) hpc ((code_get_8 60).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 60 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_573 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 573)) : fetch image s = some (.base (.OR .x7 .x7 .x28)) := fetch_at 573 0x01c3e3b3#32 (.base (.OR .x7 .x7 .x28)) s (by decide) hpc ((code_get_8 61).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 61 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_574 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 574)) : fetch image s = some (.base (.SLLI .x6 .x6 (31#6))) := fetch_at 574 0x01f31313#32 (.base (.SLLI .x6 .x6 (31#6))) s (by decide) hpc ((code_get_8 62).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 62 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_575 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 575)) : fetch image s = some (.base (.SRLI .x28 .x5 (33#6))) := fetch_at 575 0x0212de13#32 (.base (.SRLI .x28 .x5 (33#6))) s (by decide) hpc ((code_get_8 63).trans ((getElem?_append_left_of_len chunk_8 tail_9 64 63 chunk_8_len (by decide)).trans rfl)) rfl
theorem f_576 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 576)) : fetch image s = some (.base (.OR .x6 .x6 .x28)) := fetch_at 576 0x01c36333#32 (.base (.OR .x6 .x6 .x28)) s (by decide) hpc ((code_get_9 0).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 0 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_577 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 577)) : fetch image s = some (.base (.SLLI .x5 .x5 (31#6))) := fetch_at 577 0x01f29293#32 (.base (.SLLI .x5 .x5 (31#6))) s (by decide) hpc ((code_get_9 1).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 1 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_578 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 578)) : fetch image s = some (.base (.SRLI .x28 .x11 (33#6))) := fetch_at 578 0x0215de13#32 (.base (.SRLI .x28 .x11 (33#6))) s (by decide) hpc ((code_get_9 2).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 2 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_579 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 579)) : fetch image s = some (.base (.OR .x5 .x5 .x28)) := fetch_at 579 0x01c2e2b3#32 (.base (.OR .x5 .x5 .x28)) s (by decide) hpc ((code_get_9 3).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 3 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_580 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 580)) : fetch image s = some (.base (.SLLI .x11 .x11 (31#6))) := fetch_at 580 0x01f59593#32 (.base (.SLLI .x11 .x11 (31#6))) s (by decide) hpc ((code_get_9 4).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 4 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_581 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 581)) : fetch image s = some (.base (.SRLI .x28 .x15 (33#6))) := fetch_at 581 0x0217de13#32 (.base (.SRLI .x28 .x15 (33#6))) s (by decide) hpc ((code_get_9 5).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 5 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_582 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 582)) : fetch image s = some (.base (.OR .x11 .x11 .x28)) := fetch_at 582 0x01c5e5b3#32 (.base (.OR .x11 .x11 .x28)) s (by decide) hpc ((code_get_9 6).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 6 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_583 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 583)) : fetch image s = some (.base (.SLLI .x15 .x15 (31#6))) := fetch_at 583 0x01f79793#32 (.base (.SLLI .x15 .x15 (31#6))) s (by decide) hpc ((code_get_9 7).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 7 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_584 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 584)) : fetch image s = some (.base (.SRLI .x28 .x14 (33#6))) := fetch_at 584 0x02175e13#32 (.base (.SRLI .x28 .x14 (33#6))) s (by decide) hpc ((code_get_9 8).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 8 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_585 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 585)) : fetch image s = some (.base (.OR .x15 .x15 .x28)) := fetch_at 585 0x01c7e7b3#32 (.base (.OR .x15 .x15 .x28)) s (by decide) hpc ((code_get_9 9).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 9 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_586 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 586)) : fetch image s = some (.base (.SLLI .x14 .x14 (31#6))) := fetch_at 586 0x01f71713#32 (.base (.SLLI .x14 .x14 (31#6))) s (by decide) hpc ((code_get_9 10).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 10 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_587 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 587)) : fetch image s = some (.base (.SRLI .x28 .x13 (33#6))) := fetch_at 587 0x0216de13#32 (.base (.SRLI .x28 .x13 (33#6))) s (by decide) hpc ((code_get_9 11).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 11 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_588 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 588)) : fetch image s = some (.base (.OR .x14 .x14 .x28)) := fetch_at 588 0x01c76733#32 (.base (.OR .x14 .x14 .x28)) s (by decide) hpc ((code_get_9 12).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 12 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_589 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 589)) : fetch image s = some (.base (.SLLI .x13 .x13 (31#6))) := fetch_at 589 0x01f69693#32 (.base (.SLLI .x13 .x13 (31#6))) s (by decide) hpc ((code_get_9 13).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 13 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_590 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 590)) : fetch image s = some (.base (.ADDI .x28 .x5 (0#12))) := fetch_at 590 0x00028e13#32 (.base (.ADDI .x28 .x5 (0#12))) s (by decide) hpc ((code_get_9 14).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 14 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_591 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 591)) : fetch image s = some (.base (.ADDI .x30 .x6 (0#12))) := fetch_at 591 0x00030f13#32 (.base (.ADDI .x30 .x6 (0#12))) s (by decide) hpc ((code_get_9 15).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 15 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_592 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 592)) : fetch image s = some (.base (.ADDI .x29 .x16 (0#12))) := fetch_at 592 0x00080e93#32 (.base (.ADDI .x29 .x16 (0#12))) s (by decide) hpc ((code_get_9 16).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 16 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_593 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 593)) : fetch image s = some (.base (.ADDI .x12 .x0 (64#12))) := fetch_at 593 0x04000613#32 (.base (.ADDI .x12 .x0 (64#12))) s (by decide) hpc ((code_get_9 17).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 17 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_594 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 594)) : fetch image s = some (.base (.BLT .x16 .x12 (16#13))) := fetch_at 594 0x00c84863#32 (.base (.BLT .x16 .x12 (16#13))) s (by decide) hpc ((code_get_9 18).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 18 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_595 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 595)) : fetch image s = some (.base (.ADDI .x28 .x6 (0#12))) := fetch_at 595 0x00030e13#32 (.base (.ADDI .x28 .x6 (0#12))) s (by decide) hpc ((code_get_9 19).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 19 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_596 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 596)) : fetch image s = some (.base (.ADDI .x30 .x7 (0#12))) := fetch_at 596 0x00038f13#32 (.base (.ADDI .x30 .x7 (0#12))) s (by decide) hpc ((code_get_9 20).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 20 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_597 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 597)) : fetch image s = some (.base (.SUB .x29 .x16 .x12)) := fetch_at 597 0x40c80eb3#32 (.base (.SUB .x29 .x16 .x12)) s (by decide) hpc ((code_get_9 21).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 21 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_598 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 598)) : fetch image s = some (.base (.BEQ .x29 .x0 (20#13))) := fetch_at 598 0x000e8a63#32 (.base (.BEQ .x29 .x0 (20#13))) s (by decide) hpc ((code_get_9 22).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 22 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_599 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 599)) : fetch image s = some (.base (.SRL .x28 .x28 .x29)) := fetch_at 599 0x01de5e33#32 (.base (.SRL .x28 .x28 .x29)) s (by decide) hpc ((code_get_9 23).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 23 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_600 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 600)) : fetch image s = some (.base (.SUB .x12 .x12 .x29)) := fetch_at 600 0x41d60633#32 (.base (.SUB .x12 .x12 .x29)) s (by decide) hpc ((code_get_9 24).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 24 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_601 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 601)) : fetch image s = some (.base (.SLL .x30 .x30 .x12)) := fetch_at 601 0x00cf1f33#32 (.base (.SLL .x30 .x30 .x12)) s (by decide) hpc ((code_get_9 25).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 25 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_602 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 602)) : fetch image s = some (.base (.OR .x28 .x28 .x30)) := fetch_at 602 0x01ee6e33#32 (.base (.OR .x28 .x28 .x30)) s (by decide) hpc ((code_get_9 26).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 26 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_603 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 603)) : fetch image s = some (.base (.DIVU .x28 .x28 .x17)) := fetch_at 603 0x031e5e33#32 (.base (.DIVU .x28 .x28 .x17)) s (by decide) hpc ((code_get_9 27).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 27 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_604 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 604)) : fetch image s = some (.base (.SRLI .x29 .x28 (31#6))) := fetch_at 604 0x01fe5e93#32 (.base (.SRLI .x29 .x28 (31#6))) s (by decide) hpc ((code_get_9 28).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 28 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_605 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 605)) : fetch image s = some (.base (.BEQ .x29 .x0 (16#13))) := fetch_at 605 0x000e8863#32 (.base (.BEQ .x29 .x0 (16#13))) s (by decide) hpc ((code_get_9 29).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 29 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_606 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 606)) : fetch image s = some (.base (.ADDI .x28 .x0 (1#12))) := fetch_at 606 0x00100e13#32 (.base (.ADDI .x28 .x0 (1#12))) s (by decide) hpc ((code_get_9 30).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 30 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_607 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 607)) : fetch image s = some (.base (.SLLI .x28 .x28 (31#6))) := fetch_at 607 0x01fe1e13#32 (.base (.SLLI .x28 .x28 (31#6))) s (by decide) hpc ((code_get_9 31).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 31 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_608 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 608)) : fetch image s = some (.base (.ADDI .x28 .x28 (4095#12))) := fetch_at 608 0xfffe0e13#32 (.base (.ADDI .x28 .x28 (4095#12))) s (by decide) hpc ((code_get_9 32).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 32 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_609 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 609)) : fetch image s = some (.base (.MUL .x29 .x28 .x3)) := fetch_at 609 0x023e0eb3#32 (.base (.MUL .x29 .x28 .x3)) s (by decide) hpc ((code_get_9 33).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 33 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_610 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 610)) : fetch image s = some (.base (.MULHU .x30 .x28 .x3)) := fetch_at 610 0x023e3f33#32 (.base (.MULHU .x30 .x28 .x3)) s (by decide) hpc ((code_get_9 34).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 34 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_611 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 611)) : fetch image s = some (.base (.MUL .x12 .x28 .x4)) := fetch_at 611 0x024e0633#32 (.base (.MUL .x12 .x28 .x4)) s (by decide) hpc ((code_get_9 35).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 35 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_612 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 612)) : fetch image s = some (.base (.MULHU .x31 .x28 .x4)) := fetch_at 612 0x024e3fb3#32 (.base (.MULHU .x31 .x28 .x4)) s (by decide) hpc ((code_get_9 36).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 36 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_613 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 613)) : fetch image s = some (.base (.ADD .x30 .x30 .x12)) := fetch_at 613 0x00cf0f33#32 (.base (.ADD .x30 .x30 .x12)) s (by decide) hpc ((code_get_9 37).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 37 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_614 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 614)) : fetch image s = some (.base (.SLTU .x12 .x30 .x12)) := fetch_at 614 0x00cf3633#32 (.base (.SLTU .x12 .x30 .x12)) s (by decide) hpc ((code_get_9 38).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 38 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_615 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 615)) : fetch image s = some (.base (.ADD .x31 .x31 .x12)) := fetch_at 615 0x00cf8fb3#32 (.base (.ADD .x31 .x31 .x12)) s (by decide) hpc ((code_get_9 39).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 39 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_616 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 616)) : fetch image s = some (.base (.SLTU .x12 .x5 .x29)) := fetch_at 616 0x01d2b633#32 (.base (.SLTU .x12 .x5 .x29)) s (by decide) hpc ((code_get_9 40).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 40 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_617 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 617)) : fetch image s = some (.base (.SUB .x5 .x5 .x29)) := fetch_at 617 0x41d282b3#32 (.base (.SUB .x5 .x5 .x29)) s (by decide) hpc ((code_get_9 41).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 41 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_618 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 618)) : fetch image s = some (.base (.SUB .x29 .x6 .x30)) := fetch_at 618 0x41e30eb3#32 (.base (.SUB .x29 .x6 .x30)) s (by decide) hpc ((code_get_9 42).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 42 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_619 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 619)) : fetch image s = some (.base (.SLTU .x30 .x6 .x30)) := fetch_at 619 0x01e33f33#32 (.base (.SLTU .x30 .x6 .x30)) s (by decide) hpc ((code_get_9 43).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 43 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_620 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 620)) : fetch image s = some (.base (.SUB .x6 .x29 .x12)) := fetch_at 620 0x40ce8333#32 (.base (.SUB .x6 .x29 .x12)) s (by decide) hpc ((code_get_9 44).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 44 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_621 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 621)) : fetch image s = some (.base (.SLTU .x12 .x29 .x12)) := fetch_at 621 0x00ceb633#32 (.base (.SLTU .x12 .x29 .x12)) s (by decide) hpc ((code_get_9 45).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 45 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_622 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 622)) : fetch image s = some (.base (.OR .x12 .x30 .x12)) := fetch_at 622 0x00cf6633#32 (.base (.OR .x12 .x30 .x12)) s (by decide) hpc ((code_get_9 46).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 46 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_623 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 623)) : fetch image s = some (.base (.SUB .x29 .x7 .x31)) := fetch_at 623 0x41f38eb3#32 (.base (.SUB .x29 .x7 .x31)) s (by decide) hpc ((code_get_9 47).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 47 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_624 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 624)) : fetch image s = some (.base (.SLTU .x30 .x7 .x31)) := fetch_at 624 0x01f3bf33#32 (.base (.SLTU .x30 .x7 .x31)) s (by decide) hpc ((code_get_9 48).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 48 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_625 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 625)) : fetch image s = some (.base (.SUB .x7 .x29 .x12)) := fetch_at 625 0x40ce83b3#32 (.base (.SUB .x7 .x29 .x12)) s (by decide) hpc ((code_get_9 49).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 49 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_626 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 626)) : fetch image s = some (.base (.SLTU .x12 .x29 .x12)) := fetch_at 626 0x00ceb633#32 (.base (.SLTU .x12 .x29 .x12)) s (by decide) hpc ((code_get_9 50).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 50 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_627 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 627)) : fetch image s = some (.base (.OR .x12 .x30 .x12)) := fetch_at 627 0x00cf6633#32 (.base (.OR .x12 .x30 .x12)) s (by decide) hpc ((code_get_9 51).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 51 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_628 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 628)) : fetch image s = some (.base (.BEQ .x12 .x0 (44#13))) := fetch_at 628 0x02060663#32 (.base (.BEQ .x12 .x0 (44#13))) s (by decide) hpc ((code_get_9 52).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 52 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_629 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 629)) : fetch image s = some (.base (.ADDI .x28 .x28 (4095#12))) := fetch_at 629 0xfffe0e13#32 (.base (.ADDI .x28 .x28 (4095#12))) s (by decide) hpc ((code_get_9 53).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 53 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_630 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 630)) : fetch image s = some (.base (.ADD .x29 .x5 .x3)) := fetch_at 630 0x00328eb3#32 (.base (.ADD .x29 .x5 .x3)) s (by decide) hpc ((code_get_9 54).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 54 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_631 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 631)) : fetch image s = some (.base (.SLTU .x12 .x29 .x5)) := fetch_at 631 0x005eb633#32 (.base (.SLTU .x12 .x29 .x5)) s (by decide) hpc ((code_get_9 55).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 55 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_632 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 632)) : fetch image s = some (.base (.ADDI .x5 .x29 (0#12))) := fetch_at 632 0x000e8293#32 (.base (.ADDI .x5 .x29 (0#12))) s (by decide) hpc ((code_get_9 56).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 56 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_633 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 633)) : fetch image s = some (.base (.ADD .x29 .x6 .x4)) := fetch_at 633 0x00430eb3#32 (.base (.ADD .x29 .x6 .x4)) s (by decide) hpc ((code_get_9 57).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 57 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_634 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 634)) : fetch image s = some (.base (.SLTU .x30 .x29 .x6)) := fetch_at 634 0x006ebf33#32 (.base (.SLTU .x30 .x29 .x6)) s (by decide) hpc ((code_get_9 58).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 58 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_635 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 635)) : fetch image s = some (.base (.ADD .x6 .x29 .x12)) := fetch_at 635 0x00ce8333#32 (.base (.ADD .x6 .x29 .x12)) s (by decide) hpc ((code_get_9 59).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 59 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_636 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 636)) : fetch image s = some (.base (.SLTU .x12 .x6 .x29)) := fetch_at 636 0x01d33633#32 (.base (.SLTU .x12 .x6 .x29)) s (by decide) hpc ((code_get_9 60).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 60 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_637 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 637)) : fetch image s = some (.base (.ADD .x7 .x7 .x30)) := fetch_at 637 0x01e383b3#32 (.base (.ADD .x7 .x7 .x30)) s (by decide) hpc ((code_get_9 61).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 61 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_638 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 638)) : fetch image s = some (.base (.ADD .x7 .x7 .x12)) := fetch_at 638 0x00c383b3#32 (.base (.ADD .x7 .x7 .x12)) s (by decide) hpc ((code_get_9 62).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 62 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_639 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 639)) : fetch image s = some (.base (.OR .x13 .x13 .x28)) := fetch_at 639 0x01c6e6b3#32 (.base (.OR .x13 .x13 .x28)) s (by decide) hpc ((code_get_9 63).trans ((getElem?_append_left_of_len chunk_9 tail_10 64 63 chunk_9_len (by decide)).trans rfl)) rfl
theorem f_640 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 640)) : fetch image s = some (.base (.ADDI .x2 .x2 (4095#12))) := fetch_at 640 0xfff10113#32 (.base (.ADDI .x2 .x2 (4095#12))) s (by decide) hpc ((code_get_10 0).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 0 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_641 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 641)) : fetch image s = some (.base (.BNE .x2 .x0 (7912#13))) := fetch_at 641 0xee0114e3#32 (.base (.BNE .x2 .x0 (7912#13))) s (by decide) hpc ((code_get_10 1).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 1 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_642 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 642)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 642 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_10 2).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 2 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_643 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 643)) : fetch image s = some (.base (.ADDI .x31 .x0 (0#12))) := fetch_at 643 0x00000f93#32 (.base (.ADDI .x31 .x0 (0#12))) s (by decide) hpc ((code_get_10 3).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 3 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_644 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 644)) : fetch image s = some (.base (.JAL .x0 (8#21))) := fetch_at 644 0x0080006f#32 (.base (.JAL .x0 (8#21))) s (by decide) hpc ((code_get_10 4).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 4 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_645 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 645)) : fetch image s = some (.base (.ADDI .x31 .x0 (1#12))) := fetch_at 645 0x00100f93#32 (.base (.ADDI .x31 .x0 (1#12))) s (by decide) hpc ((code_get_10 5).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 5 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_646 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 646)) : fetch image s = some (.base (.ADDI .x27 .x1 (0#12))) := fetch_at 646 0x00008d93#32 (.base (.ADDI .x27 .x1 (0#12))) s (by decide) hpc ((code_get_10 6).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 6 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_647 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 647)) : fetch image s = some (.base (.LD .x13 .x11 (0#12))) := fetch_at 647 0x0005b683#32 (.base (.LD .x13 .x11 (0#12))) s (by decide) hpc ((code_get_10 7).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 7 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_648 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 648)) : fetch image s = some (.base (.LD .x14 .x11 (8#12))) := fetch_at 648 0x0085b703#32 (.base (.LD .x14 .x11 (8#12))) s (by decide) hpc ((code_get_10 8).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 8 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_649 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 649)) : fetch image s = some (.base (.LD .x15 .x11 (16#12))) := fetch_at 649 0x0105b783#32 (.base (.LD .x15 .x11 (16#12))) s (by decide) hpc ((code_get_10 9).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 9 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_650 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 650)) : fetch image s = some (.base (.LD .x11 .x11 (24#12))) := fetch_at 650 0x0185b583#32 (.base (.LD .x11 .x11 (24#12))) s (by decide) hpc ((code_get_10 10).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 10 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_651 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 651)) : fetch image s = some (.base (.LD .x3 .x12 (0#12))) := fetch_at 651 0x00063183#32 (.base (.LD .x3 .x12 (0#12))) s (by decide) hpc ((code_get_10 11).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 11 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_652 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 652)) : fetch image s = some (.base (.LD .x4 .x12 (8#12))) := fetch_at 652 0x00863203#32 (.base (.LD .x4 .x12 (8#12))) s (by decide) hpc ((code_get_10 12).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 12 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_653 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 653)) : fetch image s = some (.base (.SLT .x26 .x11 .x0)) := fetch_at 653 0x0005ad33#32 (.base (.SLT .x26 .x11 .x0)) s (by decide) hpc ((code_get_10 13).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 13 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_654 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 654)) : fetch image s = some (.base (.BEQ .x26 .x0 (48#13))) := fetch_at 654 0x020d0863#32 (.base (.BEQ .x26 .x0 (48#13))) s (by decide) hpc ((code_get_10 14).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 14 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_655 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 655)) : fetch image s = some (.base (.XORI .x13 .x13 (4095#12))) := fetch_at 655 0xfff6c693#32 (.base (.XORI .x13 .x13 (4095#12))) s (by decide) hpc ((code_get_10 15).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 15 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_656 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 656)) : fetch image s = some (.base (.XORI .x14 .x14 (4095#12))) := fetch_at 656 0xfff74713#32 (.base (.XORI .x14 .x14 (4095#12))) s (by decide) hpc ((code_get_10 16).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 16 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_657 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 657)) : fetch image s = some (.base (.XORI .x15 .x15 (4095#12))) := fetch_at 657 0xfff7c793#32 (.base (.XORI .x15 .x15 (4095#12))) s (by decide) hpc ((code_get_10 17).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 17 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_658 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 658)) : fetch image s = some (.base (.XORI .x11 .x11 (4095#12))) := fetch_at 658 0xfff5c593#32 (.base (.XORI .x11 .x11 (4095#12))) s (by decide) hpc ((code_get_10 18).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 18 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_659 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 659)) : fetch image s = some (.base (.ADDI .x13 .x13 (1#12))) := fetch_at 659 0x00168693#32 (.base (.ADDI .x13 .x13 (1#12))) s (by decide) hpc ((code_get_10 19).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 19 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_660 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 660)) : fetch image s = some (.base (.SLTIU .x5 .x13 (1#12))) := fetch_at 660 0x0016b293#32 (.base (.SLTIU .x5 .x13 (1#12))) s (by decide) hpc ((code_get_10 20).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 20 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_661 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 661)) : fetch image s = some (.base (.ADD .x14 .x14 .x5)) := fetch_at 661 0x00570733#32 (.base (.ADD .x14 .x14 .x5)) s (by decide) hpc ((code_get_10 21).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 21 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_662 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 662)) : fetch image s = some (.base (.SLTU .x5 .x14 .x5)) := fetch_at 662 0x005732b3#32 (.base (.SLTU .x5 .x14 .x5)) s (by decide) hpc ((code_get_10 22).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 22 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_663 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 663)) : fetch image s = some (.base (.ADD .x15 .x15 .x5)) := fetch_at 663 0x005787b3#32 (.base (.ADD .x15 .x15 .x5)) s (by decide) hpc ((code_get_10 23).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 23 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_664 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 664)) : fetch image s = some (.base (.SLTU .x5 .x15 .x5)) := fetch_at 664 0x0057b2b3#32 (.base (.SLTU .x5 .x15 .x5)) s (by decide) hpc ((code_get_10 24).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 24 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_665 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 665)) : fetch image s = some (.base (.ADD .x11 .x11 .x5)) := fetch_at 665 0x005585b3#32 (.base (.ADD .x11 .x11 .x5)) s (by decide) hpc ((code_get_10 25).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 25 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_666 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 666)) : fetch image s = some (.base (.BEQ .x31 .x0 (100#13))) := fetch_at 666 0x060f8263#32 (.base (.BEQ .x31 .x0 (100#13))) s (by decide) hpc ((code_get_10 26).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 26 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_667 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 667)) : fetch image s = some (.base (.SLLI .x11 .x11 (1#6))) := fetch_at 667 0x00159593#32 (.base (.SLLI .x11 .x11 (1#6))) s (by decide) hpc ((code_get_10 27).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 27 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_668 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 668)) : fetch image s = some (.base (.SRLI .x5 .x15 (63#6))) := fetch_at 668 0x03f7d293#32 (.base (.SRLI .x5 .x15 (63#6))) s (by decide) hpc ((code_get_10 28).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 28 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_669 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 669)) : fetch image s = some (.base (.OR .x11 .x11 .x5)) := fetch_at 669 0x0055e5b3#32 (.base (.OR .x11 .x11 .x5)) s (by decide) hpc ((code_get_10 29).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 29 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_670 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 670)) : fetch image s = some (.base (.SLLI .x15 .x15 (1#6))) := fetch_at 670 0x00179793#32 (.base (.SLLI .x15 .x15 (1#6))) s (by decide) hpc ((code_get_10 30).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 30 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_671 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 671)) : fetch image s = some (.base (.SRLI .x5 .x14 (63#6))) := fetch_at 671 0x03f75293#32 (.base (.SRLI .x5 .x14 (63#6))) s (by decide) hpc ((code_get_10 31).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 31 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_672 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 672)) : fetch image s = some (.base (.OR .x15 .x15 .x5)) := fetch_at 672 0x0057e7b3#32 (.base (.OR .x15 .x15 .x5)) s (by decide) hpc ((code_get_10 32).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 32 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_673 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 673)) : fetch image s = some (.base (.SLLI .x14 .x14 (1#6))) := fetch_at 673 0x00171713#32 (.base (.SLLI .x14 .x14 (1#6))) s (by decide) hpc ((code_get_10 33).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 33 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_674 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 674)) : fetch image s = some (.base (.SRLI .x5 .x13 (63#6))) := fetch_at 674 0x03f6d293#32 (.base (.SRLI .x5 .x13 (63#6))) s (by decide) hpc ((code_get_10 34).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 34 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_675 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 675)) : fetch image s = some (.base (.OR .x14 .x14 .x5)) := fetch_at 675 0x00576733#32 (.base (.OR .x14 .x14 .x5)) s (by decide) hpc ((code_get_10 35).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 35 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_676 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 676)) : fetch image s = some (.base (.SLLI .x13 .x13 (1#6))) := fetch_at 676 0x00169693#32 (.base (.SLLI .x13 .x13 (1#6))) s (by decide) hpc ((code_get_10 36).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 36 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_677 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 677)) : fetch image s = some (.base (.ADD .x13 .x13 .x3)) := fetch_at 677 0x003686b3#32 (.base (.ADD .x13 .x13 .x3)) s (by decide) hpc ((code_get_10 37).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 37 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_678 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 678)) : fetch image s = some (.base (.SLTU .x5 .x13 .x3)) := fetch_at 678 0x0036b2b3#32 (.base (.SLTU .x5 .x13 .x3)) s (by decide) hpc ((code_get_10 38).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 38 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_679 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 679)) : fetch image s = some (.base (.ADD .x6 .x14 .x4)) := fetch_at 679 0x00470333#32 (.base (.ADD .x6 .x14 .x4)) s (by decide) hpc ((code_get_10 39).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 39 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_680 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 680)) : fetch image s = some (.base (.SLTU .x7 .x6 .x14)) := fetch_at 680 0x00e333b3#32 (.base (.SLTU .x7 .x6 .x14)) s (by decide) hpc ((code_get_10 40).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 40 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_681 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 681)) : fetch image s = some (.base (.ADD .x14 .x6 .x5)) := fetch_at 681 0x00530733#32 (.base (.ADD .x14 .x6 .x5)) s (by decide) hpc ((code_get_10 41).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 41 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_682 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 682)) : fetch image s = some (.base (.SLTU .x5 .x14 .x6)) := fetch_at 682 0x006732b3#32 (.base (.SLTU .x5 .x14 .x6)) s (by decide) hpc ((code_get_10 42).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 42 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_683 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 683)) : fetch image s = some (.base (.ADD .x5 .x5 .x7)) := fetch_at 683 0x007282b3#32 (.base (.ADD .x5 .x5 .x7)) s (by decide) hpc ((code_get_10 43).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 43 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_684 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 684)) : fetch image s = some (.base (.ADD .x15 .x15 .x5)) := fetch_at 684 0x005787b3#32 (.base (.ADD .x15 .x15 .x5)) s (by decide) hpc ((code_get_10 44).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 44 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_685 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 685)) : fetch image s = some (.base (.SLTU .x5 .x15 .x5)) := fetch_at 685 0x0057b2b3#32 (.base (.SLTU .x5 .x15 .x5)) s (by decide) hpc ((code_get_10 45).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 45 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_686 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 686)) : fetch image s = some (.base (.ADD .x11 .x11 .x5)) := fetch_at 686 0x005585b3#32 (.base (.ADD .x11 .x11 .x5)) s (by decide) hpc ((code_get_10 46).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 46 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_687 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 687)) : fetch image s = some (.base (.SLLI .x4 .x4 (1#6))) := fetch_at 687 0x00121213#32 (.base (.SLLI .x4 .x4 (1#6))) s (by decide) hpc ((code_get_10 47).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 47 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_688 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 688)) : fetch image s = some (.base (.SRLI .x5 .x3 (63#6))) := fetch_at 688 0x03f1d293#32 (.base (.SRLI .x5 .x3 (63#6))) s (by decide) hpc ((code_get_10 48).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 48 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_689 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 689)) : fetch image s = some (.base (.OR .x4 .x4 .x5)) := fetch_at 689 0x00526233#32 (.base (.OR .x4 .x4 .x5)) s (by decide) hpc ((code_get_10 49).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 49 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_690 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 690)) : fetch image s = some (.base (.SLLI .x3 .x3 (1#6))) := fetch_at 690 0x00119193#32 (.base (.SLLI .x3 .x3 (1#6))) s (by decide) hpc ((code_get_10 50).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 50 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_691 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 691)) : fetch image s = some (.base (.JAL .x1 (2096104#21))) := fetch_at 691 0xbe9ff0ef#32 (.base (.JAL .x1 (2096104#21))) s (by decide) hpc ((code_get_10 51).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 51 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_692 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 692)) : fetch image s = some (.base (.BEQ .x26 .x0 (48#13))) := fetch_at 692 0x020d0863#32 (.base (.BEQ .x26 .x0 (48#13))) s (by decide) hpc ((code_get_10 52).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 52 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_693 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 693)) : fetch image s = some (.base (.XORI .x13 .x13 (4095#12))) := fetch_at 693 0xfff6c693#32 (.base (.XORI .x13 .x13 (4095#12))) s (by decide) hpc ((code_get_10 53).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 53 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_694 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 694)) : fetch image s = some (.base (.XORI .x14 .x14 (4095#12))) := fetch_at 694 0xfff74713#32 (.base (.XORI .x14 .x14 (4095#12))) s (by decide) hpc ((code_get_10 54).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 54 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_695 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 695)) : fetch image s = some (.base (.XORI .x15 .x15 (4095#12))) := fetch_at 695 0xfff7c793#32 (.base (.XORI .x15 .x15 (4095#12))) s (by decide) hpc ((code_get_10 55).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 55 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_696 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 696)) : fetch image s = some (.base (.XORI .x11 .x11 (4095#12))) := fetch_at 696 0xfff5c593#32 (.base (.XORI .x11 .x11 (4095#12))) s (by decide) hpc ((code_get_10 56).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 56 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_697 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 697)) : fetch image s = some (.base (.ADDI .x13 .x13 (1#12))) := fetch_at 697 0x00168693#32 (.base (.ADDI .x13 .x13 (1#12))) s (by decide) hpc ((code_get_10 57).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 57 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_698 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 698)) : fetch image s = some (.base (.SLTIU .x6 .x13 (1#12))) := fetch_at 698 0x0016b313#32 (.base (.SLTIU .x6 .x13 (1#12))) s (by decide) hpc ((code_get_10 58).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 58 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_699 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 699)) : fetch image s = some (.base (.ADD .x14 .x14 .x6)) := fetch_at 699 0x00670733#32 (.base (.ADD .x14 .x14 .x6)) s (by decide) hpc ((code_get_10 59).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 59 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_700 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 700)) : fetch image s = some (.base (.SLTU .x6 .x14 .x6)) := fetch_at 700 0x00673333#32 (.base (.SLTU .x6 .x14 .x6)) s (by decide) hpc ((code_get_10 60).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 60 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_701 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 701)) : fetch image s = some (.base (.ADD .x15 .x15 .x6)) := fetch_at 701 0x006787b3#32 (.base (.ADD .x15 .x15 .x6)) s (by decide) hpc ((code_get_10 61).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 61 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_702 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 702)) : fetch image s = some (.base (.SLTU .x6 .x15 .x6)) := fetch_at 702 0x0067b333#32 (.base (.SLTU .x6 .x15 .x6)) s (by decide) hpc ((code_get_10 62).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 62 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_703 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 703)) : fetch image s = some (.base (.ADD .x11 .x11 .x6)) := fetch_at 703 0x006585b3#32 (.base (.ADD .x11 .x11 .x6)) s (by decide) hpc ((code_get_10 63).trans ((getElem?_append_left_of_len chunk_10 tail_11 64 63 chunk_10_len (by decide)).trans rfl)) rfl
theorem f_704 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 704)) : fetch image s = some (.base (.SD .x10 .x13 (0#12))) := fetch_at 704 0x00d53023#32 (.base (.SD .x10 .x13 (0#12))) s (by decide) hpc ((code_get_11 0).trans rfl) rfl
theorem f_705 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 705)) : fetch image s = some (.base (.SD .x10 .x14 (8#12))) := fetch_at 705 0x00e53423#32 (.base (.SD .x10 .x14 (8#12))) s (by decide) hpc ((code_get_11 1).trans rfl) rfl
theorem f_706 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 706)) : fetch image s = some (.base (.SD .x10 .x15 (16#12))) := fetch_at 706 0x00f53823#32 (.base (.SD .x10 .x15 (16#12))) s (by decide) hpc ((code_get_11 2).trans rfl) rfl
theorem f_707 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 707)) : fetch image s = some (.base (.SD .x10 .x11 (24#12))) := fetch_at 707 0x00b53c23#32 (.base (.SD .x10 .x11 (24#12))) s (by decide) hpc ((code_get_11 3).trans rfl) rfl
theorem f_708 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 708)) : fetch image s = some (.base (.ADDI .x10 .x13 (0#12))) := fetch_at 708 0x00068513#32 (.base (.ADDI .x10 .x13 (0#12))) s (by decide) hpc ((code_get_11 4).trans rfl) rfl
theorem f_709 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 709)) : fetch image s = some (.base (.JALR .x0 .x27 (0#12))) := fetch_at 709 0x000d8067#32 (.base (.JALR .x0 .x27 (0#12))) s (by decide) hpc ((code_get_11 5).trans rfl) rfl

end HermiteSVP.Dim4.Prog
