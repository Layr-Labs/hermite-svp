import RiscvMachine

namespace HermiteSVP.Dim4.Prog

open HermiteSVP.Riscv RiscvZkvm.Rv64

/-! Auto-generated v4-mini hyper-compact 4D Bareiss-LLL (delta=1/2) RV64IM image (`452` insns, `512` B scratch). -/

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
def L_gram_dot : Nat := 28
def L_bar_p : Nat := 47
def L_bar_r : Nat := 48
def L_bar_c : Nat := 49
def L_bar_div : Nat := 78
def L_bar_c_next : Nat := 89
def L_sr_l : Nat := 96
def L_sr_b_loop : Nat := 114
def L_sr_nu_loop : Nat := 124
def L_sr_next : Nat := 141
def L_lov_copy_d2 : Nat := 151
def L_lov_s_gt1 : Nat := 158
def L_lov_add_nu : Nat := 165
def L_swap_loop : Nat := 199
def L_lov_ok : Nat := 211
def L_lll_done : Nat := 213
def L_svp_init_loop : Nat := 217
def L_svp_set_z2 : Nat := 230
def L_svp_loops : Nat := 234
def L_svp_z3 : Nat := 235
def L_svp_z2 : Nat := 236
def L_svp_z1 : Nat := 237
def L_svp_w_loop : Nat := 243
def L_svp_z0_neg : Nat := 264
def L_svp_z0_div : Nat := 265
def L_svp_v_loop : Nat := 269
def L_svp_copy_best : Nat := 283
def L_svp_z1_next : Nat := 288
def L_k1_out : Nat := 297
def L_write_ptr_out : Nat := 298
def L_out_loop : Nat := 299
def L_tri_ptr : Nat := 308
def L_i256_add : Nat := 316
def L_i256_sub : Nat := 318
def L_addsub_go : Nat := 319
def L_addsub_loop : Nat := 321
def L_i256_mul : Nat := 336
def L_mul_i : Nat := 341
def L_mul_j : Nat := 348
def L_udiv248_r31 : Nat := 370
def L_ud_loop : Nat := 373
def L_ud_next : Nat := 401
def L_neg256 : Nat := 404
def L_neg256_ret : Nat := 416
def L_i256_div_exact : Nat := 417
def L_i256_round_div : Nat := 419
def L_i256_sdiv : Nat := 420
def L_sdiv_call : Nat := 444

def CODE_LEN : Nat := 452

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
  0x46548063#32, --  17: BEQ ('s1', 't0', 'k1_out')
  0x00100993#32, --  18: ADDI ('s3', 'zero', 1)
  0x08040f13#32, --  19: ADDI ('t5', 's0', 128) [lll_loop]
  0x00000a13#32, --  20: ADDI ('s4', 'zero', 0)
  0x00000a93#32, --  21: ADDI ('s5', 'zero', 0) [gram_r]
  0x005a1293#32, --  22: SLLI ('t0', 's4', 5) [gram_c]
  0x005402b3#32, --  23: ADD ('t0', 's0', 't0')
  0x005a9313#32, --  24: SLLI ('t1', 's5', 5)
  0x00640333#32, --  25: ADD ('t1', 's0', 't1')
  0x00000393#32, --  26: ADDI ('t2', 'zero', 0)
  0x00400f93#32, --  27: ADDI ('t6', 'zero', 4)
  0x0002be03#32, --  28: LD ('t3', 't0', 0) [gram_dot]
  0x00033e83#32, --  29: LD ('t4', 't1', 0)
  0x03de0e33#32, --  30: MUL ('t3', 't3', 't4')
  0x01c383b3#32, --  31: ADD ('t2', 't2', 't3')
  0x00828293#32, --  32: ADDI ('t0', 't0', 8)
  0x00830313#32, --  33: ADDI ('t1', 't1', 8)
  0xffff8f93#32, --  34: ADDI ('t6', 't6', -1)
  0xfe0f92e3#32, --  35: BNE ('t6', 'zero', 'gram_dot')
  0x007f3023#32, --  36: SD ('t2', 't5', 0)
  0x43f3de13#32, --  37: SRAI ('t3', 't2', 63)
  0x01cf3423#32, --  38: SD ('t3', 't5', 8)
  0x01cf3823#32, --  39: SD ('t3', 't5', 16)
  0x01cf3c23#32, --  40: SD ('t3', 't5', 24)
  0x020f0f13#32, --  41: ADDI ('t5', 't5', 32)
  0x001a8a93#32, --  42: ADDI ('s5', 's5', 1)
  0xfb5a56e3#32, --  43: BGE ('s4', 's5', 'gram_c')
  0x001a0a13#32, --  44: ADDI ('s4', 's4', 1)
  0xfb49d0e3#32, --  45: BGE ('s3', 's4', 'gram_r')
  0x00000a13#32, --  46: ADDI ('s4', 'zero', 0)
  0x001a0a93#32, --  47: ADDI ('s5', 's4', 1) [bar_p]
  0x001a0b13#32, --  48: ADDI ('s6', 's4', 1) [bar_r]
  0x000a0513#32, --  49: ADDI ('a0', 's4', 0) [bar_c]
  0x000a0593#32, --  50: ADDI ('a1', 's4', 0)
  0x404000ef#32, --  51: JAL ('ra', 'tri_ptr')
  0x00050b93#32, --  52: ADDI ('s7', 'a0', 0)
  0x000a8513#32, --  53: ADDI ('a0', 's5', 0)
  0x000b0593#32, --  54: ADDI ('a1', 's6', 0)
  0x3f4000ef#32, --  55: JAL ('ra', 'tri_ptr')
  0x00050c13#32, --  56: ADDI ('s8', 'a0', 0)
  0x1c040513#32, --  57: ADDI ('a0', 's0', 448)
  0x000b8593#32, --  58: ADDI ('a1', 's7', 0)
  0x000c0613#32, --  59: ADDI ('a2', 's8', 0)
  0x450000ef#32, --  60: JAL ('ra', 'i256_mul')
  0x000a8513#32, --  61: ADDI ('a0', 's5', 0)
  0x000a0593#32, --  62: ADDI ('a1', 's4', 0)
  0x3d4000ef#32 --  63: JAL ('ra', 'tri_ptr')
]

def chunk_1 : List (BitVec 32) := [
  0x00050c93#32, --  64: ADDI ('s9', 'a0', 0)
  0x000b0513#32, --  65: ADDI ('a0', 's6', 0)
  0x000a0593#32, --  66: ADDI ('a1', 's4', 0)
  0x3c4000ef#32, --  67: JAL ('ra', 'tri_ptr')
  0x00050613#32, --  68: ADDI ('a2', 'a0', 0)
  0x1e040513#32, --  69: ADDI ('a0', 's0', 480)
  0x000c8593#32, --  70: ADDI ('a1', 's9', 0)
  0x424000ef#32, --  71: JAL ('ra', 'i256_mul')
  0x000a1c63#32, --  72: BNE ('s4', 'zero', 'bar_div')
  0x000c0513#32, --  73: ADDI ('a0', 's8', 0)
  0x1c040593#32, --  74: ADDI ('a1', 's0', 448)
  0x1e040613#32, --  75: ADDI ('a2', 's0', 480)
  0x3c8000ef#32, --  76: JAL ('ra', 'i256_sub')
  0x0300006f#32, --  77: JAL ('zero', 'bar_c_next')
  0x1c040513#32, --  78: ADDI ('a0', 's0', 448) [bar_div]
  0x1c040593#32, --  79: ADDI ('a1', 's0', 448)
  0x1e040613#32, --  80: ADDI ('a2', 's0', 480)
  0x3b4000ef#32, --  81: JAL ('ra', 'i256_sub')
  0xfffa0513#32, --  82: ADDI ('a0', 's4', -1)
  0xfffa0593#32, --  83: ADDI ('a1', 's4', -1)
  0x380000ef#32, --  84: JAL ('ra', 'tri_ptr')
  0x00050613#32, --  85: ADDI ('a2', 'a0', 0)
  0x000c0513#32, --  86: ADDI ('a0', 's8', 0)
  0x1c040593#32, --  87: ADDI ('a1', 's0', 448)
  0x524000ef#32, --  88: JAL ('ra', 'i256_div_exact')
  0x001b0b13#32, --  89: ADDI ('s6', 's6', 1) [bar_c_next]
  0xf56adee3#32, --  90: BGE ('s5', 's6', 'bar_c')
  0x001a8a93#32, --  91: ADDI ('s5', 's5', 1)
  0xf559d8e3#32, --  92: BGE ('s3', 's5', 'bar_r')
  0x001a0a13#32, --  93: ADDI ('s4', 's4', 1)
  0xf53a42e3#32, --  94: BLT ('s4', 's3', 'bar_p')
  0xfff98a13#32, --  95: ADDI ('s4', 's3', -1)
  0x00098513#32, --  96: ADDI ('a0', 's3', 0) [sr_l]
  0x000a0593#32, --  97: ADDI ('a1', 's4', 0)
  0x348000ef#32, --  98: JAL ('ra', 'tri_ptr')
  0x00050b93#32, --  99: ADDI ('s7', 'a0', 0)
  0x000a0513#32, -- 100: ADDI ('a0', 's4', 0)
  0x000a0593#32, -- 101: ADDI ('a1', 's4', 0)
  0x338000ef#32, -- 102: JAL ('ra', 'tri_ptr')
  0x00050613#32, -- 103: ADDI ('a2', 'a0', 0)
  0x1c040513#32, -- 104: ADDI ('a0', 's0', 448)
  0x000b8593#32, -- 105: ADDI ('a1', 's7', 0)
  0x4e4000ef#32, -- 106: JAL ('ra', 'i256_round_div')
  0x08050463#32, -- 107: BEQ ('a0', 'zero', 'sr_next')
  0x00050a93#32, -- 108: ADDI ('s5', 'a0', 0)
  0x00599293#32, -- 109: SLLI ('t0', 's3', 5)
  0x005402b3#32, -- 110: ADD ('t0', 's0', 't0')
  0x005a1313#32, -- 111: SLLI ('t1', 's4', 5)
  0x00640333#32, -- 112: ADD ('t1', 's0', 't1')
  0x00400393#32, -- 113: ADDI ('t2', 'zero', 4)
  0x0002be03#32, -- 114: LD ('t3', 't0', 0) [sr_b_loop]
  0x00033e83#32, -- 115: LD ('t4', 't1', 0)
  0x03da8eb3#32, -- 116: MUL ('t4', 's5', 't4')
  0x41de0e33#32, -- 117: SUB ('t3', 't3', 't4')
  0x01c2b023#32, -- 118: SD ('t3', 't0', 0)
  0x00828293#32, -- 119: ADDI ('t0', 't0', 8)
  0x00830313#32, -- 120: ADDI ('t1', 't1', 8)
  0xfff38393#32, -- 121: ADDI ('t2', 't2', -1)
  0xfe0390e3#32, -- 122: BNE ('t2', 'zero', 'sr_b_loop')
  0x00000b13#32, -- 123: ADDI ('s6', 'zero', 0)
  0x00098513#32, -- 124: ADDI ('a0', 's3', 0) [sr_nu_loop]
  0x000b0593#32, -- 125: ADDI ('a1', 's6', 0)
  0x2d8000ef#32, -- 126: JAL ('ra', 'tri_ptr')
  0x00050b93#32 -- 127: ADDI ('s7', 'a0', 0)
]

def chunk_2 : List (BitVec 32) := [
  0x000a0513#32, -- 128: ADDI ('a0', 's4', 0)
  0x000b0593#32, -- 129: ADDI ('a1', 's6', 0)
  0x2c8000ef#32, -- 130: JAL ('ra', 'tri_ptr')
  0x00050613#32, -- 131: ADDI ('a2', 'a0', 0)
  0x1e040513#32, -- 132: ADDI ('a0', 's0', 480)
  0x1c040593#32, -- 133: ADDI ('a1', 's0', 448)
  0x328000ef#32, -- 134: JAL ('ra', 'i256_mul')
  0x000b8513#32, -- 135: ADDI ('a0', 's7', 0)
  0x000b8593#32, -- 136: ADDI ('a1', 's7', 0)
  0x1e040613#32, -- 137: ADDI ('a2', 's0', 480)
  0x2d0000ef#32, -- 138: JAL ('ra', 'i256_sub')
  0x001b0b13#32, -- 139: ADDI ('s6', 's6', 1)
  0xfd6a50e3#32, -- 140: BGE ('s4', 's6', 'sr_nu_loop')
  0xfffa0a13#32, -- 141: ADDI ('s4', 's4', -1) [sr_next]
  0xf40a54e3#32, -- 142: BGE ('s4', 'zero', 'sr_l')
  0x00098513#32, -- 143: ADDI ('a0', 's3', 0)
  0x00098593#32, -- 144: ADDI ('a1', 's3', 0)
  0x28c000ef#32, -- 145: JAL ('ra', 'tri_ptr')
  0x00050b93#32, -- 146: ADDI ('s7', 'a0', 0)
  0x00100293#32, -- 147: ADDI ('t0', 'zero', 1)
  0x02599463#32, -- 148: BNE ('s3', 't0', 'lov_s_gt1')
  0x1c040293#32, -- 149: ADDI ('t0', 's0', 448)
  0x00400313#32, -- 150: ADDI ('t1', 'zero', 4)
  0x000bb383#32, -- 151: LD ('t2', 's7', 0) [lov_copy_d2]
  0x0072b023#32, -- 152: SD ('t2', 't0', 0)
  0x008b8b93#32, -- 153: ADDI ('s7', 's7', 8)
  0x00828293#32, -- 154: ADDI ('t0', 't0', 8)
  0xfff30313#32, -- 155: ADDI ('t1', 't1', -1)
  0xfe0316e3#32, -- 156: BNE ('t1', 'zero', 'lov_copy_d2')
  0x0200006f#32, -- 157: JAL ('zero', 'lov_add_nu')
  0xffe98513#32, -- 158: ADDI ('a0', 's3', -2) [lov_s_gt1]
  0xffe98593#32, -- 159: ADDI ('a1', 's3', -2)
  0x250000ef#32, -- 160: JAL ('ra', 'tri_ptr')
  0x00050613#32, -- 161: ADDI ('a2', 'a0', 0)
  0x1c040513#32, -- 162: ADDI ('a0', 's0', 448)
  0x000b8593#32, -- 163: ADDI ('a1', 's7', 0)
  0x2b0000ef#32, -- 164: JAL ('ra', 'i256_mul')
  0x00098513#32, -- 165: ADDI ('a0', 's3', 0) [lov_add_nu]
  0xfff98593#32, -- 166: ADDI ('a1', 's3', -1)
  0x234000ef#32, -- 167: JAL ('ra', 'tri_ptr')
  0x00050593#32, -- 168: ADDI ('a1', 'a0', 0)
  0x00058613#32, -- 169: ADDI ('a2', 'a1', 0)
  0x1e040513#32, -- 170: ADDI ('a0', 's0', 480)
  0x294000ef#32, -- 171: JAL ('ra', 'i256_mul')
  0x1c040513#32, -- 172: ADDI ('a0', 's0', 448)
  0x1c040593#32, -- 173: ADDI ('a1', 's0', 448)
  0x1e040613#32, -- 174: ADDI ('a2', 's0', 480)
  0x234000ef#32, -- 175: JAL ('ra', 'i256_add')
  0x1c040513#32, -- 176: ADDI ('a0', 's0', 448)
  0x1c040593#32, -- 177: ADDI ('a1', 's0', 448)
  0x1c040613#32, -- 178: ADDI ('a2', 's0', 448)
  0x224000ef#32, -- 179: JAL ('ra', 'i256_add')
  0xfff98513#32, -- 180: ADDI ('a0', 's3', -1)
  0xfff98593#32, -- 181: ADDI ('a1', 's3', -1)
  0x1f8000ef#32, -- 182: JAL ('ra', 'tri_ptr')
  0x00050593#32, -- 183: ADDI ('a1', 'a0', 0)
  0x00058613#32, -- 184: ADDI ('a2', 'a1', 0)
  0x1e040513#32, -- 185: ADDI ('a0', 's0', 480)
  0x258000ef#32, -- 186: JAL ('ra', 'i256_mul')
  0x1c040513#32, -- 187: ADDI ('a0', 's0', 448)
  0x1c040593#32, -- 188: ADDI ('a1', 's0', 448)
  0x1e040613#32, -- 189: ADDI ('a2', 's0', 480)
  0x200000ef#32, -- 190: JAL ('ra', 'i256_sub')
  0x1d843283#32 -- 191: LD ('t0', 's0', 472)
]

def chunk_3 : List (BitVec 32) := [
  0x0402d663#32, -- 192: BGE ('t0', 'zero', 'lov_ok')
  0xfff98293#32, -- 193: ADDI ('t0', 's3', -1)
  0x00529293#32, -- 194: SLLI ('t0', 't0', 5)
  0x005402b3#32, -- 195: ADD ('t0', 's0', 't0')
  0x00599313#32, -- 196: SLLI ('t1', 's3', 5)
  0x00640333#32, -- 197: ADD ('t1', 's0', 't1')
  0x00400393#32, -- 198: ADDI ('t2', 'zero', 4)
  0x0002be03#32, -- 199: LD ('t3', 't0', 0) [swap_loop]
  0x00033e83#32, -- 200: LD ('t4', 't1', 0)
  0x01d2b023#32, -- 201: SD ('t4', 't0', 0)
  0x01c33023#32, -- 202: SD ('t3', 't1', 0)
  0x00828293#32, -- 203: ADDI ('t0', 't0', 8)
  0x00830313#32, -- 204: ADDI ('t1', 't1', 8)
  0xfff38393#32, -- 205: ADDI ('t2', 't2', -1)
  0xfe0392e3#32, -- 206: BNE ('t2', 'zero', 'swap_loop')
  0x00100293#32, -- 207: ADDI ('t0', 'zero', 1)
  0xd05986e3#32, -- 208: BEQ ('s3', 't0', 'lll_loop')
  0xfff98993#32, -- 209: ADDI ('s3', 's3', -1)
  0xd05ff06f#32, -- 210: JAL ('zero', 'lll_loop')
  0x00198993#32, -- 211: ADDI ('s3', 's3', 1) [lov_ok]
  0xce99cee3#32, -- 212: BLT ('s3', 's1', 'lll_loop')
  0x00040293#32, -- 213: ADDI ('t0', 's0', 0) [lll_done]
  0x08040313#32, -- 214: ADDI ('t1', 's0', 128)
  0x00000b93#32, -- 215: ADDI ('s7', 'zero', 0)
  0x00400393#32, -- 216: ADDI ('t2', 'zero', 4)
  0x0002be03#32, -- 217: LD ('t3', 't0', 0) [svp_init_loop]
  0x01c33023#32, -- 218: SD ('t3', 't1', 0)
  0x03ce0e33#32, -- 219: MUL ('t3', 't3', 't3')
  0x01cb8bb3#32, -- 220: ADD ('s7', 's7', 't3')
  0x00828293#32, -- 221: ADDI ('t0', 't0', 8)
  0x00830313#32, -- 222: ADDI ('t1', 't1', 8)
  0xfff38393#32, -- 223: ADDI ('t2', 't2', -1)
  0xfe0392e3#32, -- 224: BNE ('t2', 'zero', 'svp_init_loop')
  0x000b8c13#32, -- 225: ADDI ('s8', 's7', 0)
  0x00000c93#32, -- 226: ADDI ('s9', 'zero', 0)
  0x00400293#32, -- 227: ADDI ('t0', 'zero', 4)
  0x00549463#32, -- 228: BNE ('s1', 't0', 'svp_set_z2')
  0x00700c93#32, -- 229: ADDI ('s9', 'zero', 7)
  0x00000d13#32, -- 230: ADDI ('s10', 'zero', 0) [svp_set_z2]
  0x00300293#32, -- 231: ADDI ('t0', 'zero', 3)
  0x0054c463#32, -- 232: BLT ('s1', 't0', 'svp_loops')
  0x00500d13#32, -- 233: ADDI ('s10', 'zero', 5)
  0x00000a13#32, -- 234: ADDI ('s4', 'zero', 0) [svp_loops]
  0x41a00ab3#32, -- 235: SUB ('s5', 'zero', 's10') [svp_z3]
  0xff900b13#32, -- 236: ADDI ('s6', 'zero', -7) [svp_z2]
  0x015a62b3#32, -- 237: OR ('t0', 's4', 's5') [svp_z1]
  0x0162e2b3#32, -- 238: OR ('t0', 't0', 's6')
  0x0c028263#32, -- 239: BEQ ('t0', 'zero', 'svp_z1_next')
  0x00000f93#32, -- 240: ADDI ('t6', 'zero', 0)
  0x00040e93#32, -- 241: ADDI ('t4', 's0', 0)
  0x00400f13#32, -- 242: ADDI ('t5', 'zero', 4)
  0x020eb283#32, -- 243: LD ('t0', 't4', 32) [svp_w_loop]
  0x025b0333#32, -- 244: MUL ('t1', 's6', 't0')
  0x040eb283#32, -- 245: LD ('t0', 't4', 64)
  0x025a83b3#32, -- 246: MUL ('t2', 's5', 't0')
  0x00730333#32, -- 247: ADD ('t1', 't1', 't2')
  0x060eb283#32, -- 248: LD ('t0', 't4', 96)
  0x025a03b3#32, -- 249: MUL ('t2', 's4', 't0')
  0x00730333#32, -- 250: ADD ('t1', 't1', 't2')
  0x0a6eb023#32, -- 251: SD ('t1', 't4', 160)
  0x000eb283#32, -- 252: LD ('t0', 't4', 0)
  0x025303b3#32, -- 253: MUL ('t2', 't1', 't0')
  0x007f8fb3#32, -- 254: ADD ('t6', 't6', 't2')
  0x008e8e93#32 -- 255: ADDI ('t4', 't4', 8)
]

def chunk_4 : List (BitVec 32) := [
  0xffff0f13#32, -- 256: ADDI ('t5', 't5', -1)
  0xfc0f14e3#32, -- 257: BNE ('t5', 'zero', 'svp_w_loop')
  0x41f00fb3#32, -- 258: SUB ('t6', 'zero', 't6')
  0x001f9f13#32, -- 259: SLLI ('t5', 't6', 1)
  0x001c1e93#32, -- 260: SLLI ('t4', 's8', 1)
  0x000fc663#32, -- 261: BLT ('t6', 'zero', 'svp_z0_neg')
  0x018f0f33#32, -- 262: ADD ('t5', 't5', 's8')
  0x0080006f#32, -- 263: JAL ('zero', 'svp_z0_div')
  0x418f0f33#32, -- 264: SUB ('t5', 't5', 's8') [svp_z0_neg]
  0x03df4f33#32, -- 265: DIV ('t5', 't5', 't4') [svp_z0_div]
  0x00000f93#32, -- 266: ADDI ('t6', 'zero', 0)
  0x00040e93#32, -- 267: ADDI ('t4', 's0', 0)
  0x00400e13#32, -- 268: ADDI ('t3', 'zero', 4)
  0x0a0eb283#32, -- 269: LD ('t0', 't4', 160) [svp_v_loop]
  0x000eb303#32, -- 270: LD ('t1', 't4', 0)
  0x026f0333#32, -- 271: MUL ('t1', 't5', 't1')
  0x006282b3#32, -- 272: ADD ('t0', 't0', 't1')
  0x0a5eb023#32, -- 273: SD ('t0', 't4', 160)
  0x02528333#32, -- 274: MUL ('t1', 't0', 't0')
  0x006f8fb3#32, -- 275: ADD ('t6', 't6', 't1')
  0x008e8e93#32, -- 276: ADDI ('t4', 't4', 8)
  0xfffe0e13#32, -- 277: ADDI ('t3', 't3', -1)
  0xfc0e1ee3#32, -- 278: BNE ('t3', 'zero', 'svp_v_loop')
  0x037fd263#32, -- 279: BGE ('t6', 's7', 'svp_z1_next')
  0x000f8b93#32, -- 280: ADDI ('s7', 't6', 0)
  0x00040e93#32, -- 281: ADDI ('t4', 's0', 0)
  0x00400e13#32, -- 282: ADDI ('t3', 'zero', 4)
  0x0a0eb283#32, -- 283: LD ('t0', 't4', 160) [svp_copy_best]
  0x085eb023#32, -- 284: SD ('t0', 't4', 128)
  0x008e8e93#32, -- 285: ADDI ('t4', 't4', 8)
  0xfffe0e13#32, -- 286: ADDI ('t3', 't3', -1)
  0xfe0e18e3#32, -- 287: BNE ('t3', 'zero', 'svp_copy_best')
  0x001b0b13#32, -- 288: ADDI ('s6', 's6', 1) [svp_z1_next]
  0x00700293#32, -- 289: ADDI ('t0', 'zero', 7)
  0xf362d6e3#32, -- 290: BGE ('t0', 's6', 'svp_z1')
  0x001a8a93#32, -- 291: ADDI ('s5', 's5', 1)
  0xf35d50e3#32, -- 292: BGE ('s10', 's5', 'svp_z2')
  0x001a0a13#32, -- 293: ADDI ('s4', 's4', 1)
  0xf14cdae3#32, -- 294: BGE ('s9', 's4', 'svp_z3')
  0x08040293#32, -- 295: ADDI ('t0', 's0', 128)
  0x0080006f#32, -- 296: JAL ('zero', 'write_ptr_out')
  0x00040293#32, -- 297: ADDI ('t0', 's0', 0) [k1_out]
  0x00000313#32, -- 298: ADDI ('t1', 'zero', 0) [write_ptr_out]
  0x0002b383#32, -- 299: LD ('t2', 't0', 0) [out_loop]
  0x00793023#32, -- 300: SD ('t2', 's2', 0)
  0x00828293#32, -- 301: ADDI ('t0', 't0', 8)
  0x00890913#32, -- 302: ADDI ('s2', 's2', 8)
  0x00130313#32, -- 303: ADDI ('t1', 't1', 1)
  0xfe9346e3#32, -- 304: BLT ('t1', 's1', 'out_loop')
  0x00100293#32, -- 305: ADDI ('t0', 'zero', 1)
  0x00000513#32, -- 306: ADDI ('a0', 'zero', 0)
  0x00000073#32, -- 307: ECALL ()
  0x00150293#32, -- 308: ADDI ('t0', 'a0', 1) [tri_ptr]
  0x02a282b3#32, -- 309: MUL ('t0', 't0', 'a0')
  0x0012d293#32, -- 310: SRLI ('t0', 't0', 1)
  0x00b282b3#32, -- 311: ADD ('t0', 't0', 'a1')
  0x00529293#32, -- 312: SLLI ('t0', 't0', 5)
  0x08028293#32, -- 313: ADDI ('t0', 't0', 128)
  0x00540533#32, -- 314: ADD ('a0', 's0', 't0')
  0x00008067#32, -- 315: JALR ('zero', 'ra', 0)
  0x00000293#32, -- 316: ADDI ('t0', 'zero', 0) [i256_add]
  0x0080006f#32, -- 317: JAL ('zero', 'addsub_go')
  0x00100293#32, -- 318: ADDI ('t0', 'zero', 1) [i256_sub]
  0x405008b3#32 -- 319: SUB ('a7', 'zero', 't0') [addsub_go]
]

def chunk_5 : List (BitVec 32) := [
  0x00400313#32, -- 320: ADDI ('t1', 'zero', 4)
  0x0005b383#32, -- 321: LD ('t2', 'a1', 0) [addsub_loop]
  0x00063e03#32, -- 322: LD ('t3', 'a2', 0)
  0x011e4e33#32, -- 323: XOR ('t3', 't3', 'a7')
  0x01c38eb3#32, -- 324: ADD ('t4', 't2', 't3')
  0x007ebf33#32, -- 325: SLTU ('t5', 't4', 't2')
  0x005e8fb3#32, -- 326: ADD ('t6', 't4', 't0')
  0x01dfb2b3#32, -- 327: SLTU ('t0', 't6', 't4')
  0x005f62b3#32, -- 328: OR ('t0', 't5', 't0')
  0x01f53023#32, -- 329: SD ('t6', 'a0', 0)
  0x00850513#32, -- 330: ADDI ('a0', 'a0', 8)
  0x00858593#32, -- 331: ADDI ('a1', 'a1', 8)
  0x00860613#32, -- 332: ADDI ('a2', 'a2', 8)
  0xfff30313#32, -- 333: ADDI ('t1', 't1', -1)
  0xfc0316e3#32, -- 334: BNE ('t1', 'zero', 'addsub_loop')
  0x00008067#32, -- 335: JALR ('zero', 'ra', 0)
  0x00053023#32, -- 336: SD ('zero', 'a0', 0) [i256_mul]
  0x00053423#32, -- 337: SD ('zero', 'a0', 8)
  0x00053823#32, -- 338: SD ('zero', 'a0', 16)
  0x00053c23#32, -- 339: SD ('zero', 'a0', 24)
  0x00000693#32, -- 340: ADDI ('a3', 'zero', 0)
  0x00369293#32, -- 341: SLLI ('t0', 'a3', 3) [mul_i]
  0x005582b3#32, -- 342: ADD ('t0', 'a1', 't0')
  0x0002b783#32, -- 343: LD ('a5', 't0', 0)
  0x00000713#32, -- 344: ADDI ('a4', 'zero', 0)
  0x00000813#32, -- 345: ADDI ('a6', 'zero', 0)
  0x00400893#32, -- 346: ADDI ('a7', 'zero', 4)
  0x40d888b3#32, -- 347: SUB ('a7', 'a7', 'a3')
  0x00371293#32, -- 348: SLLI ('t0', 'a4', 3) [mul_j]
  0x005602b3#32, -- 349: ADD ('t0', 'a2', 't0')
  0x0002b303#32, -- 350: LD ('t1', 't0', 0)
  0x026783b3#32, -- 351: MUL ('t2', 'a5', 't1')
  0x0267be33#32, -- 352: MULHU ('t3', 'a5', 't1')
  0x00e682b3#32, -- 353: ADD ('t0', 'a3', 'a4')
  0x00329293#32, -- 354: SLLI ('t0', 't0', 3)
  0x005502b3#32, -- 355: ADD ('t0', 'a0', 't0')
  0x0002be83#32, -- 356: LD ('t4', 't0', 0)
  0x007e8f33#32, -- 357: ADD ('t5', 't4', 't2')
  0x01df3fb3#32, -- 358: SLTU ('t6', 't5', 't4')
  0x01fe0e33#32, -- 359: ADD ('t3', 't3', 't6')
  0x010f0eb3#32, -- 360: ADD ('t4', 't5', 'a6')
  0x01eebfb3#32, -- 361: SLTU ('t6', 't4', 't5')
  0x01fe0833#32, -- 362: ADD ('a6', 't3', 't6')
  0x01d2b023#32, -- 363: SD ('t4', 't0', 0)
  0x00170713#32, -- 364: ADDI ('a4', 'a4', 1)
  0xfb174ee3#32, -- 365: BLT ('a4', 'a7', 'mul_j')
  0x00168693#32, -- 366: ADDI ('a3', 'a3', 1)
  0x00400293#32, -- 367: ADDI ('t0', 'zero', 4)
  0xf856cae3#32, -- 368: BLT ('a3', 't0', 'mul_i')
  0x00008067#32, -- 369: JALR ('zero', 'ra', 0)
  0x00000293#32, -- 370: ADDI ('t0', 'zero', 0) [udiv248_r31]
  0x00000313#32, -- 371: ADDI ('t1', 'zero', 0)
  0x10000113#32, -- 372: ADDI ('sp', 'zero', 256)
  0x03f5de13#32, -- 373: SRLI ('t3', 'a1', 63) [ud_loop]
  0x00159593#32, -- 374: SLLI ('a1', 'a1', 1)
  0x03f7de93#32, -- 375: SRLI ('t4', 'a5', 63)
  0x01d5e5b3#32, -- 376: OR ('a1', 'a1', 't4')
  0x00179793#32, -- 377: SLLI ('a5', 'a5', 1)
  0x03f75e93#32, -- 378: SRLI ('t4', 'a4', 63)
  0x01d7e7b3#32, -- 379: OR ('a5', 'a5', 't4')
  0x00171713#32, -- 380: SLLI ('a4', 'a4', 1)
  0x03f6de93#32, -- 381: SRLI ('t4', 'a3', 63)
  0x01d76733#32, -- 382: OR ('a4', 'a4', 't4')
  0x00169693#32 -- 383: SLLI ('a3', 'a3', 1)
]

def chunk_6 : List (BitVec 32) := [
  0x03f35393#32, -- 384: SRLI ('t2', 't1', 63)
  0x00131313#32, -- 385: SLLI ('t1', 't1', 1)
  0x03f2de93#32, -- 386: SRLI ('t4', 't0', 63)
  0x01d36333#32, -- 387: OR ('t1', 't1', 't4')
  0x00129293#32, -- 388: SLLI ('t0', 't0', 1)
  0x01c2e2b3#32, -- 389: OR ('t0', 't0', 't3')
  0x0032be33#32, -- 390: SLTU ('t3', 't0', 'gp')
  0x40328eb3#32, -- 391: SUB ('t4', 't0', 'gp')
  0x00433fb3#32, -- 392: SLTU ('t6', 't1', 'tp')
  0x40430f33#32, -- 393: SUB ('t5', 't1', 'tp')
  0x01cf3633#32, -- 394: SLTU ('a2', 't5', 't3')
  0x41cf0f33#32, -- 395: SUB ('t5', 't5', 't3')
  0x00cfefb3#32, -- 396: OR ('t6', 't6', 'a2')
  0x01f3e863#32, -- 397: BLTU ('t2', 't6', 'ud_next')
  0x000e8293#32, -- 398: ADDI ('t0', 't4', 0)
  0x000f0313#32, -- 399: ADDI ('t1', 't5', 0)
  0x0016e693#32, -- 400: ORI ('a3', 'a3', 1)
  0xfff10113#32, -- 401: ADDI ('sp', 'sp', -1) [ud_next]
  0xf80116e3#32, -- 402: BNE ('sp', 'zero', 'ud_loop')
  0x00008067#32, -- 403: JALR ('zero', 'ra', 0)
  0x020d0863#32, -- 404: BEQ ('s10', 'zero', 'neg256_ret') [neg256]
  0xfff6c693#32, -- 405: XORI ('a3', 'a3', -1)
  0xfff74713#32, -- 406: XORI ('a4', 'a4', -1)
  0xfff7c793#32, -- 407: XORI ('a5', 'a5', -1)
  0xfff5c593#32, -- 408: XORI ('a1', 'a1', -1)
  0x00168693#32, -- 409: ADDI ('a3', 'a3', 1)
  0x0016b293#32, -- 410: SLTIU ('t0', 'a3', 1)
  0x00570733#32, -- 411: ADD ('a4', 'a4', 't0')
  0x005732b3#32, -- 412: SLTU ('t0', 'a4', 't0')
  0x005787b3#32, -- 413: ADD ('a5', 'a5', 't0')
  0x0057b2b3#32, -- 414: SLTU ('t0', 'a5', 't0')
  0x005585b3#32, -- 415: ADD ('a1', 'a1', 't0')
  0x00008067#32, -- 416: JALR ('zero', 'ra', 0) [neg256_ret]
  0x00000f93#32, -- 417: ADDI ('t6', 'zero', 0) [i256_div_exact]
  0x0080006f#32, -- 418: JAL ('zero', 'i256_sdiv')
  0x00100f93#32, -- 419: ADDI ('t6', 'zero', 1) [i256_round_div]
  0x00008d93#32, -- 420: ADDI ('s11', 'ra', 0) [i256_sdiv]
  0x0005b683#32, -- 421: LD ('a3', 'a1', 0)
  0x0085b703#32, -- 422: LD ('a4', 'a1', 8)
  0x0105b783#32, -- 423: LD ('a5', 'a1', 16)
  0x0185b583#32, -- 424: LD ('a1', 'a1', 24)
  0x00063183#32, -- 425: LD ('gp', 'a2', 0)
  0x00863203#32, -- 426: LD ('tp', 'a2', 8)
  0x0005ad33#32, -- 427: SLT ('s10', 'a1', 'zero')
  0xfa1ff0ef#32, -- 428: JAL ('ra', 'neg256')
  0x020f8e63#32, -- 429: BEQ ('t6', 'zero', 'sdiv_call')
  0x0011d313#32, -- 430: SRLI ('t1', 'gp', 1)
  0x03f21293#32, -- 431: SLLI ('t0', 'tp', 63)
  0x00536333#32, -- 432: OR ('t1', 't1', 't0')
  0x00125393#32, -- 433: SRLI ('t2', 'tp', 1)
  0x006686b3#32, -- 434: ADD ('a3', 'a3', 't1')
  0x0066b2b3#32, -- 435: SLTU ('t0', 'a3', 't1')
  0x00770333#32, -- 436: ADD ('t1', 'a4', 't2')
  0x00e333b3#32, -- 437: SLTU ('t2', 't1', 'a4')
  0x00530733#32, -- 438: ADD ('a4', 't1', 't0')
  0x006732b3#32, -- 439: SLTU ('t0', 'a4', 't1')
  0x0072e2b3#32, -- 440: OR ('t0', 't0', 't2')
  0x005787b3#32, -- 441: ADD ('a5', 'a5', 't0')
  0x0057b2b3#32, -- 442: SLTU ('t0', 'a5', 't0')
  0x005585b3#32, -- 443: ADD ('a1', 'a1', 't0')
  0xed9ff0ef#32, -- 444: JAL ('ra', 'udiv248_r31') [sdiv_call]
  0xf5dff0ef#32, -- 445: JAL ('ra', 'neg256')
  0x00d53023#32, -- 446: SD ('a3', 'a0', 0)
  0x00e53423#32 -- 447: SD ('a4', 'a0', 8)
]

def chunk_7 : List (BitVec 32) := [
  0x00f53823#32, -- 448: SD ('a5', 'a0', 16)
  0x00b53c23#32, -- 449: SD ('a1', 'a0', 24)
  0x00068513#32, -- 450: ADDI ('a0', 'a3', 0)
  0x000d8067#32 -- 451: JALR ('zero', 's11', 0)
]

def tail_7 : List (BitVec 32) := chunk_7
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
private theorem chunk_7_len : chunk_7.length = 4 := rfl

theorem image_code_length : image.code.length = CODE_LEN := by
  change tail_0.length = CODE_LEN
  rw [show tail_0 = chunk_0 ++ tail_1 from rfl, List.length_append, chunk_0_len]
  rw [show tail_1 = chunk_1 ++ tail_2 from rfl, List.length_append, chunk_1_len]
  rw [show tail_2 = chunk_2 ++ tail_3 from rfl, List.length_append, chunk_2_len]
  rw [show tail_3 = chunk_3 ++ tail_4 from rfl, List.length_append, chunk_3_len]
  rw [show tail_4 = chunk_4 ++ tail_5 from rfl, List.length_append, chunk_4_len]
  rw [show tail_5 = chunk_5 ++ tail_6 from rfl, List.length_append, chunk_5_len]
  rw [show tail_6 = chunk_6 ++ tail_7 from rfl, List.length_append, chunk_6_len]
  rw [show tail_7 = chunk_7 from rfl, chunk_7_len]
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
theorem f_17 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 17)) : fetch image s = some (.base (.BEQ .x9 .x5 (1120#13))) := fetch_at 17 0x46548063#32 (.base (.BEQ .x9 .x5 (1120#13))) s (by decide) hpc ((code_get_0 17).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 17 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_18 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 18)) : fetch image s = some (.base (.ADDI .x19 .x0 (1#12))) := fetch_at 18 0x00100993#32 (.base (.ADDI .x19 .x0 (1#12))) s (by decide) hpc ((code_get_0 18).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 18 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_19 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 19)) : fetch image s = some (.base (.ADDI .x30 .x8 (128#12))) := fetch_at 19 0x08040f13#32 (.base (.ADDI .x30 .x8 (128#12))) s (by decide) hpc ((code_get_0 19).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 19 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_20 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 20)) : fetch image s = some (.base (.ADDI .x20 .x0 (0#12))) := fetch_at 20 0x00000a13#32 (.base (.ADDI .x20 .x0 (0#12))) s (by decide) hpc ((code_get_0 20).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 20 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_21 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 21)) : fetch image s = some (.base (.ADDI .x21 .x0 (0#12))) := fetch_at 21 0x00000a93#32 (.base (.ADDI .x21 .x0 (0#12))) s (by decide) hpc ((code_get_0 21).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 21 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_22 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 22)) : fetch image s = some (.base (.SLLI .x5 .x20 (5#6))) := fetch_at 22 0x005a1293#32 (.base (.SLLI .x5 .x20 (5#6))) s (by decide) hpc ((code_get_0 22).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 22 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_23 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 23)) : fetch image s = some (.base (.ADD .x5 .x8 .x5)) := fetch_at 23 0x005402b3#32 (.base (.ADD .x5 .x8 .x5)) s (by decide) hpc ((code_get_0 23).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 23 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_24 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 24)) : fetch image s = some (.base (.SLLI .x6 .x21 (5#6))) := fetch_at 24 0x005a9313#32 (.base (.SLLI .x6 .x21 (5#6))) s (by decide) hpc ((code_get_0 24).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 24 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_25 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 25)) : fetch image s = some (.base (.ADD .x6 .x8 .x6)) := fetch_at 25 0x00640333#32 (.base (.ADD .x6 .x8 .x6)) s (by decide) hpc ((code_get_0 25).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 25 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_26 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 26)) : fetch image s = some (.base (.ADDI .x7 .x0 (0#12))) := fetch_at 26 0x00000393#32 (.base (.ADDI .x7 .x0 (0#12))) s (by decide) hpc ((code_get_0 26).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 26 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_27 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 27)) : fetch image s = some (.base (.ADDI .x31 .x0 (4#12))) := fetch_at 27 0x00400f93#32 (.base (.ADDI .x31 .x0 (4#12))) s (by decide) hpc ((code_get_0 27).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 27 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_28 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 28)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 28 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_0 28).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 28 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_29 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 29)) : fetch image s = some (.base (.LD .x29 .x6 (0#12))) := fetch_at 29 0x00033e83#32 (.base (.LD .x29 .x6 (0#12))) s (by decide) hpc ((code_get_0 29).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 29 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_30 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 30)) : fetch image s = some (.base (.MUL .x28 .x28 .x29)) := fetch_at 30 0x03de0e33#32 (.base (.MUL .x28 .x28 .x29)) s (by decide) hpc ((code_get_0 30).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 30 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_31 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 31)) : fetch image s = some (.base (.ADD .x7 .x7 .x28)) := fetch_at 31 0x01c383b3#32 (.base (.ADD .x7 .x7 .x28)) s (by decide) hpc ((code_get_0 31).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 31 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_32 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 32)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 32 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_0 32).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 32 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_33 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 33)) : fetch image s = some (.base (.ADDI .x6 .x6 (8#12))) := fetch_at 33 0x00830313#32 (.base (.ADDI .x6 .x6 (8#12))) s (by decide) hpc ((code_get_0 33).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 33 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_34 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 34)) : fetch image s = some (.base (.ADDI .x31 .x31 (4095#12))) := fetch_at 34 0xffff8f93#32 (.base (.ADDI .x31 .x31 (4095#12))) s (by decide) hpc ((code_get_0 34).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 34 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_35 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 35)) : fetch image s = some (.base (.BNE .x31 .x0 (8164#13))) := fetch_at 35 0xfe0f92e3#32 (.base (.BNE .x31 .x0 (8164#13))) s (by decide) hpc ((code_get_0 35).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 35 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_36 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 36)) : fetch image s = some (.base (.SD .x30 .x7 (0#12))) := fetch_at 36 0x007f3023#32 (.base (.SD .x30 .x7 (0#12))) s (by decide) hpc ((code_get_0 36).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 36 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_37 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 37)) : fetch image s = some (.base (.SRAI .x28 .x7 (63#6))) := fetch_at 37 0x43f3de13#32 (.base (.SRAI .x28 .x7 (63#6))) s (by decide) hpc ((code_get_0 37).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 37 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_38 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 38)) : fetch image s = some (.base (.SD .x30 .x28 (8#12))) := fetch_at 38 0x01cf3423#32 (.base (.SD .x30 .x28 (8#12))) s (by decide) hpc ((code_get_0 38).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 38 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_39 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 39)) : fetch image s = some (.base (.SD .x30 .x28 (16#12))) := fetch_at 39 0x01cf3823#32 (.base (.SD .x30 .x28 (16#12))) s (by decide) hpc ((code_get_0 39).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 39 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_40 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 40)) : fetch image s = some (.base (.SD .x30 .x28 (24#12))) := fetch_at 40 0x01cf3c23#32 (.base (.SD .x30 .x28 (24#12))) s (by decide) hpc ((code_get_0 40).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 40 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_41 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 41)) : fetch image s = some (.base (.ADDI .x30 .x30 (32#12))) := fetch_at 41 0x020f0f13#32 (.base (.ADDI .x30 .x30 (32#12))) s (by decide) hpc ((code_get_0 41).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 41 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_42 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 42)) : fetch image s = some (.base (.ADDI .x21 .x21 (1#12))) := fetch_at 42 0x001a8a93#32 (.base (.ADDI .x21 .x21 (1#12))) s (by decide) hpc ((code_get_0 42).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 42 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_43 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 43)) : fetch image s = some (.base (.BGE .x20 .x21 (8108#13))) := fetch_at 43 0xfb5a56e3#32 (.base (.BGE .x20 .x21 (8108#13))) s (by decide) hpc ((code_get_0 43).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 43 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_44 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 44)) : fetch image s = some (.base (.ADDI .x20 .x20 (1#12))) := fetch_at 44 0x001a0a13#32 (.base (.ADDI .x20 .x20 (1#12))) s (by decide) hpc ((code_get_0 44).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 44 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_45 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 45)) : fetch image s = some (.base (.BGE .x19 .x20 (8096#13))) := fetch_at 45 0xfb49d0e3#32 (.base (.BGE .x19 .x20 (8096#13))) s (by decide) hpc ((code_get_0 45).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 45 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_46 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 46)) : fetch image s = some (.base (.ADDI .x20 .x0 (0#12))) := fetch_at 46 0x00000a13#32 (.base (.ADDI .x20 .x0 (0#12))) s (by decide) hpc ((code_get_0 46).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 46 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_47 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 47)) : fetch image s = some (.base (.ADDI .x21 .x20 (1#12))) := fetch_at 47 0x001a0a93#32 (.base (.ADDI .x21 .x20 (1#12))) s (by decide) hpc ((code_get_0 47).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 47 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_48 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 48)) : fetch image s = some (.base (.ADDI .x22 .x20 (1#12))) := fetch_at 48 0x001a0b13#32 (.base (.ADDI .x22 .x20 (1#12))) s (by decide) hpc ((code_get_0 48).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 48 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_49 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 49)) : fetch image s = some (.base (.ADDI .x10 .x20 (0#12))) := fetch_at 49 0x000a0513#32 (.base (.ADDI .x10 .x20 (0#12))) s (by decide) hpc ((code_get_0 49).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 49 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_50 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 50)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 50 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_0 50).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 50 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_51 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 51)) : fetch image s = some (.base (.JAL .x1 (1028#21))) := fetch_at 51 0x404000ef#32 (.base (.JAL .x1 (1028#21))) s (by decide) hpc ((code_get_0 51).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 51 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_52 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 52)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 52 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_0 52).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 52 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_53 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 53)) : fetch image s = some (.base (.ADDI .x10 .x21 (0#12))) := fetch_at 53 0x000a8513#32 (.base (.ADDI .x10 .x21 (0#12))) s (by decide) hpc ((code_get_0 53).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 53 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_54 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 54)) : fetch image s = some (.base (.ADDI .x11 .x22 (0#12))) := fetch_at 54 0x000b0593#32 (.base (.ADDI .x11 .x22 (0#12))) s (by decide) hpc ((code_get_0 54).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 54 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_55 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 55)) : fetch image s = some (.base (.JAL .x1 (1012#21))) := fetch_at 55 0x3f4000ef#32 (.base (.JAL .x1 (1012#21))) s (by decide) hpc ((code_get_0 55).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 55 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_56 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 56)) : fetch image s = some (.base (.ADDI .x24 .x10 (0#12))) := fetch_at 56 0x00050c13#32 (.base (.ADDI .x24 .x10 (0#12))) s (by decide) hpc ((code_get_0 56).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 56 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_57 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 57)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 57 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_0 57).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 57 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_58 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 58)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 58 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_0 58).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 58 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_59 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 59)) : fetch image s = some (.base (.ADDI .x12 .x24 (0#12))) := fetch_at 59 0x000c0613#32 (.base (.ADDI .x12 .x24 (0#12))) s (by decide) hpc ((code_get_0 59).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 59 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_60 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 60)) : fetch image s = some (.base (.JAL .x1 (1104#21))) := fetch_at 60 0x450000ef#32 (.base (.JAL .x1 (1104#21))) s (by decide) hpc ((code_get_0 60).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 60 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_61 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 61)) : fetch image s = some (.base (.ADDI .x10 .x21 (0#12))) := fetch_at 61 0x000a8513#32 (.base (.ADDI .x10 .x21 (0#12))) s (by decide) hpc ((code_get_0 61).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 61 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_62 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 62)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 62 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_0 62).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 62 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_63 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 63)) : fetch image s = some (.base (.JAL .x1 (980#21))) := fetch_at 63 0x3d4000ef#32 (.base (.JAL .x1 (980#21))) s (by decide) hpc ((code_get_0 63).trans ((getElem?_append_left_of_len chunk_0 tail_1 64 63 chunk_0_len (by decide)).trans rfl)) rfl
theorem f_64 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 64)) : fetch image s = some (.base (.ADDI .x25 .x10 (0#12))) := fetch_at 64 0x00050c93#32 (.base (.ADDI .x25 .x10 (0#12))) s (by decide) hpc ((code_get_1 0).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 0 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_65 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 65)) : fetch image s = some (.base (.ADDI .x10 .x22 (0#12))) := fetch_at 65 0x000b0513#32 (.base (.ADDI .x10 .x22 (0#12))) s (by decide) hpc ((code_get_1 1).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 1 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_66 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 66)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 66 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_1 2).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 2 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_67 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 67)) : fetch image s = some (.base (.JAL .x1 (964#21))) := fetch_at 67 0x3c4000ef#32 (.base (.JAL .x1 (964#21))) s (by decide) hpc ((code_get_1 3).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 3 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_68 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 68)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 68 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_1 4).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 4 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_69 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 69)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 69 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_1 5).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 5 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_70 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 70)) : fetch image s = some (.base (.ADDI .x11 .x25 (0#12))) := fetch_at 70 0x000c8593#32 (.base (.ADDI .x11 .x25 (0#12))) s (by decide) hpc ((code_get_1 6).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 6 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_71 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 71)) : fetch image s = some (.base (.JAL .x1 (1060#21))) := fetch_at 71 0x424000ef#32 (.base (.JAL .x1 (1060#21))) s (by decide) hpc ((code_get_1 7).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 7 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_72 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 72)) : fetch image s = some (.base (.BNE .x20 .x0 (24#13))) := fetch_at 72 0x000a1c63#32 (.base (.BNE .x20 .x0 (24#13))) s (by decide) hpc ((code_get_1 8).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 8 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_73 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 73)) : fetch image s = some (.base (.ADDI .x10 .x24 (0#12))) := fetch_at 73 0x000c0513#32 (.base (.ADDI .x10 .x24 (0#12))) s (by decide) hpc ((code_get_1 9).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 9 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_74 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 74)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 74 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_1 10).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 10 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_75 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 75)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 75 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_1 11).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 11 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_76 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 76)) : fetch image s = some (.base (.JAL .x1 (968#21))) := fetch_at 76 0x3c8000ef#32 (.base (.JAL .x1 (968#21))) s (by decide) hpc ((code_get_1 12).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 12 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_77 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 77)) : fetch image s = some (.base (.JAL .x0 (48#21))) := fetch_at 77 0x0300006f#32 (.base (.JAL .x0 (48#21))) s (by decide) hpc ((code_get_1 13).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 13 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_78 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 78)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 78 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_1 14).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 14 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_79 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 79)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 79 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_1 15).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 15 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_80 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 80)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 80 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_1 16).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 16 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_81 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 81)) : fetch image s = some (.base (.JAL .x1 (948#21))) := fetch_at 81 0x3b4000ef#32 (.base (.JAL .x1 (948#21))) s (by decide) hpc ((code_get_1 17).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 17 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_82 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 82)) : fetch image s = some (.base (.ADDI .x10 .x20 (4095#12))) := fetch_at 82 0xfffa0513#32 (.base (.ADDI .x10 .x20 (4095#12))) s (by decide) hpc ((code_get_1 18).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 18 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_83 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 83)) : fetch image s = some (.base (.ADDI .x11 .x20 (4095#12))) := fetch_at 83 0xfffa0593#32 (.base (.ADDI .x11 .x20 (4095#12))) s (by decide) hpc ((code_get_1 19).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 19 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_84 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 84)) : fetch image s = some (.base (.JAL .x1 (896#21))) := fetch_at 84 0x380000ef#32 (.base (.JAL .x1 (896#21))) s (by decide) hpc ((code_get_1 20).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 20 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_85 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 85)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 85 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_1 21).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 21 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_86 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 86)) : fetch image s = some (.base (.ADDI .x10 .x24 (0#12))) := fetch_at 86 0x000c0513#32 (.base (.ADDI .x10 .x24 (0#12))) s (by decide) hpc ((code_get_1 22).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 22 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_87 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 87)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 87 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_1 23).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 23 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_88 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 88)) : fetch image s = some (.base (.JAL .x1 (1316#21))) := fetch_at 88 0x524000ef#32 (.base (.JAL .x1 (1316#21))) s (by decide) hpc ((code_get_1 24).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 24 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_89 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 89)) : fetch image s = some (.base (.ADDI .x22 .x22 (1#12))) := fetch_at 89 0x001b0b13#32 (.base (.ADDI .x22 .x22 (1#12))) s (by decide) hpc ((code_get_1 25).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 25 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_90 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 90)) : fetch image s = some (.base (.BGE .x21 .x22 (8028#13))) := fetch_at 90 0xf56adee3#32 (.base (.BGE .x21 .x22 (8028#13))) s (by decide) hpc ((code_get_1 26).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 26 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_91 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 91)) : fetch image s = some (.base (.ADDI .x21 .x21 (1#12))) := fetch_at 91 0x001a8a93#32 (.base (.ADDI .x21 .x21 (1#12))) s (by decide) hpc ((code_get_1 27).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 27 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_92 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 92)) : fetch image s = some (.base (.BGE .x19 .x21 (8016#13))) := fetch_at 92 0xf559d8e3#32 (.base (.BGE .x19 .x21 (8016#13))) s (by decide) hpc ((code_get_1 28).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 28 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_93 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 93)) : fetch image s = some (.base (.ADDI .x20 .x20 (1#12))) := fetch_at 93 0x001a0a13#32 (.base (.ADDI .x20 .x20 (1#12))) s (by decide) hpc ((code_get_1 29).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 29 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_94 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 94)) : fetch image s = some (.base (.BLT .x20 .x19 (8004#13))) := fetch_at 94 0xf53a42e3#32 (.base (.BLT .x20 .x19 (8004#13))) s (by decide) hpc ((code_get_1 30).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 30 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_95 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 95)) : fetch image s = some (.base (.ADDI .x20 .x19 (4095#12))) := fetch_at 95 0xfff98a13#32 (.base (.ADDI .x20 .x19 (4095#12))) s (by decide) hpc ((code_get_1 31).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 31 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_96 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 96)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 96 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_1 32).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 32 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_97 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 97)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 97 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_1 33).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 33 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_98 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 98)) : fetch image s = some (.base (.JAL .x1 (840#21))) := fetch_at 98 0x348000ef#32 (.base (.JAL .x1 (840#21))) s (by decide) hpc ((code_get_1 34).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 34 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_99 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 99)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 99 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_1 35).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 35 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_100 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 100)) : fetch image s = some (.base (.ADDI .x10 .x20 (0#12))) := fetch_at 100 0x000a0513#32 (.base (.ADDI .x10 .x20 (0#12))) s (by decide) hpc ((code_get_1 36).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 36 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_101 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 101)) : fetch image s = some (.base (.ADDI .x11 .x20 (0#12))) := fetch_at 101 0x000a0593#32 (.base (.ADDI .x11 .x20 (0#12))) s (by decide) hpc ((code_get_1 37).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 37 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_102 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 102)) : fetch image s = some (.base (.JAL .x1 (824#21))) := fetch_at 102 0x338000ef#32 (.base (.JAL .x1 (824#21))) s (by decide) hpc ((code_get_1 38).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 38 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_103 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 103)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 103 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_1 39).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 39 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_104 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 104)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 104 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_1 40).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 40 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_105 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 105)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 105 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_1 41).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 41 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_106 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 106)) : fetch image s = some (.base (.JAL .x1 (1252#21))) := fetch_at 106 0x4e4000ef#32 (.base (.JAL .x1 (1252#21))) s (by decide) hpc ((code_get_1 42).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 42 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_107 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 107)) : fetch image s = some (.base (.BEQ .x10 .x0 (136#13))) := fetch_at 107 0x08050463#32 (.base (.BEQ .x10 .x0 (136#13))) s (by decide) hpc ((code_get_1 43).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 43 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_108 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 108)) : fetch image s = some (.base (.ADDI .x21 .x10 (0#12))) := fetch_at 108 0x00050a93#32 (.base (.ADDI .x21 .x10 (0#12))) s (by decide) hpc ((code_get_1 44).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 44 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_109 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 109)) : fetch image s = some (.base (.SLLI .x5 .x19 (5#6))) := fetch_at 109 0x00599293#32 (.base (.SLLI .x5 .x19 (5#6))) s (by decide) hpc ((code_get_1 45).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 45 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_110 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 110)) : fetch image s = some (.base (.ADD .x5 .x8 .x5)) := fetch_at 110 0x005402b3#32 (.base (.ADD .x5 .x8 .x5)) s (by decide) hpc ((code_get_1 46).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 46 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_111 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 111)) : fetch image s = some (.base (.SLLI .x6 .x20 (5#6))) := fetch_at 111 0x005a1313#32 (.base (.SLLI .x6 .x20 (5#6))) s (by decide) hpc ((code_get_1 47).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 47 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_112 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 112)) : fetch image s = some (.base (.ADD .x6 .x8 .x6)) := fetch_at 112 0x00640333#32 (.base (.ADD .x6 .x8 .x6)) s (by decide) hpc ((code_get_1 48).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 48 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_113 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 113)) : fetch image s = some (.base (.ADDI .x7 .x0 (4#12))) := fetch_at 113 0x00400393#32 (.base (.ADDI .x7 .x0 (4#12))) s (by decide) hpc ((code_get_1 49).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 49 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_114 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 114)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 114 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_1 50).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 50 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_115 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 115)) : fetch image s = some (.base (.LD .x29 .x6 (0#12))) := fetch_at 115 0x00033e83#32 (.base (.LD .x29 .x6 (0#12))) s (by decide) hpc ((code_get_1 51).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 51 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_116 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 116)) : fetch image s = some (.base (.MUL .x29 .x21 .x29)) := fetch_at 116 0x03da8eb3#32 (.base (.MUL .x29 .x21 .x29)) s (by decide) hpc ((code_get_1 52).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 52 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_117 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 117)) : fetch image s = some (.base (.SUB .x28 .x28 .x29)) := fetch_at 117 0x41de0e33#32 (.base (.SUB .x28 .x28 .x29)) s (by decide) hpc ((code_get_1 53).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 53 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_118 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 118)) : fetch image s = some (.base (.SD .x5 .x28 (0#12))) := fetch_at 118 0x01c2b023#32 (.base (.SD .x5 .x28 (0#12))) s (by decide) hpc ((code_get_1 54).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 54 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_119 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 119)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 119 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_1 55).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 55 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_120 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 120)) : fetch image s = some (.base (.ADDI .x6 .x6 (8#12))) := fetch_at 120 0x00830313#32 (.base (.ADDI .x6 .x6 (8#12))) s (by decide) hpc ((code_get_1 56).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 56 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_121 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 121)) : fetch image s = some (.base (.ADDI .x7 .x7 (4095#12))) := fetch_at 121 0xfff38393#32 (.base (.ADDI .x7 .x7 (4095#12))) s (by decide) hpc ((code_get_1 57).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 57 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_122 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 122)) : fetch image s = some (.base (.BNE .x7 .x0 (8160#13))) := fetch_at 122 0xfe0390e3#32 (.base (.BNE .x7 .x0 (8160#13))) s (by decide) hpc ((code_get_1 58).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 58 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_123 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 123)) : fetch image s = some (.base (.ADDI .x22 .x0 (0#12))) := fetch_at 123 0x00000b13#32 (.base (.ADDI .x22 .x0 (0#12))) s (by decide) hpc ((code_get_1 59).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 59 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_124 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 124)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 124 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_1 60).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 60 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_125 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 125)) : fetch image s = some (.base (.ADDI .x11 .x22 (0#12))) := fetch_at 125 0x000b0593#32 (.base (.ADDI .x11 .x22 (0#12))) s (by decide) hpc ((code_get_1 61).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 61 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_126 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 126)) : fetch image s = some (.base (.JAL .x1 (728#21))) := fetch_at 126 0x2d8000ef#32 (.base (.JAL .x1 (728#21))) s (by decide) hpc ((code_get_1 62).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 62 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_127 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 127)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 127 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_1 63).trans ((getElem?_append_left_of_len chunk_1 tail_2 64 63 chunk_1_len (by decide)).trans rfl)) rfl
theorem f_128 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 128)) : fetch image s = some (.base (.ADDI .x10 .x20 (0#12))) := fetch_at 128 0x000a0513#32 (.base (.ADDI .x10 .x20 (0#12))) s (by decide) hpc ((code_get_2 0).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 0 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_129 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 129)) : fetch image s = some (.base (.ADDI .x11 .x22 (0#12))) := fetch_at 129 0x000b0593#32 (.base (.ADDI .x11 .x22 (0#12))) s (by decide) hpc ((code_get_2 1).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 1 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_130 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 130)) : fetch image s = some (.base (.JAL .x1 (712#21))) := fetch_at 130 0x2c8000ef#32 (.base (.JAL .x1 (712#21))) s (by decide) hpc ((code_get_2 2).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 2 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_131 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 131)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 131 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_2 3).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 3 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_132 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 132)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 132 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_2 4).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 4 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_133 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 133)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 133 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_2 5).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 5 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_134 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 134)) : fetch image s = some (.base (.JAL .x1 (808#21))) := fetch_at 134 0x328000ef#32 (.base (.JAL .x1 (808#21))) s (by decide) hpc ((code_get_2 6).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 6 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_135 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 135)) : fetch image s = some (.base (.ADDI .x10 .x23 (0#12))) := fetch_at 135 0x000b8513#32 (.base (.ADDI .x10 .x23 (0#12))) s (by decide) hpc ((code_get_2 7).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 7 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_136 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 136)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 136 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_2 8).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 8 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_137 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 137)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 137 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_2 9).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 9 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_138 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 138)) : fetch image s = some (.base (.JAL .x1 (720#21))) := fetch_at 138 0x2d0000ef#32 (.base (.JAL .x1 (720#21))) s (by decide) hpc ((code_get_2 10).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 10 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_139 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 139)) : fetch image s = some (.base (.ADDI .x22 .x22 (1#12))) := fetch_at 139 0x001b0b13#32 (.base (.ADDI .x22 .x22 (1#12))) s (by decide) hpc ((code_get_2 11).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 11 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_140 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 140)) : fetch image s = some (.base (.BGE .x20 .x22 (8128#13))) := fetch_at 140 0xfd6a50e3#32 (.base (.BGE .x20 .x22 (8128#13))) s (by decide) hpc ((code_get_2 12).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 12 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_141 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 141)) : fetch image s = some (.base (.ADDI .x20 .x20 (4095#12))) := fetch_at 141 0xfffa0a13#32 (.base (.ADDI .x20 .x20 (4095#12))) s (by decide) hpc ((code_get_2 13).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 13 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_142 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 142)) : fetch image s = some (.base (.BGE .x20 .x0 (8008#13))) := fetch_at 142 0xf40a54e3#32 (.base (.BGE .x20 .x0 (8008#13))) s (by decide) hpc ((code_get_2 14).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 14 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_143 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 143)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 143 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_2 15).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 15 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_144 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 144)) : fetch image s = some (.base (.ADDI .x11 .x19 (0#12))) := fetch_at 144 0x00098593#32 (.base (.ADDI .x11 .x19 (0#12))) s (by decide) hpc ((code_get_2 16).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 16 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_145 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 145)) : fetch image s = some (.base (.JAL .x1 (652#21))) := fetch_at 145 0x28c000ef#32 (.base (.JAL .x1 (652#21))) s (by decide) hpc ((code_get_2 17).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 17 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_146 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 146)) : fetch image s = some (.base (.ADDI .x23 .x10 (0#12))) := fetch_at 146 0x00050b93#32 (.base (.ADDI .x23 .x10 (0#12))) s (by decide) hpc ((code_get_2 18).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 18 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_147 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 147)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 147 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_2 19).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 19 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_148 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 148)) : fetch image s = some (.base (.BNE .x19 .x5 (40#13))) := fetch_at 148 0x02599463#32 (.base (.BNE .x19 .x5 (40#13))) s (by decide) hpc ((code_get_2 20).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 20 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_149 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 149)) : fetch image s = some (.base (.ADDI .x5 .x8 (448#12))) := fetch_at 149 0x1c040293#32 (.base (.ADDI .x5 .x8 (448#12))) s (by decide) hpc ((code_get_2 21).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 21 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_150 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 150)) : fetch image s = some (.base (.ADDI .x6 .x0 (4#12))) := fetch_at 150 0x00400313#32 (.base (.ADDI .x6 .x0 (4#12))) s (by decide) hpc ((code_get_2 22).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 22 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_151 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 151)) : fetch image s = some (.base (.LD .x7 .x23 (0#12))) := fetch_at 151 0x000bb383#32 (.base (.LD .x7 .x23 (0#12))) s (by decide) hpc ((code_get_2 23).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 23 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_152 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 152)) : fetch image s = some (.base (.SD .x5 .x7 (0#12))) := fetch_at 152 0x0072b023#32 (.base (.SD .x5 .x7 (0#12))) s (by decide) hpc ((code_get_2 24).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 24 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_153 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 153)) : fetch image s = some (.base (.ADDI .x23 .x23 (8#12))) := fetch_at 153 0x008b8b93#32 (.base (.ADDI .x23 .x23 (8#12))) s (by decide) hpc ((code_get_2 25).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 25 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_154 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 154)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 154 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_2 26).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 26 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_155 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 155)) : fetch image s = some (.base (.ADDI .x6 .x6 (4095#12))) := fetch_at 155 0xfff30313#32 (.base (.ADDI .x6 .x6 (4095#12))) s (by decide) hpc ((code_get_2 27).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 27 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_156 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 156)) : fetch image s = some (.base (.BNE .x6 .x0 (8172#13))) := fetch_at 156 0xfe0316e3#32 (.base (.BNE .x6 .x0 (8172#13))) s (by decide) hpc ((code_get_2 28).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 28 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_157 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 157)) : fetch image s = some (.base (.JAL .x0 (32#21))) := fetch_at 157 0x0200006f#32 (.base (.JAL .x0 (32#21))) s (by decide) hpc ((code_get_2 29).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 29 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_158 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 158)) : fetch image s = some (.base (.ADDI .x10 .x19 (4094#12))) := fetch_at 158 0xffe98513#32 (.base (.ADDI .x10 .x19 (4094#12))) s (by decide) hpc ((code_get_2 30).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 30 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_159 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 159)) : fetch image s = some (.base (.ADDI .x11 .x19 (4094#12))) := fetch_at 159 0xffe98593#32 (.base (.ADDI .x11 .x19 (4094#12))) s (by decide) hpc ((code_get_2 31).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 31 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_160 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 160)) : fetch image s = some (.base (.JAL .x1 (592#21))) := fetch_at 160 0x250000ef#32 (.base (.JAL .x1 (592#21))) s (by decide) hpc ((code_get_2 32).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 32 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_161 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 161)) : fetch image s = some (.base (.ADDI .x12 .x10 (0#12))) := fetch_at 161 0x00050613#32 (.base (.ADDI .x12 .x10 (0#12))) s (by decide) hpc ((code_get_2 33).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 33 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_162 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 162)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 162 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_2 34).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 34 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_163 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 163)) : fetch image s = some (.base (.ADDI .x11 .x23 (0#12))) := fetch_at 163 0x000b8593#32 (.base (.ADDI .x11 .x23 (0#12))) s (by decide) hpc ((code_get_2 35).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 35 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_164 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 164)) : fetch image s = some (.base (.JAL .x1 (688#21))) := fetch_at 164 0x2b0000ef#32 (.base (.JAL .x1 (688#21))) s (by decide) hpc ((code_get_2 36).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 36 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_165 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 165)) : fetch image s = some (.base (.ADDI .x10 .x19 (0#12))) := fetch_at 165 0x00098513#32 (.base (.ADDI .x10 .x19 (0#12))) s (by decide) hpc ((code_get_2 37).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 37 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_166 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 166)) : fetch image s = some (.base (.ADDI .x11 .x19 (4095#12))) := fetch_at 166 0xfff98593#32 (.base (.ADDI .x11 .x19 (4095#12))) s (by decide) hpc ((code_get_2 38).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 38 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_167 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 167)) : fetch image s = some (.base (.JAL .x1 (564#21))) := fetch_at 167 0x234000ef#32 (.base (.JAL .x1 (564#21))) s (by decide) hpc ((code_get_2 39).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 39 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_168 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 168)) : fetch image s = some (.base (.ADDI .x11 .x10 (0#12))) := fetch_at 168 0x00050593#32 (.base (.ADDI .x11 .x10 (0#12))) s (by decide) hpc ((code_get_2 40).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 40 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_169 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 169)) : fetch image s = some (.base (.ADDI .x12 .x11 (0#12))) := fetch_at 169 0x00058613#32 (.base (.ADDI .x12 .x11 (0#12))) s (by decide) hpc ((code_get_2 41).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 41 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_170 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 170)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 170 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_2 42).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 42 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_171 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 171)) : fetch image s = some (.base (.JAL .x1 (660#21))) := fetch_at 171 0x294000ef#32 (.base (.JAL .x1 (660#21))) s (by decide) hpc ((code_get_2 43).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 43 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_172 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 172)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 172 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_2 44).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 44 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_173 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 173)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 173 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_2 45).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 45 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_174 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 174)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 174 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_2 46).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 46 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_175 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 175)) : fetch image s = some (.base (.JAL .x1 (564#21))) := fetch_at 175 0x234000ef#32 (.base (.JAL .x1 (564#21))) s (by decide) hpc ((code_get_2 47).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 47 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_176 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 176)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 176 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_2 48).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 48 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_177 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 177)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 177 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_2 49).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 49 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_178 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 178)) : fetch image s = some (.base (.ADDI .x12 .x8 (448#12))) := fetch_at 178 0x1c040613#32 (.base (.ADDI .x12 .x8 (448#12))) s (by decide) hpc ((code_get_2 50).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 50 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_179 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 179)) : fetch image s = some (.base (.JAL .x1 (548#21))) := fetch_at 179 0x224000ef#32 (.base (.JAL .x1 (548#21))) s (by decide) hpc ((code_get_2 51).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 51 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_180 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 180)) : fetch image s = some (.base (.ADDI .x10 .x19 (4095#12))) := fetch_at 180 0xfff98513#32 (.base (.ADDI .x10 .x19 (4095#12))) s (by decide) hpc ((code_get_2 52).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 52 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_181 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 181)) : fetch image s = some (.base (.ADDI .x11 .x19 (4095#12))) := fetch_at 181 0xfff98593#32 (.base (.ADDI .x11 .x19 (4095#12))) s (by decide) hpc ((code_get_2 53).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 53 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_182 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 182)) : fetch image s = some (.base (.JAL .x1 (504#21))) := fetch_at 182 0x1f8000ef#32 (.base (.JAL .x1 (504#21))) s (by decide) hpc ((code_get_2 54).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 54 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_183 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 183)) : fetch image s = some (.base (.ADDI .x11 .x10 (0#12))) := fetch_at 183 0x00050593#32 (.base (.ADDI .x11 .x10 (0#12))) s (by decide) hpc ((code_get_2 55).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 55 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_184 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 184)) : fetch image s = some (.base (.ADDI .x12 .x11 (0#12))) := fetch_at 184 0x00058613#32 (.base (.ADDI .x12 .x11 (0#12))) s (by decide) hpc ((code_get_2 56).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 56 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_185 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 185)) : fetch image s = some (.base (.ADDI .x10 .x8 (480#12))) := fetch_at 185 0x1e040513#32 (.base (.ADDI .x10 .x8 (480#12))) s (by decide) hpc ((code_get_2 57).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 57 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_186 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 186)) : fetch image s = some (.base (.JAL .x1 (600#21))) := fetch_at 186 0x258000ef#32 (.base (.JAL .x1 (600#21))) s (by decide) hpc ((code_get_2 58).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 58 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_187 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 187)) : fetch image s = some (.base (.ADDI .x10 .x8 (448#12))) := fetch_at 187 0x1c040513#32 (.base (.ADDI .x10 .x8 (448#12))) s (by decide) hpc ((code_get_2 59).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 59 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_188 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 188)) : fetch image s = some (.base (.ADDI .x11 .x8 (448#12))) := fetch_at 188 0x1c040593#32 (.base (.ADDI .x11 .x8 (448#12))) s (by decide) hpc ((code_get_2 60).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 60 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_189 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 189)) : fetch image s = some (.base (.ADDI .x12 .x8 (480#12))) := fetch_at 189 0x1e040613#32 (.base (.ADDI .x12 .x8 (480#12))) s (by decide) hpc ((code_get_2 61).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 61 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_190 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 190)) : fetch image s = some (.base (.JAL .x1 (512#21))) := fetch_at 190 0x200000ef#32 (.base (.JAL .x1 (512#21))) s (by decide) hpc ((code_get_2 62).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 62 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_191 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 191)) : fetch image s = some (.base (.LD .x5 .x8 (472#12))) := fetch_at 191 0x1d843283#32 (.base (.LD .x5 .x8 (472#12))) s (by decide) hpc ((code_get_2 63).trans ((getElem?_append_left_of_len chunk_2 tail_3 64 63 chunk_2_len (by decide)).trans rfl)) rfl
theorem f_192 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 192)) : fetch image s = some (.base (.BGE .x5 .x0 (76#13))) := fetch_at 192 0x0402d663#32 (.base (.BGE .x5 .x0 (76#13))) s (by decide) hpc ((code_get_3 0).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 0 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_193 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 193)) : fetch image s = some (.base (.ADDI .x5 .x19 (4095#12))) := fetch_at 193 0xfff98293#32 (.base (.ADDI .x5 .x19 (4095#12))) s (by decide) hpc ((code_get_3 1).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 1 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_194 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 194)) : fetch image s = some (.base (.SLLI .x5 .x5 (5#6))) := fetch_at 194 0x00529293#32 (.base (.SLLI .x5 .x5 (5#6))) s (by decide) hpc ((code_get_3 2).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 2 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_195 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 195)) : fetch image s = some (.base (.ADD .x5 .x8 .x5)) := fetch_at 195 0x005402b3#32 (.base (.ADD .x5 .x8 .x5)) s (by decide) hpc ((code_get_3 3).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 3 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_196 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 196)) : fetch image s = some (.base (.SLLI .x6 .x19 (5#6))) := fetch_at 196 0x00599313#32 (.base (.SLLI .x6 .x19 (5#6))) s (by decide) hpc ((code_get_3 4).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 4 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_197 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 197)) : fetch image s = some (.base (.ADD .x6 .x8 .x6)) := fetch_at 197 0x00640333#32 (.base (.ADD .x6 .x8 .x6)) s (by decide) hpc ((code_get_3 5).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 5 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_198 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 198)) : fetch image s = some (.base (.ADDI .x7 .x0 (4#12))) := fetch_at 198 0x00400393#32 (.base (.ADDI .x7 .x0 (4#12))) s (by decide) hpc ((code_get_3 6).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 6 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_199 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 199)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 199 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_3 7).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 7 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_200 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 200)) : fetch image s = some (.base (.LD .x29 .x6 (0#12))) := fetch_at 200 0x00033e83#32 (.base (.LD .x29 .x6 (0#12))) s (by decide) hpc ((code_get_3 8).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 8 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_201 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 201)) : fetch image s = some (.base (.SD .x5 .x29 (0#12))) := fetch_at 201 0x01d2b023#32 (.base (.SD .x5 .x29 (0#12))) s (by decide) hpc ((code_get_3 9).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 9 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_202 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 202)) : fetch image s = some (.base (.SD .x6 .x28 (0#12))) := fetch_at 202 0x01c33023#32 (.base (.SD .x6 .x28 (0#12))) s (by decide) hpc ((code_get_3 10).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 10 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_203 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 203)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 203 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_3 11).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 11 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_204 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 204)) : fetch image s = some (.base (.ADDI .x6 .x6 (8#12))) := fetch_at 204 0x00830313#32 (.base (.ADDI .x6 .x6 (8#12))) s (by decide) hpc ((code_get_3 12).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 12 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_205 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 205)) : fetch image s = some (.base (.ADDI .x7 .x7 (4095#12))) := fetch_at 205 0xfff38393#32 (.base (.ADDI .x7 .x7 (4095#12))) s (by decide) hpc ((code_get_3 13).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 13 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_206 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 206)) : fetch image s = some (.base (.BNE .x7 .x0 (8164#13))) := fetch_at 206 0xfe0392e3#32 (.base (.BNE .x7 .x0 (8164#13))) s (by decide) hpc ((code_get_3 14).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 14 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_207 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 207)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 207 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_3 15).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 15 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_208 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 208)) : fetch image s = some (.base (.BEQ .x19 .x5 (7436#13))) := fetch_at 208 0xd05986e3#32 (.base (.BEQ .x19 .x5 (7436#13))) s (by decide) hpc ((code_get_3 16).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 16 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_209 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 209)) : fetch image s = some (.base (.ADDI .x19 .x19 (4095#12))) := fetch_at 209 0xfff98993#32 (.base (.ADDI .x19 .x19 (4095#12))) s (by decide) hpc ((code_get_3 17).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 17 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_210 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 210)) : fetch image s = some (.base (.JAL .x0 (2096388#21))) := fetch_at 210 0xd05ff06f#32 (.base (.JAL .x0 (2096388#21))) s (by decide) hpc ((code_get_3 18).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 18 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_211 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 211)) : fetch image s = some (.base (.ADDI .x19 .x19 (1#12))) := fetch_at 211 0x00198993#32 (.base (.ADDI .x19 .x19 (1#12))) s (by decide) hpc ((code_get_3 19).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 19 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_212 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 212)) : fetch image s = some (.base (.BLT .x19 .x9 (7420#13))) := fetch_at 212 0xce99cee3#32 (.base (.BLT .x19 .x9 (7420#13))) s (by decide) hpc ((code_get_3 20).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 20 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_213 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 213)) : fetch image s = some (.base (.ADDI .x5 .x8 (0#12))) := fetch_at 213 0x00040293#32 (.base (.ADDI .x5 .x8 (0#12))) s (by decide) hpc ((code_get_3 21).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 21 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_214 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 214)) : fetch image s = some (.base (.ADDI .x6 .x8 (128#12))) := fetch_at 214 0x08040313#32 (.base (.ADDI .x6 .x8 (128#12))) s (by decide) hpc ((code_get_3 22).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 22 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_215 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 215)) : fetch image s = some (.base (.ADDI .x23 .x0 (0#12))) := fetch_at 215 0x00000b93#32 (.base (.ADDI .x23 .x0 (0#12))) s (by decide) hpc ((code_get_3 23).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 23 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_216 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 216)) : fetch image s = some (.base (.ADDI .x7 .x0 (4#12))) := fetch_at 216 0x00400393#32 (.base (.ADDI .x7 .x0 (4#12))) s (by decide) hpc ((code_get_3 24).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 24 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_217 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 217)) : fetch image s = some (.base (.LD .x28 .x5 (0#12))) := fetch_at 217 0x0002be03#32 (.base (.LD .x28 .x5 (0#12))) s (by decide) hpc ((code_get_3 25).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 25 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_218 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 218)) : fetch image s = some (.base (.SD .x6 .x28 (0#12))) := fetch_at 218 0x01c33023#32 (.base (.SD .x6 .x28 (0#12))) s (by decide) hpc ((code_get_3 26).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 26 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_219 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 219)) : fetch image s = some (.base (.MUL .x28 .x28 .x28)) := fetch_at 219 0x03ce0e33#32 (.base (.MUL .x28 .x28 .x28)) s (by decide) hpc ((code_get_3 27).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 27 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_220 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 220)) : fetch image s = some (.base (.ADD .x23 .x23 .x28)) := fetch_at 220 0x01cb8bb3#32 (.base (.ADD .x23 .x23 .x28)) s (by decide) hpc ((code_get_3 28).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 28 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_221 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 221)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 221 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_3 29).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 29 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_222 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 222)) : fetch image s = some (.base (.ADDI .x6 .x6 (8#12))) := fetch_at 222 0x00830313#32 (.base (.ADDI .x6 .x6 (8#12))) s (by decide) hpc ((code_get_3 30).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 30 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_223 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 223)) : fetch image s = some (.base (.ADDI .x7 .x7 (4095#12))) := fetch_at 223 0xfff38393#32 (.base (.ADDI .x7 .x7 (4095#12))) s (by decide) hpc ((code_get_3 31).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 31 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_224 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 224)) : fetch image s = some (.base (.BNE .x7 .x0 (8164#13))) := fetch_at 224 0xfe0392e3#32 (.base (.BNE .x7 .x0 (8164#13))) s (by decide) hpc ((code_get_3 32).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 32 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_225 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 225)) : fetch image s = some (.base (.ADDI .x24 .x23 (0#12))) := fetch_at 225 0x000b8c13#32 (.base (.ADDI .x24 .x23 (0#12))) s (by decide) hpc ((code_get_3 33).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 33 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_226 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 226)) : fetch image s = some (.base (.ADDI .x25 .x0 (0#12))) := fetch_at 226 0x00000c93#32 (.base (.ADDI .x25 .x0 (0#12))) s (by decide) hpc ((code_get_3 34).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 34 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_227 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 227)) : fetch image s = some (.base (.ADDI .x5 .x0 (4#12))) := fetch_at 227 0x00400293#32 (.base (.ADDI .x5 .x0 (4#12))) s (by decide) hpc ((code_get_3 35).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 35 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_228 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 228)) : fetch image s = some (.base (.BNE .x9 .x5 (8#13))) := fetch_at 228 0x00549463#32 (.base (.BNE .x9 .x5 (8#13))) s (by decide) hpc ((code_get_3 36).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 36 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_229 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 229)) : fetch image s = some (.base (.ADDI .x25 .x0 (7#12))) := fetch_at 229 0x00700c93#32 (.base (.ADDI .x25 .x0 (7#12))) s (by decide) hpc ((code_get_3 37).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 37 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_230 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 230)) : fetch image s = some (.base (.ADDI .x26 .x0 (0#12))) := fetch_at 230 0x00000d13#32 (.base (.ADDI .x26 .x0 (0#12))) s (by decide) hpc ((code_get_3 38).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 38 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_231 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 231)) : fetch image s = some (.base (.ADDI .x5 .x0 (3#12))) := fetch_at 231 0x00300293#32 (.base (.ADDI .x5 .x0 (3#12))) s (by decide) hpc ((code_get_3 39).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 39 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_232 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 232)) : fetch image s = some (.base (.BLT .x9 .x5 (8#13))) := fetch_at 232 0x0054c463#32 (.base (.BLT .x9 .x5 (8#13))) s (by decide) hpc ((code_get_3 40).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 40 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_233 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 233)) : fetch image s = some (.base (.ADDI .x26 .x0 (5#12))) := fetch_at 233 0x00500d13#32 (.base (.ADDI .x26 .x0 (5#12))) s (by decide) hpc ((code_get_3 41).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 41 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_234 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 234)) : fetch image s = some (.base (.ADDI .x20 .x0 (0#12))) := fetch_at 234 0x00000a13#32 (.base (.ADDI .x20 .x0 (0#12))) s (by decide) hpc ((code_get_3 42).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 42 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_235 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 235)) : fetch image s = some (.base (.SUB .x21 .x0 .x26)) := fetch_at 235 0x41a00ab3#32 (.base (.SUB .x21 .x0 .x26)) s (by decide) hpc ((code_get_3 43).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 43 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_236 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 236)) : fetch image s = some (.base (.ADDI .x22 .x0 (4089#12))) := fetch_at 236 0xff900b13#32 (.base (.ADDI .x22 .x0 (4089#12))) s (by decide) hpc ((code_get_3 44).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 44 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_237 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 237)) : fetch image s = some (.base (.OR .x5 .x20 .x21)) := fetch_at 237 0x015a62b3#32 (.base (.OR .x5 .x20 .x21)) s (by decide) hpc ((code_get_3 45).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 45 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_238 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 238)) : fetch image s = some (.base (.OR .x5 .x5 .x22)) := fetch_at 238 0x0162e2b3#32 (.base (.OR .x5 .x5 .x22)) s (by decide) hpc ((code_get_3 46).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 46 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_239 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 239)) : fetch image s = some (.base (.BEQ .x5 .x0 (196#13))) := fetch_at 239 0x0c028263#32 (.base (.BEQ .x5 .x0 (196#13))) s (by decide) hpc ((code_get_3 47).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 47 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_240 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 240)) : fetch image s = some (.base (.ADDI .x31 .x0 (0#12))) := fetch_at 240 0x00000f93#32 (.base (.ADDI .x31 .x0 (0#12))) s (by decide) hpc ((code_get_3 48).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 48 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_241 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 241)) : fetch image s = some (.base (.ADDI .x29 .x8 (0#12))) := fetch_at 241 0x00040e93#32 (.base (.ADDI .x29 .x8 (0#12))) s (by decide) hpc ((code_get_3 49).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 49 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_242 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 242)) : fetch image s = some (.base (.ADDI .x30 .x0 (4#12))) := fetch_at 242 0x00400f13#32 (.base (.ADDI .x30 .x0 (4#12))) s (by decide) hpc ((code_get_3 50).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 50 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_243 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 243)) : fetch image s = some (.base (.LD .x5 .x29 (32#12))) := fetch_at 243 0x020eb283#32 (.base (.LD .x5 .x29 (32#12))) s (by decide) hpc ((code_get_3 51).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 51 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_244 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 244)) : fetch image s = some (.base (.MUL .x6 .x22 .x5)) := fetch_at 244 0x025b0333#32 (.base (.MUL .x6 .x22 .x5)) s (by decide) hpc ((code_get_3 52).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 52 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_245 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 245)) : fetch image s = some (.base (.LD .x5 .x29 (64#12))) := fetch_at 245 0x040eb283#32 (.base (.LD .x5 .x29 (64#12))) s (by decide) hpc ((code_get_3 53).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 53 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_246 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 246)) : fetch image s = some (.base (.MUL .x7 .x21 .x5)) := fetch_at 246 0x025a83b3#32 (.base (.MUL .x7 .x21 .x5)) s (by decide) hpc ((code_get_3 54).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 54 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_247 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 247)) : fetch image s = some (.base (.ADD .x6 .x6 .x7)) := fetch_at 247 0x00730333#32 (.base (.ADD .x6 .x6 .x7)) s (by decide) hpc ((code_get_3 55).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 55 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_248 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 248)) : fetch image s = some (.base (.LD .x5 .x29 (96#12))) := fetch_at 248 0x060eb283#32 (.base (.LD .x5 .x29 (96#12))) s (by decide) hpc ((code_get_3 56).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 56 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_249 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 249)) : fetch image s = some (.base (.MUL .x7 .x20 .x5)) := fetch_at 249 0x025a03b3#32 (.base (.MUL .x7 .x20 .x5)) s (by decide) hpc ((code_get_3 57).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 57 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_250 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 250)) : fetch image s = some (.base (.ADD .x6 .x6 .x7)) := fetch_at 250 0x00730333#32 (.base (.ADD .x6 .x6 .x7)) s (by decide) hpc ((code_get_3 58).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 58 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_251 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 251)) : fetch image s = some (.base (.SD .x29 .x6 (160#12))) := fetch_at 251 0x0a6eb023#32 (.base (.SD .x29 .x6 (160#12))) s (by decide) hpc ((code_get_3 59).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 59 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_252 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 252)) : fetch image s = some (.base (.LD .x5 .x29 (0#12))) := fetch_at 252 0x000eb283#32 (.base (.LD .x5 .x29 (0#12))) s (by decide) hpc ((code_get_3 60).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 60 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_253 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 253)) : fetch image s = some (.base (.MUL .x7 .x6 .x5)) := fetch_at 253 0x025303b3#32 (.base (.MUL .x7 .x6 .x5)) s (by decide) hpc ((code_get_3 61).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 61 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_254 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 254)) : fetch image s = some (.base (.ADD .x31 .x31 .x7)) := fetch_at 254 0x007f8fb3#32 (.base (.ADD .x31 .x31 .x7)) s (by decide) hpc ((code_get_3 62).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 62 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_255 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 255)) : fetch image s = some (.base (.ADDI .x29 .x29 (8#12))) := fetch_at 255 0x008e8e93#32 (.base (.ADDI .x29 .x29 (8#12))) s (by decide) hpc ((code_get_3 63).trans ((getElem?_append_left_of_len chunk_3 tail_4 64 63 chunk_3_len (by decide)).trans rfl)) rfl
theorem f_256 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 256)) : fetch image s = some (.base (.ADDI .x30 .x30 (4095#12))) := fetch_at 256 0xffff0f13#32 (.base (.ADDI .x30 .x30 (4095#12))) s (by decide) hpc ((code_get_4 0).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 0 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_257 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 257)) : fetch image s = some (.base (.BNE .x30 .x0 (8136#13))) := fetch_at 257 0xfc0f14e3#32 (.base (.BNE .x30 .x0 (8136#13))) s (by decide) hpc ((code_get_4 1).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 1 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_258 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 258)) : fetch image s = some (.base (.SUB .x31 .x0 .x31)) := fetch_at 258 0x41f00fb3#32 (.base (.SUB .x31 .x0 .x31)) s (by decide) hpc ((code_get_4 2).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 2 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_259 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 259)) : fetch image s = some (.base (.SLLI .x30 .x31 (1#6))) := fetch_at 259 0x001f9f13#32 (.base (.SLLI .x30 .x31 (1#6))) s (by decide) hpc ((code_get_4 3).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 3 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_260 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 260)) : fetch image s = some (.base (.SLLI .x29 .x24 (1#6))) := fetch_at 260 0x001c1e93#32 (.base (.SLLI .x29 .x24 (1#6))) s (by decide) hpc ((code_get_4 4).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 4 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_261 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 261)) : fetch image s = some (.base (.BLT .x31 .x0 (12#13))) := fetch_at 261 0x000fc663#32 (.base (.BLT .x31 .x0 (12#13))) s (by decide) hpc ((code_get_4 5).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 5 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_262 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 262)) : fetch image s = some (.base (.ADD .x30 .x30 .x24)) := fetch_at 262 0x018f0f33#32 (.base (.ADD .x30 .x30 .x24)) s (by decide) hpc ((code_get_4 6).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 6 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_263 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 263)) : fetch image s = some (.base (.JAL .x0 (8#21))) := fetch_at 263 0x0080006f#32 (.base (.JAL .x0 (8#21))) s (by decide) hpc ((code_get_4 7).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 7 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_264 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 264)) : fetch image s = some (.base (.SUB .x30 .x30 .x24)) := fetch_at 264 0x418f0f33#32 (.base (.SUB .x30 .x30 .x24)) s (by decide) hpc ((code_get_4 8).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 8 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_265 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 265)) : fetch image s = some (.base (.DIV .x30 .x30 .x29)) := fetch_at 265 0x03df4f33#32 (.base (.DIV .x30 .x30 .x29)) s (by decide) hpc ((code_get_4 9).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 9 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_266 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 266)) : fetch image s = some (.base (.ADDI .x31 .x0 (0#12))) := fetch_at 266 0x00000f93#32 (.base (.ADDI .x31 .x0 (0#12))) s (by decide) hpc ((code_get_4 10).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 10 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_267 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 267)) : fetch image s = some (.base (.ADDI .x29 .x8 (0#12))) := fetch_at 267 0x00040e93#32 (.base (.ADDI .x29 .x8 (0#12))) s (by decide) hpc ((code_get_4 11).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 11 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_268 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 268)) : fetch image s = some (.base (.ADDI .x28 .x0 (4#12))) := fetch_at 268 0x00400e13#32 (.base (.ADDI .x28 .x0 (4#12))) s (by decide) hpc ((code_get_4 12).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 12 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_269 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 269)) : fetch image s = some (.base (.LD .x5 .x29 (160#12))) := fetch_at 269 0x0a0eb283#32 (.base (.LD .x5 .x29 (160#12))) s (by decide) hpc ((code_get_4 13).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 13 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_270 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 270)) : fetch image s = some (.base (.LD .x6 .x29 (0#12))) := fetch_at 270 0x000eb303#32 (.base (.LD .x6 .x29 (0#12))) s (by decide) hpc ((code_get_4 14).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 14 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_271 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 271)) : fetch image s = some (.base (.MUL .x6 .x30 .x6)) := fetch_at 271 0x026f0333#32 (.base (.MUL .x6 .x30 .x6)) s (by decide) hpc ((code_get_4 15).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 15 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_272 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 272)) : fetch image s = some (.base (.ADD .x5 .x5 .x6)) := fetch_at 272 0x006282b3#32 (.base (.ADD .x5 .x5 .x6)) s (by decide) hpc ((code_get_4 16).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 16 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_273 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 273)) : fetch image s = some (.base (.SD .x29 .x5 (160#12))) := fetch_at 273 0x0a5eb023#32 (.base (.SD .x29 .x5 (160#12))) s (by decide) hpc ((code_get_4 17).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 17 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_274 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 274)) : fetch image s = some (.base (.MUL .x6 .x5 .x5)) := fetch_at 274 0x02528333#32 (.base (.MUL .x6 .x5 .x5)) s (by decide) hpc ((code_get_4 18).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 18 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_275 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 275)) : fetch image s = some (.base (.ADD .x31 .x31 .x6)) := fetch_at 275 0x006f8fb3#32 (.base (.ADD .x31 .x31 .x6)) s (by decide) hpc ((code_get_4 19).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 19 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_276 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 276)) : fetch image s = some (.base (.ADDI .x29 .x29 (8#12))) := fetch_at 276 0x008e8e93#32 (.base (.ADDI .x29 .x29 (8#12))) s (by decide) hpc ((code_get_4 20).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 20 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_277 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 277)) : fetch image s = some (.base (.ADDI .x28 .x28 (4095#12))) := fetch_at 277 0xfffe0e13#32 (.base (.ADDI .x28 .x28 (4095#12))) s (by decide) hpc ((code_get_4 21).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 21 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_278 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 278)) : fetch image s = some (.base (.BNE .x28 .x0 (8156#13))) := fetch_at 278 0xfc0e1ee3#32 (.base (.BNE .x28 .x0 (8156#13))) s (by decide) hpc ((code_get_4 22).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 22 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_279 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 279)) : fetch image s = some (.base (.BGE .x31 .x23 (36#13))) := fetch_at 279 0x037fd263#32 (.base (.BGE .x31 .x23 (36#13))) s (by decide) hpc ((code_get_4 23).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 23 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_280 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 280)) : fetch image s = some (.base (.ADDI .x23 .x31 (0#12))) := fetch_at 280 0x000f8b93#32 (.base (.ADDI .x23 .x31 (0#12))) s (by decide) hpc ((code_get_4 24).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 24 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_281 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 281)) : fetch image s = some (.base (.ADDI .x29 .x8 (0#12))) := fetch_at 281 0x00040e93#32 (.base (.ADDI .x29 .x8 (0#12))) s (by decide) hpc ((code_get_4 25).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 25 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_282 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 282)) : fetch image s = some (.base (.ADDI .x28 .x0 (4#12))) := fetch_at 282 0x00400e13#32 (.base (.ADDI .x28 .x0 (4#12))) s (by decide) hpc ((code_get_4 26).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 26 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_283 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 283)) : fetch image s = some (.base (.LD .x5 .x29 (160#12))) := fetch_at 283 0x0a0eb283#32 (.base (.LD .x5 .x29 (160#12))) s (by decide) hpc ((code_get_4 27).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 27 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_284 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 284)) : fetch image s = some (.base (.SD .x29 .x5 (128#12))) := fetch_at 284 0x085eb023#32 (.base (.SD .x29 .x5 (128#12))) s (by decide) hpc ((code_get_4 28).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 28 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_285 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 285)) : fetch image s = some (.base (.ADDI .x29 .x29 (8#12))) := fetch_at 285 0x008e8e93#32 (.base (.ADDI .x29 .x29 (8#12))) s (by decide) hpc ((code_get_4 29).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 29 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_286 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 286)) : fetch image s = some (.base (.ADDI .x28 .x28 (4095#12))) := fetch_at 286 0xfffe0e13#32 (.base (.ADDI .x28 .x28 (4095#12))) s (by decide) hpc ((code_get_4 30).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 30 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_287 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 287)) : fetch image s = some (.base (.BNE .x28 .x0 (8176#13))) := fetch_at 287 0xfe0e18e3#32 (.base (.BNE .x28 .x0 (8176#13))) s (by decide) hpc ((code_get_4 31).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 31 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_288 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 288)) : fetch image s = some (.base (.ADDI .x22 .x22 (1#12))) := fetch_at 288 0x001b0b13#32 (.base (.ADDI .x22 .x22 (1#12))) s (by decide) hpc ((code_get_4 32).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 32 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_289 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 289)) : fetch image s = some (.base (.ADDI .x5 .x0 (7#12))) := fetch_at 289 0x00700293#32 (.base (.ADDI .x5 .x0 (7#12))) s (by decide) hpc ((code_get_4 33).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 33 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_290 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 290)) : fetch image s = some (.base (.BGE .x5 .x22 (7980#13))) := fetch_at 290 0xf362d6e3#32 (.base (.BGE .x5 .x22 (7980#13))) s (by decide) hpc ((code_get_4 34).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 34 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_291 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 291)) : fetch image s = some (.base (.ADDI .x21 .x21 (1#12))) := fetch_at 291 0x001a8a93#32 (.base (.ADDI .x21 .x21 (1#12))) s (by decide) hpc ((code_get_4 35).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 35 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_292 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 292)) : fetch image s = some (.base (.BGE .x26 .x21 (7968#13))) := fetch_at 292 0xf35d50e3#32 (.base (.BGE .x26 .x21 (7968#13))) s (by decide) hpc ((code_get_4 36).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 36 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_293 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 293)) : fetch image s = some (.base (.ADDI .x20 .x20 (1#12))) := fetch_at 293 0x001a0a13#32 (.base (.ADDI .x20 .x20 (1#12))) s (by decide) hpc ((code_get_4 37).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 37 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_294 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 294)) : fetch image s = some (.base (.BGE .x25 .x20 (7956#13))) := fetch_at 294 0xf14cdae3#32 (.base (.BGE .x25 .x20 (7956#13))) s (by decide) hpc ((code_get_4 38).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 38 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_295 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 295)) : fetch image s = some (.base (.ADDI .x5 .x8 (128#12))) := fetch_at 295 0x08040293#32 (.base (.ADDI .x5 .x8 (128#12))) s (by decide) hpc ((code_get_4 39).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 39 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_296 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 296)) : fetch image s = some (.base (.JAL .x0 (8#21))) := fetch_at 296 0x0080006f#32 (.base (.JAL .x0 (8#21))) s (by decide) hpc ((code_get_4 40).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 40 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_297 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 297)) : fetch image s = some (.base (.ADDI .x5 .x8 (0#12))) := fetch_at 297 0x00040293#32 (.base (.ADDI .x5 .x8 (0#12))) s (by decide) hpc ((code_get_4 41).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 41 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_298 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 298)) : fetch image s = some (.base (.ADDI .x6 .x0 (0#12))) := fetch_at 298 0x00000313#32 (.base (.ADDI .x6 .x0 (0#12))) s (by decide) hpc ((code_get_4 42).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 42 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_299 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 299)) : fetch image s = some (.base (.LD .x7 .x5 (0#12))) := fetch_at 299 0x0002b383#32 (.base (.LD .x7 .x5 (0#12))) s (by decide) hpc ((code_get_4 43).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 43 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_300 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 300)) : fetch image s = some (.base (.SD .x18 .x7 (0#12))) := fetch_at 300 0x00793023#32 (.base (.SD .x18 .x7 (0#12))) s (by decide) hpc ((code_get_4 44).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 44 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_301 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 301)) : fetch image s = some (.base (.ADDI .x5 .x5 (8#12))) := fetch_at 301 0x00828293#32 (.base (.ADDI .x5 .x5 (8#12))) s (by decide) hpc ((code_get_4 45).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 45 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_302 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 302)) : fetch image s = some (.base (.ADDI .x18 .x18 (8#12))) := fetch_at 302 0x00890913#32 (.base (.ADDI .x18 .x18 (8#12))) s (by decide) hpc ((code_get_4 46).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 46 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_303 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 303)) : fetch image s = some (.base (.ADDI .x6 .x6 (1#12))) := fetch_at 303 0x00130313#32 (.base (.ADDI .x6 .x6 (1#12))) s (by decide) hpc ((code_get_4 47).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 47 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_304 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 304)) : fetch image s = some (.base (.BLT .x6 .x9 (8172#13))) := fetch_at 304 0xfe9346e3#32 (.base (.BLT .x6 .x9 (8172#13))) s (by decide) hpc ((code_get_4 48).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 48 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_305 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 305)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 305 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_4 49).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 49 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_306 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 306)) : fetch image s = some (.base (.ADDI .x10 .x0 (0#12))) := fetch_at 306 0x00000513#32 (.base (.ADDI .x10 .x0 (0#12))) s (by decide) hpc ((code_get_4 50).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 50 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_307 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 307)) : fetch image s = some (.base .ECALL) := fetch_at 307 0x00000073#32 (.base .ECALL) s (by decide) hpc ((code_get_4 51).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 51 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_308 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 308)) : fetch image s = some (.base (.ADDI .x5 .x10 (1#12))) := fetch_at 308 0x00150293#32 (.base (.ADDI .x5 .x10 (1#12))) s (by decide) hpc ((code_get_4 52).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 52 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_309 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 309)) : fetch image s = some (.base (.MUL .x5 .x5 .x10)) := fetch_at 309 0x02a282b3#32 (.base (.MUL .x5 .x5 .x10)) s (by decide) hpc ((code_get_4 53).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 53 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_310 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 310)) : fetch image s = some (.base (.SRLI .x5 .x5 (1#6))) := fetch_at 310 0x0012d293#32 (.base (.SRLI .x5 .x5 (1#6))) s (by decide) hpc ((code_get_4 54).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 54 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_311 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 311)) : fetch image s = some (.base (.ADD .x5 .x5 .x11)) := fetch_at 311 0x00b282b3#32 (.base (.ADD .x5 .x5 .x11)) s (by decide) hpc ((code_get_4 55).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 55 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_312 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 312)) : fetch image s = some (.base (.SLLI .x5 .x5 (5#6))) := fetch_at 312 0x00529293#32 (.base (.SLLI .x5 .x5 (5#6))) s (by decide) hpc ((code_get_4 56).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 56 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_313 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 313)) : fetch image s = some (.base (.ADDI .x5 .x5 (128#12))) := fetch_at 313 0x08028293#32 (.base (.ADDI .x5 .x5 (128#12))) s (by decide) hpc ((code_get_4 57).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 57 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_314 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 314)) : fetch image s = some (.base (.ADD .x10 .x8 .x5)) := fetch_at 314 0x00540533#32 (.base (.ADD .x10 .x8 .x5)) s (by decide) hpc ((code_get_4 58).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 58 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_315 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 315)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 315 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_4 59).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 59 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_316 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 316)) : fetch image s = some (.base (.ADDI .x5 .x0 (0#12))) := fetch_at 316 0x00000293#32 (.base (.ADDI .x5 .x0 (0#12))) s (by decide) hpc ((code_get_4 60).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 60 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_317 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 317)) : fetch image s = some (.base (.JAL .x0 (8#21))) := fetch_at 317 0x0080006f#32 (.base (.JAL .x0 (8#21))) s (by decide) hpc ((code_get_4 61).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 61 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_318 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 318)) : fetch image s = some (.base (.ADDI .x5 .x0 (1#12))) := fetch_at 318 0x00100293#32 (.base (.ADDI .x5 .x0 (1#12))) s (by decide) hpc ((code_get_4 62).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 62 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_319 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 319)) : fetch image s = some (.base (.SUB .x17 .x0 .x5)) := fetch_at 319 0x405008b3#32 (.base (.SUB .x17 .x0 .x5)) s (by decide) hpc ((code_get_4 63).trans ((getElem?_append_left_of_len chunk_4 tail_5 64 63 chunk_4_len (by decide)).trans rfl)) rfl
theorem f_320 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 320)) : fetch image s = some (.base (.ADDI .x6 .x0 (4#12))) := fetch_at 320 0x00400313#32 (.base (.ADDI .x6 .x0 (4#12))) s (by decide) hpc ((code_get_5 0).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 0 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_321 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 321)) : fetch image s = some (.base (.LD .x7 .x11 (0#12))) := fetch_at 321 0x0005b383#32 (.base (.LD .x7 .x11 (0#12))) s (by decide) hpc ((code_get_5 1).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 1 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_322 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 322)) : fetch image s = some (.base (.LD .x28 .x12 (0#12))) := fetch_at 322 0x00063e03#32 (.base (.LD .x28 .x12 (0#12))) s (by decide) hpc ((code_get_5 2).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 2 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_323 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 323)) : fetch image s = some (.base (.XOR .x28 .x28 .x17)) := fetch_at 323 0x011e4e33#32 (.base (.XOR .x28 .x28 .x17)) s (by decide) hpc ((code_get_5 3).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 3 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_324 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 324)) : fetch image s = some (.base (.ADD .x29 .x7 .x28)) := fetch_at 324 0x01c38eb3#32 (.base (.ADD .x29 .x7 .x28)) s (by decide) hpc ((code_get_5 4).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 4 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_325 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 325)) : fetch image s = some (.base (.SLTU .x30 .x29 .x7)) := fetch_at 325 0x007ebf33#32 (.base (.SLTU .x30 .x29 .x7)) s (by decide) hpc ((code_get_5 5).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 5 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_326 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 326)) : fetch image s = some (.base (.ADD .x31 .x29 .x5)) := fetch_at 326 0x005e8fb3#32 (.base (.ADD .x31 .x29 .x5)) s (by decide) hpc ((code_get_5 6).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 6 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_327 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 327)) : fetch image s = some (.base (.SLTU .x5 .x31 .x29)) := fetch_at 327 0x01dfb2b3#32 (.base (.SLTU .x5 .x31 .x29)) s (by decide) hpc ((code_get_5 7).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 7 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_328 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 328)) : fetch image s = some (.base (.OR .x5 .x30 .x5)) := fetch_at 328 0x005f62b3#32 (.base (.OR .x5 .x30 .x5)) s (by decide) hpc ((code_get_5 8).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 8 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_329 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 329)) : fetch image s = some (.base (.SD .x10 .x31 (0#12))) := fetch_at 329 0x01f53023#32 (.base (.SD .x10 .x31 (0#12))) s (by decide) hpc ((code_get_5 9).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 9 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_330 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 330)) : fetch image s = some (.base (.ADDI .x10 .x10 (8#12))) := fetch_at 330 0x00850513#32 (.base (.ADDI .x10 .x10 (8#12))) s (by decide) hpc ((code_get_5 10).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 10 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_331 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 331)) : fetch image s = some (.base (.ADDI .x11 .x11 (8#12))) := fetch_at 331 0x00858593#32 (.base (.ADDI .x11 .x11 (8#12))) s (by decide) hpc ((code_get_5 11).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 11 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_332 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 332)) : fetch image s = some (.base (.ADDI .x12 .x12 (8#12))) := fetch_at 332 0x00860613#32 (.base (.ADDI .x12 .x12 (8#12))) s (by decide) hpc ((code_get_5 12).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 12 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_333 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 333)) : fetch image s = some (.base (.ADDI .x6 .x6 (4095#12))) := fetch_at 333 0xfff30313#32 (.base (.ADDI .x6 .x6 (4095#12))) s (by decide) hpc ((code_get_5 13).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 13 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_334 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 334)) : fetch image s = some (.base (.BNE .x6 .x0 (8140#13))) := fetch_at 334 0xfc0316e3#32 (.base (.BNE .x6 .x0 (8140#13))) s (by decide) hpc ((code_get_5 14).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 14 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_335 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 335)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 335 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 15).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 15 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_336 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 336)) : fetch image s = some (.base (.SD .x10 .x0 (0#12))) := fetch_at 336 0x00053023#32 (.base (.SD .x10 .x0 (0#12))) s (by decide) hpc ((code_get_5 16).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 16 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_337 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 337)) : fetch image s = some (.base (.SD .x10 .x0 (8#12))) := fetch_at 337 0x00053423#32 (.base (.SD .x10 .x0 (8#12))) s (by decide) hpc ((code_get_5 17).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 17 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_338 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 338)) : fetch image s = some (.base (.SD .x10 .x0 (16#12))) := fetch_at 338 0x00053823#32 (.base (.SD .x10 .x0 (16#12))) s (by decide) hpc ((code_get_5 18).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 18 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_339 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 339)) : fetch image s = some (.base (.SD .x10 .x0 (24#12))) := fetch_at 339 0x00053c23#32 (.base (.SD .x10 .x0 (24#12))) s (by decide) hpc ((code_get_5 19).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 19 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_340 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 340)) : fetch image s = some (.base (.ADDI .x13 .x0 (0#12))) := fetch_at 340 0x00000693#32 (.base (.ADDI .x13 .x0 (0#12))) s (by decide) hpc ((code_get_5 20).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 20 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_341 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 341)) : fetch image s = some (.base (.SLLI .x5 .x13 (3#6))) := fetch_at 341 0x00369293#32 (.base (.SLLI .x5 .x13 (3#6))) s (by decide) hpc ((code_get_5 21).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 21 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_342 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 342)) : fetch image s = some (.base (.ADD .x5 .x11 .x5)) := fetch_at 342 0x005582b3#32 (.base (.ADD .x5 .x11 .x5)) s (by decide) hpc ((code_get_5 22).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 22 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_343 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 343)) : fetch image s = some (.base (.LD .x15 .x5 (0#12))) := fetch_at 343 0x0002b783#32 (.base (.LD .x15 .x5 (0#12))) s (by decide) hpc ((code_get_5 23).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 23 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_344 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 344)) : fetch image s = some (.base (.ADDI .x14 .x0 (0#12))) := fetch_at 344 0x00000713#32 (.base (.ADDI .x14 .x0 (0#12))) s (by decide) hpc ((code_get_5 24).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 24 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_345 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 345)) : fetch image s = some (.base (.ADDI .x16 .x0 (0#12))) := fetch_at 345 0x00000813#32 (.base (.ADDI .x16 .x0 (0#12))) s (by decide) hpc ((code_get_5 25).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 25 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_346 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 346)) : fetch image s = some (.base (.ADDI .x17 .x0 (4#12))) := fetch_at 346 0x00400893#32 (.base (.ADDI .x17 .x0 (4#12))) s (by decide) hpc ((code_get_5 26).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 26 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_347 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 347)) : fetch image s = some (.base (.SUB .x17 .x17 .x13)) := fetch_at 347 0x40d888b3#32 (.base (.SUB .x17 .x17 .x13)) s (by decide) hpc ((code_get_5 27).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 27 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_348 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 348)) : fetch image s = some (.base (.SLLI .x5 .x14 (3#6))) := fetch_at 348 0x00371293#32 (.base (.SLLI .x5 .x14 (3#6))) s (by decide) hpc ((code_get_5 28).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 28 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_349 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 349)) : fetch image s = some (.base (.ADD .x5 .x12 .x5)) := fetch_at 349 0x005602b3#32 (.base (.ADD .x5 .x12 .x5)) s (by decide) hpc ((code_get_5 29).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 29 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_350 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 350)) : fetch image s = some (.base (.LD .x6 .x5 (0#12))) := fetch_at 350 0x0002b303#32 (.base (.LD .x6 .x5 (0#12))) s (by decide) hpc ((code_get_5 30).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 30 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_351 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 351)) : fetch image s = some (.base (.MUL .x7 .x15 .x6)) := fetch_at 351 0x026783b3#32 (.base (.MUL .x7 .x15 .x6)) s (by decide) hpc ((code_get_5 31).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 31 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_352 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 352)) : fetch image s = some (.base (.MULHU .x28 .x15 .x6)) := fetch_at 352 0x0267be33#32 (.base (.MULHU .x28 .x15 .x6)) s (by decide) hpc ((code_get_5 32).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 32 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_353 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 353)) : fetch image s = some (.base (.ADD .x5 .x13 .x14)) := fetch_at 353 0x00e682b3#32 (.base (.ADD .x5 .x13 .x14)) s (by decide) hpc ((code_get_5 33).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 33 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_354 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 354)) : fetch image s = some (.base (.SLLI .x5 .x5 (3#6))) := fetch_at 354 0x00329293#32 (.base (.SLLI .x5 .x5 (3#6))) s (by decide) hpc ((code_get_5 34).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 34 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_355 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 355)) : fetch image s = some (.base (.ADD .x5 .x10 .x5)) := fetch_at 355 0x005502b3#32 (.base (.ADD .x5 .x10 .x5)) s (by decide) hpc ((code_get_5 35).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 35 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_356 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 356)) : fetch image s = some (.base (.LD .x29 .x5 (0#12))) := fetch_at 356 0x0002be83#32 (.base (.LD .x29 .x5 (0#12))) s (by decide) hpc ((code_get_5 36).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 36 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_357 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 357)) : fetch image s = some (.base (.ADD .x30 .x29 .x7)) := fetch_at 357 0x007e8f33#32 (.base (.ADD .x30 .x29 .x7)) s (by decide) hpc ((code_get_5 37).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 37 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_358 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 358)) : fetch image s = some (.base (.SLTU .x31 .x30 .x29)) := fetch_at 358 0x01df3fb3#32 (.base (.SLTU .x31 .x30 .x29)) s (by decide) hpc ((code_get_5 38).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 38 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_359 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 359)) : fetch image s = some (.base (.ADD .x28 .x28 .x31)) := fetch_at 359 0x01fe0e33#32 (.base (.ADD .x28 .x28 .x31)) s (by decide) hpc ((code_get_5 39).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 39 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_360 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 360)) : fetch image s = some (.base (.ADD .x29 .x30 .x16)) := fetch_at 360 0x010f0eb3#32 (.base (.ADD .x29 .x30 .x16)) s (by decide) hpc ((code_get_5 40).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 40 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_361 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 361)) : fetch image s = some (.base (.SLTU .x31 .x29 .x30)) := fetch_at 361 0x01eebfb3#32 (.base (.SLTU .x31 .x29 .x30)) s (by decide) hpc ((code_get_5 41).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 41 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_362 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 362)) : fetch image s = some (.base (.ADD .x16 .x28 .x31)) := fetch_at 362 0x01fe0833#32 (.base (.ADD .x16 .x28 .x31)) s (by decide) hpc ((code_get_5 42).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 42 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_363 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 363)) : fetch image s = some (.base (.SD .x5 .x29 (0#12))) := fetch_at 363 0x01d2b023#32 (.base (.SD .x5 .x29 (0#12))) s (by decide) hpc ((code_get_5 43).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 43 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_364 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 364)) : fetch image s = some (.base (.ADDI .x14 .x14 (1#12))) := fetch_at 364 0x00170713#32 (.base (.ADDI .x14 .x14 (1#12))) s (by decide) hpc ((code_get_5 44).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 44 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_365 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 365)) : fetch image s = some (.base (.BLT .x14 .x17 (8124#13))) := fetch_at 365 0xfb174ee3#32 (.base (.BLT .x14 .x17 (8124#13))) s (by decide) hpc ((code_get_5 45).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 45 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_366 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 366)) : fetch image s = some (.base (.ADDI .x13 .x13 (1#12))) := fetch_at 366 0x00168693#32 (.base (.ADDI .x13 .x13 (1#12))) s (by decide) hpc ((code_get_5 46).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 46 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_367 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 367)) : fetch image s = some (.base (.ADDI .x5 .x0 (4#12))) := fetch_at 367 0x00400293#32 (.base (.ADDI .x5 .x0 (4#12))) s (by decide) hpc ((code_get_5 47).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 47 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_368 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 368)) : fetch image s = some (.base (.BLT .x13 .x5 (8084#13))) := fetch_at 368 0xf856cae3#32 (.base (.BLT .x13 .x5 (8084#13))) s (by decide) hpc ((code_get_5 48).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 48 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_369 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 369)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 369 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_5 49).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 49 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_370 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 370)) : fetch image s = some (.base (.ADDI .x5 .x0 (0#12))) := fetch_at 370 0x00000293#32 (.base (.ADDI .x5 .x0 (0#12))) s (by decide) hpc ((code_get_5 50).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 50 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_371 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 371)) : fetch image s = some (.base (.ADDI .x6 .x0 (0#12))) := fetch_at 371 0x00000313#32 (.base (.ADDI .x6 .x0 (0#12))) s (by decide) hpc ((code_get_5 51).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 51 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_372 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 372)) : fetch image s = some (.base (.ADDI .x2 .x0 (256#12))) := fetch_at 372 0x10000113#32 (.base (.ADDI .x2 .x0 (256#12))) s (by decide) hpc ((code_get_5 52).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 52 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_373 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 373)) : fetch image s = some (.base (.SRLI .x28 .x11 (63#6))) := fetch_at 373 0x03f5de13#32 (.base (.SRLI .x28 .x11 (63#6))) s (by decide) hpc ((code_get_5 53).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 53 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_374 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 374)) : fetch image s = some (.base (.SLLI .x11 .x11 (1#6))) := fetch_at 374 0x00159593#32 (.base (.SLLI .x11 .x11 (1#6))) s (by decide) hpc ((code_get_5 54).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 54 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_375 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 375)) : fetch image s = some (.base (.SRLI .x29 .x15 (63#6))) := fetch_at 375 0x03f7de93#32 (.base (.SRLI .x29 .x15 (63#6))) s (by decide) hpc ((code_get_5 55).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 55 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_376 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 376)) : fetch image s = some (.base (.OR .x11 .x11 .x29)) := fetch_at 376 0x01d5e5b3#32 (.base (.OR .x11 .x11 .x29)) s (by decide) hpc ((code_get_5 56).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 56 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_377 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 377)) : fetch image s = some (.base (.SLLI .x15 .x15 (1#6))) := fetch_at 377 0x00179793#32 (.base (.SLLI .x15 .x15 (1#6))) s (by decide) hpc ((code_get_5 57).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 57 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_378 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 378)) : fetch image s = some (.base (.SRLI .x29 .x14 (63#6))) := fetch_at 378 0x03f75e93#32 (.base (.SRLI .x29 .x14 (63#6))) s (by decide) hpc ((code_get_5 58).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 58 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_379 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 379)) : fetch image s = some (.base (.OR .x15 .x15 .x29)) := fetch_at 379 0x01d7e7b3#32 (.base (.OR .x15 .x15 .x29)) s (by decide) hpc ((code_get_5 59).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 59 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_380 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 380)) : fetch image s = some (.base (.SLLI .x14 .x14 (1#6))) := fetch_at 380 0x00171713#32 (.base (.SLLI .x14 .x14 (1#6))) s (by decide) hpc ((code_get_5 60).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 60 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_381 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 381)) : fetch image s = some (.base (.SRLI .x29 .x13 (63#6))) := fetch_at 381 0x03f6de93#32 (.base (.SRLI .x29 .x13 (63#6))) s (by decide) hpc ((code_get_5 61).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 61 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_382 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 382)) : fetch image s = some (.base (.OR .x14 .x14 .x29)) := fetch_at 382 0x01d76733#32 (.base (.OR .x14 .x14 .x29)) s (by decide) hpc ((code_get_5 62).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 62 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_383 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 383)) : fetch image s = some (.base (.SLLI .x13 .x13 (1#6))) := fetch_at 383 0x00169693#32 (.base (.SLLI .x13 .x13 (1#6))) s (by decide) hpc ((code_get_5 63).trans ((getElem?_append_left_of_len chunk_5 tail_6 64 63 chunk_5_len (by decide)).trans rfl)) rfl
theorem f_384 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 384)) : fetch image s = some (.base (.SRLI .x7 .x6 (63#6))) := fetch_at 384 0x03f35393#32 (.base (.SRLI .x7 .x6 (63#6))) s (by decide) hpc ((code_get_6 0).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 0 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_385 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 385)) : fetch image s = some (.base (.SLLI .x6 .x6 (1#6))) := fetch_at 385 0x00131313#32 (.base (.SLLI .x6 .x6 (1#6))) s (by decide) hpc ((code_get_6 1).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 1 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_386 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 386)) : fetch image s = some (.base (.SRLI .x29 .x5 (63#6))) := fetch_at 386 0x03f2de93#32 (.base (.SRLI .x29 .x5 (63#6))) s (by decide) hpc ((code_get_6 2).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 2 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_387 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 387)) : fetch image s = some (.base (.OR .x6 .x6 .x29)) := fetch_at 387 0x01d36333#32 (.base (.OR .x6 .x6 .x29)) s (by decide) hpc ((code_get_6 3).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 3 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_388 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 388)) : fetch image s = some (.base (.SLLI .x5 .x5 (1#6))) := fetch_at 388 0x00129293#32 (.base (.SLLI .x5 .x5 (1#6))) s (by decide) hpc ((code_get_6 4).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 4 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_389 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 389)) : fetch image s = some (.base (.OR .x5 .x5 .x28)) := fetch_at 389 0x01c2e2b3#32 (.base (.OR .x5 .x5 .x28)) s (by decide) hpc ((code_get_6 5).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 5 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_390 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 390)) : fetch image s = some (.base (.SLTU .x28 .x5 .x3)) := fetch_at 390 0x0032be33#32 (.base (.SLTU .x28 .x5 .x3)) s (by decide) hpc ((code_get_6 6).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 6 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_391 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 391)) : fetch image s = some (.base (.SUB .x29 .x5 .x3)) := fetch_at 391 0x40328eb3#32 (.base (.SUB .x29 .x5 .x3)) s (by decide) hpc ((code_get_6 7).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 7 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_392 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 392)) : fetch image s = some (.base (.SLTU .x31 .x6 .x4)) := fetch_at 392 0x00433fb3#32 (.base (.SLTU .x31 .x6 .x4)) s (by decide) hpc ((code_get_6 8).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 8 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_393 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 393)) : fetch image s = some (.base (.SUB .x30 .x6 .x4)) := fetch_at 393 0x40430f33#32 (.base (.SUB .x30 .x6 .x4)) s (by decide) hpc ((code_get_6 9).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 9 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_394 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 394)) : fetch image s = some (.base (.SLTU .x12 .x30 .x28)) := fetch_at 394 0x01cf3633#32 (.base (.SLTU .x12 .x30 .x28)) s (by decide) hpc ((code_get_6 10).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 10 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_395 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 395)) : fetch image s = some (.base (.SUB .x30 .x30 .x28)) := fetch_at 395 0x41cf0f33#32 (.base (.SUB .x30 .x30 .x28)) s (by decide) hpc ((code_get_6 11).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 11 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_396 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 396)) : fetch image s = some (.base (.OR .x31 .x31 .x12)) := fetch_at 396 0x00cfefb3#32 (.base (.OR .x31 .x31 .x12)) s (by decide) hpc ((code_get_6 12).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 12 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_397 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 397)) : fetch image s = some (.base (.BLTU .x7 .x31 (16#13))) := fetch_at 397 0x01f3e863#32 (.base (.BLTU .x7 .x31 (16#13))) s (by decide) hpc ((code_get_6 13).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 13 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_398 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 398)) : fetch image s = some (.base (.ADDI .x5 .x29 (0#12))) := fetch_at 398 0x000e8293#32 (.base (.ADDI .x5 .x29 (0#12))) s (by decide) hpc ((code_get_6 14).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 14 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_399 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 399)) : fetch image s = some (.base (.ADDI .x6 .x30 (0#12))) := fetch_at 399 0x000f0313#32 (.base (.ADDI .x6 .x30 (0#12))) s (by decide) hpc ((code_get_6 15).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 15 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_400 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 400)) : fetch image s = some (.base (.ORI .x13 .x13 (1#12))) := fetch_at 400 0x0016e693#32 (.base (.ORI .x13 .x13 (1#12))) s (by decide) hpc ((code_get_6 16).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 16 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_401 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 401)) : fetch image s = some (.base (.ADDI .x2 .x2 (4095#12))) := fetch_at 401 0xfff10113#32 (.base (.ADDI .x2 .x2 (4095#12))) s (by decide) hpc ((code_get_6 17).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 17 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_402 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 402)) : fetch image s = some (.base (.BNE .x2 .x0 (8076#13))) := fetch_at 402 0xf80116e3#32 (.base (.BNE .x2 .x0 (8076#13))) s (by decide) hpc ((code_get_6 18).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 18 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_403 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 403)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 403 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_6 19).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 19 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_404 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 404)) : fetch image s = some (.base (.BEQ .x26 .x0 (48#13))) := fetch_at 404 0x020d0863#32 (.base (.BEQ .x26 .x0 (48#13))) s (by decide) hpc ((code_get_6 20).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 20 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_405 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 405)) : fetch image s = some (.base (.XORI .x13 .x13 (4095#12))) := fetch_at 405 0xfff6c693#32 (.base (.XORI .x13 .x13 (4095#12))) s (by decide) hpc ((code_get_6 21).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 21 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_406 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 406)) : fetch image s = some (.base (.XORI .x14 .x14 (4095#12))) := fetch_at 406 0xfff74713#32 (.base (.XORI .x14 .x14 (4095#12))) s (by decide) hpc ((code_get_6 22).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 22 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_407 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 407)) : fetch image s = some (.base (.XORI .x15 .x15 (4095#12))) := fetch_at 407 0xfff7c793#32 (.base (.XORI .x15 .x15 (4095#12))) s (by decide) hpc ((code_get_6 23).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 23 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_408 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 408)) : fetch image s = some (.base (.XORI .x11 .x11 (4095#12))) := fetch_at 408 0xfff5c593#32 (.base (.XORI .x11 .x11 (4095#12))) s (by decide) hpc ((code_get_6 24).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 24 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_409 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 409)) : fetch image s = some (.base (.ADDI .x13 .x13 (1#12))) := fetch_at 409 0x00168693#32 (.base (.ADDI .x13 .x13 (1#12))) s (by decide) hpc ((code_get_6 25).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 25 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_410 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 410)) : fetch image s = some (.base (.SLTIU .x5 .x13 (1#12))) := fetch_at 410 0x0016b293#32 (.base (.SLTIU .x5 .x13 (1#12))) s (by decide) hpc ((code_get_6 26).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 26 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_411 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 411)) : fetch image s = some (.base (.ADD .x14 .x14 .x5)) := fetch_at 411 0x00570733#32 (.base (.ADD .x14 .x14 .x5)) s (by decide) hpc ((code_get_6 27).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 27 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_412 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 412)) : fetch image s = some (.base (.SLTU .x5 .x14 .x5)) := fetch_at 412 0x005732b3#32 (.base (.SLTU .x5 .x14 .x5)) s (by decide) hpc ((code_get_6 28).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 28 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_413 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 413)) : fetch image s = some (.base (.ADD .x15 .x15 .x5)) := fetch_at 413 0x005787b3#32 (.base (.ADD .x15 .x15 .x5)) s (by decide) hpc ((code_get_6 29).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 29 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_414 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 414)) : fetch image s = some (.base (.SLTU .x5 .x15 .x5)) := fetch_at 414 0x0057b2b3#32 (.base (.SLTU .x5 .x15 .x5)) s (by decide) hpc ((code_get_6 30).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 30 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_415 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 415)) : fetch image s = some (.base (.ADD .x11 .x11 .x5)) := fetch_at 415 0x005585b3#32 (.base (.ADD .x11 .x11 .x5)) s (by decide) hpc ((code_get_6 31).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 31 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_416 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 416)) : fetch image s = some (.base (.JALR .x0 .x1 (0#12))) := fetch_at 416 0x00008067#32 (.base (.JALR .x0 .x1 (0#12))) s (by decide) hpc ((code_get_6 32).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 32 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_417 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 417)) : fetch image s = some (.base (.ADDI .x31 .x0 (0#12))) := fetch_at 417 0x00000f93#32 (.base (.ADDI .x31 .x0 (0#12))) s (by decide) hpc ((code_get_6 33).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 33 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_418 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 418)) : fetch image s = some (.base (.JAL .x0 (8#21))) := fetch_at 418 0x0080006f#32 (.base (.JAL .x0 (8#21))) s (by decide) hpc ((code_get_6 34).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 34 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_419 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 419)) : fetch image s = some (.base (.ADDI .x31 .x0 (1#12))) := fetch_at 419 0x00100f93#32 (.base (.ADDI .x31 .x0 (1#12))) s (by decide) hpc ((code_get_6 35).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 35 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_420 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 420)) : fetch image s = some (.base (.ADDI .x27 .x1 (0#12))) := fetch_at 420 0x00008d93#32 (.base (.ADDI .x27 .x1 (0#12))) s (by decide) hpc ((code_get_6 36).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 36 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_421 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 421)) : fetch image s = some (.base (.LD .x13 .x11 (0#12))) := fetch_at 421 0x0005b683#32 (.base (.LD .x13 .x11 (0#12))) s (by decide) hpc ((code_get_6 37).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 37 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_422 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 422)) : fetch image s = some (.base (.LD .x14 .x11 (8#12))) := fetch_at 422 0x0085b703#32 (.base (.LD .x14 .x11 (8#12))) s (by decide) hpc ((code_get_6 38).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 38 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_423 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 423)) : fetch image s = some (.base (.LD .x15 .x11 (16#12))) := fetch_at 423 0x0105b783#32 (.base (.LD .x15 .x11 (16#12))) s (by decide) hpc ((code_get_6 39).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 39 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_424 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 424)) : fetch image s = some (.base (.LD .x11 .x11 (24#12))) := fetch_at 424 0x0185b583#32 (.base (.LD .x11 .x11 (24#12))) s (by decide) hpc ((code_get_6 40).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 40 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_425 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 425)) : fetch image s = some (.base (.LD .x3 .x12 (0#12))) := fetch_at 425 0x00063183#32 (.base (.LD .x3 .x12 (0#12))) s (by decide) hpc ((code_get_6 41).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 41 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_426 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 426)) : fetch image s = some (.base (.LD .x4 .x12 (8#12))) := fetch_at 426 0x00863203#32 (.base (.LD .x4 .x12 (8#12))) s (by decide) hpc ((code_get_6 42).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 42 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_427 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 427)) : fetch image s = some (.base (.SLT .x26 .x11 .x0)) := fetch_at 427 0x0005ad33#32 (.base (.SLT .x26 .x11 .x0)) s (by decide) hpc ((code_get_6 43).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 43 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_428 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 428)) : fetch image s = some (.base (.JAL .x1 (2097056#21))) := fetch_at 428 0xfa1ff0ef#32 (.base (.JAL .x1 (2097056#21))) s (by decide) hpc ((code_get_6 44).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 44 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_429 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 429)) : fetch image s = some (.base (.BEQ .x31 .x0 (60#13))) := fetch_at 429 0x020f8e63#32 (.base (.BEQ .x31 .x0 (60#13))) s (by decide) hpc ((code_get_6 45).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 45 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_430 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 430)) : fetch image s = some (.base (.SRLI .x6 .x3 (1#6))) := fetch_at 430 0x0011d313#32 (.base (.SRLI .x6 .x3 (1#6))) s (by decide) hpc ((code_get_6 46).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 46 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_431 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 431)) : fetch image s = some (.base (.SLLI .x5 .x4 (63#6))) := fetch_at 431 0x03f21293#32 (.base (.SLLI .x5 .x4 (63#6))) s (by decide) hpc ((code_get_6 47).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 47 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_432 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 432)) : fetch image s = some (.base (.OR .x6 .x6 .x5)) := fetch_at 432 0x00536333#32 (.base (.OR .x6 .x6 .x5)) s (by decide) hpc ((code_get_6 48).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 48 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_433 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 433)) : fetch image s = some (.base (.SRLI .x7 .x4 (1#6))) := fetch_at 433 0x00125393#32 (.base (.SRLI .x7 .x4 (1#6))) s (by decide) hpc ((code_get_6 49).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 49 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_434 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 434)) : fetch image s = some (.base (.ADD .x13 .x13 .x6)) := fetch_at 434 0x006686b3#32 (.base (.ADD .x13 .x13 .x6)) s (by decide) hpc ((code_get_6 50).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 50 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_435 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 435)) : fetch image s = some (.base (.SLTU .x5 .x13 .x6)) := fetch_at 435 0x0066b2b3#32 (.base (.SLTU .x5 .x13 .x6)) s (by decide) hpc ((code_get_6 51).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 51 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_436 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 436)) : fetch image s = some (.base (.ADD .x6 .x14 .x7)) := fetch_at 436 0x00770333#32 (.base (.ADD .x6 .x14 .x7)) s (by decide) hpc ((code_get_6 52).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 52 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_437 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 437)) : fetch image s = some (.base (.SLTU .x7 .x6 .x14)) := fetch_at 437 0x00e333b3#32 (.base (.SLTU .x7 .x6 .x14)) s (by decide) hpc ((code_get_6 53).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 53 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_438 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 438)) : fetch image s = some (.base (.ADD .x14 .x6 .x5)) := fetch_at 438 0x00530733#32 (.base (.ADD .x14 .x6 .x5)) s (by decide) hpc ((code_get_6 54).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 54 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_439 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 439)) : fetch image s = some (.base (.SLTU .x5 .x14 .x6)) := fetch_at 439 0x006732b3#32 (.base (.SLTU .x5 .x14 .x6)) s (by decide) hpc ((code_get_6 55).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 55 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_440 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 440)) : fetch image s = some (.base (.OR .x5 .x5 .x7)) := fetch_at 440 0x0072e2b3#32 (.base (.OR .x5 .x5 .x7)) s (by decide) hpc ((code_get_6 56).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 56 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_441 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 441)) : fetch image s = some (.base (.ADD .x15 .x15 .x5)) := fetch_at 441 0x005787b3#32 (.base (.ADD .x15 .x15 .x5)) s (by decide) hpc ((code_get_6 57).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 57 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_442 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 442)) : fetch image s = some (.base (.SLTU .x5 .x15 .x5)) := fetch_at 442 0x0057b2b3#32 (.base (.SLTU .x5 .x15 .x5)) s (by decide) hpc ((code_get_6 58).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 58 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_443 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 443)) : fetch image s = some (.base (.ADD .x11 .x11 .x5)) := fetch_at 443 0x005585b3#32 (.base (.ADD .x11 .x11 .x5)) s (by decide) hpc ((code_get_6 59).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 59 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_444 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 444)) : fetch image s = some (.base (.JAL .x1 (2096856#21))) := fetch_at 444 0xed9ff0ef#32 (.base (.JAL .x1 (2096856#21))) s (by decide) hpc ((code_get_6 60).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 60 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_445 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 445)) : fetch image s = some (.base (.JAL .x1 (2096988#21))) := fetch_at 445 0xf5dff0ef#32 (.base (.JAL .x1 (2096988#21))) s (by decide) hpc ((code_get_6 61).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 61 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_446 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 446)) : fetch image s = some (.base (.SD .x10 .x13 (0#12))) := fetch_at 446 0x00d53023#32 (.base (.SD .x10 .x13 (0#12))) s (by decide) hpc ((code_get_6 62).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 62 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_447 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 447)) : fetch image s = some (.base (.SD .x10 .x14 (8#12))) := fetch_at 447 0x00e53423#32 (.base (.SD .x10 .x14 (8#12))) s (by decide) hpc ((code_get_6 63).trans ((getElem?_append_left_of_len chunk_6 tail_7 64 63 chunk_6_len (by decide)).trans rfl)) rfl
theorem f_448 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 448)) : fetch image s = some (.base (.SD .x10 .x15 (16#12))) := fetch_at 448 0x00f53823#32 (.base (.SD .x10 .x15 (16#12))) s (by decide) hpc ((code_get_7 0).trans rfl) rfl
theorem f_449 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 449)) : fetch image s = some (.base (.SD .x10 .x11 (24#12))) := fetch_at 449 0x00b53c23#32 (.base (.SD .x10 .x11 (24#12))) s (by decide) hpc ((code_get_7 1).trans rfl) rfl
theorem f_450 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 450)) : fetch image s = some (.base (.ADDI .x10 .x13 (0#12))) := fetch_at 450 0x00068513#32 (.base (.ADDI .x10 .x13 (0#12))) s (by decide) hpc ((code_get_7 2).trans rfl) rfl
theorem f_451 (s : State) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 451)) : fetch image s = some (.base (.JALR .x0 .x27 (0#12))) := fetch_at 451 0x000d8067#32 (.base (.JALR .x0 .x27 (0#12))) s (by decide) hpc ((code_get_7 3).trans rfl) rfl

end HermiteSVP.Dim4.Prog
