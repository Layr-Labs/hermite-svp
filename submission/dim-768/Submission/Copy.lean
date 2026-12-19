import Submission.Input
import Submission.Codec

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Image := ⟨[
  0x00850513, --   0: addi a0, a0, 8
  0x00400393, --   1: addi x7, zero, 4
  0x1a768863, --   2: beq a3, x7, p47
  0x00300393, --   3: addi x7, zero, 3
  0x10768263, --   4: beq a3, x7, p3x
  0x00200393, --   5: addi x7, zero, 2
  0x06768c63, --   6: beq a3, x7, p2x
  0x00500393, --   7: addi x7, zero, 5
  0x02770c63, --   8: beq a4, x7, p15
  0x00361313, --   9: slli x6, a2, 3 [p14]
  0x00053483, --  10: ld x9, 0(a0) [p14_loop]
  0x0095b023, --  11: sd x9, 0(a1)
  0x43f4d493, --  12: srai x9, x9, 63
  0x0095b423, --  13: sd x9, 8(a1)
  0x0095b823, --  14: sd x9, 16(a1)
  0x0095bc23, --  15: sd x9, 24(a1)
  0x00650533, --  16: add a0, a0, x6
  0x02058593, --  17: addi a1, a1, 32
  0xfef590e3, --  18: bne a1, a5, p14_loop
  0x00100293, --  19: addi t0, zero, 1
  0x00000513, --  20: addi a0, zero, 0
  0x00000073, --  21: ecall
  0x00361313, --  22: slli x6, a2, 3 [p15]
  0x00053483, --  23: ld x9, 0(a0) [p15_loop]
  0x0095b023, --  24: sd x9, 0(a1)
  0x43f4d493, --  25: srai x9, x9, 63
  0x0095b423, --  26: sd x9, 8(a1)
  0x0095b823, --  27: sd x9, 16(a1)
  0x0095bc23, --  28: sd x9, 24(a1)
  0x0295b023, --  29: sd x9, 32(a1)
  0x00650533, --  30: add a0, a0, x6
  0x02858593, --  31: addi a1, a1, 40
  0xfcf59ee3, --  32: bne a1, a5, p15_loop
  0x00100293, --  33: addi t0, zero, 1
  0x00000513, --  34: addi a0, zero, 0
  0x00000073, --  35: ecall
  0x00600393, --  36: addi x7, zero, 6 [p2x]
  0x04770063, --  37: beq a4, x7, p26
  0x00461313, --  38: slli x6, a2, 4 [p25]
  0x00053483, --  39: ld x9, 0(a0) [p25_loop]
  0x0095b023, --  40: sd x9, 0(a1)
  0x00853483, --  41: ld x9, 8(a0)
  0x0095b423, --  42: sd x9, 8(a1)
  0x43f4d493, --  43: srai x9, x9, 63
  0x0095b823, --  44: sd x9, 16(a1)
  0x0095bc23, --  45: sd x9, 24(a1)
  0x0295b023, --  46: sd x9, 32(a1)
  0x00650533, --  47: add a0, a0, x6
  0x02858593, --  48: addi a1, a1, 40
  0xfcf59ce3, --  49: bne a1, a5, p25_loop
  0x00100293, --  50: addi t0, zero, 1
  0x00000513, --  51: addi a0, zero, 0
  0x00000073, --  52: ecall
  0x00461313, --  53: slli x6, a2, 4 [p26]
  0x00053483, --  54: ld x9, 0(a0) [p26_loop]
  0x0095b023, --  55: sd x9, 0(a1)
  0x00853483, --  56: ld x9, 8(a0)
  0x0095b423, --  57: sd x9, 8(a1)
  0x43f4d493, --  58: srai x9, x9, 63
  0x0095b823, --  59: sd x9, 16(a1)
  0x0095bc23, --  60: sd x9, 24(a1)
  0x0295b023, --  61: sd x9, 32(a1)
  0x0295b423, --  62: sd x9, 40(a1)
  0x00650533, --  63: add a0, a0, x6
  0x03058593, --  64: addi a1, a1, 48
  0xfcf59ae3, --  65: bne a1, a5, p26_loop
  0x00100293, --  66: addi t0, zero, 1
  0x00000513, --  67: addi a0, zero, 0
  0x00000073, --  68: ecall
  0x00700393, --  69: addi x7, zero, 7 [p3x]
  0x04770863, --  70: beq a4, x7, p37
  0x00461313, --  71: slli x6, a2, 4 [p36]
  0x00361393, --  72: slli x7, a2, 3
  0x00730333, --  73: add x6, x6, x7
  0x00053483, --  74: ld x9, 0(a0) [p36_loop]
  0x0095b023, --  75: sd x9, 0(a1)
  0x00853483, --  76: ld x9, 8(a0)
  0x0095b423, --  77: sd x9, 8(a1)
  0x01053483, --  78: ld x9, 16(a0)
  0x0095b823, --  79: sd x9, 16(a1)
  0x43f4d493, --  80: srai x9, x9, 63
  0x0095bc23, --  81: sd x9, 24(a1)
  0x0295b023, --  82: sd x9, 32(a1)
  0x0295b423, --  83: sd x9, 40(a1)
  0x00650533, --  84: add a0, a0, x6
  0x03058593, --  85: addi a1, a1, 48
  0xfcf598e3, --  86: bne a1, a5, p36_loop
  0x00100293, --  87: addi t0, zero, 1
  0x00000513, --  88: addi a0, zero, 0
  0x00000073, --  89: ecall
  0x00461313, --  90: slli x6, a2, 4 [p37]
  0x00361393, --  91: slli x7, a2, 3
  0x00730333, --  92: add x6, x6, x7
  0x00053483, --  93: ld x9, 0(a0) [p37_loop]
  0x0095b023, --  94: sd x9, 0(a1)
  0x00853483, --  95: ld x9, 8(a0)
  0x0095b423, --  96: sd x9, 8(a1)
  0x01053483, --  97: ld x9, 16(a0)
  0x0095b823, --  98: sd x9, 16(a1)
  0x43f4d493, --  99: srai x9, x9, 63
  0x0095bc23, -- 100: sd x9, 24(a1)
  0x0295b023, -- 101: sd x9, 32(a1)
  0x0295b423, -- 102: sd x9, 40(a1)
  0x0295b823, -- 103: sd x9, 48(a1)
  0x00650533, -- 104: add a0, a0, x6
  0x03858593, -- 105: addi a1, a1, 56
  0xfcf596e3, -- 106: bne a1, a5, p37_loop
  0x00100293, -- 107: addi t0, zero, 1
  0x00000513, -- 108: addi a0, zero, 0
  0x00000073, -- 109: ecall
  0x00561313, -- 110: slli x6, a2, 5 [p47]
  0x00465913, -- 111: srli x18, a2, 4
  0x00891393, -- 112: slli x7, x18, 8
  0x00791913, -- 113: slli x18, x18, 7
  0x00790933, -- 114: add x18, x18, x7
  0x00139393, -- 115: slli x7, x7, 1
  0x00790933, -- 116: add x18, x18, x7
  0x00b90933, -- 117: add x18, x18, a1
  0x35258663, -- 118: beq a1, x18, tail0
  0x00053483, -- 119: ld x9, 0(a0) [main]
  0x0095b023, -- 120: sd x9, 0(a1)
  0x00853483, -- 121: ld x9, 8(a0)
  0x0095b423, -- 122: sd x9, 8(a1)
  0x01053483, -- 123: ld x9, 16(a0)
  0x0095b823, -- 124: sd x9, 16(a1)
  0x01853483, -- 125: ld x9, 24(a0)
  0x0095bc23, -- 126: sd x9, 24(a1)
  0x43f4d493, -- 127: srai x9, x9, 63
  0x0295b023, -- 128: sd x9, 32(a1)
  0x0295b423, -- 129: sd x9, 40(a1)
  0x0295b823, -- 130: sd x9, 48(a1)
  0x00650533, -- 131: add a0, a0, x6
  0x00053483, -- 132: ld x9, 0(a0)
  0x0295bc23, -- 133: sd x9, 56(a1)
  0x00853483, -- 134: ld x9, 8(a0)
  0x0495b023, -- 135: sd x9, 64(a1)
  0x01053483, -- 136: ld x9, 16(a0)
  0x0495b423, -- 137: sd x9, 72(a1)
  0x01853483, -- 138: ld x9, 24(a0)
  0x0495b823, -- 139: sd x9, 80(a1)
  0x43f4d493, -- 140: srai x9, x9, 63
  0x0495bc23, -- 141: sd x9, 88(a1)
  0x0695b023, -- 142: sd x9, 96(a1)
  0x0695b423, -- 143: sd x9, 104(a1)
  0x00650533, -- 144: add a0, a0, x6
  0x00053483, -- 145: ld x9, 0(a0)
  0x0695b823, -- 146: sd x9, 112(a1)
  0x00853483, -- 147: ld x9, 8(a0)
  0x0695bc23, -- 148: sd x9, 120(a1)
  0x01053483, -- 149: ld x9, 16(a0)
  0x0895b023, -- 150: sd x9, 128(a1)
  0x01853483, -- 151: ld x9, 24(a0)
  0x0895b423, -- 152: sd x9, 136(a1)
  0x43f4d493, -- 153: srai x9, x9, 63
  0x0895b823, -- 154: sd x9, 144(a1)
  0x0895bc23, -- 155: sd x9, 152(a1)
  0x0a95b023, -- 156: sd x9, 160(a1)
  0x00650533, -- 157: add a0, a0, x6
  0x00053483, -- 158: ld x9, 0(a0)
  0x0a95b423, -- 159: sd x9, 168(a1)
  0x00853483, -- 160: ld x9, 8(a0)
  0x0a95b823, -- 161: sd x9, 176(a1)
  0x01053483, -- 162: ld x9, 16(a0)
  0x0a95bc23, -- 163: sd x9, 184(a1)
  0x01853483, -- 164: ld x9, 24(a0)
  0x0c95b023, -- 165: sd x9, 192(a1)
  0x43f4d493, -- 166: srai x9, x9, 63
  0x0c95b423, -- 167: sd x9, 200(a1)
  0x0c95b823, -- 168: sd x9, 208(a1)
  0x0c95bc23, -- 169: sd x9, 216(a1)
  0x00650533, -- 170: add a0, a0, x6
  0x00053483, -- 171: ld x9, 0(a0)
  0x0e95b023, -- 172: sd x9, 224(a1)
  0x00853483, -- 173: ld x9, 8(a0)
  0x0e95b423, -- 174: sd x9, 232(a1)
  0x01053483, -- 175: ld x9, 16(a0)
  0x0e95b823, -- 176: sd x9, 240(a1)
  0x01853483, -- 177: ld x9, 24(a0)
  0x0e95bc23, -- 178: sd x9, 248(a1)
  0x43f4d493, -- 179: srai x9, x9, 63
  0x1095b023, -- 180: sd x9, 256(a1)
  0x1095b423, -- 181: sd x9, 264(a1)
  0x1095b823, -- 182: sd x9, 272(a1)
  0x00650533, -- 183: add a0, a0, x6
  0x00053483, -- 184: ld x9, 0(a0)
  0x1095bc23, -- 185: sd x9, 280(a1)
  0x00853483, -- 186: ld x9, 8(a0)
  0x1295b023, -- 187: sd x9, 288(a1)
  0x01053483, -- 188: ld x9, 16(a0)
  0x1295b423, -- 189: sd x9, 296(a1)
  0x01853483, -- 190: ld x9, 24(a0)
  0x1295b823, -- 191: sd x9, 304(a1)
  0x43f4d493, -- 192: srai x9, x9, 63
  0x1295bc23, -- 193: sd x9, 312(a1)
  0x1495b023, -- 194: sd x9, 320(a1)
  0x1495b423, -- 195: sd x9, 328(a1)
  0x00650533, -- 196: add a0, a0, x6
  0x00053483, -- 197: ld x9, 0(a0)
  0x1495b823, -- 198: sd x9, 336(a1)
  0x00853483, -- 199: ld x9, 8(a0)
  0x1495bc23, -- 200: sd x9, 344(a1)
  0x01053483, -- 201: ld x9, 16(a0)
  0x1695b023, -- 202: sd x9, 352(a1)
  0x01853483, -- 203: ld x9, 24(a0)
  0x1695b423, -- 204: sd x9, 360(a1)
  0x43f4d493, -- 205: srai x9, x9, 63
  0x1695b823, -- 206: sd x9, 368(a1)
  0x1695bc23, -- 207: sd x9, 376(a1)
  0x1895b023, -- 208: sd x9, 384(a1)
  0x00650533, -- 209: add a0, a0, x6
  0x00053483, -- 210: ld x9, 0(a0)
  0x1895b423, -- 211: sd x9, 392(a1)
  0x00853483, -- 212: ld x9, 8(a0)
  0x1895b823, -- 213: sd x9, 400(a1)
  0x01053483, -- 214: ld x9, 16(a0)
  0x1895bc23, -- 215: sd x9, 408(a1)
  0x01853483, -- 216: ld x9, 24(a0)
  0x1a95b023, -- 217: sd x9, 416(a1)
  0x43f4d493, -- 218: srai x9, x9, 63
  0x1a95b423, -- 219: sd x9, 424(a1)
  0x1a95b823, -- 220: sd x9, 432(a1)
  0x1a95bc23, -- 221: sd x9, 440(a1)
  0x00650533, -- 222: add a0, a0, x6
  0x00053483, -- 223: ld x9, 0(a0)
  0x1c95b023, -- 224: sd x9, 448(a1)
  0x00853483, -- 225: ld x9, 8(a0)
  0x1c95b423, -- 226: sd x9, 456(a1)
  0x01053483, -- 227: ld x9, 16(a0)
  0x1c95b823, -- 228: sd x9, 464(a1)
  0x01853483, -- 229: ld x9, 24(a0)
  0x1c95bc23, -- 230: sd x9, 472(a1)
  0x43f4d493, -- 231: srai x9, x9, 63
  0x1e95b023, -- 232: sd x9, 480(a1)
  0x1e95b423, -- 233: sd x9, 488(a1)
  0x1e95b823, -- 234: sd x9, 496(a1)
  0x00650533, -- 235: add a0, a0, x6
  0x00053483, -- 236: ld x9, 0(a0)
  0x1e95bc23, -- 237: sd x9, 504(a1)
  0x00853483, -- 238: ld x9, 8(a0)
  0x2095b023, -- 239: sd x9, 512(a1)
  0x01053483, -- 240: ld x9, 16(a0)
  0x2095b423, -- 241: sd x9, 520(a1)
  0x01853483, -- 242: ld x9, 24(a0)
  0x2095b823, -- 243: sd x9, 528(a1)
  0x43f4d493, -- 244: srai x9, x9, 63
  0x2095bc23, -- 245: sd x9, 536(a1)
  0x2295b023, -- 246: sd x9, 544(a1)
  0x2295b423, -- 247: sd x9, 552(a1)
  0x00650533, -- 248: add a0, a0, x6
  0x00053483, -- 249: ld x9, 0(a0)
  0x2295b823, -- 250: sd x9, 560(a1)
  0x00853483, -- 251: ld x9, 8(a0)
  0x2295bc23, -- 252: sd x9, 568(a1)
  0x01053483, -- 253: ld x9, 16(a0)
  0x2495b023, -- 254: sd x9, 576(a1)
  0x01853483, -- 255: ld x9, 24(a0)
  0x2495b423, -- 256: sd x9, 584(a1)
  0x43f4d493, -- 257: srai x9, x9, 63
  0x2495b823, -- 258: sd x9, 592(a1)
  0x2495bc23, -- 259: sd x9, 600(a1)
  0x2695b023, -- 260: sd x9, 608(a1)
  0x00650533, -- 261: add a0, a0, x6
  0x00053483, -- 262: ld x9, 0(a0)
  0x2695b423, -- 263: sd x9, 616(a1)
  0x00853483, -- 264: ld x9, 8(a0)
  0x2695b823, -- 265: sd x9, 624(a1)
  0x01053483, -- 266: ld x9, 16(a0)
  0x2695bc23, -- 267: sd x9, 632(a1)
  0x01853483, -- 268: ld x9, 24(a0)
  0x2895b023, -- 269: sd x9, 640(a1)
  0x43f4d493, -- 270: srai x9, x9, 63
  0x2895b423, -- 271: sd x9, 648(a1)
  0x2895b823, -- 272: sd x9, 656(a1)
  0x2895bc23, -- 273: sd x9, 664(a1)
  0x00650533, -- 274: add a0, a0, x6
  0x00053483, -- 275: ld x9, 0(a0)
  0x2a95b023, -- 276: sd x9, 672(a1)
  0x00853483, -- 277: ld x9, 8(a0)
  0x2a95b423, -- 278: sd x9, 680(a1)
  0x01053483, -- 279: ld x9, 16(a0)
  0x2a95b823, -- 280: sd x9, 688(a1)
  0x01853483, -- 281: ld x9, 24(a0)
  0x2a95bc23, -- 282: sd x9, 696(a1)
  0x43f4d493, -- 283: srai x9, x9, 63
  0x2c95b023, -- 284: sd x9, 704(a1)
  0x2c95b423, -- 285: sd x9, 712(a1)
  0x2c95b823, -- 286: sd x9, 720(a1)
  0x00650533, -- 287: add a0, a0, x6
  0x00053483, -- 288: ld x9, 0(a0)
  0x2c95bc23, -- 289: sd x9, 728(a1)
  0x00853483, -- 290: ld x9, 8(a0)
  0x2e95b023, -- 291: sd x9, 736(a1)
  0x01053483, -- 292: ld x9, 16(a0)
  0x2e95b423, -- 293: sd x9, 744(a1)
  0x01853483, -- 294: ld x9, 24(a0)
  0x2e95b823, -- 295: sd x9, 752(a1)
  0x43f4d493, -- 296: srai x9, x9, 63
  0x2e95bc23, -- 297: sd x9, 760(a1)
  0x3095b023, -- 298: sd x9, 768(a1)
  0x3095b423, -- 299: sd x9, 776(a1)
  0x00650533, -- 300: add a0, a0, x6
  0x00053483, -- 301: ld x9, 0(a0)
  0x3095b823, -- 302: sd x9, 784(a1)
  0x00853483, -- 303: ld x9, 8(a0)
  0x3095bc23, -- 304: sd x9, 792(a1)
  0x01053483, -- 305: ld x9, 16(a0)
  0x3295b023, -- 306: sd x9, 800(a1)
  0x01853483, -- 307: ld x9, 24(a0)
  0x3295b423, -- 308: sd x9, 808(a1)
  0x43f4d493, -- 309: srai x9, x9, 63
  0x3295b823, -- 310: sd x9, 816(a1)
  0x3295bc23, -- 311: sd x9, 824(a1)
  0x3495b023, -- 312: sd x9, 832(a1)
  0x00650533, -- 313: add a0, a0, x6
  0x00053483, -- 314: ld x9, 0(a0)
  0x3495b423, -- 315: sd x9, 840(a1)
  0x00853483, -- 316: ld x9, 8(a0)
  0x3495b823, -- 317: sd x9, 848(a1)
  0x01053483, -- 318: ld x9, 16(a0)
  0x3495bc23, -- 319: sd x9, 856(a1)
  0x01853483, -- 320: ld x9, 24(a0)
  0x3695b023, -- 321: sd x9, 864(a1)
  0x43f4d493, -- 322: srai x9, x9, 63
  0x3695b423, -- 323: sd x9, 872(a1)
  0x3695b823, -- 324: sd x9, 880(a1)
  0x3695bc23, -- 325: sd x9, 888(a1)
  0x00650533, -- 326: add a0, a0, x6
  0x38058593, -- 327: addi a1, a1, 896
  0xcb259ee3, -- 328: bne a1, x18, main
  0x04f58063, -- 329: beq a1, a5, fin [tail0]
  0x00053483, -- 330: ld x9, 0(a0) [tail]
  0x0095b023, -- 331: sd x9, 0(a1)
  0x00853483, -- 332: ld x9, 8(a0)
  0x0095b423, -- 333: sd x9, 8(a1)
  0x01053483, -- 334: ld x9, 16(a0)
  0x0095b823, -- 335: sd x9, 16(a1)
  0x01853483, -- 336: ld x9, 24(a0)
  0x0095bc23, -- 337: sd x9, 24(a1)
  0x43f4d493, -- 338: srai x9, x9, 63
  0x0295b023, -- 339: sd x9, 32(a1)
  0x0295b423, -- 340: sd x9, 40(a1)
  0x0295b823, -- 341: sd x9, 48(a1)
  0x00650533, -- 342: add a0, a0, x6
  0x03858593, -- 343: addi a1, a1, 56
  0xfcf594e3, -- 344: bne a1, a5, tail
  0x00100293, -- 345: addi t0, zero, 1 [fin]
  0x00000513, -- 346: addi a0, zero, 0
  0x00000073  -- 347: ecall
], []⟩

private abbrev word := BitVec.ofNat 64
private def source (n mi row limb : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + row * (n * mi) + limb)
private def destination (n mi mo row limb : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + n * (n * mi)) + 8 * (row * mo + limb)

def padded (input : Nat → Nat → Word) (mi row limb : Nat) : Word :=
  if limb < mi then input row limb else (input row (mi - 1)).sshiftRight 63

private structure Sizes (n mi mo : Nat) : Prop where
  npos : 0 < n
  nmax : n ≤ 1024
  ipos : 0 < mi
  imax : mi ≤ 5
  order : mi < mo
  omax : mo ≤ 9

private theorem source_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb ≤ mi) :
    source n mi row limb ≤ destination n mi mo 0 0 := by
  have ir : mi ≤ n * mi := Nat.le_mul_of_pos_left _ sizes.npos
  have rows := Nat.mul_le_mul_right (n * mi) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at rows
  unfold source destination
  omega

private theorem source_strict_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb < mi) :
    source n mi row limb + 8 ≤ destination n mi mo 0 0 := by
  have ir : mi ≤ n * mi := Nat.le_mul_of_pos_left _ sizes.npos
  have rows := Nat.mul_le_mul_right (n * mi) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at rows
  unfold source destination
  omega

private theorem destination_bounds_le {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row ≤ n) (hl : limb ≤ mo) :
    destination n mi mo row limb + 8 ≤ MEMORY_BYTES := by
  have nn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul sizes.nmax sizes.nmax
  have nni : n * (n * mi) ≤ 1024 * 1024 * 5 := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul nn sizes.imax
  have no : n * mo ≤ 1024 * 9 := Nat.mul_le_mul sizes.nmax sizes.omax
  have rows : row * mo ≤ n * mo := Nat.mul_le_mul_right mo hr
  have hl9 : limb ≤ 9 := le_trans hl sizes.omax
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE
  omega

private theorem destination_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb < mo) :
    destination n mi mo row limb + 8 ≤ MEMORY_BYTES :=
  destination_bounds_le sizes (le_of_lt hr) (le_of_lt hl)

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem source_destination_ne {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hj : j < n) (hli : li < mi) (hlj : lj < mo) :
    word (source n mi i li) ≠ word (destination n mi mo j lj) := by
  have sep := source_strict_bounds sizes hi hli
  have finish := destination_bounds sizes hj hlj
  have order : destination n mi mo 0 0 ≤ destination n mi mo j lj := by
    unfold destination; omega
  unfold MEMORY_BYTES at finish
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem destination_ne {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hj : j < n) (hli : li < mo) (hlj : lj < mo)
    (different : i ≠ j ∨ li ≠ lj) :
    word (destination n mi mo i li) ≠ word (destination n mi mo j lj) := by
  have bi := destination_bounds sizes hi hli
  have bj := destination_bounds sizes hj hlj
  unfold MEMORY_BYTES at bi bj
  apply encoded_ne (by omega) (by omega)
  intro same
  by_cases rows : i = j
  · subst j; unfold destination at same; omega
  · rcases lt_or_gt_of_ne rows with h | h
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at step
      unfold destination at same; omega
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at step
      unfold destination at same; omega

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private structure CopyAccess (n mi mo : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ row < n, ∀ limb < mi,
    regions.permits image (word (source n mi row limb)).toNat 8 false = true
  store : ∀ row < n, ∀ limb < mo,
    regions.permits image (word (destination n mi mo row limb)).toNat 8 true = true

private structure MemoryReady (n mi mo : Nat) (input : Nat → Nat → Word)
    (row upto : Nat) (s : State) : Prop where
  inputs : ∀ i < n, ∀ limb < mi, s.getMem (word (source n mi i limb)) = input i limb
  outputs : ∀ i < n, ∀ limb < mo, (i < row ∨ i = row ∧ limb < upto) →
    s.getMem (word (destination n mi mo i limb)) = padded input mi i limb

private theorem MemoryReady.congr {n mi mo row upto : Nat} {input : Nat → Nat → Word}
    {s t : State} (ready : MemoryReady n mi mo input row upto s)
    (mem : ∀ a, t.getMem a = s.getMem a) : MemoryReady n mi mo input row upto t := by
  constructor
  · intro i hi limb hl; rw [mem]; exact ready.inputs i hi limb hl
  · intro i hi limb hl before; rw [mem]; exact ready.outputs i hi limb hl before

private theorem MemoryReady.store {n mi mo row upto : Nat} {input : Nat → Nat → Word}
    {s t : State} (sizes : Sizes n mi mo) (hr : row < n) (hu : upto < mo)
    (ready : MemoryReady n mi mo input row upto s)
    (mem : ∀ a, t.getMem a = if a = word (destination n mi mo row upto)
      then padded input mi row upto else s.getMem a) :
    MemoryReady n mi mo input row (upto + 1) t := by
  constructor
  · intro i hi limb hl
    rw [mem, if_neg (source_destination_ne sizes hi hr hl hu), ready.inputs i hi limb hl]
  · intro i hi limb hl before
    by_cases same : i = row ∧ limb = upto
    · rcases same with ⟨rfl, rfl⟩; rw [mem, if_pos rfl]
    · have ne : i ≠ row ∨ limb ≠ upto := by omega
      rw [mem, if_neg (destination_ne sizes hi hr hl hu ne)]
      exact ready.outputs i hi limb hl (by omega)

private theorem MemoryReady.advance {n mi mo row : Nat} {input : Nat → Nat → Word}
    {s : State} (ready : MemoryReady n mi mo input row mo s) :
    MemoryReady n mi mo input (row + 1) 0 s := by
  refine ⟨ready.inputs, ?_⟩
  intro i hi limb hl before
  exact ready.outputs i hi limb hl (by omega)

/-! ## Machine-level building blocks -/

deriving instance DecidableEq for Instruction

private def pcw (c : Nat) : Word := word (4096 + 4 * c)

/-- The branch offset from the instruction at index `c` to the instruction at index `tgt`. -/
private def offOf (c tgt : Nat) : BitVec 13 := BitVec.ofInt 13 (4 * ((tgt : Int) - (c : Int)))

/-- Instruction `i` sits at code index `c` of the image. -/
private def Code (c : Nat) (i : Instr) : Prop :=
  c < 348 ∧ (image.code[c]?).bind decodeInstruction = some (.base i)

private instance (c : Nat) (i : Instr) : Decidable (Code c i) := by
  unfold Code; infer_instance

private theorem pcw_succ (c : Nat) : pcw c + 4 = pcw (c + 1) := by
  unfold pcw word
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  apply congrArg
  omega

private theorem shr4 (k : Nat) (h : k < 2 ^ 64) : word k >>> 4 = word (k / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [Nat.shiftRight_eq_div_pow]
  have : k / 16 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]

private theorem shr3 (k : Nat) (h : k < 2 ^ 64) : word k >>> 3 = word (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [Nat.shiftRight_eq_div_pow]
  have : k / 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]

private theorem twoPow_eq (s : Nat) : BitVec.twoPow 64 s = word (2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

private theorem shl_ofNat (x s : Nat) : word x <<< s = word (x * 2 ^ s) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, twoPow_eq, ← BitVec.ofNat_mul]

/-- What a one-instruction step did to the machine state. -/
private structure Effect (s t : State) (rd : Reg) (v : Word) (pc : Word) : Prop where
  pc : t.pc = pc
  val : rd ≠ .x0 → t.getReg rd = v
  other : ∀ r, r ≠ rd → t.getReg r = s.getReg r
  mem : ∀ a, t.getMem a = s.getMem a

private theorem effect_reg (s : State) (rd : Reg) (v : Word) :
    Effect s ((s.setReg rd v).setPC (s.pc + 4)) rd v (s.pc + 4) := by
  refine ⟨rfl, fun h => ?_, fun r h => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq h
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · cases rd <;> rfl

private theorem fetch_code {s : State} {c : Nat} {i : Instr} (hc : Code c i)
    (pc : s.pc = pcw c) : fetch image s = some (.base i) :=
  fetch_of_code image s c (.base i) (by have := hc.1; omega) pc hc.2

private theorem do_alu {s : State} {c : Nat} {i : Instr} {rd : Reg} {v : Word}
    {regions : MemoryRegions}
    (hc : Code c i) (pc : s.pc = pcw c)
    (allowed : instructionMemoryAllowed (some regions) image s (.base i) = true)
    (stepped : ordinaryStep s (.base i) = some (execInstrBr s i))
    (cyc : instructionCycles (.base i) = 1)
    (sem : execInstrBr s i = (s.setReg rd v).setPC (s.pc + 4)) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ Effect s t rd v (pcw (c + 1)) := by
  refine ⟨execInstrBr s i, ?_, ?_⟩
  · have g := GuardedRuns.ordinary (fetch_code hc pc) allowed stepped
    rwa [cyc] at g
  · have e : Effect s (execInstrBr s i) rd v (s.pc + 4) := by
      rw [sem]; exact effect_reg s rd v
    have : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [← this]; exact e

private theorem do_beq {s : State} {c tgt : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    {regions : MemoryRegions}
    (hc : Code c (.BEQ rs1 rs2 off)) (pc : s.pc = pcw c)
    (target : pcw c + signExtend13 off = pcw tgt) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧
      t.pc = (if s.getReg rs1 = s.getReg rs2 then pcw tgt else pcw (c + 1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have key : execInstrBr s (.BEQ rs1 rs2 off) = if s.getReg rs1 == s.getReg rs2
      then s.setPC (s.pc + signExtend13 off) else s.setPC (s.pc + 4) := rfl
  refine ⟨execInstrBr s (.BEQ rs1 rs2 off), GuardedRuns.ordinary (fetch_code hc pc) rfl rfl,
    ?_, ?_, ?_⟩
  · have h1 : s.pc + signExtend13 off = pcw tgt := by rw [pc]; exact target
    have h2 : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [key]
    by_cases h : s.getReg rs1 = s.getReg rs2
    · rw [if_pos (beq_iff_eq.mpr h), if_pos h]; exact h1
    · rw [if_neg (by simpa using h), if_neg h]; exact h2
  · intro r
    rw [key]
    split <;> simp
  · intro a
    rw [key]
    split <;> rfl

private theorem do_bne {s : State} {c tgt : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    {regions : MemoryRegions}
    (hc : Code c (.BNE rs1 rs2 off)) (pc : s.pc = pcw c)
    (target : pcw c + signExtend13 off = pcw tgt) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧
      t.pc = (if s.getReg rs1 = s.getReg rs2 then pcw (c + 1) else pcw tgt) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have key : execInstrBr s (.BNE rs1 rs2 off) = if s.getReg rs1 != s.getReg rs2
      then s.setPC (s.pc + signExtend13 off) else s.setPC (s.pc + 4) := rfl
  refine ⟨execInstrBr s (.BNE rs1 rs2 off), GuardedRuns.ordinary (fetch_code hc pc) rfl rfl,
    ?_, ?_, ?_⟩
  · have h1 : s.pc + signExtend13 off = pcw tgt := by rw [pc]; exact target
    have h2 : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [key]
    by_cases h : s.getReg rs1 = s.getReg rs2
    · rw [if_neg (by simp [h]), if_pos h]; exact h2
    · rw [if_pos (bne_iff_ne.mpr h), if_neg h]; exact h1
  · intro r
    rw [key]
    split <;> simp
  · intro a
    rw [key]
    split <;> rfl

private theorem do_ld {s : State} {c : Nat} {rd rs1 : Reg} {off : BitVec 12}
    {regions : MemoryRegions}
    (hc : Code c (.LD rd rs1 off)) (pc : s.pc = pcw c)
    (perm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true)
    (valid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧
      Effect s t rd (s.getMem (s.getReg rs1 + signExtend12 off)) (pcw (c + 1)) := by
  have step : ordinaryStep s (.base (.LD rd rs1 off)) = some (execInstrBr s (.LD rd rs1 off)) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then _ else none) = _
    rw [valid]; rfl
  have g : GuardedRuns regions image s (execInstrBr s (.LD rd rs1 off)) 1 1 :=
    GuardedRuns.ordinary (fetch_code hc pc) perm step
  refine ⟨_, g, ?_⟩
  have e : Effect s (execInstrBr s (.LD rd rs1 off)) rd
      (s.getMem (s.getReg rs1 + signExtend12 off)) (s.pc + 4) := effect_reg s rd _
  have : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
  rw [← this]; exact e

private theorem do_sd {s : State} {c : Nat} {rs1 rs2 : Reg} {off : BitVec 12}
    {regions : MemoryRegions}
    (hc : Code c (.SD rs1 rs2 off)) (pc : s.pc = pcw c)
    (perm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true)
    (valid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw (c + 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg rs1 + signExtend12 off then s.getReg rs2
        else s.getMem a) := by
  have step : ordinaryStep s (.base (.SD rs1 rs2 off)) = some (execInstrBr s (.SD rs1 rs2 off)) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then _ else none) = _
    rw [valid]; rfl
  have g : GuardedRuns regions image s (execInstrBr s (.SD rs1 rs2 off)) 1 1 :=
    GuardedRuns.ordinary (fetch_code hc pc) perm step
  refine ⟨_, g, ?_, ?_, ?_⟩
  · have : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [← this]; rfl
  · intro r; cases r <;> rfl
  · intro a
    change (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).getMem a = _
    simp [MachineState.getMem, MachineState.setMem]

private theorem dest_ne {n mi mo a b : Nat} (sizes : Sizes n mi mo) (ha : a ≤ n) (hb : b ≤ n)
    (h : a ≠ b) : word (destination n mi mo a 0) ≠ word (destination n mi mo b 0) := by
  have bi := destination_bounds_le sizes ha (Nat.zero_le mo)
  have bj := destination_bounds_le sizes hb (Nat.zero_le mo)
  unfold MEMORY_BYTES at bi bj
  apply encoded_ne (by omega) (by omega)
  intro same
  apply h
  unfold destination at same
  have hmo : 0 < mo := lt_trans sizes.ipos sizes.order
  have : a * mo = b * mo := by omega
  exact Nat.eq_of_mul_eq_mul_right hmo this

private theorem dest_eq_iff {n mi mo a b : Nat} (sizes : Sizes n mi mo) (ha : a ≤ n) (hb : b ≤ n) :
    word (destination n mi mo a 0) = word (destination n mi mo b 0) ↔ a = b :=
  ⟨fun h => by_contra fun ne => dest_ne sizes ha hb ne h, fun h => by rw [h]⟩

/-! ## Limb steps -/

private theorem load_step {n mi mo row l c : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hl : l < mi)
    (hc : Code c (.LD .x9 .x10 (BitVec.ofNat 12 (8 * l))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * l)) = word (8 * l))
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row 0))
    (mem : MemoryReady n mi mo input row l s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ Effect s t .x9 (input row l) (pcw (c + 1)) := by
  have addr : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * l)) =
      word (source n mi row l) := by
    rw [hse, src, ← BitVec.ofNat_add]; apply congrArg word; unfold source; omega
  have sep := source_strict_bounds sizes hr hl
  have zeroBound := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
  have valid : accessValid (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * l))) 8 = true := by
    rw [addr]; apply access_word (by omega)
    unfold source DIMENSION_INPUT_BASE; omega
  have perm : regions.permits image
      (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * l))).toNat 8 false = true := by
    rw [addr]; exact access.load row hr l hl
  obtain ⟨t, g, e⟩ := do_ld hc pc perm valid
  rw [addr, mem.inputs row hr l hl] at e
  exact ⟨t, g, e⟩

private theorem store_step {n mi mo row l c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hl : l < mo)
    (hc : Code c (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * l))))
    (hse : signExtend12 (BitVec.ofNat 12 (off + 8 * l)) = word (off + 8 * l))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (dst : s.getReg .x11 = word D)
    (x9 : s.getReg .x9 = padded input mi row l)
    (mem : MemoryReady n mi mo input row l s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw (c + 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemoryReady n mi mo input row (l + 1) t := by
  have addr : s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * l)) =
      word (destination n mi mo row l) := by
    rw [hse, dst, ← BitVec.ofNat_add]; apply congrArg word
    unfold destination at hD ⊢; omega
  have bound := destination_bounds sizes hr hl
  have valid : accessValid (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * l))) 8
      = true := by
    rw [addr]; apply access_word bound
    unfold destination DIMENSION_INPUT_BASE; omega
  have perm : regions.permits image
      (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * l))).toNat 8 true = true := by
    rw [addr]; exact access.store row hr l hl
  obtain ⟨t, g, pcn, regs, mems⟩ := do_sd hc pc perm valid
  refine ⟨t, g, pcn, regs, MemoryReady.store sizes hr hl mem ?_⟩
  intro a
  rw [mems a, addr, x9]

/-! ## One row -/

/-- The straight-line code of one row starting at index `c`: copy `mi` limbs, extend the sign,
store the remaining `mo - mi` limbs and advance the source pointer. Output stores use offset
`off` from the destination register. -/
private def BodyCode (c mi mo off : Nat) : Prop :=
  (∀ l < mi, Code (c + 2 * l) (.LD .x9 .x10 (BitVec.ofNat 12 (8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (8 * l)) = word (8 * l) ∧
      Code (c + 2 * l + 1) (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * l)) = word (off + 8 * l)) ∧
  Code (c + 2 * mi) (.SRAI .x9 .x9 63) ∧
  (∀ l < mo - mi, Code (c + 2 * mi + 1 + l)
        (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (mi + l)))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * (mi + l))) = word (off + 8 * (mi + l))) ∧
  Code (c + mi + mo + 1) (.ADD .x10 .x10 .x6)

private instance (c mi mo off : Nat) : Decidable (BodyCode c mi mo off) := by
  unfold BodyCode; infer_instance

private theorem copy_pairs {n mi mo row c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n)
    (code : ∀ l < mi, Code (c + 2 * l) (.LD .x9 .x10 (BitVec.ofNat 12 (8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (8 * l)) = word (8 * l) ∧
      Code (c + 2 * l + 1) (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * l)) = word (off + 8 * l))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row 0))
    (dst : s.getReg .x11 = word D) (mem : MemoryReady n mi mo input row 0 s)
    (k : Nat) (hk : k ≤ mi) :
    ∃ t, GuardedRuns regions image s t (2 * k) (2 * k) ∧ t.pc = pcw (c + 2 * k) ∧
      (∀ r, r ≠ .x9 → t.getReg r = s.getReg r) ∧
      (0 < k → t.getReg .x9 = input row (k - 1)) ∧ MemoryReady n mi mo input row k t := by
  induction k with
  | zero =>
    exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ _ => rfl,
      fun h => absurd h (lt_irrefl 0), mem⟩
  | succ k ih =>
    obtain ⟨m, g1, pcm, frame, _, memm⟩ := ih (by omega)
    obtain ⟨hld, hse1, hsd, hse2⟩ := code k (by omega)
    have srcm : m.getReg .x10 = word (source n mi row 0) := by
      rw [frame _ (by decide), src]
    have dstm : m.getReg .x11 = word D := by rw [frame _ (by decide), dst]
    obtain ⟨m1, gl, el⟩ := load_step sizes access hr (by omega) hld hse1 pcm srcm memm
    have x9v : m1.getReg .x9 = padded input mi row k := by
      rw [el.val (by decide)]; simp [padded, show k < mi by omega]
    have dst1 : m1.getReg .x11 = word D := by rw [el.other _ (by decide), dstm]
    obtain ⟨m2, gs, pcs, regs2, mem2⟩ := store_step sizes access hr
      (by have := sizes.order; omega) hsd hse2 hD el.pc dst1 x9v (memm.congr el.mem)
    have total := (g1.thenDo gl).thenDo gs
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at total
    refine ⟨m2, total, ?_, ?_, ?_, mem2⟩
    · rw [pcs, show c + 2 * k + 1 + 1 = c + 2 * (k + 1) by omega]
    · intro r hr9; rw [regs2, el.other r hr9, frame r hr9]
    · intro _; rw [regs2, x9v]; simp [padded, show k < mi by omega]

private theorem pad_stores {n mi mo row c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n)
    (code : ∀ l < mo - mi, Code (c + l) (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (mi + l)))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * (mi + l))) = word (off + 8 * (mi + l)))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (dst : s.getReg .x11 = word D)
    (x9 : s.getReg .x9 = (input row (mi - 1)).sshiftRight 63)
    (mem : MemoryReady n mi mo input row mi s) (k : Nat) (hk : k ≤ mo - mi) :
    ∃ t, GuardedRuns regions image s t k k ∧ t.pc = pcw (c + k) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemoryReady n mi mo input row (mi + k) t := by
  induction k with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ => rfl, by simpa using mem⟩
  | succ k ih =>
    obtain ⟨m, g1, pcm, frame, memm⟩ := ih (by omega)
    obtain ⟨hsd, hse⟩ := code k (by omega)
    have x9m : m.getReg .x9 = padded input mi row (mi + k) := by
      rw [frame, x9]; simp [padded]
    have dstm : m.getReg .x11 = word D := by rw [frame, dst]
    obtain ⟨m2, gs, pcs, regs2, mem2⟩ := store_step (l := mi + k) sizes access hr
      (by omega) hsd hse hD pcm dstm x9m memm
    refine ⟨m2, g1.thenDo gs, ?_, fun r => by rw [regs2, frame], mem2⟩
    exact pcs

private theorem row_body {n mi mo row c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (code : BodyCode c mi mo off) (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row 0))
    (dst : s.getReg .x11 = word D) (stride : s.getReg .x6 = word (8 * (n * mi)))
    (mem : MemoryReady n mi mo input row 0 s) :
    ∃ t, GuardedRuns regions image s t (mi + mo + 2) (mi + mo + 2) ∧
      t.pc = pcw (c + (mi + mo + 2)) ∧
      (∀ r, r ≠ .x9 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      t.getReg .x10 = word (source n mi (row + 1) 0) ∧
      MemoryReady n mi mo input (row + 1) 0 t := by
  obtain ⟨hcopy, hsrai, hpad, hadd⟩ := code
  have order := sizes.order
  obtain ⟨m, g1, pcm, frame1, x9m, memm⟩ :=
    copy_pairs sizes access hr hcopy hD pc src dst mem mi (le_refl mi)
  obtain ⟨m1, g2, e2⟩ := do_alu (regions := regions) (i := .SRAI .x9 .x9 63) (rd := .x9) hsrai pcm rfl rfl rfl rfl
  have x9s : m1.getReg .x9 = (input row (mi - 1)).sshiftRight 63 := by
    rw [e2.val (by decide), x9m sizes.ipos]; rfl
  have dst1 : m1.getReg .x11 = word D := by
    rw [e2.other _ (by decide), frame1 _ (by decide), dst]
  obtain ⟨m2, g3, pc3, regs3, mem3⟩ := pad_stores sizes access hr hpad hD e2.pc dst1 x9s
    (memm.congr e2.mem) (mo - mi) (le_refl _)
  have endIndex : mi + (mo - mi) = mo := by omega
  rw [endIndex] at mem3
  have pc3' : m2.pc = pcw (c + mi + mo + 1) := by
    rw [pc3, show c + 2 * mi + 1 + (mo - mi) = c + mi + mo + 1 by omega]
  obtain ⟨m3, g4, e4⟩ := do_alu (regions := regions) (i := .ADD .x10 .x10 .x6) (rd := .x10)
    hadd pc3' rfl rfl rfl rfl
  have src2 : m2.getReg .x10 = word (source n mi row 0) := by
    rw [regs3, e2.other _ (by decide), frame1 _ (by decide), src]
  have str2 : m2.getReg .x6 = word (8 * (n * mi)) := by
    rw [regs3, e2.other _ (by decide), frame1 _ (by decide), stride]
  have total := ((g1.thenDo g2).thenDo g3).thenDo g4
  rw [show 2 * mi + 1 + (mo - mi) + 1 = mi + mo + 2 by omega] at total
  refine ⟨m3, total, ?_, ?_, ?_, ?_⟩
  · rw [e4.pc, show c + mi + mo + 1 + 1 = c + (mi + mo + 2) by omega]
  · intro r h9 h10
    rw [e4.other r h10, regs3 r, e2.other r h9, frame1 r h9]
  · rw [e4.val (by decide), src2, str2, ← BitVec.ofNat_add]
    apply congrArg word; unfold source; ring
  · exact mem3.advance.congr (fun a => e4.mem a)


/-! ## Loops -/

private theorem block_rows {n mi mo row0 c m : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hm : row0 + m ≤ n)
    (code : ∀ j < m, BodyCode (c + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row0 0))
    (dst : s.getReg .x11 = word (destination n mi mo row0 0))
    (stride : s.getReg .x6 = word (8 * (n * mi)))
    (mem : MemoryReady n mi mo input row0 0 s) (j : Nat) (hj : j ≤ m) :
    ∃ t, GuardedRuns regions image s t ((mi + mo + 2) * j) ((mi + mo + 2) * j) ∧
      t.pc = pcw (c + (mi + mo + 2) * j) ∧
      (∀ r, r ≠ .x9 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      t.getReg .x10 = word (source n mi (row0 + j) 0) ∧
      MemoryReady n mi mo input (row0 + j) 0 t := by
  induction j with
  | zero =>
    exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ _ _ => rfl,
      by simpa using src, by simpa using mem⟩
  | succ j ih =>
    obtain ⟨t, g1, pct, frame, srct, memt⟩ := ih (by omega)
    have dstt : t.getReg .x11 = word (destination n mi mo row0 0) := by
      rw [frame _ (by decide) (by decide)]; exact dst
    have strt : t.getReg .x6 = word (8 * (n * mi)) := by
      rw [frame _ (by decide) (by decide)]; exact stride
    obtain ⟨t2, g2, pc2, frame2, src2, mem2⟩ := row_body (row := row0 + j) (off := 8 * mo * j)
      (D := destination n mi mo row0 0) sizes access (by omega) (code j (by omega))
      (by unfold destination; ring) pct srct dstt strt memt
    have e : (mi + mo + 2) * (j + 1) = (mi + mo + 2) * j + (mi + mo + 2) := Nat.mul_succ _ _
    refine ⟨t2, ?_, ?_, ?_, src2, mem2⟩
    · rw [e]; exact g1.thenDo g2
    · rw [pc2, e, Nat.add_assoc]
    · intro r h9 h10; rw [frame2 r h9 h10, frame r h9 h10]

/-- The state at the head of a row loop: `row` rows are done, the loop runs until `stop`. -/
private structure Head (n mi mo stop head exit row : Nat) (er : Reg)
    (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = pcw (if row < stop then head else exit)
  stride : s.getReg .x6 = word (8 * (n * mi))
  src : s.getReg .x10 = word (source n mi row 0)
  dst : s.getReg .x11 = word (destination n mi mo row 0)
  endOut : s.getReg .x15 = word (destination n mi mo n 0)
  stopReg : s.getReg er = word (destination n mi mo stop 0)
  memory : MemoryReady n mi mo input row 0 s

private theorem loop_step {n mi mo stop head exit row m : Nat} {er : Reg}
    {input : Nat → Nat → Word} {s : State} {regions : MemoryRegions}
    (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hm : 0 < m) (hstop : stop ≤ n) (hrow : row + m ≤ stop)
    (her : er ≠ .x9 ∧ er ≠ .x10 ∧ er ≠ .x11)
    (code : ∀ j < m, BodyCode (head + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (hadd : Code (head + (mi + mo + 2) * m) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * m))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * m)) = word (8 * mo * m))
    (hbne : Code (head + (mi + mo + 2) * m + 1)
      (.BNE .x11 er (offOf (head + (mi + mo + 2) * m + 1) head)))
    (htarget : pcw (head + (mi + mo + 2) * m + 1) +
      signExtend13 (offOf (head + (mi + mo + 2) * m + 1) head) = pcw head)
    (hexit : exit = head + (mi + mo + 2) * m + 2)
    (cur : Head n mi mo stop head exit row er input s) :
    ∃ next, GuardedRuns regions image s next ((mi + mo + 2) * m + 2) ((mi + mo + 2) * m + 2) ∧
      Head n mi mo stop head exit (row + m) er input next := by
  have pc0 : s.pc = pcw head := by rw [cur.pc, if_pos (by omega)]
  obtain ⟨t, g1, pc1, frame, src1, mem1⟩ := block_rows sizes access (by omega) code pc0
    cur.src cur.dst cur.stride cur.memory m (le_refl m)
  have dst1 : t.getReg .x11 = word (destination n mi mo row 0) := by
    rw [frame _ (by decide) (by decide)]; exact cur.dst
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * m)))
    (rd := .x11) hadd pc1 rfl rfl rfl rfl
  have dst2 : t2.getReg .x11 = word (destination n mi mo (row + m) 0) := by
    rw [e2.val (by decide), dst1, hse, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; ring
  have stop2 : t2.getReg er = word (destination n mi mo stop 0) := by
    rw [e2.other er her.2.2, frame er her.1 her.2.1]; exact cur.stopReg
  obtain ⟨t3, g3, pc3, regs3, mem3⟩ := do_bne (regions := regions) hbne e2.pc htarget
  refine ⟨t3, (g1.thenDo g2).thenDo g3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc3, dst2, stop2]
    by_cases more : row + m < stop
    · rw [if_neg (dest_ne sizes (by omega) hstop (by omega)), if_pos more]
    · have heq : row + m = stop := by omega
      rw [heq, if_pos rfl, if_neg (lt_irrefl stop)]
      congr 1; omega
  · rw [regs3, e2.other _ (by decide), frame _ (by decide) (by decide)]; exact cur.stride
  · rw [regs3, e2.other _ (by decide)]; exact src1
  · rw [regs3]; exact dst2
  · rw [regs3, e2.other _ (by decide), frame _ (by decide) (by decide)]; exact cur.endOut
  · rw [regs3]; exact stop2
  · exact mem1.congr (fun a => by rw [mem3, e2.mem])

private theorem loop_runs {n mi mo stop head exit row m : Nat} {er : Reg}
    {input : Nat → Nat → Word} {s : State} {regions : MemoryRegions}
    (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hm : 0 < m) (hstop : stop ≤ n)
    (her : er ≠ .x9 ∧ er ≠ .x10 ∧ er ≠ .x11)
    (code : ∀ j < m, BodyCode (head + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (hadd : Code (head + (mi + mo + 2) * m) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * m))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * m)) = word (8 * mo * m))
    (hbne : Code (head + (mi + mo + 2) * m + 1)
      (.BNE .x11 er (offOf (head + (mi + mo + 2) * m + 1) head)))
    (htarget : pcw (head + (mi + mo + 2) * m + 1) +
      signExtend13 (offOf (head + (mi + mo + 2) * m + 1) head) = pcw head)
    (hexit : exit = head + (mi + mo + 2) * m + 2)
    (cur : Head n mi mo stop head exit row er input s) (t : Nat) (ht : row + m * t ≤ stop) :
    ∃ f, GuardedRuns regions image s f (((mi + mo + 2) * m + 2) * t)
        (((mi + mo + 2) * m + 2) * t) ∧
      Head n mi mo stop head exit (row + m * t) er input f := by
  induction t with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using cur⟩
  | succ t ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨mid, g1, h1⟩ := ih (by omega)
    obtain ⟨next, g2, h2⟩ := loop_step sizes access hm hstop (by omega) her code hadd hse hbne
      htarget hexit h1
    refine ⟨next, ?_, ?_⟩
    · rw [Nat.mul_succ]; exact g1.thenDo g2
    · rw [Nat.mul_succ, ← Nat.add_assoc]; exact h2

/-! ## Entering and leaving the loops -/

private theorem epilogue {c : Nat} {s : State} {regions : MemoryRegions}
    (c1 : Code c (.ADDI .x5 .x0 (BitVec.ofNat 12 1)))
    (c2 : Code (c + 1) (.ADDI .x10 .x0 (BitVec.ofNat 12 0)))
    (c3 : Code (c + 2) .ECALL) (pc : s.pc = pcw c) :
    ∃ f, GuardedRuns regions image s f 2 2 ∧ fetch image f = some (.base .ECALL) ∧
      f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧ (∀ a, f.getMem a = s.getMem a) := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .ADDI .x5 .x0 (BitVec.ofNat 12 1))
    (rd := .x5) c1 pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .ADDI .x10 .x0 (BitVec.ofNat 12 0))
    (rd := .x10) c2 e1.pc rfl rfl rfl rfl
  refine ⟨t2, g1.thenDo g2, fetch_code c3 e2.pc, ?_, ?_, fun a => by rw [e2.mem, e1.mem]⟩
  · rw [e2.other .x5 (by decide), e1.val (by decide)]
    exact (by decide : (0#64 + signExtend12 (BitVec.ofNat 12 1) = 1))
  · rw [e2.val (by decide)]
    exact (by decide : (0#64 + signExtend12 (BitVec.ofNat 12 0) = 0))

/-- The program reaches its final `ECALL` after `T` cycles with all outputs written. -/
private def Reaches (n mi mo : Nat) (input : Nat → Nat → Word) (regions : MemoryRegions)
    (s : State) (T : Nat) : Prop :=
  ∃ f, GuardedRuns regions image s f T T ∧ f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧
    fetch image f = some (.base .ECALL) ∧ MemoryReady n mi mo input n 0 f

private theorem Reaches.prepend {n mi mo a T : Nat} {input : Nat → Nat → Word}
    {regions : MemoryRegions} {s t : State} (g : GuardedRuns regions image s t a a)
    (h : Reaches n mi mo input regions t T) : Reaches n mi mo input regions s (a + T) := by
  obtain ⟨f, g2, h5, h10, hf, hm⟩ := h
  exact ⟨f, g.thenDo g2, h5, h10, hf, hm⟩

private theorem Reaches.halt {n mi mo T : Nat} {input : Nat → Nat → Word}
    {regions : MemoryRegions} {s : State} (h : Reaches n mi mo input regions s T) (fuel : Nat)
    (hf : T + 1 ≤ fuel) :
    (execute image fuel s (some regions)).exit = .success ∧
      (∀ row < n, ∀ limb < mo,
        (execute image fuel s (some regions)).state.getMem (word (destination n mi mo row limb)) =
          padded input mi row limb) ∧
      (execute image fuel s (some regions)).cycles = T + 1 := by
  obtain ⟨f, g, h5, h10, hfetch, hm⟩ := h
  have halted := g.halt_success hfetch h5 h10 (fuel - T - 1)
  rw [show T + (fuel - T - 1 + 1) = fuel by omega] at halted
  rw [halted]
  exact ⟨rfl, fun i hi limb hl => hm.outputs i hi limb hl (Or.inl hi), rfl⟩

/-- Registers `a0`..`a5` and the input buffer, as the dispatch code leaves them. -/
private structure Ctx (n mi mo : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  src : s.getReg .x10 = word (source n mi 0 0)
  dst : s.getReg .x11 = word (destination n mi mo 0 0)
  cnt : s.getReg .x12 = word n
  inw : s.getReg .x13 = word mi
  outw : s.getReg .x14 = word mo
  endOut : s.getReg .x15 = word (destination n mi mo n 0)
  memory : MemoryReady n mi mo input 0 0 s

private theorem Ctx.eff {n mi mo : Nat} {input : Nat → Nat → Word} {s t : State} {rd : Reg}
    {v pc : Word} (ctx : Ctx n mi mo input s) (e : Effect s t rd v pc)
    (h : rd ≠ .x10 ∧ rd ≠ .x11 ∧ rd ≠ .x12 ∧ rd ≠ .x13 ∧ rd ≠ .x14 ∧ rd ≠ .x15 := by decide) :
    Ctx n mi mo input t := by
  obtain ⟨h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ctx.memory.congr e.mem⟩
  · rw [e.other _ (Ne.symm h10)]; exact ctx.src
  · rw [e.other _ (Ne.symm h11)]; exact ctx.dst
  · rw [e.other _ (Ne.symm h12)]; exact ctx.cnt
  · rw [e.other _ (Ne.symm h13)]; exact ctx.inw
  · rw [e.other _ (Ne.symm h14)]; exact ctx.outw
  · rw [e.other _ (Ne.symm h15)]; exact ctx.endOut

private theorem Ctx.same {n mi mo : Nat} {input : Nat → Nat → Word} {s t : State}
    (ctx : Ctx n mi mo input s) (regs : ∀ r, t.getReg r = s.getReg r)
    (mem : ∀ a, t.getMem a = s.getMem a) : Ctx n mi mo input t :=
  ⟨by rw [regs]; exact ctx.src, by rw [regs]; exact ctx.dst, by rw [regs]; exact ctx.cnt,
    by rw [regs]; exact ctx.inw, by rw [regs]; exact ctx.outw, by rw [regs]; exact ctx.endOut,
    ctx.memory.congr mem⟩

/-- `addi t2, zero, K; beq r, t2, target`: a two-instruction compare-and-branch. -/
private theorem cmp_branch {n mi mo c tgt K : Nat} {r : Reg} {input : Nat → Nat → Word}
    {s : State} {regions : MemoryRegions} (hr : r ≠ .x7)
    (c1 : Code c (.ADDI .x7 .x0 (BitVec.ofNat 12 K)))
    (hK : signExtend12 (BitVec.ofNat 12 K) = word K)
    (c2 : Code (c + 1) (.BEQ r .x7 (offOf (c + 1) tgt)))
    (target : pcw (c + 1) + signExtend13 (offOf (c + 1) tgt) = pcw tgt)
    (pc : s.pc = pcw c) (ctx : Ctx n mi mo input s) :
    ∃ t, GuardedRuns regions image s t 2 2 ∧
      t.pc = (if s.getReg r = word K then pcw tgt else pcw (c + 2)) ∧
      Ctx n mi mo input t := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .ADDI .x7 .x0 (BitVec.ofNat 12 K))
    (rd := .x7) c1 pc rfl rfl rfl rfl
  have x7v : t1.getReg .x7 = word K := by
    rw [e1.val (by decide), hK]
    exact (by simp [MachineState.getReg] : s.getReg .x0 + word K = word K)
  obtain ⟨t2, g2, pc2, regs2, mem2⟩ := do_beq (regions := regions) c2 e1.pc target
  refine ⟨t2, g1.thenDo g2, ?_, (ctx.eff e1).same regs2 mem2⟩
  rw [pc2, e1.other r hr, x7v]


/-! ## The specialised paths -/

private theorem shl_ofNat' (x s m : Nat) (h : 2 ^ s = m) : word x <<< s = word (x * m) := by
  rw [shl_ofNat, h]

/-- Flat one-row loop for a fixed band: `slli t1, a2, sh` then the row loop. -/
private theorem flat_path {n mi mo sh c0 : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hsh : 8 * mi = 2 ^ sh) (hsh6 : sh < 64)
    (c_sl : Code c0 (.SLLI .x6 .x12 (BitVec.ofNat 6 sh)))
    (body : ∀ j < 1, BodyCode (c0 + 1 + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (hadd : Code (c0 + 1 + (mi + mo + 2) * 1) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * 1))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * 1)) = word (8 * mo * 1))
    (hbne : Code (c0 + 1 + (mi + mo + 2) * 1 + 1)
      (.BNE .x11 .x15 (offOf (c0 + 1 + (mi + mo + 2) * 1 + 1) (c0 + 1))))
    (htarget : pcw (c0 + 1 + (mi + mo + 2) * 1 + 1) +
      signExtend13 (offOf (c0 + 1 + (mi + mo + 2) * 1 + 1) (c0 + 1)) = pcw (c0 + 1))
    (e1 : Code (c0 + 1 + (mi + mo + 2) * 1 + 2) (.ADDI .x5 .x0 (BitVec.ofNat 12 1)))
    (e2 : Code (c0 + 1 + (mi + mo + 2) * 1 + 2 + 1) (.ADDI .x10 .x0 (BitVec.ofNat 12 0)))
    (e3 : Code (c0 + 1 + (mi + mo + 2) * 1 + 2 + 2) .ECALL)
    (pc : s.pc = pcw c0) (ctx : Ctx n mi mo input s) :
    Reaches n mi mo input regions s (1 + ((mi + mo + 2) * 1 + 2) * n + 2) := by
  obtain ⟨t1, g1, e⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 sh))
    (rd := .x6) c_sl pc rfl rfl rfl rfl
  have hs : (BitVec.ofNat 6 sh).toNat = sh := by
    rw [BitVec.toNat_ofNat]
    have h : (2 : Nat) ^ 6 = 64 := by norm_num
    exact Nat.mod_eq_of_lt (by omega)
  have hhead : Head n mi mo n (c0 + 1) (c0 + 1 + (mi + mo + 2) * 1 + 2) 0 .x15 input t1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e.pc, if_pos sizes.npos]
    · rw [e.val (by decide), hs, ctx.cnt, shl_ofNat' n sh (8 * mi) hsh.symm]
      apply congrArg word; ring
    · rw [e.other _ (by decide)]; exact ctx.src
    · rw [e.other _ (by decide)]; exact ctx.dst
    · rw [e.other _ (by decide)]; exact ctx.endOut
    · rw [e.other _ (by decide)]; exact ctx.endOut
    · exact ctx.memory.congr e.mem
  obtain ⟨f, g2, hf⟩ := loop_runs (m := 1) (t := n) sizes access (by omega) (le_refl n) (by decide)
    body hadd hse hbne htarget rfl hhead (by omega)
  have hpc : f.pc = pcw (c0 + 1 + (mi + mo + 2) * 1 + 2) := by
    rw [hf.pc, if_neg (by omega)]
  obtain ⟨f2, g3, hfetch, h5, h10, hmem⟩ := epilogue (regions := regions) e1 e2 e3 hpc
  have hm := hf.memory
  rw [show 0 + 1 * n = n by omega] at hm
  exact ⟨f2, (g1.thenDo g2).thenDo g3, h5, h10, hfetch, hm.congr hmem⟩


/-- Flat one-row loop for a fixed `mi = 3` band: `slli x6, a2, 4; slli x7, a2, 3; add x6, x6, x7` then the row loop. -/
private theorem flat_path3 {n mo c0 : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 3 mo) (access : CopyAccess n 3 mo regions)
    (c_sl1 : Code c0 (.SLLI .x6 .x12 (BitVec.ofNat 6 4)))
    (c_sl2 : Code (c0 + 1) (.SLLI .x7 .x12 (BitVec.ofNat 6 3)))
    (c_add : Code (c0 + 2) (.ADD .x6 .x6 .x7))
    (body : ∀ j < 1, BodyCode (c0 + 3 + (3 + mo + 2) * j) 3 mo (8 * mo * j))
    (hadd : Code (c0 + 3 + (3 + mo + 2) * 1) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * 1))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * 1)) = word (8 * mo * 1))
    (hbne : Code (c0 + 3 + (3 + mo + 2) * 1 + 1)
      (.BNE .x11 .x15 (offOf (c0 + 3 + (3 + mo + 2) * 1 + 1) (c0 + 3))))
    (htarget : pcw (c0 + 3 + (3 + mo + 2) * 1 + 1) +
      signExtend13 (offOf (c0 + 3 + (3 + mo + 2) * 1 + 1) (c0 + 3)) = pcw (c0 + 3))
    (e1 : Code (c0 + 3 + (3 + mo + 2) * 1 + 2) (.ADDI .x5 .x0 (BitVec.ofNat 12 1)))
    (e2 : Code (c0 + 3 + (3 + mo + 2) * 1 + 2 + 1) (.ADDI .x10 .x0 (BitVec.ofNat 12 0)))
    (e3 : Code (c0 + 3 + (3 + mo + 2) * 1 + 2 + 2) .ECALL)
    (pc : s.pc = pcw c0) (ctx : Ctx n 3 mo input s) :
    Reaches n 3 mo input regions s (3 + ((3 + mo + 2) * 1 + 2) * n + 2) := by
  have hs4 : (BitVec.ofNat 6 4).toNat = 4 := by decide
  have hs3 : (BitVec.ofNat 6 3).toNat = 3 := by decide
  obtain ⟨t1, g1, e1'⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 4))
    (rd := .x6) c_sl1 pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2'⟩ := do_alu (regions := regions) (i := .SLLI .x7 .x12 (BitVec.ofNat 6 3))
    (rd := .x7) c_sl2 e1'.pc rfl rfl rfl rfl
  obtain ⟨t3, g3, e3'⟩ := do_alu (regions := regions) (i := .ADD .x6 .x6 .x7)
    (rd := .x6) c_add e2'.pc rfl rfl rfl rfl
  have v1 : t1.getReg .x6 = word (n * 16) := by
    rw [e1'.val (by decide), hs4, ctx.cnt, shl_ofNat' n 4 16 (by norm_num)]
  have v2 : t2.getReg .x7 = word (n * 8) := by
    rw [e2'.val (by decide), hs3, e1'.other _ (by decide), ctx.cnt, shl_ofNat' n 3 8 (by norm_num)]
  have v3 : t3.getReg .x6 = word (8 * (n * 3)) := by
    rw [e3'.val (by decide), e2'.other _ (by decide), v1, v2, ← BitVec.ofNat_add]
    apply congrArg word; omega
  have ctx3 : Ctx n 3 mo input t3 := ((ctx.eff e1').eff e2').eff e3'
  have hhead : Head n 3 mo n (c0 + 3) (c0 + 3 + (3 + mo + 2) * 1 + 2) 0 .x15 input t3 := by
    refine ⟨?_, v3, ctx3.src, ctx3.dst, ctx3.endOut, ctx3.endOut, ctx3.memory⟩
    rw [e3'.pc, if_pos sizes.npos]
  obtain ⟨f, g4, hf⟩ := loop_runs (m := 1) (t := n) sizes access (by omega) (le_refl n) (by decide)
    body hadd hse hbne htarget rfl hhead (by omega)
  have hpc : f.pc = pcw (c0 + 3 + (3 + mo + 2) * 1 + 2) := by
    rw [hf.pc, if_neg (by omega)]
  obtain ⟨f2, g5, hfetch, h5, h10, hmem⟩ := epilogue (regions := regions) e1 e2 e3 hpc
  have hm := hf.memory
  rw [show 0 + 1 * n = n by omega] at hm
  exact ⟨f2, (((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5, h5, h10, hfetch, hm.congr hmem⟩

/-- The `(IL, OL) = (4, 7)` path: sixteen rows per iteration, then a one-row tail loop. -/
private theorem main_path {n : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 4 7) (access : CopyAccess n 4 7 regions)
    (pc : s.pc = pcw 110) (ctx : Ctx n 4 7 input s) :
    ∃ T, T = 12 + 210 * (n / 16) + 15 * (n - 16 * (n / 16)) ∧ Reaches n 4 7 input regions s T := by
  have n64 : n < 2 ^ 64 := by have := sizes.nmax; omega
  have hs1 : (BitVec.ofNat 6 1).toNat = 1 := by decide
  have hs4 : (BitVec.ofNat 6 4).toNat = 4 := by decide
  have hs5 : (BitVec.ofNat 6 5).toNat = 5 := by decide
  have hs7 : (BitVec.ofNat 6 7).toNat = 7 := by decide
  have hs8 : (BitVec.ofNat 6 8).toNat = 8 := by decide
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 5))
    (rd := .x6) (by decide +kernel) pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .SRLI .x18 .x12 (BitVec.ofNat 6 4))
    (rd := .x18) (by decide +kernel) e1.pc rfl rfl rfl rfl
  obtain ⟨t3, g3, e3⟩ := do_alu (regions := regions) (i := .SLLI .x7 .x18 (BitVec.ofNat 6 8))
    (rd := .x7) (by decide +kernel) e2.pc rfl rfl rfl rfl
  obtain ⟨t4, g4, e4⟩ := do_alu (regions := regions) (i := .SLLI .x18 .x18 (BitVec.ofNat 6 7))
    (rd := .x18) (by decide +kernel) e3.pc rfl rfl rfl rfl
  obtain ⟨t5, g5, e5⟩ := do_alu (regions := regions) (i := .ADD .x18 .x18 .x7)
    (rd := .x18) (by decide +kernel) e4.pc rfl rfl rfl rfl
  obtain ⟨t6, g6, e6⟩ := do_alu (regions := regions) (i := .SLLI .x7 .x7 (BitVec.ofNat 6 1))
    (rd := .x7) (by decide +kernel) e5.pc rfl rfl rfl rfl
  obtain ⟨t7, g7, e7⟩ := do_alu (regions := regions) (i := .ADD .x18 .x18 .x7)
    (rd := .x18) (by decide +kernel) e6.pc rfl rfl rfl rfl
  obtain ⟨t8, g8, e8⟩ := do_alu (regions := regions) (i := .ADD .x18 .x18 .x11)
    (rd := .x18) (by decide +kernel) e7.pc rfl rfl rfl rfl
  have ctx8 : Ctx n 4 7 input t8 :=
    (((((((ctx.eff e1).eff e2).eff e3).eff e4).eff e5).eff e6).eff e7).eff e8
  have v1 : t1.getReg .x6 = word (8 * (n * 4)) := by
    rw [e1.val (by decide), hs5, ctx.cnt, shl_ofNat' n 5 32 (by norm_num)]
    apply congrArg word; omega
  have v2 : t2.getReg .x18 = word (n / 16) := by
    rw [e2.val (by decide), hs4, e1.other _ (by decide), ctx.cnt, shr4 n n64]
  have v3 : t3.getReg .x7 = word (n / 16 * 256) := by
    rw [e3.val (by decide), hs8, v2, shl_ofNat' (n / 16) 8 256 (by norm_num)]
  have v4 : t4.getReg .x18 = word (n / 16 * 128) := by
    rw [e4.val (by decide), hs7, e3.other _ (by decide), v2, shl_ofNat' (n / 16) 7 128 (by norm_num)]
  have v5 : t5.getReg .x18 = word (n / 16 * 384) := by
    rw [e5.val (by decide), e4.other .x7 (by decide), v4, v3, ← BitVec.ofNat_add]
    apply congrArg word; omega
  have x7_5 : t5.getReg .x7 = word (n / 16 * 256) := by
    rw [e5.other _ (by decide), e4.other _ (by decide), v3]
  have v6 : t6.getReg .x7 = word (n / 16 * 512) := by
    rw [e6.val (by decide), hs1, x7_5, shl_ofNat' (n / 16 * 256) 1 2 (by norm_num)]
    apply congrArg word; omega
  have v7 : t7.getReg .x18 = word (n / 16 * 896) := by
    rw [e7.val (by decide), e6.other .x18 (by decide), v5, v6, ← BitVec.ofNat_add]
    apply congrArg word; omega
  have x11_7 : t7.getReg .x11 = word (destination n 4 7 0 0) := by
    rw [e7.other _ (by decide), e6.other _ (by decide), e5.other _ (by decide),
      e4.other _ (by decide), e3.other _ (by decide), e2.other _ (by decide),
      e1.other _ (by decide), ctx.dst]
  have v8 : t8.getReg .x18 = word (destination n 4 7 (16 * (n / 16)) 0) := by
    rw [e8.val (by decide), v7, x11_7, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have str8 : t8.getReg .x6 = word (8 * (n * 4)) := by
    rw [e8.other _ (by decide), e7.other _ (by decide), e6.other _ (by decide),
      e5.other _ (by decide), e4.other _ (by decide), e3.other _ (by decide),
      e2.other _ (by decide), v1]
  have c_b1 : Code 118 (.BEQ .x11 .x18 (offOf 118 329)) := by decide +kernel
  obtain ⟨t9, g9, pc9, regs9, mem9⟩ := do_beq (regions := regions) (tgt := 329) c_b1 e8.pc
    (by decide +kernel)
  have ctx9 : Ctx n 4 7 input t9 := ctx8.same regs9 mem9
  have head1 : Head n 4 7 (16 * (n / 16)) 119 329 0 .x18 input t9 := by
    refine ⟨?_, by rw [regs9]; exact str8, ctx9.src, ctx9.dst, ctx9.endOut,
      by rw [regs9]; exact v8, ctx9.memory⟩
    rw [pc9, ctx8.dst, v8]
    by_cases hE : 16 * (n / 16) = 0
    · rw [hE, if_pos rfl, if_neg (lt_irrefl 0)]
    · rw [if_neg (dest_ne sizes (Nat.zero_le n) (by omega) (Ne.symm hE)), if_pos (by omega)]
  have codeM : ∀ j < 16, BodyCode (119 + (4 + 7 + 2) * j) 4 7 (8 * 7 * j) := by decide +kernel
  have addM : Code (119 + (4 + 7 + 2) * 16) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * 7 * 16))) := by
    decide +kernel
  have seM : signExtend12 (BitVec.ofNat 12 (8 * 7 * 16)) = word (8 * 7 * 16) := by decide
  have bneM : Code (119 + (4 + 7 + 2) * 16 + 1)
      (.BNE .x11 .x18 (offOf (119 + (4 + 7 + 2) * 16 + 1) 119)) := by decide +kernel
  have tgtM : pcw (119 + (4 + 7 + 2) * 16 + 1) +
      signExtend13 (offOf (119 + (4 + 7 + 2) * 16 + 1) 119) = pcw 119 := by decide +kernel
  obtain ⟨f1, gm, hf1⟩ := loop_runs (m := 16) (t := n / 16) sizes access (by norm_num) (by omega)
    (by decide) codeM addM seM bneM tgtM (by norm_num) head1 (by omega)
  have c_b2 : Code 329 (.BEQ .x11 .x15 (offOf 329 345)) := by decide +kernel
  have hpc1 : f1.pc = pcw 329 := by rw [hf1.pc, if_neg (by omega)]
  obtain ⟨t10, g10, pc10, regs10, mem10⟩ := do_beq (regions := regions) (tgt := 345) c_b2 hpc1
    (by decide +kernel)
  have head2 : Head n 4 7 n 330 345 (0 + 16 * (n / 16)) .x15 input t10 := by
    refine ⟨?_, by rw [regs10]; exact hf1.stride, by rw [regs10]; exact hf1.src,
      by rw [regs10]; exact hf1.dst, by rw [regs10]; exact hf1.endOut,
      by rw [regs10]; exact hf1.endOut, hf1.memory.congr mem10⟩
    rw [pc10, hf1.dst, hf1.endOut]
    by_cases hq : 16 * (n / 16) = n
    · rw [show 0 + 16 * (n / 16) = n by omega, if_pos rfl, if_neg (lt_irrefl n)]
    · rw [if_neg (dest_ne sizes (by omega) (le_refl n) (by omega)), if_pos (by omega)]
  have codeT : ∀ j < 1, BodyCode (330 + (4 + 7 + 2) * j) 4 7 (8 * 7 * j) := by decide +kernel
  have addT : Code (330 + (4 + 7 + 2) * 1) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * 7 * 1))) := by
    decide +kernel
  have seT : signExtend12 (BitVec.ofNat 12 (8 * 7 * 1)) = word (8 * 7 * 1) := by decide
  have bneT : Code (330 + (4 + 7 + 2) * 1 + 1)
      (.BNE .x11 .x15 (offOf (330 + (4 + 7 + 2) * 1 + 1) 330)) := by decide +kernel
  have tgtT : pcw (330 + (4 + 7 + 2) * 1 + 1) +
      signExtend13 (offOf (330 + (4 + 7 + 2) * 1 + 1) 330) = pcw 330 := by decide +kernel
  obtain ⟨f2, gt, hf2⟩ := loop_runs (m := 1) (t := n - 16 * (n / 16)) sizes access (by norm_num)
    (le_refl n) (by decide) codeT addT seT bneT tgtT (by norm_num) head2 (by omega)
  have hpc2 : f2.pc = pcw 345 := by rw [hf2.pc, if_neg (by omega)]
  obtain ⟨f3, gE, hfetch, h5, h10, hmemE⟩ := epilogue (regions := regions) (c := 345)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpc2
  have hm := hf2.memory
  rw [show 0 + 16 * (n / 16) + 1 * (n - 16 * (n / 16)) = n by omega] at hm
  have hall := (((((((((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo
    g7).thenDo g8).thenDo g9).thenDo gm).thenDo g10).thenDo gt).thenDo gE
  have hreach : Reaches n 4 7 input regions s _ := ⟨f3, hall, h5, h10, hfetch, hm.congr hmemE⟩
  exact ⟨_, by omega, hreach⟩

def Band (n mi mo : Nat) : Prop :=
  (mi = 1 ∧ mo = 4 ∧ n ≤ 64) ∨ (mi = 1 ∧ mo = 5 ∧ n ≤ 188) ∨
  (mi = 2 ∧ mo = 5 ∧ n ≤ 320) ∨ (mi = 2 ∧ mo = 6 ∧ n ≤ 444) ∨
  (mi = 3 ∧ mo = 6 ∧ n ≤ 576) ∨ (mi = 3 ∧ mo = 7 ∧ n ≤ 700) ∨
  (mi = 4 ∧ mo = 7 ∧ n ≤ 768)

private theorem execute_copy {n mi mo fuel : Nat} (s : State) (input : Nat → Nat → Word)
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (band : Band n mi mo) (enough : 10111 ≤ fuel)
    (pc : s.pc = pcw 0) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n mi mo 0 0))
    (count : s.getReg .x12 = word n) (inputWidth : s.getReg .x13 = word mi)
    (outputWidth : s.getReg .x14 = word mo)
    (endOut : s.getReg .x15 = word (destination n mi mo n 0))
    (inputs : ∀ row < n, ∀ limb < mi, s.getMem (word (source n mi row limb)) = input row limb) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ row < n, ∀ limb < mo, result.state.getMem (word (destination n mi mo row limb)) =
        padded input mi row limb) ∧ result.cycles ≤ 10111 := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .ADDI .x10 .x10 (BitVec.ofNat 12 8))
    (rd := .x10) (by decide +kernel) pc rfl rfl rfl rfl
  have ctx1 : Ctx n mi mo input t1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun i hi limb hl => ?_, fun i hi limb hl h => by omega⟩⟩
    · rw [e1.val (by decide), src, show signExtend12 (BitVec.ofNat 12 8) = word 8 from by decide,
        ← BitVec.ofNat_add]
      apply congrArg word; unfold source DIMENSION_INPUT_BASE; omega
    · rw [e1.other _ (by decide)]; exact dst
    · rw [e1.other _ (by decide)]; exact count
    · rw [e1.other _ (by decide)]; exact inputWidth
    · rw [e1.other _ (by decide)]; exact outputWidth
    · rw [e1.other _ (by decide)]; exact endOut
    · rw [e1.mem]; exact inputs i hi limb hl
  obtain ⟨T, hT, reach⟩ : ∃ T, T + 1 ≤ 10111 ∧ Reaches n mi mo input regions s T := by
    rcases band with ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩
    · -- (1, 4)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
      have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 69)) := by decide +kernel
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 69)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_neg (by decide)] at d1pc
      have d2a : Code 5 (.ADDI .x7 .x0 (BitVec.ofNat 12 2)) := by decide +kernel
      have d2b : Code 6 (.BEQ .x13 .x7 (offOf 6 36)) := by decide +kernel
      obtain ⟨d2t, d2g, d2pc, d2ctx⟩ := cmp_branch (regions := regions) (tgt := 36)
        (by decide) d2a (by decide) d2b (by decide +kernel) d1pc d1ctx
      rw [d1ctx.inw, if_neg (by decide)] at d2pc
      have d3a : Code 7 (.ADDI .x7 .x0 (BitVec.ofNat 12 5)) := by decide +kernel
      have d3b : Code 8 (.BEQ .x14 .x7 (offOf 8 22)) := by decide +kernel
      obtain ⟨d3t, d3g, d3pc, d3ctx⟩ := cmp_branch (regions := regions) (tgt := 22)
        (by decide) d3a (by decide) d3b (by decide +kernel) d2pc d2ctx
      rw [d2ctx.outw, if_neg (by decide)] at d3pc
      have reach := flat_path (c0 := 9) (sh := 3) sizes access (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d3pc d3ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g (Reaches.prepend d2g (Reaches.prepend d3g (reach)))))⟩
    · -- (1, 5)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
      have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 69)) := by decide +kernel
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 69)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_neg (by decide)] at d1pc
      have d2a : Code 5 (.ADDI .x7 .x0 (BitVec.ofNat 12 2)) := by decide +kernel
      have d2b : Code 6 (.BEQ .x13 .x7 (offOf 6 36)) := by decide +kernel
      obtain ⟨d2t, d2g, d2pc, d2ctx⟩ := cmp_branch (regions := regions) (tgt := 36)
        (by decide) d2a (by decide) d2b (by decide +kernel) d1pc d1ctx
      rw [d1ctx.inw, if_neg (by decide)] at d2pc
      have d3a : Code 7 (.ADDI .x7 .x0 (BitVec.ofNat 12 5)) := by decide +kernel
      have d3b : Code 8 (.BEQ .x14 .x7 (offOf 8 22)) := by decide +kernel
      obtain ⟨d3t, d3g, d3pc, d3ctx⟩ := cmp_branch (regions := regions) (tgt := 22)
        (by decide) d3a (by decide) d3b (by decide +kernel) d2pc d2ctx
      rw [d2ctx.outw, if_pos rfl] at d3pc
      have reach := flat_path (c0 := 22) (sh := 3) sizes access (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d3pc d3ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g (Reaches.prepend d2g (Reaches.prepend d3g (reach)))))⟩
    · -- (2, 5)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
      have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 69)) := by decide +kernel
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 69)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_neg (by decide)] at d1pc
      have d2a : Code 5 (.ADDI .x7 .x0 (BitVec.ofNat 12 2)) := by decide +kernel
      have d2b : Code 6 (.BEQ .x13 .x7 (offOf 6 36)) := by decide +kernel
      obtain ⟨d2t, d2g, d2pc, d2ctx⟩ := cmp_branch (regions := regions) (tgt := 36)
        (by decide) d2a (by decide) d2b (by decide +kernel) d1pc d1ctx
      rw [d1ctx.inw, if_pos rfl] at d2pc
      have d3a : Code 36 (.ADDI .x7 .x0 (BitVec.ofNat 12 6)) := by decide +kernel
      have d3b : Code 37 (.BEQ .x14 .x7 (offOf 37 53)) := by decide +kernel
      obtain ⟨d3t, d3g, d3pc, d3ctx⟩ := cmp_branch (regions := regions) (tgt := 53)
        (by decide) d3a (by decide) d3b (by decide +kernel) d2pc d2ctx
      rw [d2ctx.outw, if_neg (by decide)] at d3pc
      have reach := flat_path (c0 := 38) (sh := 4) sizes access (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d3pc d3ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g (Reaches.prepend d2g (Reaches.prepend d3g (reach)))))⟩
    · -- (2, 6)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
      have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 69)) := by decide +kernel
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 69)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_neg (by decide)] at d1pc
      have d2a : Code 5 (.ADDI .x7 .x0 (BitVec.ofNat 12 2)) := by decide +kernel
      have d2b : Code 6 (.BEQ .x13 .x7 (offOf 6 36)) := by decide +kernel
      obtain ⟨d2t, d2g, d2pc, d2ctx⟩ := cmp_branch (regions := regions) (tgt := 36)
        (by decide) d2a (by decide) d2b (by decide +kernel) d1pc d1ctx
      rw [d1ctx.inw, if_pos rfl] at d2pc
      have d3a : Code 36 (.ADDI .x7 .x0 (BitVec.ofNat 12 6)) := by decide +kernel
      have d3b : Code 37 (.BEQ .x14 .x7 (offOf 37 53)) := by decide +kernel
      obtain ⟨d3t, d3g, d3pc, d3ctx⟩ := cmp_branch (regions := regions) (tgt := 53)
        (by decide) d3a (by decide) d3b (by decide +kernel) d2pc d2ctx
      rw [d2ctx.outw, if_pos rfl] at d3pc
      have reach := flat_path (c0 := 53) (sh := 4) sizes access (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d3pc d3ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g (Reaches.prepend d2g (Reaches.prepend d3g (reach)))))⟩
    · -- (3, 6)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
      have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 69)) := by decide +kernel
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 69)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_pos rfl] at d1pc
      have d2a : Code 69 (.ADDI .x7 .x0 (BitVec.ofNat 12 7)) := by decide +kernel
      have d2b : Code 70 (.BEQ .x14 .x7 (offOf 70 90)) := by decide +kernel
      obtain ⟨d2t, d2g, d2pc, d2ctx⟩ := cmp_branch (regions := regions) (tgt := 90)
        (by decide) d2a (by decide) d2b (by decide +kernel) d1pc d1ctx
      rw [d1ctx.outw, if_neg (by decide)] at d2pc
      have reach := flat_path3 (c0 := 71) sizes access
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d2pc d2ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g (Reaches.prepend d2g (reach))))⟩
    · -- (3, 7)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
      have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 69)) := by decide +kernel
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 69)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_pos rfl] at d1pc
      have d2a : Code 69 (.ADDI .x7 .x0 (BitVec.ofNat 12 7)) := by decide +kernel
      have d2b : Code 70 (.BEQ .x14 .x7 (offOf 70 90)) := by decide +kernel
      obtain ⟨d2t, d2g, d2pc, d2ctx⟩ := cmp_branch (regions := regions) (tgt := 90)
        (by decide) d2a (by decide) d2b (by decide +kernel) d1pc d1ctx
      rw [d1ctx.outw, if_pos rfl] at d2pc
      have reach := flat_path3 (c0 := 90) sizes access
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d2pc d2ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g (Reaches.prepend d2g (reach))))⟩
    · -- (4, 7)
      have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 4)) := by decide +kernel
      have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 110)) := by decide +kernel
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 110)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_pos rfl] at d0pc
      obtain ⟨T, hT, reach⟩ := main_path sizes access d0pc d0ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (reach))⟩
  obtain ⟨hx, hm, hc⟩ := reach.halt fuel (by omega)
  dsimp only
  exact ⟨hx, hm, by omega⟩


private theorem copyAccess {p n a b : Nat} (sizes : Sizes n (inputLimbs p) (outputLimbs p a b))
    (S : Nat) : CopyAccess n (inputLimbs p) (outputLimbs p a b) (dimensionRegions p n image S a b) := by
  constructor
  · intro row hr limb hl
    have sep := source_strict_bounds sizes hr hl
    have finish := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
    have address : source n (inputLimbs p) row limb < 2 ^ 64 := by unfold MEMORY_BYTES at finish; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n)
        (source n (inputLimbs p) row limb) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      constructor
      · unfold source; omega
      · simpa only [destination, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, inputBytes, Nat.mul_assoc] using sep
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro row hr limb hl
    have finish := destination_bounds sizes hr hl
    have address : destination n (inputLimbs p) (outputLimbs p a b) row limb < 2 ^ 64 := by
      unfold MEMORY_BYTES at finish; omega
    have rows := Nat.mul_le_mul_right (outputLimbs p a b) (Nat.succ_le_of_lt hr)
    simp only [Nat.succ_mul] at rows
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n a b)
        (destination n (inputLimbs p) (outputLimbs p a b) row limb) 8 = true := by
      simp only [regionContains, decide_eq_true_eq, riscvDimensionOutputBase, inputBytes, outputBytes,
        destination, Nat.mul_assoc]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem decodeSigned_congr {width : Nat} {f g : Nat → Word}
    (same : ∀ j < width, f j = g j) : decodeSigned width f = decodeSigned width g := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
    cases width with
    | zero => exact congrArg BitVec.toInt (same 0 (by decide))
    | succ width =>
      change (f 0).toNat + (2 : Int) ^ 64 * decodeSigned (width + 1) (fun j => f (j + 1)) =
        (g 0).toNat + (2 : Int) ^ 64 * decodeSigned (width + 1) (fun j => g (j + 1))
      rw [same 0 (by omega), ih (fun j hj => same (j + 1) (by omega))]

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 1024)
    (S a b : Nat) (band : Band n (inputLimbs p) (outputLimbs p a b)) (enough : 10111 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p n image S a b))
    result.exit = .success ∧ riscvDimensionOutput p n a b result.state =
      (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 10111 := by
  have inputPositive : 0 < inputLimbs p := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have inputMax : inputLimbs p ≤ 5 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have order : inputLimbs p < outputLimbs p a b := by
    unfold Band at band; omega
  have outMax : outputLimbs p a b ≤ 9 := by
    unfold Band at band; omega
  have sizes : Sizes n (inputLimbs p) (outputLimbs p a b) :=
    ⟨pos, by omega, inputPositive, inputMax, order, outMax⟩
  let encoded : Nat → Nat → Word := fun row limb =>
    if h : row < n then signedLimb (basis ⟨row, h⟩ ⟨0, pos⟩) limb else 0
  let initial := riscvDimensionInitial p image basis S a b
  have base : riscvDimensionOutputBase p n = destination n (inputLimbs p) (outputLimbs p a b) 0 0 := by
    simp [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc]
  have endBase : riscvDimensionOutputBase p n + outputBytes p n a b =
      destination n (inputLimbs p) (outputLimbs p a b) n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, destination, Nat.mul_assoc]
  have words : ∀ row < n, ∀ limb < inputLimbs p,
      initial.getMem (word (source n (inputLimbs p) row limb)) = encoded row limb := by
    intro row hr limb hl
    have got := dimensionInitial_limb hp hn image basis S a b ⟨row, hr⟩ ⟨0, pos⟩ limb hl
    simpa only [initial, encoded, dif_pos hr, source, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using got
  obtain ⟨halted, outputs, cycles⟩ := execute_copy initial encoded sizes (copyAccess sizes S) band
    enough rfl rfl (congrArg word base) rfl rfl rfl (congrArg word endBase) words
  refine ⟨halted, ?_, cycles⟩
  funext i
  have encoded_eq (j : Nat) : encoded i.val j = signedLimb (basis i ⟨0, pos⟩) j := by
    simp only [encoded, dif_pos i.isLt, Fin.eta]
  change decodeSigned (outputLimbs p a b) (fun j =>
    (execute image W initial (some (dimensionRegions p n image S a b))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * outputLimbs p a b + j)))) = _
  calc
    _ = decodeSigned (outputLimbs p a b) (fun j => padded encoded (inputLimbs p) i.val j) := by
      apply decodeSigned_congr
      intro j hj
      simpa only [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc] using outputs i.val i.isLt j hj
    _ = decodeSigned (inputLimbs p) (signedLimb (basis i ⟨0, pos⟩)) := by
      simpa only [padded, encoded_eq] using
        Starter.decodeSigned_sign_extend inputPositive order.le (signedLimb (basis i ⟨0, pos⟩))
    _ = basis i ⟨0, pos⟩ := by
      have bits : riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 := by
        simp only [inputLimbs, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
        omega
      have cap := (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by decide) bits)
      have absolute : |basis i ⟨0, pos⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast cap
      exact decodeSigned_signedLimb inputPositive _ (abs_lt.mp absolute).1.le (abs_lt.mp absolute).2


end HermiteSVP.FirstColumnCopy
