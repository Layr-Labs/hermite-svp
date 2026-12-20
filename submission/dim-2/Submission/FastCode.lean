import RiscvMachine

namespace HermiteSVP.Fast244

open Riscv RiscvZkvm.Rv64

def code0 : List (BitVec 32) := [
  0x00853403, --   0: 0x1000
  0x20d60063, --   1: 0x1004
  0x01053483, --   2: 0x1008
  0x01853903, --   3: 0x100c
  0x02053983, --   4: 0x1010
  0x02840333, --   5: 0x1014
  0x032903b3, --   6: 0x1018
  0x00730a33, --   7: 0x101c
  0x02948333, --   8: 0x1020
  0x033983b3, --   9: 0x1024
  0x00730ab3, --  10: 0x1028
  0x02940333, --  11: 0x102c
  0x033903b3, --  12: 0x1030
  0x00730333, --  13: 0x1034
  0x02091913, --  14: 0x1038
  0x01240433, --  15: 0x103c
  0x02099993, --  16: 0x1040
  0x013484b3, --  17: 0x1044
  0x00035663, --  18: 0x1048
  0x40600333, --  19: 0x104c
  0x409004b3, --  20: 0x1050
  0x074ae063, --  21: 0x1054
  0x00131313, --  22: 0x1058
  0x106a7663, --  23: 0x105c
  0x001a1e13, --  24: 0x1060
  0x41c303b3, --  25: 0x1064
  0x027a4063, --  26: 0x1068
  0x01438eb3, --  27: 0x106c
  0x41da8ab3, --  28: 0x1070
  0x0f4afa63, --  29: 0x1074
  0x408484b3, --  30: 0x1078
  0x0c03d063, --  31: 0x107c
  0x407003b3, --  32: 0x1080
  0x1300006f, --  33: 0x1084
  0x41c383b3, --  34: 0x1088
  0x001e1e13, --  35: 0x108c
  0x1943d463, --  36: 0x1090
  0x00730eb3, --  37: 0x1094
  0x41da8ab3, --  38: 0x1098
  0x0d4af663, --  39: 0x109c
  0x00141e93, --  40: 0x10a0
  0x41d484b3, --  41: 0x10a4
  0x0803da63, --  42: 0x10a8
  0x407003b3, --  43: 0x10ac
  0x1040006f, --  44: 0x10b0
  0x00131393, --  45: 0x10b4
  0x127af663, --  46: 0x10b8
  0x001a9e13, --  47: 0x10bc
  0x41c38333, --  48: 0x10c0
  0x026ac063, --  49: 0x10c4
  0x01530eb3, --  50: 0x10c8
  0x41da0a33, --  51: 0x10cc
  0x115a7a63, --  52: 0x10d0
  0x40940433, --  53: 0x10d4
  0x02035c63, --  54: 0x10d8
  0x40600333, --  55: 0x10dc
  0x0a80006f, --  56: 0x10e0
  0x41c30333, --  57: 0x10e4
  0x001e1e13, --  58: 0x10e8
  0x2d535e63, --  59: 0x10ec
  0x00638eb3, --  60: 0x10f0
  0x41da0a33, --  61: 0x10f4
  0x0f5a7663, --  62: 0x10f8
  0x00149e93, --  63: 0x10fc
  0x41d40433, --  64: 0x1100
  0x00035663, --  65: 0x1104
  0x40600333, --  66: 0x1108
  0x07c0006f --  67: 0x110c
]

def code1 : List (BitVec 32) := [
  0x002a1e13, --  68: 0x1110
  0x41c303b3, --  69: 0x1114
  0x1143d063, --  70: 0x1118
  0x01438eb3, --  71: 0x111c
  0x05d05463, --  72: 0x1120
  0x00730eb3, --  73: 0x1124
  0x41da8ab3, --  74: 0x1128
  0x034afe63, --  75: 0x112c
  0x00141e93, --  76: 0x1130
  0x41d484b3, --  77: 0x1134
  0x0a705663, --  78: 0x1138
  0x002a9e13, --  79: 0x113c
  0x41c38333, --  80: 0x1140
  0x29535263, --  81: 0x1144
  0x01530eb3, --  82: 0x1148
  0x09d05c63, --  83: 0x114c
  0x00638eb3, --  84: 0x1150
  0x41da0a33, --  85: 0x1154
  0x095a7663, --  86: 0x1158
  0x00149e93, --  87: 0x115c
  0x41d40433, --  88: 0x1160
  0xfa6046e3, --  89: 0x1164
  0x00040e1b, --  90: 0x1168
  0x41c40933, --  91: 0x116c
  0x42095913, --  92: 0x1170
  0x01c5b023, --  93: 0x1174
  0x0125b423, --  94: 0x1178
  0x00100293, --  95: 0x117c
  0x00000513, --  96: 0x1180
  0x00000073, --  97: 0x1184
  0x002a1e13, --  98: 0x1188
  0x41c303b3, --  99: 0x118c
  0x1743d063, -- 100: 0x1190
  0x01438eb3, -- 101: 0x1194
  0xfdd058e3, -- 102: 0x1198
  0x00730eb3, -- 103: 0x119c
  0x41da8ab3, -- 104: 0x11a0
  0xfd4af2e3, -- 105: 0x11a4
  0x00141e93, -- 106: 0x11a8
  0x01d484b3, -- 107: 0x11ac
  0x02705a63, -- 108: 0x11b0
  0x002a9e13, -- 109: 0x11b4
  0x41c38333, -- 110: 0x11b8
  0x2f535263, -- 111: 0x11bc
  0x01530eb3, -- 112: 0x11c0
  0x03d05063, -- 113: 0x11c4
  0x00638eb3, -- 114: 0x11c8
  0x41da0a33, -- 115: 0x11cc
  0x015a7a63, -- 116: 0x11d0
  0x00149e93, -- 117: 0x11d4
  0x01d40433, -- 118: 0x11d8
  0xfa6046e3, -- 119: 0x11dc
  0xf89ff06f, -- 120: 0x11e0
  0x00048e1b, -- 121: 0x11e4
  0x41c48933, -- 122: 0x11e8
  0x42095913, -- 123: 0x11ec
  0x01c5b023, -- 124: 0x11f0
  0x0125b423, -- 125: 0x11f4
  0x00100293, -- 126: 0x11f8
  0x00000513, -- 127: 0x11fc
  0x00000073, -- 128: 0x1200
  0x0085b023, -- 129: 0x1204
  0x0125b423, -- 130: 0x1208
  0x00100293, -- 131: 0x120c
  0x00000513, -- 132: 0x1210
  0x00000073 -- 133: 0x1214
]

def code2 : List (BitVec 32) := [
  0x414e0eb3, -- 134: 0x1218
  0x03d3da63, -- 135: 0x121c
  0x01438e33, -- 136: 0x1220
  0x41ce83b3, -- 137: 0x1224
  0x001e1e93, -- 138: 0x1228
  0x01ce8eb3, -- 139: 0x122c
  0x41da8ab3, -- 140: 0x1230
  0xf34afae3, -- 141: 0x1234
  0x00141e93, -- 142: 0x1238
  0x008e8eb3, -- 143: 0x123c
  0x41d484b3, -- 144: 0x1240
  0xf67048e3, -- 145: 0x1244
  0x407003b3, -- 146: 0x1248
  0xef1ff06f, -- 147: 0x124c
  0x41c383b3, -- 148: 0x1250
  0x0343d663, -- 149: 0x1254
  0x00730e33, -- 150: 0x1258
  0x001e1e13, -- 151: 0x125c
  0x41ca8ab3, -- 152: 0x1260
  0xf14af2e3, -- 153: 0x1264
  0x00241e13, -- 154: 0x1268
  0x41c484b3, -- 155: 0x126c
  0x407003b3, -- 156: 0x1270
  0xf47040e3, -- 157: 0x1274
  0x407003b3, -- 158: 0x1278
  0xec1ff06f, -- 159: 0x127c
  0x03d3dc63, -- 160: 0x1280
  0x01d38e33, -- 161: 0x1284
  0x001a1e93, -- 162: 0x1288
  0x407e83b3, -- 163: 0x128c
  0x002e1e93, -- 164: 0x1290
  0x01ce8eb3, -- 165: 0x1294
  0x41da8ab3, -- 166: 0x1298
  0xed4af6e3, -- 167: 0x129c
  0x00241e93, -- 168: 0x12a0
  0x008e8eb3, -- 169: 0x12a4
  0x41d484b3, -- 170: 0x12a8
  0xf07044e3, -- 171: 0x12ac
  0x407003b3, -- 172: 0x12b0
  0xe89ff06f, -- 173: 0x12b4
  0x01430e33, -- 174: 0x12b8
  0x001e5e13, -- 175: 0x12bc
  0x034e5e33, -- 176: 0x12c0
  0x034e0eb3, -- 177: 0x12c4
  0x41d303b3, -- 178: 0x12c8
  0x027e0f33, -- 179: 0x12cc
  0x41ea8ab3, -- 180: 0x12d0
  0xe94afae3, -- 181: 0x12d4
  0x407e83b3, -- 182: 0x12d8
  0x028e0f33, -- 183: 0x12dc
  0x41e484b3, -- 184: 0x12e0
  0xec7048e3, -- 185: 0x12e4
  0x407003b3, -- 186: 0x12e8
  0xe51ff06f -- 187: 0x12ec
]

def code3 : List (BitVec 32) := [
  0x414e0eb3, -- 188: 0x12f0
  0x03d3da63, -- 189: 0x12f4
  0x01438e33, -- 190: 0x12f8
  0x41ce83b3, -- 191: 0x12fc
  0x001e1e93, -- 192: 0x1300
  0x01ce8eb3, -- 193: 0x1304
  0x41da8ab3, -- 194: 0x1308
  0xe54afee3, -- 195: 0x130c
  0x00141e93, -- 196: 0x1310
  0x008e8eb3, -- 197: 0x1314
  0x01d484b3, -- 198: 0x1318
  0xe27040e3, -- 199: 0x131c
  0x407003b3, -- 200: 0x1320
  0xe91ff06f, -- 201: 0x1324
  0x41c383b3, -- 202: 0x1328
  0x0343d663, -- 203: 0x132c
  0x00730e33, -- 204: 0x1330
  0x001e1e13, -- 205: 0x1334
  0x41ca8ab3, -- 206: 0x1338
  0xe34af6e3, -- 207: 0x133c
  0x00241e13, -- 208: 0x1340
  0x01c484b3, -- 209: 0x1344
  0x407003b3, -- 210: 0x1348
  0xde7048e3, -- 211: 0x134c
  0x407003b3, -- 212: 0x1350
  0xe61ff06f, -- 213: 0x1354
  0x03d3dc63, -- 214: 0x1358
  0x01d38e33, -- 215: 0x135c
  0x001a1e93, -- 216: 0x1360
  0x407e83b3, -- 217: 0x1364
  0x002e1e93, -- 218: 0x1368
  0x01ce8eb3, -- 219: 0x136c
  0x41da8ab3, -- 220: 0x1370
  0xdf4afae3, -- 221: 0x1374
  0x00241e93, -- 222: 0x1378
  0x008e8eb3, -- 223: 0x137c
  0x01d484b3, -- 224: 0x1380
  0xda704ce3, -- 225: 0x1384
  0x407003b3, -- 226: 0x1388
  0xe29ff06f, -- 227: 0x138c
  0x01430e33, -- 228: 0x1390
  0x001e5e13, -- 229: 0x1394
  0x034e5e33, -- 230: 0x1398
  0x034e0eb3, -- 231: 0x139c
  0x41d303b3, -- 232: 0x13a0
  0x027e0f33, -- 233: 0x13a4
  0x41ea8ab3, -- 234: 0x13a8
  0xdb4afee3, -- 235: 0x13ac
  0x407e83b3, -- 236: 0x13b0
  0x028e0f33, -- 237: 0x13b4
  0x01e484b3, -- 238: 0x13b8
  0xd87040e3, -- 239: 0x13bc
  0x407003b3, -- 240: 0x13c0
  0xdf1ff06f -- 241: 0x13c4
]

def code4 : List (BitVec 32) := [
  0x415e0eb3, -- 242: 0x13c8
  0x03d35a63, -- 243: 0x13cc
  0x01530e33, -- 244: 0x13d0
  0x41ce8333, -- 245: 0x13d4
  0x001e1e93, -- 246: 0x13d8
  0x01ce8eb3, -- 247: 0x13dc
  0x41da0a33, -- 248: 0x13e0
  0xe15a70e3, -- 249: 0x13e4
  0x00149e93, -- 250: 0x13e8
  0x009e8eb3, -- 251: 0x13ec
  0x41d40433, -- 252: 0x13f0
  0xd8604ae3, -- 253: 0x13f4
  0x40600333, -- 254: 0x13f8
  0xd15ff06f, -- 255: 0x13fc
  0x41c30333, -- 256: 0x1400
  0x03535663, -- 257: 0x1404
  0x00638e33, -- 258: 0x1408
  0x001e1e13, -- 259: 0x140c
  0x41ca0a33, -- 260: 0x1410
  0xdd5a78e3, -- 261: 0x1414
  0x00249e13, -- 262: 0x1418
  0x41c40433, -- 263: 0x141c
  0x40600333, -- 264: 0x1420
  0xd66042e3, -- 265: 0x1424
  0x40600333, -- 266: 0x1428
  0xce5ff06f, -- 267: 0x142c
  0x03d35c63, -- 268: 0x1430
  0x01d30e33, -- 269: 0x1434
  0x001a9e93, -- 270: 0x1438
  0x406e8333, -- 271: 0x143c
  0x002e1e93, -- 272: 0x1440
  0x01ce8eb3, -- 273: 0x1444
  0x41da0a33, -- 274: 0x1448
  0xd95a7ce3, -- 275: 0x144c
  0x00249e93, -- 276: 0x1450
  0x009e8eb3, -- 277: 0x1454
  0x41d40433, -- 278: 0x1458
  0xd26046e3, -- 279: 0x145c
  0x40600333, -- 280: 0x1460
  0xcadff06f, -- 281: 0x1464
  0x01538e33, -- 282: 0x1468
  0x001e5e13, -- 283: 0x146c
  0x035e5e33, -- 284: 0x1470
  0x035e0eb3, -- 285: 0x1474
  0x41d38333, -- 286: 0x1478
  0x026e0f33, -- 287: 0x147c
  0x41ea0a33, -- 288: 0x1480
  0xd75a70e3, -- 289: 0x1484
  0x406e8333, -- 290: 0x1488
  0x029e0f33, -- 291: 0x148c
  0x41e40433, -- 292: 0x1490
  0xce604ae3, -- 293: 0x1494
  0x40600333, -- 294: 0x1498
  0xc75ff06f -- 295: 0x149c
]

def code5 : List (BitVec 32) := [
  0x415e0eb3, -- 296: 0x14a0
  0x03d35a63, -- 297: 0x14a4
  0x01530e33, -- 298: 0x14a8
  0x41ce8333, -- 299: 0x14ac
  0x001e1e93, -- 300: 0x14b0
  0x01ce8eb3, -- 301: 0x14b4
  0x41da0a33, -- 302: 0x14b8
  0xd35a74e3, -- 303: 0x14bc
  0x00149e93, -- 304: 0x14c0
  0x009e8eb3, -- 305: 0x14c4
  0x01d40433, -- 306: 0x14c8
  0xc46042e3, -- 307: 0x14cc
  0x40600333, -- 308: 0x14d0
  0xcb5ff06f, -- 309: 0x14d4
  0x41c30333, -- 310: 0x14d8
  0x03535663, -- 311: 0x14dc
  0x00638e33, -- 312: 0x14e0
  0x001e1e13, -- 313: 0x14e4
  0x41ca0a33, -- 314: 0x14e8
  0xcf5a7ce3, -- 315: 0x14ec
  0x00249e13, -- 316: 0x14f0
  0x01c40433, -- 317: 0x14f4
  0x40600333, -- 318: 0x14f8
  0xc0604ae3, -- 319: 0x14fc
  0x40600333, -- 320: 0x1500
  0xc85ff06f, -- 321: 0x1504
  0x03d35c63, -- 322: 0x1508
  0x01d30e33, -- 323: 0x150c
  0x001a9e93, -- 324: 0x1510
  0x406e8333, -- 325: 0x1514
  0x002e1e93, -- 326: 0x1518
  0x01ce8eb3, -- 327: 0x151c
  0x41da0a33, -- 328: 0x1520
  0xcd5a70e3, -- 329: 0x1524
  0x00249e93, -- 330: 0x1528
  0x009e8eb3, -- 331: 0x152c
  0x01d40433, -- 332: 0x1530
  0xbc604ee3, -- 333: 0x1534
  0x40600333, -- 334: 0x1538
  0xc4dff06f, -- 335: 0x153c
  0x01538e33, -- 336: 0x1540
  0x001e5e13, -- 337: 0x1544
  0x035e5e33, -- 338: 0x1548
  0x035e0eb3, -- 339: 0x154c
  0x41d38333, -- 340: 0x1550
  0x026e0f33, -- 341: 0x1554
  0x41ea0a33, -- 342: 0x1558
  0xc95a74e3, -- 343: 0x155c
  0x406e8333, -- 344: 0x1560
  0x029e0f33, -- 345: 0x1564
  0x01e40433, -- 346: 0x1568
  0xba6042e3, -- 347: 0x156c
  0x40600333, -- 348: 0x1570
  0xc15ff06f -- 349: 0x1574
]

def image : Image := ⟨((code0 ++ code1) ++ (code2 ++ code3)) ++ (code4 ++ code5), []⟩

lemma len_code0 : code0.length = 68 := by decide
lemma len_code1 : code1.length = 66 := by decide
lemma len_code2 : code2.length = 54 := by decide
lemma len_code3 : code3.length = 54 := by decide
lemma len_code4 : code4.length = 54 := by decide
lemma len_code5 : code5.length = 54 := by decide

lemma get_code0 (k : Nat) (hk : k < 68) : image.code[k]? = code0[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp [len_code0, len_code1, len_code2, len_code3]; omega)]
  rw [List.getElem?_append_left (by simp [len_code0, len_code1]; omega)]
  rw [List.getElem?_append_left (by simp [len_code0]; omega)]

lemma get_code1 (k : Nat) (hk : k < 66) : image.code[68 + k]? = code1[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp [len_code0, len_code1, len_code2, len_code3]; omega)]
  rw [List.getElem?_append_left (by simp [len_code0, len_code1]; omega)]
  rw [List.getElem?_append_right (by simp [len_code0])]
  simp [len_code0]

lemma get_code2 (k : Nat) (hk : k < 54) : image.code[134 + k]? = code2[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp [len_code0, len_code1, len_code2, len_code3]; omega)]
  rw [List.getElem?_append_right (by simp [len_code0, len_code1])]
  rw [List.getElem?_append_left (by simp [len_code0, len_code1, len_code2]; omega)]
  simp [len_code0, len_code1]

lemma get_code3 (k : Nat) (hk : k < 54) : image.code[188 + k]? = code3[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2]
  rw [show 188 + k - (68 + 66) - 54 = k by omega]

lemma get_code4 (k : Nat) (hk : k < 54) : image.code[242 + k]? = code4[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3]
  rw [show 242 + k - (68 + 66 + (54 + 54)) = k by omega]

lemma get_code5 (k : Nat) (hk : k < 54) : image.code[296 + k]? = code5[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4]
  rw [show 296 + k - (68 + 66 + (54 + 54)) - 54 = k by omega]

def codeGet (idx : Nat) : Option (BitVec 32) :=
  if idx < 68 then code0[idx]?
  else if idx < 134 then code1[idx - 68]?
  else if idx < 188 then code2[idx - 134]?
  else if idx < 242 then code3[idx - 188]?
  else if idx < 296 then code4[idx - 242]?
  else if idx < 350 then code5[idx - 296]?
  else none

lemma image_code_length : image.code.length = 350 := by
  simp [image, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5]

lemma image_code_get (idx : Nat) : image.code[idx]? = codeGet idx := by
  unfold codeGet
  by_cases h0 : idx < 68
  · simp only [h0, ↓reduceIte]; exact get_code0 idx h0
  · simp only [h0, ↓reduceIte]
    by_cases h1 : idx < 134
    · simp only [h1, ↓reduceIte]
      have := get_code1 (idx - 68) (by omega)
      rwa [show 68 + (idx - 68) = idx by omega] at this
    · simp only [h1, ↓reduceIte]
      by_cases h2 : idx < 188
      · simp only [h2, ↓reduceIte]
        have := get_code2 (idx - 134) (by omega)
        rwa [show 134 + (idx - 134) = idx by omega] at this
      · simp only [h2, ↓reduceIte]
        by_cases h3 : idx < 242
        · simp only [h3, ↓reduceIte]
          have := get_code3 (idx - 188) (by omega)
          rwa [show 188 + (idx - 188) = idx by omega] at this
        · simp only [h3, ↓reduceIte]
          by_cases h4 : idx < 296
          · simp only [h4, ↓reduceIte]
            have := get_code4 (idx - 242) (by omega)
            rwa [show 242 + (idx - 242) = idx by omega] at this
          · simp only [h4, ↓reduceIte]
            by_cases h5 : idx < 350
            · simp only [h5, ↓reduceIte]
              have := get_code5 (idx - 296) (by omega)
              rwa [show 296 + (idx - 296) = idx by omega] at this
            · simp only [h5, ↓reduceIte]
              exact List.getElem?_eq_none (by rw [image_code_length]; omega)

end HermiteSVP.Fast244
