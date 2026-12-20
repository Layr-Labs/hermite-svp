import RiscvMachine

namespace HermiteSVP.Fast219

open Riscv RiscvZkvm.Rv64

def code0 : List (BitVec 32) := [
  0x00853403, --   0: 0x1000
  0x36d60a63, --   1: 0x1004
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
  0x0c035263, --  18: 0x1048
  0x40600333, --  19: 0x104c
  0x074ae063, --  20: 0x1050
  0x00131313, --  21: 0x1054
  0x001a1e13, --  22: 0x1058
  0x41c303b3, --  23: 0x105c
  0x007a4e63, --  24: 0x1060
  0x01438eb3, --  25: 0x1064
  0x41da8ab3, --  26: 0x1068
  0x2d4af663, --  27: 0x106c
  0x008484b3, --  28: 0x1070
  0x1c704e63, --  29: 0x1074
  0x2e00006f, --  30: 0x1078
  0x41c383b3, --  31: 0x107c
  0x0343d463, --  32: 0x1080
  0x00730eb3, --  33: 0x1084
  0x41da8ab3, --  34: 0x1088
  0x2b4af663, --  35: 0x108c
  0x00141e93, --  36: 0x1090
  0x01d484b3, --  37: 0x1094
  0x407003b3, --  38: 0x1098
  0x26704663, --  39: 0x109c
  0x407003b3, --  40: 0x10a0
  0x1ac0006f, --  41: 0x10a4
  0x001e1e13, --  42: 0x10a8
  0x2300006f, --  43: 0x10ac
  0x00131393, --  44: 0x10b0
  0x001a9e13, --  45: 0x10b4
  0x41c38333, --  46: 0x10b8
  0x006ace63, --  47: 0x10bc
  0x01530eb3, --  48: 0x10c0
  0x41da0a33, --  49: 0x10c4
  0x295a7863, --  50: 0x10c8
  0x00940433, --  51: 0x10cc
  0x1c604e63, --  52: 0x10d0
  0x2640006f, --  53: 0x10d4
  0x41c30333, --  54: 0x10d8
  0x03535463, --  55: 0x10dc
  0x00638eb3, --  56: 0x10e0
  0x41da0a33, --  57: 0x10e4
  0x275a7863, --  58: 0x10e8
  0x00149e93 --  59: 0x10ec
]

def code1 : List (BitVec 32) := [
  0x01d40433, --  60: 0x10f0
  0x40600333, --  61: 0x10f4
  0x0e604e63, --  62: 0x10f8
  0x40600333, --  63: 0x10fc
  0x1ac0006f, --  64: 0x1100
  0x001e1e13, --  65: 0x1104
  0x0c00006f, --  66: 0x1108
  0x074ae063, --  67: 0x110c
  0x00131313, --  68: 0x1110
  0x001a1e13, --  69: 0x1114
  0x41c303b3, --  70: 0x1118
  0x007a4e63, --  71: 0x111c
  0x01438eb3, --  72: 0x1120
  0x41da8ab3, --  73: 0x1124
  0x214af863, --  74: 0x1128
  0x408484b3, --  75: 0x112c
  0x1c704c63, --  76: 0x1130
  0x2240006f, --  77: 0x1134
  0x41c383b3, --  78: 0x1138
  0x0343d463, --  79: 0x113c
  0x00730eb3, --  80: 0x1140
  0x41da8ab3, --  81: 0x1144
  0x1f4af863, --  82: 0x1148
  0x00141e93, --  83: 0x114c
  0x41d484b3, --  84: 0x1150
  0x407003b3, --  85: 0x1154
  0x0e704c63, --  86: 0x1158
  0x407003b3, --  87: 0x115c
  0x1a80006f, --  88: 0x1160
  0x001e1e13, --  89: 0x1164
  0x0bc0006f, --  90: 0x1168
  0x00131393, --  91: 0x116c
  0x001a9e13, --  92: 0x1170
  0x41c38333, --  93: 0x1174
  0x006ace63, --  94: 0x1178
  0x01530eb3, --  95: 0x117c
  0x41da0a33, --  96: 0x1180
  0x1d5a7a63, --  97: 0x1184
  0x40940433, --  98: 0x1188
  0x06604463, --  99: 0x118c
  0x1a80006f, -- 100: 0x1190
  0x41c30333, -- 101: 0x1194
  0x03535463, -- 102: 0x1198
  0x00638eb3, -- 103: 0x119c
  0x41da0a33, -- 104: 0x11a0
  0x1b5a7a63, -- 105: 0x11a4
  0x00149e93, -- 106: 0x11a8
  0x41d40433, -- 107: 0x11ac
  0x40600333, -- 108: 0x11b0
  0x0e604c63, -- 109: 0x11b4
  0x40600333, -- 110: 0x11b8
  0x0380006f, -- 111: 0x11bc
  0x001e1e13, -- 112: 0x11c0
  0x0bc0006f, -- 113: 0x11c4
  0x001a9e93, -- 114: 0x11c8
  0x37d35463, -- 115: 0x11cc
  0x01530e33, -- 116: 0x11d0
  0x406e8333, -- 117: 0x11d4
  0x001e1e93, -- 118: 0x11d8
  0x01ce8eb3 -- 119: 0x11dc
]

def code2 : List (BitVec 32) := [
  0x41da0a33, -- 120: 0x11e0
  0x175a7a63, -- 121: 0x11e4
  0x00149e93, -- 122: 0x11e8
  0x009e8eb3, -- 123: 0x11ec
  0x01d40433, -- 124: 0x11f0
  0x002a1e13, -- 125: 0x11f4
  0x41c303b3, -- 126: 0x11f8
  0x0343d463, -- 127: 0x11fc
  0x01438eb3, -- 128: 0x1200
  0x13d05a63, -- 129: 0x1204
  0x00730eb3, -- 130: 0x1208
  0x41da8ab3, -- 131: 0x120c
  0x134af463, -- 132: 0x1210
  0x00141e93, -- 133: 0x1214
  0x41d484b3, -- 134: 0x1218
  0x0e704663, -- 135: 0x121c
  0x1380006f, -- 136: 0x1220
  0x001a1e93, -- 137: 0x1224
  0x17d3d263, -- 138: 0x1228
  0x01438e33, -- 139: 0x122c
  0x407e83b3, -- 140: 0x1230
  0x001e1e93, -- 141: 0x1234
  0x01ce8eb3, -- 142: 0x1238
  0x41da8ab3, -- 143: 0x123c
  0x0f4afc63, -- 144: 0x1240
  0x00141e93, -- 145: 0x1244
  0x008e8eb3, -- 146: 0x1248
  0x41d484b3, -- 147: 0x124c
  0x002a9e13, -- 148: 0x1250
  0x41c38333, -- 149: 0x1254
  0xf75358e3, -- 150: 0x1258
  0x01530eb3, -- 151: 0x125c
  0x0fd05c63, -- 152: 0x1260
  0x00638eb3, -- 153: 0x1264
  0x41da0a33, -- 154: 0x1268
  0x0f5a7663, -- 155: 0x126c
  0x00149e93, -- 156: 0x1270
  0x01d40433, -- 157: 0x1274
  0x02604a63, -- 158: 0x1278
  0x0bc0006f, -- 159: 0x127c
  0x001a9e93, -- 160: 0x1280
  0x61d35063, -- 161: 0x1284
  0x01530e33, -- 162: 0x1288
  0x406e8333, -- 163: 0x128c
  0x001e1e93, -- 164: 0x1290
  0x01ce8eb3, -- 165: 0x1294
  0x41da0a33, -- 166: 0x1298
  0x0b5a7e63, -- 167: 0x129c
  0x00149e93, -- 168: 0x12a0
  0x009e8eb3, -- 169: 0x12a4
  0x41d40433, -- 170: 0x12a8
  0x002a1e13, -- 171: 0x12ac
  0x41c303b3, -- 172: 0x12b0
  0x0343d463, -- 173: 0x12b4
  0x01438eb3, -- 174: 0x12b8
  0x07d05e63, -- 175: 0x12bc
  0x00730eb3, -- 176: 0x12c0
  0x41da8ab3, -- 177: 0x12c4
  0x074af863, -- 178: 0x12c8
  0x00141e93 -- 179: 0x12cc
]

def code3 : List (BitVec 32) := [
  0x01d484b3, -- 180: 0x12d0
  0xf6704ee3, -- 181: 0x12d4
  0x0800006f, -- 182: 0x12d8
  0x001a1e93, -- 183: 0x12dc
  0x3fd3de63, -- 184: 0x12e0
  0x01438e33, -- 185: 0x12e4
  0x407e83b3, -- 186: 0x12e8
  0x001e1e93, -- 187: 0x12ec
  0x01ce8eb3, -- 188: 0x12f0
  0x41da8ab3, -- 189: 0x12f4
  0x054af063, -- 190: 0x12f8
  0x00141e93, -- 191: 0x12fc
  0x008e8eb3, -- 192: 0x1300
  0x01d484b3, -- 193: 0x1304
  0x002a9e13, -- 194: 0x1308
  0x41c38333, -- 195: 0x130c
  0xf75358e3, -- 196: 0x1310
  0x01530eb3, -- 197: 0x1314
  0x05d05063, -- 198: 0x1318
  0x00638eb3, -- 199: 0x131c
  0x41da0a33, -- 200: 0x1320
  0x035a7a63, -- 201: 0x1324
  0x00149e93, -- 202: 0x1328
  0x41d40433, -- 203: 0x132c
  0xec6042e3, -- 204: 0x1330
  0x0040006f, -- 205: 0x1334
  0x00040e1b, -- 206: 0x1338
  0x41c40933, -- 207: 0x133c
  0x42095913, -- 208: 0x1340
  0x01c5b023, -- 209: 0x1344
  0x0125b423, -- 210: 0x1348
  0x00100293, -- 211: 0x134c
  0x00000513, -- 212: 0x1350
  0x00000073, -- 213: 0x1354
  0x00048e1b, -- 214: 0x1358
  0x41c48933, -- 215: 0x135c
  0x42095913, -- 216: 0x1360
  0x01c5b023, -- 217: 0x1364
  0x0125b423, -- 218: 0x1368
  0x00100293, -- 219: 0x136c
  0x00000513, -- 220: 0x1370
  0x00000073, -- 221: 0x1374
  0x0085b023, -- 222: 0x1378
  0x0125b423, -- 223: 0x137c
  0x00100293, -- 224: 0x1380
  0x00000513, -- 225: 0x1384
  0x00000073, -- 226: 0x1388
  0x014e8f33, -- 227: 0x138c
  0x03e3d663, -- 228: 0x1390
  0x01438e33, -- 229: 0x1394
  0x41d383b3, -- 230: 0x1398
  0x001e1e93, -- 231: 0x139c
  0x01ce8eb3, -- 232: 0x13a0
  0x41da8ab3, -- 233: 0x13a4
  0xf94af8e3, -- 234: 0x13a8
  0x00141e93, -- 235: 0x13ac
  0x008e8eb3, -- 236: 0x13b0
  0x41d484b3, -- 237: 0x13b4
  0xf51ff06f, -- 238: 0x13b8
  0x01ee0fb3 -- 239: 0x13bc
]

def code4 : List (BitVec 32) := [
  0x07f3d263, -- 240: 0x13c0
  0x41c383b3, -- 241: 0x13c4
  0x0343d663, -- 242: 0x13c8
  0x407003b3, -- 243: 0x13cc
  0x40730e33, -- 244: 0x13d0
  0x001e1e13, -- 245: 0x13d4
  0x41ca8ab3, -- 246: 0x13d8
  0xf54afee3, -- 247: 0x13dc
  0x00241e13, -- 248: 0x13e0
  0x41c484b3, -- 249: 0x13e4
  0xe67044e3, -- 250: 0x13e8
  0x407003b3, -- 251: 0x13ec
  0xf19ff06f, -- 252: 0x13f0
  0x01e38e33, -- 253: 0x13f4
  0x407e83b3, -- 254: 0x13f8
  0x002e1e93, -- 255: 0x13fc
  0x01ce8eb3, -- 256: 0x1400
  0x41da8ab3, -- 257: 0x1404
  0xf34af8e3, -- 258: 0x1408
  0x00241e93, -- 259: 0x140c
  0x008e8eb3, -- 260: 0x1410
  0x41d484b3, -- 261: 0x1414
  0xe2704ce3, -- 262: 0x1418
  0x407003b3, -- 263: 0x141c
  0xee9ff06f, -- 264: 0x1420
  0x001e1913, -- 265: 0x1424
  0x412383b3, -- 266: 0x1428
  0x0343da63, -- 267: 0x142c
  0x00730e33, -- 268: 0x1430
  0x001e1e93, -- 269: 0x1434
  0x01ce8eb3, -- 270: 0x1438
  0x41da8ab3, -- 271: 0x143c
  0xef4afce3, -- 272: 0x1440
  0x00141e13, -- 273: 0x1444
  0x00241e93, -- 274: 0x1448
  0x01ce8eb3, -- 275: 0x144c
  0x41d484b3, -- 276: 0x1450
  0xea03dae3, -- 277: 0x1454
  0x407003b3, -- 278: 0x1458
  0xdf5ff06f, -- 279: 0x145c
  0x09f3de63, -- 280: 0x1460
  0x03e3dc63, -- 281: 0x1464
  0x01c38e33, -- 282: 0x1468
  0x014e0e33, -- 283: 0x146c
  0x407e83b3, -- 284: 0x1470
  0x003e1e93, -- 285: 0x1474
  0x41ce8eb3, -- 286: 0x1478
  0x41da8ab3, -- 287: 0x147c
  0xeb4afce3, -- 288: 0x1480
  0x00341e93, -- 289: 0x1484
  0x408e8eb3, -- 290: 0x1488
  0x41d484b3, -- 291: 0x148c
  0xdc7040e3, -- 292: 0x1490
  0x407003b3, -- 293: 0x1494
  0xe71ff06f, -- 294: 0x1498
  0x41c383b3, -- 295: 0x149c
  0x0343d663, -- 296: 0x14a0
  0x407003b3, -- 297: 0x14a4
  0x40730e33, -- 298: 0x14a8
  0x002e1e13 -- 299: 0x14ac
]

def code5 : List (BitVec 32) := [
  0x41ca8ab3, -- 300: 0x14b0
  0xe94af2e3, -- 301: 0x14b4
  0x00341e13, -- 302: 0x14b8
  0x41c484b3, -- 303: 0x14bc
  0xd87048e3, -- 304: 0x14c0
  0x407003b3, -- 305: 0x14c4
  0xe41ff06f, -- 306: 0x14c8
  0x01f38e33, -- 307: 0x14cc
  0x407e83b3, -- 308: 0x14d0
  0x003e1e93, -- 309: 0x14d4
  0x01ce8eb3, -- 310: 0x14d8
  0x41da8ab3, -- 311: 0x14dc
  0xe54afce3, -- 312: 0x14e0
  0x00341e93, -- 313: 0x14e4
  0x008e8eb3, -- 314: 0x14e8
  0x41d484b3, -- 315: 0x14ec
  0xd67040e3, -- 316: 0x14f0
  0x407003b3, -- 317: 0x14f4
  0xe11ff06f, -- 318: 0x14f8
  0x01430e33, -- 319: 0x14fc
  0x001e5e13, -- 320: 0x1500
  0x034e5e33, -- 321: 0x1504
  0x034e0eb3, -- 322: 0x1508
  0x41d303b3, -- 323: 0x150c
  0x027e0f33, -- 324: 0x1510
  0x41ea8ab3, -- 325: 0x1514
  0xe34af0e3, -- 326: 0x1518
  0x407e83b3, -- 327: 0x151c
  0x028e0f33, -- 328: 0x1520
  0x41e484b3, -- 329: 0x1524
  0xd27044e3, -- 330: 0x1528
  0x407003b3, -- 331: 0x152c
  0xdd9ff06f, -- 332: 0x1530
  0x015e8f33, -- 333: 0x1534
  0x03e35663, -- 334: 0x1538
  0x01530e33, -- 335: 0x153c
  0x41d30333, -- 336: 0x1540
  0x001e1e93, -- 337: 0x1544
  0x01ce8eb3, -- 338: 0x1548
  0x41da0a33, -- 339: 0x154c
  0xe15a74e3, -- 340: 0x1550
  0x00149e93, -- 341: 0x1554
  0x009e8eb3, -- 342: 0x1558
  0x01d40433, -- 343: 0x155c
  0xd4dff06f, -- 344: 0x1560
  0x01ee0fb3, -- 345: 0x1564
  0x07f35263, -- 346: 0x1568
  0x41c30333, -- 347: 0x156c
  0x03535663, -- 348: 0x1570
  0x40600333, -- 349: 0x1574
  0x40638e33, -- 350: 0x1578
  0x001e1e13, -- 351: 0x157c
  0x41ca0a33, -- 352: 0x1580
  0xdd5a7ae3, -- 353: 0x1584
  0x00249e13, -- 354: 0x1588
  0x01c40433, -- 355: 0x158c
  0xc66042e3, -- 356: 0x1590
  0x40600333, -- 357: 0x1594
  0xd15ff06f, -- 358: 0x1598
  0x01e30e33 -- 359: 0x159c
]

def code6 : List (BitVec 32) := [
  0x406e8333, -- 360: 0x15a0
  0x002e1e93, -- 361: 0x15a4
  0x01ce8eb3, -- 362: 0x15a8
  0x41da0a33, -- 363: 0x15ac
  0xdb5a74e3, -- 364: 0x15b0
  0x00249e93, -- 365: 0x15b4
  0x009e8eb3, -- 366: 0x15b8
  0x01d40433, -- 367: 0x15bc
  0xc2604ae3, -- 368: 0x15c0
  0x40600333, -- 369: 0x15c4
  0xce5ff06f, -- 370: 0x15c8
  0x001e1913, -- 371: 0x15cc
  0x41230333, -- 372: 0x15d0
  0x03535a63, -- 373: 0x15d4
  0x00638e33, -- 374: 0x15d8
  0x001e1e93, -- 375: 0x15dc
  0x01ce8eb3, -- 376: 0x15e0
  0x41da0a33, -- 377: 0x15e4
  0xd75a78e3, -- 378: 0x15e8
  0x00149e13, -- 379: 0x15ec
  0x00249e93, -- 380: 0x15f0
  0x01ce8eb3, -- 381: 0x15f4
  0x01d40433, -- 382: 0x15f8
  0xca0358e3, -- 383: 0x15fc
  0x40600333, -- 384: 0x1600
  0xbf1ff06f, -- 385: 0x1604
  0x09f35e63, -- 386: 0x1608
  0x03e35c63, -- 387: 0x160c
  0x01c30e33, -- 388: 0x1610
  0x015e0e33, -- 389: 0x1614
  0x406e8333, -- 390: 0x1618
  0x003e1e93, -- 391: 0x161c
  0x41ce8eb3, -- 392: 0x1620
  0x41da0a33, -- 393: 0x1624
  0xd35a78e3, -- 394: 0x1628
  0x00349e93, -- 395: 0x162c
  0x409e8eb3, -- 396: 0x1630
  0x01d40433, -- 397: 0x1634
  0xba604ee3, -- 398: 0x1638
  0x40600333, -- 399: 0x163c
  0xc6dff06f, -- 400: 0x1640
  0x41c30333, -- 401: 0x1644
  0x03535663, -- 402: 0x1648
  0x40600333, -- 403: 0x164c
  0x40638e33, -- 404: 0x1650
  0x002e1e13, -- 405: 0x1654
  0x41ca0a33, -- 406: 0x1658
  0xcf5a7ee3, -- 407: 0x165c
  0x00349e13, -- 408: 0x1660
  0x01c40433, -- 409: 0x1664
  0xb86046e3, -- 410: 0x1668
  0x40600333, -- 411: 0x166c
  0xc3dff06f, -- 412: 0x1670
  0x01f30e33, -- 413: 0x1674
  0x406e8333, -- 414: 0x1678
  0x003e1e93, -- 415: 0x167c
  0x01ce8eb3, -- 416: 0x1680
  0x41da0a33, -- 417: 0x1684
  0xcd5a78e3, -- 418: 0x1688
  0x00349e93 -- 419: 0x168c
]

def code7 : List (BitVec 32) := [
  0x009e8eb3, -- 420: 0x1690
  0x01d40433, -- 421: 0x1694
  0xb4604ee3, -- 422: 0x1698
  0x40600333, -- 423: 0x169c
  0xc0dff06f, -- 424: 0x16a0
  0x01538e33, -- 425: 0x16a4
  0x001e5e13, -- 426: 0x16a8
  0x035e5e33, -- 427: 0x16ac
  0x035e0eb3, -- 428: 0x16b0
  0x41d38333, -- 429: 0x16b4
  0x026e0f33, -- 430: 0x16b8
  0x41ea0a33, -- 431: 0x16bc
  0xc95a7ce3, -- 432: 0x16c0
  0x406e8333, -- 433: 0x16c4
  0x029e0f33, -- 434: 0x16c8
  0x01e40433, -- 435: 0x16cc
  0xb26042e3, -- 436: 0x16d0
  0x40600333, -- 437: 0x16d4
  0xbd5ff06f, -- 438: 0x16d8
  0x014e8f33, -- 439: 0x16dc
  0x03e3d663, -- 440: 0x16e0
  0x01438e33, -- 441: 0x16e4
  0x41d383b3, -- 442: 0x16e8
  0x001e1e93, -- 443: 0x16ec
  0x01ce8eb3, -- 444: 0x16f0
  0x41da8ab3, -- 445: 0x16f4
  0xc54af0e3, -- 446: 0x16f8
  0x00141e93, -- 447: 0x16fc
  0x008e8eb3, -- 448: 0x1700
  0x01d484b3, -- 449: 0x1704
  0xb49ff06f, -- 450: 0x1708
  0x01ee0fb3, -- 451: 0x170c
  0x07f3d263, -- 452: 0x1710
  0x41c383b3, -- 453: 0x1714
  0x0343d663, -- 454: 0x1718
  0x407003b3, -- 455: 0x171c
  0x40730e33, -- 456: 0x1720
  0x001e1e13, -- 457: 0x1724
  0x41ca8ab3, -- 458: 0x1728
  0xc14af6e3, -- 459: 0x172c
  0x00241e13, -- 460: 0x1730
  0x01c484b3, -- 461: 0x1734
  0xbc7048e3, -- 462: 0x1738
  0x407003b3, -- 463: 0x173c
  0xb11ff06f, -- 464: 0x1740
  0x01e38e33, -- 465: 0x1744
  0x407e83b3, -- 466: 0x1748
  0x002e1e93, -- 467: 0x174c
  0x01ce8eb3, -- 468: 0x1750
  0x41da8ab3, -- 469: 0x1754
  0xbf4af0e3, -- 470: 0x1758
  0x00241e93, -- 471: 0x175c
  0x008e8eb3, -- 472: 0x1760
  0x01d484b3, -- 473: 0x1764
  0xba7040e3, -- 474: 0x1768
  0x407003b3, -- 475: 0x176c
  0xae1ff06f, -- 476: 0x1770
  0x001e1913, -- 477: 0x1774
  0x412383b3, -- 478: 0x1778
  0x0343da63 -- 479: 0x177c
]

def code8 : List (BitVec 32) := [
  0x00730e33, -- 480: 0x1780
  0x001e1e93, -- 481: 0x1784
  0x01ce8eb3, -- 482: 0x1788
  0x41da8ab3, -- 483: 0x178c
  0xbb4af4e3, -- 484: 0x1790
  0x00141e13, -- 485: 0x1794
  0x00241e93, -- 486: 0x1798
  0x01ce8eb3, -- 487: 0x179c
  0x01d484b3, -- 488: 0x17a0
  0xaa03d6e3, -- 489: 0x17a4
  0x407003b3, -- 490: 0x17a8
  0xb5dff06f, -- 491: 0x17ac
  0x09f3de63, -- 492: 0x17b0
  0x03e3dc63, -- 493: 0x17b4
  0x01c38e33, -- 494: 0x17b8
  0x014e0e33, -- 495: 0x17bc
  0x407e83b3, -- 496: 0x17c0
  0x003e1e93, -- 497: 0x17c4
  0x41ce8eb3, -- 498: 0x17c8
  0x41da8ab3, -- 499: 0x17cc
  0xb74af4e3, -- 500: 0x17d0
  0x00341e93, -- 501: 0x17d4
  0x408e8eb3, -- 502: 0x17d8
  0x01d484b3, -- 503: 0x17dc
  0xb27044e3, -- 504: 0x17e0
  0x407003b3, -- 505: 0x17e4
  0xa69ff06f, -- 506: 0x17e8
  0x41c383b3, -- 507: 0x17ec
  0x0343d663, -- 508: 0x17f0
  0x407003b3, -- 509: 0x17f4
  0x40730e33, -- 510: 0x17f8
  0x002e1e13, -- 511: 0x17fc
  0x41ca8ab3, -- 512: 0x1800
  0xb34afae3, -- 513: 0x1804
  0x00341e13, -- 514: 0x1808
  0x01c484b3, -- 515: 0x180c
  0xae704ce3, -- 516: 0x1810
  0x407003b3, -- 517: 0x1814
  0xa39ff06f, -- 518: 0x1818
  0x01f38e33, -- 519: 0x181c
  0x407e83b3, -- 520: 0x1820
  0x003e1e93, -- 521: 0x1824
  0x01ce8eb3, -- 522: 0x1828
  0x41da8ab3, -- 523: 0x182c
  0xb14af4e3, -- 524: 0x1830
  0x00341e93, -- 525: 0x1834
  0x008e8eb3, -- 526: 0x1838
  0x01d484b3, -- 527: 0x183c
  0xac7044e3, -- 528: 0x1840
  0x407003b3, -- 529: 0x1844
  0xa09ff06f, -- 530: 0x1848
  0x01430e33, -- 531: 0x184c
  0x001e5e13, -- 532: 0x1850
  0x034e5e33, -- 533: 0x1854
  0x034e0eb3, -- 534: 0x1858
  0x41d303b3, -- 535: 0x185c
  0x027e0f33, -- 536: 0x1860
  0x41ea8ab3, -- 537: 0x1864
  0xad4af8e3, -- 538: 0x1868
  0x407e83b3 -- 539: 0x186c
]

def code9 : List (BitVec 32) := [
  0x028e0f33, -- 540: 0x1870
  0x01e484b3, -- 541: 0x1874
  0xa87048e3, -- 542: 0x1878
  0x407003b3, -- 543: 0x187c
  0x9d1ff06f, -- 544: 0x1880
  0x015e8f33, -- 545: 0x1884
  0x03e35663, -- 546: 0x1888
  0x01530e33, -- 547: 0x188c
  0x41d30333, -- 548: 0x1890
  0x001e1e93, -- 549: 0x1894
  0x01ce8eb3, -- 550: 0x1898
  0x41da0a33, -- 551: 0x189c
  0xab5a7ce3, -- 552: 0x18a0
  0x00149e93, -- 553: 0x18a4
  0x009e8eb3, -- 554: 0x18a8
  0x41d40433, -- 555: 0x18ac
  0x945ff06f, -- 556: 0x18b0
  0x01ee0fb3, -- 557: 0x18b4
  0x07f35263, -- 558: 0x18b8
  0x41c30333, -- 559: 0x18bc
  0x03535663, -- 560: 0x18c0
  0x40600333, -- 561: 0x18c4
  0x40638e33, -- 562: 0x18c8
  0x001e1e13, -- 563: 0x18cc
  0x41ca0a33, -- 564: 0x18d0
  0xa95a72e3, -- 565: 0x18d4
  0x00249e13, -- 566: 0x18d8
  0x41c40433, -- 567: 0x18dc
  0x9c6046e3, -- 568: 0x18e0
  0x40600333, -- 569: 0x18e4
  0x90dff06f, -- 570: 0x18e8
  0x01e30e33, -- 571: 0x18ec
  0x406e8333, -- 572: 0x18f0
  0x002e1e93, -- 573: 0x18f4
  0x01ce8eb3, -- 574: 0x18f8
  0x41da0a33, -- 575: 0x18fc
  0xa55a7ce3, -- 576: 0x1900
  0x00249e93, -- 577: 0x1904
  0x009e8eb3, -- 578: 0x1908
  0x41d40433, -- 579: 0x190c
  0x98604ee3, -- 580: 0x1910
  0x40600333, -- 581: 0x1914
  0x8ddff06f, -- 582: 0x1918
  0x001e1913, -- 583: 0x191c
  0x41230333, -- 584: 0x1920
  0x03535a63, -- 585: 0x1924
  0x00638e33, -- 586: 0x1928
  0x001e1e93, -- 587: 0x192c
  0x01ce8eb3, -- 588: 0x1930
  0x41da0a33, -- 589: 0x1934
  0xa35a70e3, -- 590: 0x1938
  0x00149e13, -- 591: 0x193c
  0x00249e93, -- 592: 0x1940
  0x01ce8eb3, -- 593: 0x1944
  0x41d40433, -- 594: 0x1948
  0x8a0354e3, -- 595: 0x194c
  0x40600333, -- 596: 0x1950
  0x959ff06f, -- 597: 0x1954
  0x09f35e63, -- 598: 0x1958
  0x03e35c63 -- 599: 0x195c
]

def code10 : List (BitVec 32) := [
  0x01c30e33, -- 600: 0x1960
  0x015e0e33, -- 601: 0x1964
  0x406e8333, -- 602: 0x1968
  0x003e1e93, -- 603: 0x196c
  0x41ce8eb3, -- 604: 0x1970
  0x41da0a33, -- 605: 0x1974
  0x9f5a70e3, -- 606: 0x1978
  0x00349e93, -- 607: 0x197c
  0x409e8eb3, -- 608: 0x1980
  0x41d40433, -- 609: 0x1984
  0x926042e3, -- 610: 0x1988
  0x40600333, -- 611: 0x198c
  0x865ff06f, -- 612: 0x1990
  0x41c30333, -- 613: 0x1994
  0x03535663, -- 614: 0x1998
  0x40600333, -- 615: 0x199c
  0x40638e33, -- 616: 0x19a0
  0x002e1e13, -- 617: 0x19a4
  0x41ca0a33, -- 618: 0x19a8
  0x9b5a76e3, -- 619: 0x19ac
  0x00349e13, -- 620: 0x19b0
  0x41c40433, -- 621: 0x19b4
  0x8e604ae3, -- 622: 0x19b8
  0x40600333, -- 623: 0x19bc
  0x835ff06f, -- 624: 0x19c0
  0x01f30e33, -- 625: 0x19c4
  0x406e8333, -- 626: 0x19c8
  0x003e1e93, -- 627: 0x19cc
  0x01ce8eb3, -- 628: 0x19d0
  0x41da0a33, -- 629: 0x19d4
  0x995a70e3, -- 630: 0x19d8
  0x00349e93, -- 631: 0x19dc
  0x009e8eb3, -- 632: 0x19e0
  0x41d40433, -- 633: 0x19e4
  0x8c6042e3, -- 634: 0x19e8
  0x40600333, -- 635: 0x19ec
  0x805ff06f, -- 636: 0x19f0
  0x01538e33, -- 637: 0x19f4
  0x001e5e13, -- 638: 0x19f8
  0x035e5e33, -- 639: 0x19fc
  0x035e0eb3, -- 640: 0x1a00
  0x41d38333, -- 641: 0x1a04
  0x026e0f33, -- 642: 0x1a08
  0x41ea0a33, -- 643: 0x1a0c
  0x955a74e3, -- 644: 0x1a10
  0x406e8333, -- 645: 0x1a14
  0x029e0f33, -- 646: 0x1a18
  0x41e40433, -- 647: 0x1a1c
  0x886046e3, -- 648: 0x1a20
  0x40600333, -- 649: 0x1a24
  0xfccff06f -- 650: 0x1a28
]

def image : Image := ⟨(((code0 ++ code1) ++ (code2 ++ code3)) ++ (code4 ++ code5)) ++ (((code6 ++ code7) ++ (code8 ++ code9)) ++ code10), []⟩

lemma len_code0 : code0.length = 60 := by decide
lemma len_code1 : code1.length = 60 := by decide
lemma len_code2 : code2.length = 60 := by decide
lemma len_code3 : code3.length = 60 := by decide
lemma len_code4 : code4.length = 60 := by decide
lemma len_code5 : code5.length = 60 := by decide
lemma len_code6 : code6.length = 60 := by decide
lemma len_code7 : code7.length = 60 := by decide
lemma len_code8 : code8.length = 60 := by decide
lemma len_code9 : code9.length = 60 := by decide
lemma len_code10 : code10.length = 51 := by decide

lemma image_code_length : image.code.length = 651 := by
  simp [image, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]

lemma get_code0 (k : Nat) (hk : k < 60) : image.code[k]? = code0[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]

lemma get_code1 (k : Nat) (hk : k < 60) : image.code[60 + k]? = code1[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code1[x]?) (by omega)

lemma get_code2 (k : Nat) (hk : k < 60) : image.code[120 + k]? = code2[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code2[x]?) (by omega)

lemma get_code3 (k : Nat) (hk : k < 60) : image.code[180 + k]? = code3[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code3[x]?) (by omega)

lemma get_code4 (k : Nat) (hk : k < 60) : image.code[240 + k]? = code4[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code4[x]?) (by omega)

lemma get_code5 (k : Nat) (hk : k < 60) : image.code[300 + k]? = code5[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code5[x]?) (by omega)

lemma get_code6 (k : Nat) (hk : k < 60) : image.code[360 + k]? = code6[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code6[x]?) (by omega)

lemma get_code7 (k : Nat) (hk : k < 60) : image.code[420 + k]? = code7[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code7[x]?) (by omega)

lemma get_code8 (k : Nat) (hk : k < 60) : image.code[480 + k]? = code8[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code8[x]?) (by omega)

lemma get_code9 (k : Nat) (hk : k < 60) : image.code[540 + k]? = code9[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code9[x]?) (by omega)

lemma get_code10 (k : Nat) (hk : k < 51) : image.code[600 + k]? = code10[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10]
  exact congrArg (fun x => code10[x]?) (by omega)

def codeGet (idx : Nat) : Option (BitVec 32) :=
  if idx < 60 then code0[idx]?
  else if idx < 120 then code1[idx - 60]?
  else if idx < 180 then code2[idx - 120]?
  else if idx < 240 then code3[idx - 180]?
  else if idx < 300 then code4[idx - 240]?
  else if idx < 360 then code5[idx - 300]?
  else if idx < 420 then code6[idx - 360]?
  else if idx < 480 then code7[idx - 420]?
  else if idx < 540 then code8[idx - 480]?
  else if idx < 600 then code9[idx - 540]?
  else if idx < 651 then code10[idx - 600]?
  else none

lemma image_code_get (idx : Nat) : image.code[idx]? = codeGet idx := by
  unfold codeGet
  by_cases h0 : idx < 60
  · simp only [h0, ↓reduceIte]
    exact get_code0 idx h0
  · simp only [h0, ↓reduceIte]
    by_cases h1 : idx < 120
    · simp only [h1, ↓reduceIte]
      have := get_code1 (idx - 60) (by omega)
      rwa [show 60 + (idx - 60) = idx by omega] at this
    · simp only [h1, ↓reduceIte]
      by_cases h2 : idx < 180
      · simp only [h2, ↓reduceIte]
        have := get_code2 (idx - 120) (by omega)
        rwa [show 120 + (idx - 120) = idx by omega] at this
      · simp only [h2, ↓reduceIte]
        by_cases h3 : idx < 240
        · simp only [h3, ↓reduceIte]
          have := get_code3 (idx - 180) (by omega)
          rwa [show 180 + (idx - 180) = idx by omega] at this
        · simp only [h3, ↓reduceIte]
          by_cases h4 : idx < 300
          · simp only [h4, ↓reduceIte]
            have := get_code4 (idx - 240) (by omega)
            rwa [show 240 + (idx - 240) = idx by omega] at this
          · simp only [h4, ↓reduceIte]
            by_cases h5 : idx < 360
            · simp only [h5, ↓reduceIte]
              have := get_code5 (idx - 300) (by omega)
              rwa [show 300 + (idx - 300) = idx by omega] at this
            · simp only [h5, ↓reduceIte]
              by_cases h6 : idx < 420
              · simp only [h6, ↓reduceIte]
                have := get_code6 (idx - 360) (by omega)
                rwa [show 360 + (idx - 360) = idx by omega] at this
              · simp only [h6, ↓reduceIte]
                by_cases h7 : idx < 480
                · simp only [h7, ↓reduceIte]
                  have := get_code7 (idx - 420) (by omega)
                  rwa [show 420 + (idx - 420) = idx by omega] at this
                · simp only [h7, ↓reduceIte]
                  by_cases h8 : idx < 540
                  · simp only [h8, ↓reduceIte]
                    have := get_code8 (idx - 480) (by omega)
                    rwa [show 480 + (idx - 480) = idx by omega] at this
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : idx < 600
                    · simp only [h9, ↓reduceIte]
                      have := get_code9 (idx - 540) (by omega)
                      rwa [show 540 + (idx - 540) = idx by omega] at this
                    · simp only [h9, ↓reduceIte]
                      by_cases h10 : idx < 651
                      · simp only [h10, ↓reduceIte]
                        have := get_code10 (idx - 600) (by omega)
                        rwa [show 600 + (idx - 600) = idx by omega] at this
                      · simp only [h10, ↓reduceIte]
                        exact List.getElem?_eq_none (by rw [image_code_length]; omega)

end HermiteSVP.Fast219
