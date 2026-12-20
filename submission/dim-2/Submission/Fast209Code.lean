import RiscvMachine

namespace HermiteSVP.Fast209

open Riscv RiscvZkvm.Rv64

def code0 : List (BitVec 32) := [
  0x00853403, --   0: 0x1000
  0x0cd602e3, --   1: 0x1004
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
  0x0c035a63, --  18: 0x1048
  0x40600333, --  19: 0x104c
  0x074ae463, --  20: 0x1050
  0x00131313, --  21: 0x1054
  0x001a1e13, --  22: 0x1058
  0x41c303b3, --  23: 0x105c
  0x007a4e63, --  24: 0x1060
  0x01438eb3, --  25: 0x1064
  0x41da8ab3, --  26: 0x1068
  0x014afee3, --  27: 0x106c
  0x008484b3, --  28: 0x1070
  0x1c704463, --  29: 0x1074
  0x0310006f, --  30: 0x1078
  0x41c383b3, --  31: 0x107c
  0x0343d463, --  32: 0x1080
  0x00730eb3, --  33: 0x1084
  0x41da8ab3, --  34: 0x1088
  0x7f4afe63, --  35: 0x108c
  0x00141e93, --  36: 0x1090
  0x01d484b3, --  37: 0x1094
  0x407003b3, --  38: 0x1098
  0x24704463, --  39: 0x109c
  0x407003b3, --  40: 0x10a0
  0x1980006f, --  41: 0x10a4
  0x001e1e13, --  42: 0x10a8
  0x41438eb3, --  43: 0x10ac
  0x214ec863, --  44: 0x10b0
  0x0290006f, --  45: 0x10b4
  0x00131393, --  46: 0x10b8
  0x001a9e13, --  47: 0x10bc
  0x41c38333, --  48: 0x10c0
  0x006ace63, --  49: 0x10c4
  0x01530eb3, --  50: 0x10c8
  0x41da0a33, --  51: 0x10cc
  0x7d5a7c63, --  52: 0x10d0
  0x00940433, --  53: 0x10d4
  0x1a604c63, --  54: 0x10d8
  0x7ac0006f, --  55: 0x10dc
  0x41c30333, --  56: 0x10e0
  0x03535463, --  57: 0x10e4
  0x00638eb3, --  58: 0x10e8
  0x41da0a33 --  59: 0x10ec
]

def code1 : List (BitVec 32) := [
  0x7b5a7c63, --  60: 0x10f0
  0x00149e93, --  61: 0x10f4
  0x01d40433, --  62: 0x10f8
  0x40600333, --  63: 0x10fc
  0x0e604463, --  64: 0x1100
  0x40600333, --  65: 0x1104
  0x1880006f, --  66: 0x1108
  0x001e1e13, --  67: 0x110c
  0x41530eb3, --  68: 0x1110
  0x155ecc63, --  69: 0x1114
  0x4c80006f, --  70: 0x1118
  0x074ae463, --  71: 0x111c
  0x00131313, --  72: 0x1120
  0x001a1e13, --  73: 0x1124
  0x41c303b3, --  74: 0x1128
  0x007a4e63, --  75: 0x112c
  0x01438eb3, --  76: 0x1130
  0x41da8ab3, --  77: 0x1134
  0x754af863, --  78: 0x1138
  0x408484b3, --  79: 0x113c
  0x1a704263, --  80: 0x1140
  0x7640006f, --  81: 0x1144
  0x41c383b3, --  82: 0x1148
  0x0343d463, --  83: 0x114c
  0x00730eb3, --  84: 0x1150
  0x41da8ab3, --  85: 0x1154
  0x734af863, --  86: 0x1158
  0x00141e93, --  87: 0x115c
  0x41d484b3, --  88: 0x1160
  0x407003b3, --  89: 0x1164
  0x0c704a63, --  90: 0x1168
  0x407003b3, --  91: 0x116c
  0x1740006f, --  92: 0x1170
  0x001e1e13, --  93: 0x1174
  0x41438eb3, --  94: 0x1178
  0x094ece63, --  95: 0x117c
  0x1b80006f, --  96: 0x1180
  0x00131393, --  97: 0x1184
  0x001a9e13, --  98: 0x1188
  0x41c38333, --  99: 0x118c
  0x006ace63, -- 100: 0x1190
  0x01530eb3, -- 101: 0x1194
  0x41da0a33, -- 102: 0x1198
  0x715a7663, -- 103: 0x119c
  0x40940433, -- 104: 0x11a0
  0x04604263, -- 105: 0x11a4
  0x6e00006f, -- 106: 0x11a8
  0x41c30333, -- 107: 0x11ac
  0x03535463, -- 108: 0x11b0
  0x00638eb3, -- 109: 0x11b4
  0x41da0a33, -- 110: 0x11b8
  0x6f5a7663, -- 111: 0x11bc
  0x00149e93, -- 112: 0x11c0
  0x41d40433, -- 113: 0x11c4
  0x40600333, -- 114: 0x11c8
  0x0c604263, -- 115: 0x11cc
  0x40600333, -- 116: 0x11d0
  0x0140006f, -- 117: 0x11d4
  0x001e1e13, -- 118: 0x11d8
  0x41530eb3 -- 119: 0x11dc
]

def code2 : List (BitVec 32) := [
  0x135eca63, -- 120: 0x11e0
  0x1a10006f, -- 121: 0x11e4
  0x002a1e13, -- 122: 0x11e8
  0x41c303b3, -- 123: 0x11ec
  0x0343d063, -- 124: 0x11f0
  0x00730eb3, -- 125: 0x11f4
  0x41da8ab3, -- 126: 0x11f8
  0x694af663, -- 127: 0x11fc
  0x00141e93, -- 128: 0x1200
  0x41d484b3, -- 129: 0x1204
  0x0c704e63, -- 130: 0x1208
  0x69c0006f, -- 131: 0x120c
  0x41438eb3, -- 132: 0x1210
  0x134ed263, -- 133: 0x1214
  0x01d38e33, -- 134: 0x1218
  0x41da03b3, -- 135: 0x121c
  0x006e0e33, -- 136: 0x1220
  0x41ca8ab3, -- 137: 0x1224
  0x00141e93, -- 138: 0x1228
  0x008e8eb3, -- 139: 0x122c
  0x41d484b3, -- 140: 0x1230
  0x014ae463, -- 141: 0x1234
  0x6500006f, -- 142: 0x1238
  0x002a9e13, -- 143: 0x123c
  0x41c38333, -- 144: 0x1240
  0x03535063, -- 145: 0x1244
  0x00638eb3, -- 146: 0x1248
  0x41da0a33, -- 147: 0x124c
  0x655a7c63, -- 148: 0x1250
  0x00149e93, -- 149: 0x1254
  0x01d40433, -- 150: 0x1258
  0x02604a63, -- 151: 0x125c
  0x6280006f, -- 152: 0x1260
  0x41530eb3, -- 153: 0x1264
  0x375edc63, -- 154: 0x1268
  0x01d30e33, -- 155: 0x126c
  0x41da8333, -- 156: 0x1270
  0x007e0e33, -- 157: 0x1274
  0x41ca0a33, -- 158: 0x1278
  0x00149e93, -- 159: 0x127c
  0x009e8eb3, -- 160: 0x1280
  0x01d40433, -- 161: 0x1284
  0xf75a60e3, -- 162: 0x1288
  0x61c0006f, -- 163: 0x128c
  0x002a1e13, -- 164: 0x1290
  0x41c303b3, -- 165: 0x1294
  0x0343d063, -- 166: 0x1298
  0x00730eb3, -- 167: 0x129c
  0x41da8ab3, -- 168: 0x12a0
  0x5f4af263, -- 169: 0x12a4
  0x00141e93, -- 170: 0x12a8
  0x01d484b3, -- 171: 0x12ac
  0xf87046e3, -- 172: 0x12b0
  0x5f40006f, -- 173: 0x12b4
  0x41438eb3, -- 174: 0x12b8
  0x634ed063, -- 175: 0x12bc
  0x01d38e33, -- 176: 0x12c0
  0x41da03b3, -- 177: 0x12c4
  0x006e0e33, -- 178: 0x12c8
  0x41ca8ab3 -- 179: 0x12cc
]

def code3 : List (BitVec 32) := [
  0x00141e93, -- 180: 0x12d0
  0x008e8eb3, -- 181: 0x12d4
  0x01d484b3, -- 182: 0x12d8
  0x014ae463, -- 183: 0x12dc
  0x5a80006f, -- 184: 0x12e0
  0x002a9e13, -- 185: 0x12e4
  0x41c38333, -- 186: 0x12e8
  0x03535063, -- 187: 0x12ec
  0x00638eb3, -- 188: 0x12f0
  0x41da0a33, -- 189: 0x12f4
  0x5b5a7863, -- 190: 0x12f8
  0x00149e93, -- 191: 0x12fc
  0x41d40433, -- 192: 0x1300
  0xee6042e3, -- 193: 0x1304
  0x5800006f, -- 194: 0x1308
  0x41530eb3, -- 195: 0x130c
  0x075edae3, -- 196: 0x1310
  0x01d30e33, -- 197: 0x1314
  0x41da8333, -- 198: 0x1318
  0x007e0e33, -- 199: 0x131c
  0x41ca0a33, -- 200: 0x1320
  0x00149e93, -- 201: 0x1324
  0x009e8eb3, -- 202: 0x1328
  0x41d40433, -- 203: 0x132c
  0xf75a60e3, -- 204: 0x1330
  0x5740006f, -- 205: 0x1334
  0x414e8f33, -- 206: 0x1338
  0x034f5463, -- 207: 0x133c
  0x01d38e33, -- 208: 0x1340
  0x006e0e33, -- 209: 0x1344
  0x41ca8ab3, -- 210: 0x1348
  0x00141e93, -- 211: 0x134c
  0x008e8eb3, -- 212: 0x1350
  0x41d484b3, -- 213: 0x1354
  0x000f0393, -- 214: 0x1358
  0xf94ae4e3, -- 215: 0x135c
  0x5280006f, -- 216: 0x1360
  0x014e0fb3, -- 217: 0x1364
  0x05ff5c63, -- 218: 0x1368
  0x03ced463, -- 219: 0x136c
  0x00239f93, -- 220: 0x1370
  0x41fa8ab3, -- 221: 0x1374
  0x514af863, -- 222: 0x1378
  0x407e03b3, -- 223: 0x137c
  0x00241f13, -- 224: 0x1380
  0x41e484b3, -- 225: 0x1384
  0xea704ae3, -- 226: 0x1388
  0x407003b3, -- 227: 0x138c
  0xf55ff06f, -- 228: 0x1390
  0x002e9f93, -- 229: 0x1394
  0x01df8fb3, -- 230: 0x1398
  0x41fa8ab3, -- 231: 0x139c
  0x4f4af463, -- 232: 0x13a0
  0x41ee03b3, -- 233: 0x13a4
  0x00241f93, -- 234: 0x13a8
  0x008f8fb3, -- 235: 0x13ac
  0x41f484b3, -- 236: 0x13b0
  0xe87044e3, -- 237: 0x13b4
  0x407003b3, -- 238: 0x13b8
  0xf29ff06f -- 239: 0x13bc
]

def code4 : List (BitVec 32) := [
  0x001e1913, -- 240: 0x13c0
  0x412383b3, -- 241: 0x13c4
  0x0343d463, -- 242: 0x13c8
  0x00600f93, -- 243: 0x13cc
  0x03ff0eb3, -- 244: 0x13d0
  0x41da8ab3, -- 245: 0x13d4
  0x4b4af863, -- 246: 0x13d8
  0x03f40eb3, -- 247: 0x13dc
  0x41d484b3, -- 248: 0x13e0
  0xf003d0e3, -- 249: 0x13e4
  0x407003b3, -- 250: 0x13e8
  0xe51ff06f, -- 251: 0x13ec
  0x07f3d463, -- 252: 0x13f0
  0x414e09b3, -- 253: 0x13f4
  0x0333dc63, -- 254: 0x13f8
  0x414f0e33, -- 255: 0x13fc
  0x003e1e93, -- 256: 0x1400
  0x41ce8eb3, -- 257: 0x1404
  0x41da8ab3, -- 258: 0x1408
  0x474afe63, -- 259: 0x140c
  0x00341e93, -- 260: 0x1410
  0x408e8eb3, -- 261: 0x1414
  0x41d484b3, -- 262: 0x1418
  0x012f5663, -- 263: 0x141c
  0x41e903b3, -- 264: 0x1420
  0xe19ff06f, -- 265: 0x1424
  0x412f03b3, -- 266: 0x1428
  0xeb9ff06f, -- 267: 0x142c
  0x407e03b3, -- 268: 0x1430
  0x40730e33, -- 269: 0x1434
  0x002e1e13, -- 270: 0x1438
  0x41ca8ab3, -- 271: 0x143c
  0x454af463, -- 272: 0x1440
  0x00341e13, -- 273: 0x1444
  0x41c484b3, -- 274: 0x1448
  0xde7048e3, -- 275: 0x144c
  0x407003b3, -- 276: 0x1450
  0xe91ff06f, -- 277: 0x1454
  0x412383b3, -- 278: 0x1458
  0x0743d663, -- 279: 0x145c
  0x014389b3, -- 280: 0x1460
  0x0209de63, -- 281: 0x1464
  0x41cf0f33, -- 282: 0x1468
  0x014f0eb3, -- 283: 0x146c
  0x003e9e13, -- 284: 0x1470
  0x01de0e33, -- 285: 0x1474
  0x41ca8ab3, -- 286: 0x1478
  0x414af663, -- 287: 0x147c
  0x00341e13, -- 288: 0x1480
  0x008e0e33, -- 289: 0x1484
  0x41c484b3, -- 290: 0x1488
  0x012f5663, -- 291: 0x148c
  0x41e903b3, -- 292: 0x1490
  0xda9ff06f, -- 293: 0x1494
  0x412f03b3, -- 294: 0x1498
  0xe49ff06f, -- 295: 0x149c
  0x41cf0eb3, -- 296: 0x14a0
  0x00a00e13, -- 297: 0x14a4
  0x03ce8f33, -- 298: 0x14a8
  0x41ea8ab3 -- 299: 0x14ac
]

def code5 : List (BitVec 32) := [
  0x3d4afc63, -- 300: 0x14b0
  0x03c40f33, -- 301: 0x14b4
  0x41e484b3, -- 302: 0x14b8
  0xe203d4e3, -- 303: 0x14bc
  0x407003b3, -- 304: 0x14c0
  0xd79ff06f, -- 305: 0x14c4
  0x0d23de63, -- 306: 0x14c8
  0x07f3d863, -- 307: 0x14cc
  0x414e09b3, -- 308: 0x14d0
  0x0333dc63, -- 309: 0x14d4
  0x41ff0eb3, -- 310: 0x14d8
  0x00b00e13, -- 311: 0x14dc
  0x03ce8f33, -- 312: 0x14e0
  0x41ea8ab3, -- 313: 0x14e4
  0x3b4af063, -- 314: 0x14e8
  0x03c40f33, -- 315: 0x14ec
  0x41e484b3, -- 316: 0x14f0
  0x001a1e13, -- 317: 0x14f4
  0x01c3d663, -- 318: 0x14f8
  0x407e03b3, -- 319: 0x14fc
  0xd3dff06f, -- 320: 0x1500
  0x41c383b3, -- 321: 0x1504
  0xdddff06f, -- 322: 0x1508
  0x407e03b3, -- 323: 0x150c
  0x40730eb3, -- 324: 0x1510
  0x00600e13, -- 325: 0x1514
  0x03ce8f33, -- 326: 0x1518
  0x41ea8ab3, -- 327: 0x151c
  0x374af463, -- 328: 0x1520
  0x00141e93, -- 329: 0x1524
  0x03ce8f33, -- 330: 0x1528
  0x41e484b3, -- 331: 0x152c
  0xd07046e3, -- 332: 0x1530
  0x407003b3, -- 333: 0x1534
  0xdadff06f, -- 334: 0x1538
  0x41f383b3, -- 335: 0x153c
  0x001a1993, -- 336: 0x1540
  0x0333dc63, -- 337: 0x1544
  0x412f0eb3, -- 338: 0x1548
  0x014e8eb3, -- 339: 0x154c
  0x00d00e13, -- 340: 0x1550
  0x03ce8f33, -- 341: 0x1554
  0x41ea8ab3, -- 342: 0x1558
  0x334af663, -- 343: 0x155c
  0x03c40f33, -- 344: 0x1560
  0x41e484b3, -- 345: 0x1564
  0x0143d663, -- 346: 0x1568
  0x407a03b3, -- 347: 0x156c
  0xccdff06f, -- 348: 0x1570
  0x414383b3, -- 349: 0x1574
  0xd6dff06f, -- 350: 0x1578
  0x412f0eb3, -- 351: 0x157c
  0x00e00e13, -- 352: 0x1580
  0x03ce8f33, -- 353: 0x1584
  0x41ea8ab3, -- 354: 0x1588
  0x03c40f33, -- 355: 0x158c
  0x41e484b3, -- 356: 0x1590
  0x01498e33, -- 357: 0x1594
  0x407e03b3, -- 358: 0x1598
  0xcb4ae0e3 -- 359: 0x159c
]

def code6 : List (BitVec 32) := [
  0x2e80006f, -- 360: 0x15a0
  0x01430e33, -- 361: 0x15a4
  0x001e5e13, -- 362: 0x15a8
  0x034e5e33, -- 363: 0x15ac
  0x034e0eb3, -- 364: 0x15b0
  0x41d30fb3, -- 365: 0x15b4
  0x03fe0f33, -- 366: 0x15b8
  0x41ea8ab3, -- 367: 0x15bc
  0x2d4af463, -- 368: 0x15c0
  0x028e0f33, -- 369: 0x15c4
  0x41e484b3, -- 370: 0x15c8
  0x01dfd663, -- 371: 0x15cc
  0x41fe83b3, -- 372: 0x15d0
  0xc69ff06f, -- 373: 0x15d4
  0x41df83b3, -- 374: 0x15d8
  0xd09ff06f, -- 375: 0x15dc
  0x415e8f33, -- 376: 0x15e0
  0x035f5463, -- 377: 0x15e4
  0x01d30e33, -- 378: 0x15e8
  0x007e0e33, -- 379: 0x15ec
  0x41ca0a33, -- 380: 0x15f0
  0x00149e93, -- 381: 0x15f4
  0x009e8eb3, -- 382: 0x15f8
  0x01d40433, -- 383: 0x15fc
  0x000f0313, -- 384: 0x1600
  0xc95a66e3, -- 385: 0x1604
  0x2a00006f, -- 386: 0x1608
  0x015e0fb3, -- 387: 0x160c
  0x05ff5c63, -- 388: 0x1610
  0x03ced463, -- 389: 0x1614
  0x00231f93, -- 390: 0x1618
  0x41fa0a33, -- 391: 0x161c
  0x295a7463, -- 392: 0x1620
  0x406e0333, -- 393: 0x1624
  0x00249f13, -- 394: 0x1628
  0x01e40433, -- 395: 0x162c
  0xba604ce3, -- 396: 0x1630
  0x40600333, -- 397: 0x1634
  0xc59ff06f, -- 398: 0x1638
  0x002e9f93, -- 399: 0x163c
  0x01df8fb3, -- 400: 0x1640
  0x41fa0a33, -- 401: 0x1644
  0x275a7063, -- 402: 0x1648
  0x41ee0333, -- 403: 0x164c
  0x00249f93, -- 404: 0x1650
  0x009f8fb3, -- 405: 0x1654
  0x01f40433, -- 406: 0x1658
  0xb86046e3, -- 407: 0x165c
  0x40600333, -- 408: 0x1660
  0xc2dff06f, -- 409: 0x1664
  0x001e1913, -- 410: 0x1668
  0x41230333, -- 411: 0x166c
  0x03535463, -- 412: 0x1670
  0x00600f93, -- 413: 0x1674
  0x03ff0eb3, -- 414: 0x1678
  0x41da0a33, -- 415: 0x167c
  0x235a7463, -- 416: 0x1680
  0x03f48eb3, -- 417: 0x1684
  0x01d40433, -- 418: 0x1688
  0xc00352e3 -- 419: 0x168c
]

def code7 : List (BitVec 32) := [
  0x40600333, -- 420: 0x1690
  0xb55ff06f, -- 421: 0x1694
  0x07f35463, -- 422: 0x1698
  0x415e09b3, -- 423: 0x169c
  0x03335c63, -- 424: 0x16a0
  0x415f0e33, -- 425: 0x16a4
  0x003e1e93, -- 426: 0x16a8
  0x41ce8eb3, -- 427: 0x16ac
  0x41da0a33, -- 428: 0x16b0
  0x1f5a7a63, -- 429: 0x16b4
  0x00349e93, -- 430: 0x16b8
  0x409e8eb3, -- 431: 0x16bc
  0x01d40433, -- 432: 0x16c0
  0x012f5663, -- 433: 0x16c4
  0x41e90333, -- 434: 0x16c8
  0xb1dff06f, -- 435: 0x16cc
  0x412f0333, -- 436: 0x16d0
  0xbbdff06f, -- 437: 0x16d4
  0x406e0333, -- 438: 0x16d8
  0x40638e33, -- 439: 0x16dc
  0x002e1e13, -- 440: 0x16e0
  0x41ca0a33, -- 441: 0x16e4
  0x1d5a7063, -- 442: 0x16e8
  0x00349e13, -- 443: 0x16ec
  0x01c40433, -- 444: 0x16f0
  0xae604ae3, -- 445: 0x16f4
  0x40600333, -- 446: 0x16f8
  0xb95ff06f, -- 447: 0x16fc
  0x41230333, -- 448: 0x1700
  0x07535663, -- 449: 0x1704
  0x015309b3, -- 450: 0x1708
  0x0209de63, -- 451: 0x170c
  0x41cf0f33, -- 452: 0x1710
  0x015f0eb3, -- 453: 0x1714
  0x003e9e13, -- 454: 0x1718
  0x01de0e33, -- 455: 0x171c
  0x41ca0a33, -- 456: 0x1720
  0x195a7263, -- 457: 0x1724
  0x00349e13, -- 458: 0x1728
  0x009e0e33, -- 459: 0x172c
  0x01c40433, -- 460: 0x1730
  0x012f5663, -- 461: 0x1734
  0x41e90333, -- 462: 0x1738
  0xaadff06f, -- 463: 0x173c
  0x412f0333, -- 464: 0x1740
  0xb4dff06f, -- 465: 0x1744
  0x41cf0eb3, -- 466: 0x1748
  0x00a00e13, -- 467: 0x174c
  0x03ce8f33, -- 468: 0x1750
  0x41ea0a33, -- 469: 0x1754
  0x155a7863, -- 470: 0x1758
  0x03c48f33, -- 471: 0x175c
  0x01e40433, -- 472: 0x1760
  0xb20356e3, -- 473: 0x1764
  0x40600333, -- 474: 0x1768
  0xa7dff06f, -- 475: 0x176c
  0x0d235e63, -- 476: 0x1770
  0x07f35863, -- 477: 0x1774
  0x415e09b3, -- 478: 0x1778
  0x03335c63 -- 479: 0x177c
]

def code8 : List (BitVec 32) := [
  0x41ff0eb3, -- 480: 0x1780
  0x00b00e13, -- 481: 0x1784
  0x03ce8f33, -- 482: 0x1788
  0x41ea0a33, -- 483: 0x178c
  0x115a7c63, -- 484: 0x1790
  0x03c48f33, -- 485: 0x1794
  0x01e40433, -- 486: 0x1798
  0x001a9e13, -- 487: 0x179c
  0x01c35663, -- 488: 0x17a0
  0x406e0333, -- 489: 0x17a4
  0xa41ff06f, -- 490: 0x17a8
  0x41c30333, -- 491: 0x17ac
  0xae1ff06f, -- 492: 0x17b0
  0x406e0333, -- 493: 0x17b4
  0x40638eb3, -- 494: 0x17b8
  0x00600e13, -- 495: 0x17bc
  0x03ce8f33, -- 496: 0x17c0
  0x41ea0a33, -- 497: 0x17c4
  0x0f5a7063, -- 498: 0x17c8
  0x00149e93, -- 499: 0x17cc
  0x03ce8f33, -- 500: 0x17d0
  0x01e40433, -- 501: 0x17d4
  0xa06048e3, -- 502: 0x17d8
  0x40600333, -- 503: 0x17dc
  0xab1ff06f, -- 504: 0x17e0
  0x41f30333, -- 505: 0x17e4
  0x001a9993, -- 506: 0x17e8
  0x03335c63, -- 507: 0x17ec
  0x412f0eb3, -- 508: 0x17f0
  0x015e8eb3, -- 509: 0x17f4
  0x00d00e13, -- 510: 0x17f8
  0x03ce8f33, -- 511: 0x17fc
  0x41ea0a33, -- 512: 0x1800
  0x0b5a7263, -- 513: 0x1804
  0x03c48f33, -- 514: 0x1808
  0x01e40433, -- 515: 0x180c
  0x01535663, -- 516: 0x1810
  0x406a8333, -- 517: 0x1814
  0x9d1ff06f, -- 518: 0x1818
  0x41530333, -- 519: 0x181c
  0xa71ff06f, -- 520: 0x1820
  0x412f0eb3, -- 521: 0x1824
  0x00e00e13, -- 522: 0x1828
  0x03ce8f33, -- 523: 0x182c
  0x41ea0a33, -- 524: 0x1830
  0x03c48f33, -- 525: 0x1834
  0x01e40433, -- 526: 0x1838
  0x01598e33, -- 527: 0x183c
  0x406e0333, -- 528: 0x1840
  0x9b5a62e3, -- 529: 0x1844
  0x0600006f, -- 530: 0x1848
  0x01538e33, -- 531: 0x184c
  0x001e5e13, -- 532: 0x1850
  0x035e5e33, -- 533: 0x1854
  0x035e0eb3, -- 534: 0x1858
  0x41d38fb3, -- 535: 0x185c
  0x03fe0f33, -- 536: 0x1860
  0x41ea0a33, -- 537: 0x1864
  0x055a7063, -- 538: 0x1868
  0x029e0f33 -- 539: 0x186c
]

def code9 : List (BitVec 32) := [
  0x01e40433, -- 540: 0x1870
  0x01dfd663, -- 541: 0x1874
  0x41fe8333, -- 542: 0x1878
  0x96dff06f, -- 543: 0x187c
  0x41df8333, -- 544: 0x1880
  0xa0dff06f, -- 545: 0x1884
  0x00040e1b, -- 546: 0x1888
  0x41c40933, -- 547: 0x188c
  0x42095913, -- 548: 0x1890
  0x01c5b023, -- 549: 0x1894
  0x0125b423, -- 550: 0x1898
  0x00100293, -- 551: 0x189c
  0x00000513, -- 552: 0x18a0
  0x00000073, -- 553: 0x18a4
  0x00048e1b, -- 554: 0x18a8
  0x41c48933, -- 555: 0x18ac
  0x42095913, -- 556: 0x18b0
  0x01c5b023, -- 557: 0x18b4
  0x0125b423, -- 558: 0x18b8
  0x00100293, -- 559: 0x18bc
  0x00000513, -- 560: 0x18c0
  0x00000073, -- 561: 0x18c4
  0x0085b023, -- 562: 0x18c8
  0x0125b423, -- 563: 0x18cc
  0x00100293, -- 564: 0x18d0
  0x00000513, -- 565: 0x18d4
  0x00000073, -- 566: 0x18d8
  0x414e8f33, -- 567: 0x18dc
  0x034f5463, -- 568: 0x18e0
  0x01d38e33, -- 569: 0x18e4
  0x006e0e33, -- 570: 0x18e8
  0x41ca8ab3, -- 571: 0x18ec
  0x00141e93, -- 572: 0x18f0
  0x008e8eb3, -- 573: 0x18f4
  0x01d484b3, -- 574: 0x18f8
  0x000f0393, -- 575: 0x18fc
  0x934aeee3, -- 576: 0x1900
  0xf85ff06f, -- 577: 0x1904
  0x014e0fb3, -- 578: 0x1908
  0x05ff5c63, -- 579: 0x190c
  0x03ced463, -- 580: 0x1910
  0x00239f93, -- 581: 0x1914
  0x41fa8ab3, -- 582: 0x1918
  0xf74af6e3, -- 583: 0x191c
  0x407e03b3, -- 584: 0x1920
  0x00241f13, -- 585: 0x1924
  0x01e484b3, -- 586: 0x1928
  0x9a704ce3, -- 587: 0x192c
  0x407003b3, -- 588: 0x1930
  0x909ff06f, -- 589: 0x1934
  0x002e9f93, -- 590: 0x1938
  0x01df8fb3, -- 591: 0x193c
  0x41fa8ab3, -- 592: 0x1940
  0xf54af2e3, -- 593: 0x1944
  0x41ee03b3, -- 594: 0x1948
  0x00241f93, -- 595: 0x194c
  0x008f8fb3, -- 596: 0x1950
  0x01f484b3, -- 597: 0x1954
  0x987046e3, -- 598: 0x1958
  0x407003b3 -- 599: 0x195c
]

def code10 : List (BitVec 32) := [
  0x8ddff06f, -- 600: 0x1960
  0x001e1913, -- 601: 0x1964
  0x412383b3, -- 602: 0x1968
  0x0343d463, -- 603: 0x196c
  0x00600f93, -- 604: 0x1970
  0x03ff0eb3, -- 605: 0x1974
  0x41da8ab3, -- 606: 0x1978
  0xf14af6e3, -- 607: 0x197c
  0x03f40eb3, -- 608: 0x1980
  0x01d484b3, -- 609: 0x1984
  0x8a03dae3, -- 610: 0x1988
  0x407003b3, -- 611: 0x198c
  0x955ff06f, -- 612: 0x1990
  0x07f3d463, -- 613: 0x1994
  0x414e09b3, -- 614: 0x1998
  0x0333dc63, -- 615: 0x199c
  0x414f0e33, -- 616: 0x19a0
  0x003e1e93, -- 617: 0x19a4
  0x41ce8eb3, -- 618: 0x19a8
  0x41da8ab3, -- 619: 0x19ac
  0xed4afce3, -- 620: 0x19b0
  0x00341e93, -- 621: 0x19b4
  0x408e8eb3, -- 622: 0x19b8
  0x01d484b3, -- 623: 0x19bc
  0x012f5663, -- 624: 0x19c0
  0x41e903b3, -- 625: 0x19c4
  0x91dff06f, -- 626: 0x19c8
  0x412f03b3, -- 627: 0x19cc
  0x86dff06f, -- 628: 0x19d0
  0x407e03b3, -- 629: 0x19d4
  0x40730e33, -- 630: 0x19d8
  0x002e1e13, -- 631: 0x19dc
  0x41ca8ab3, -- 632: 0x19e0
  0xeb4af2e3, -- 633: 0x19e4
  0x00341e13, -- 634: 0x19e8
  0x01c484b3, -- 635: 0x19ec
  0x8e704ae3, -- 636: 0x19f0
  0x407003b3, -- 637: 0x19f4
  0x845ff06f, -- 638: 0x19f8
  0x412383b3, -- 639: 0x19fc
  0x0743d663, -- 640: 0x1a00
  0x014389b3, -- 641: 0x1a04
  0x0209de63, -- 642: 0x1a08
  0x41cf0f33, -- 643: 0x1a0c
  0x014f0eb3, -- 644: 0x1a10
  0x003e9e13, -- 645: 0x1a14
  0x01de0e33, -- 646: 0x1a18
  0x41ca8ab3, -- 647: 0x1a1c
  0xe74af4e3, -- 648: 0x1a20
  0x00341e13, -- 649: 0x1a24
  0x008e0e33, -- 650: 0x1a28
  0x01c484b3, -- 651: 0x1a2c
  0x012f5663, -- 652: 0x1a30
  0x41e903b3, -- 653: 0x1a34
  0x8adff06f, -- 654: 0x1a38
  0x412f03b3, -- 655: 0x1a3c
  0xffcff06f, -- 656: 0x1a40
  0x41cf0eb3, -- 657: 0x1a44
  0x00a00e13, -- 658: 0x1a48
  0x03ce8f33 -- 659: 0x1a4c
]

def code11 : List (BitVec 32) := [
  0x41ea8ab3, -- 660: 0x1a50
  0xe34afae3, -- 661: 0x1a54
  0x03c40f33, -- 662: 0x1a58
  0x01e484b3, -- 663: 0x1a5c
  0xfc03de63, -- 664: 0x1a60
  0x407003b3, -- 665: 0x1a64
  0x87dff06f, -- 666: 0x1a68
  0x0d23de63, -- 667: 0x1a6c
  0x07f3d863, -- 668: 0x1a70
  0x414e09b3, -- 669: 0x1a74
  0x0333dc63, -- 670: 0x1a78
  0x41ff0eb3, -- 671: 0x1a7c
  0x00b00e13, -- 672: 0x1a80
  0x03ce8f33, -- 673: 0x1a84
  0x41ea8ab3, -- 674: 0x1a88
  0xdf4afee3, -- 675: 0x1a8c
  0x03c40f33, -- 676: 0x1a90
  0x01e484b3, -- 677: 0x1a94
  0x001a1e13, -- 678: 0x1a98
  0x01c3d663, -- 679: 0x1a9c
  0x407e03b3, -- 680: 0x1aa0
  0x841ff06f, -- 681: 0x1aa4
  0x41c383b3, -- 682: 0x1aa8
  0xf90ff06f, -- 683: 0x1aac
  0x407e03b3, -- 684: 0x1ab0
  0x40730eb3, -- 685: 0x1ab4
  0x00600e13, -- 686: 0x1ab8
  0x03ce8f33, -- 687: 0x1abc
  0x41ea8ab3, -- 688: 0x1ac0
  0xdd4af2e3, -- 689: 0x1ac4
  0x00141e93, -- 690: 0x1ac8
  0x03ce8f33, -- 691: 0x1acc
  0x01e484b3, -- 692: 0x1ad0
  0x807048e3, -- 693: 0x1ad4
  0x407003b3, -- 694: 0x1ad8
  0xf60ff06f, -- 695: 0x1adc
  0x41f383b3, -- 696: 0x1ae0
  0x001a1993, -- 697: 0x1ae4
  0x0333dc63, -- 698: 0x1ae8
  0x412f0eb3, -- 699: 0x1aec
  0x014e8eb3, -- 700: 0x1af0
  0x00d00e13, -- 701: 0x1af4
  0x03ce8f33, -- 702: 0x1af8
  0x41ea8ab3, -- 703: 0x1afc
  0xd94af4e3, -- 704: 0x1b00
  0x03c40f33, -- 705: 0x1b04
  0x01e484b3, -- 706: 0x1b08
  0x0143d663, -- 707: 0x1b0c
  0x407a03b3, -- 708: 0x1b10
  0xfd0ff06f, -- 709: 0x1b14
  0x414383b3, -- 710: 0x1b18
  0xf20ff06f, -- 711: 0x1b1c
  0x412f0eb3, -- 712: 0x1b20
  0x00e00e13, -- 713: 0x1b24
  0x03ce8f33, -- 714: 0x1b28
  0x41ea8ab3, -- 715: 0x1b2c
  0x03c40f33, -- 716: 0x1b30
  0x01e484b3, -- 717: 0x1b34
  0x01498e33, -- 718: 0x1b38
  0x407e03b3 -- 719: 0x1b3c
]

def code12 : List (BitVec 32) := [
  0xfb4ae263, -- 720: 0x1b40
  0xd45ff06f, -- 721: 0x1b44
  0x01430e33, -- 722: 0x1b48
  0x001e5e13, -- 723: 0x1b4c
  0x034e5e33, -- 724: 0x1b50
  0x034e0eb3, -- 725: 0x1b54
  0x41d30fb3, -- 726: 0x1b58
  0x03fe0f33, -- 727: 0x1b5c
  0x41ea8ab3, -- 728: 0x1b60
  0xd34af2e3, -- 729: 0x1b64
  0x028e0f33, -- 730: 0x1b68
  0x01e484b3, -- 731: 0x1b6c
  0x01dfd663, -- 732: 0x1b70
  0x41fe83b3, -- 733: 0x1b74
  0xf6cff06f, -- 734: 0x1b78
  0x41df83b3, -- 735: 0x1b7c
  0xebcff06f, -- 736: 0x1b80
  0x415e8f33, -- 737: 0x1b84
  0x035f5463, -- 738: 0x1b88
  0x01d30e33, -- 739: 0x1b8c
  0x007e0e33, -- 740: 0x1b90
  0x41ca0a33, -- 741: 0x1b94
  0x00149e93, -- 742: 0x1b98
  0x009e8eb3, -- 743: 0x1b9c
  0x41d40433, -- 744: 0x1ba0
  0x000f0313, -- 745: 0x1ba4
  0xe55a6063, -- 746: 0x1ba8
  0xcfdff06f, -- 747: 0x1bac
  0x015e0fb3, -- 748: 0x1bb0
  0x05ff5c63, -- 749: 0x1bb4
  0x03ced463, -- 750: 0x1bb8
  0x00231f93, -- 751: 0x1bbc
  0x41fa0a33, -- 752: 0x1bc0
  0xcf5a72e3, -- 753: 0x1bc4
  0x406e0333, -- 754: 0x1bc8
  0x00249f13, -- 755: 0x1bcc
  0x41e40433, -- 756: 0x1bd0
  0xea604e63, -- 757: 0x1bd4
  0x40600333, -- 758: 0x1bd8
  0xe0cff06f, -- 759: 0x1bdc
  0x002e9f93, -- 760: 0x1be0
  0x01df8fb3, -- 761: 0x1be4
  0x41fa0a33, -- 762: 0x1be8
  0xcb5a7ee3, -- 763: 0x1bec
  0x41ee0333, -- 764: 0x1bf0
  0x00249f93, -- 765: 0x1bf4
  0x009f8fb3, -- 766: 0x1bf8
  0x41f40433, -- 767: 0x1bfc
  0xe8604863, -- 768: 0x1c00
  0x40600333, -- 769: 0x1c04
  0xde0ff06f, -- 770: 0x1c08
  0x001e1913, -- 771: 0x1c0c
  0x41230333, -- 772: 0x1c10
  0x03535463, -- 773: 0x1c14
  0x00600f93, -- 774: 0x1c18
  0x03ff0eb3, -- 775: 0x1c1c
  0x41da0a33, -- 776: 0x1c20
  0xc95a72e3, -- 777: 0x1c24
  0x03f48eb3, -- 778: 0x1c28
  0x41d40433 -- 779: 0x1c2c
]

def code13 : List (BitVec 32) := [
  0xda035c63, -- 780: 0x1c30
  0x40600333, -- 781: 0x1c34
  0xe58ff06f, -- 782: 0x1c38
  0x07f35463, -- 783: 0x1c3c
  0x415e09b3, -- 784: 0x1c40
  0x03335c63, -- 785: 0x1c44
  0x415f0e33, -- 786: 0x1c48
  0x003e1e93, -- 787: 0x1c4c
  0x41ce8eb3, -- 788: 0x1c50
  0x41da0a33, -- 789: 0x1c54
  0xc55a78e3, -- 790: 0x1c58
  0x00349e93, -- 791: 0x1c5c
  0x409e8eb3, -- 792: 0x1c60
  0x41d40433, -- 793: 0x1c64
  0x012f5663, -- 794: 0x1c68
  0x41e90333, -- 795: 0x1c6c
  0xe20ff06f, -- 796: 0x1c70
  0x412f0333, -- 797: 0x1c74
  0xd70ff06f, -- 798: 0x1c78
  0x406e0333, -- 799: 0x1c7c
  0x40638e33, -- 800: 0x1c80
  0x002e1e13, -- 801: 0x1c84
  0x41ca0a33, -- 802: 0x1c88
  0xc15a7ee3, -- 803: 0x1c8c
  0x00349e13, -- 804: 0x1c90
  0x41c40433, -- 805: 0x1c94
  0xde604c63, -- 806: 0x1c98
  0x40600333, -- 807: 0x1c9c
  0xd48ff06f, -- 808: 0x1ca0
  0x41230333, -- 809: 0x1ca4
  0x07535663, -- 810: 0x1ca8
  0x015309b3, -- 811: 0x1cac
  0x0209de63, -- 812: 0x1cb0
  0x41cf0f33, -- 813: 0x1cb4
  0x015f0eb3, -- 814: 0x1cb8
  0x003e9e13, -- 815: 0x1cbc
  0x01de0e33, -- 816: 0x1cc0
  0x41ca0a33, -- 817: 0x1cc4
  0xbf5a70e3, -- 818: 0x1cc8
  0x00349e13, -- 819: 0x1ccc
  0x009e0e33, -- 820: 0x1cd0
  0x41c40433, -- 821: 0x1cd4
  0x012f5663, -- 822: 0x1cd8
  0x41e90333, -- 823: 0x1cdc
  0xdb0ff06f, -- 824: 0x1ce0
  0x412f0333, -- 825: 0x1ce4
  0xd00ff06f, -- 826: 0x1ce8
  0x41cf0eb3, -- 827: 0x1cec
  0x00a00e13, -- 828: 0x1cf0
  0x03ce8f33, -- 829: 0x1cf4
  0x41ea0a33, -- 830: 0x1cf8
  0xbb5a76e3, -- 831: 0x1cfc
  0x03c48f33, -- 832: 0x1d00
  0x41e40433, -- 833: 0x1d04
  0xce035063, -- 834: 0x1d08
  0x40600333, -- 835: 0x1d0c
  0xd80ff06f, -- 836: 0x1d10
  0x0d235e63, -- 837: 0x1d14
  0x07f35863, -- 838: 0x1d18
  0x415e09b3 -- 839: 0x1d1c
]

def code14 : List (BitVec 32) := [
  0x03335c63, -- 840: 0x1d20
  0x41ff0eb3, -- 841: 0x1d24
  0x00b00e13, -- 842: 0x1d28
  0x03ce8f33, -- 843: 0x1d2c
  0x41ea0a33, -- 844: 0x1d30
  0xb75a7ae3, -- 845: 0x1d34
  0x03c48f33, -- 846: 0x1d38
  0x41e40433, -- 847: 0x1d3c
  0x001a9e13, -- 848: 0x1d40
  0x01c35663, -- 849: 0x1d44
  0x406e0333, -- 850: 0x1d48
  0xd44ff06f, -- 851: 0x1d4c
  0x41c30333, -- 852: 0x1d50
  0xc94ff06f, -- 853: 0x1d54
  0x406e0333, -- 854: 0x1d58
  0x40638eb3, -- 855: 0x1d5c
  0x00600e13, -- 856: 0x1d60
  0x03ce8f33, -- 857: 0x1d64
  0x41ea0a33, -- 858: 0x1d68
  0xb35a7ee3, -- 859: 0x1d6c
  0x00149e93, -- 860: 0x1d70
  0x03ce8f33, -- 861: 0x1d74
  0x41e40433, -- 862: 0x1d78
  0xd0604a63, -- 863: 0x1d7c
  0x40600333, -- 864: 0x1d80
  0xc64ff06f, -- 865: 0x1d84
  0x41f30333, -- 866: 0x1d88
  0x001a9993, -- 867: 0x1d8c
  0x03335c63, -- 868: 0x1d90
  0x412f0eb3, -- 869: 0x1d94
  0x015e8eb3, -- 870: 0x1d98
  0x00d00e13, -- 871: 0x1d9c
  0x03ce8f33, -- 872: 0x1da0
  0x41ea0a33, -- 873: 0x1da4
  0xb15a70e3, -- 874: 0x1da8
  0x03c48f33, -- 875: 0x1dac
  0x41e40433, -- 876: 0x1db0
  0x01535663, -- 877: 0x1db4
  0x406a8333, -- 878: 0x1db8
  0xcd4ff06f, -- 879: 0x1dbc
  0x41530333, -- 880: 0x1dc0
  0xc24ff06f, -- 881: 0x1dc4
  0x412f0eb3, -- 882: 0x1dc8
  0x00e00e13, -- 883: 0x1dcc
  0x03ce8f33, -- 884: 0x1dd0
  0x41ea0a33, -- 885: 0x1dd4
  0x03c48f33, -- 886: 0x1dd8
  0x41e40433, -- 887: 0x1ddc
  0x01598e33, -- 888: 0x1de0
  0x406e0333, -- 889: 0x1de4
  0xcb5a6463, -- 890: 0x1de8
  0xabdff06f, -- 891: 0x1dec
  0x01538e33, -- 892: 0x1df0
  0x001e5e13, -- 893: 0x1df4
  0x035e5e33, -- 894: 0x1df8
  0x035e0eb3, -- 895: 0x1dfc
  0x41d38fb3, -- 896: 0x1e00
  0x03fe0f33, -- 897: 0x1e04
  0x41ea0a33, -- 898: 0x1e08
  0xa95a7ee3 -- 899: 0x1e0c
]

def code15 : List (BitVec 32) := [
  0x029e0f33, -- 900: 0x1e10
  0x41e40433, -- 901: 0x1e14
  0x01dfd663, -- 902: 0x1e18
  0x41fe8333, -- 903: 0x1e1c
  0xc70ff06f, -- 904: 0x1e20
  0x41df8333, -- 905: 0x1e24
  0xbc0ff06f -- 906: 0x1e28
]

def image : Riscv.Image := { code := ((((code0 ++ code1) ++ (code2 ++ code3)) ++ ((code4 ++ code5) ++ (code6 ++ code7))) ++ (((code8 ++ code9) ++ (code10 ++ code11)) ++ ((code12 ++ code13) ++ (code14 ++ code15)))), data := [] }

lemma len_code0 : code0.length = 60 := rfl
lemma len_code1 : code1.length = 60 := rfl
lemma len_code2 : code2.length = 60 := rfl
lemma len_code3 : code3.length = 60 := rfl
lemma len_code4 : code4.length = 60 := rfl
lemma len_code5 : code5.length = 60 := rfl
lemma len_code6 : code6.length = 60 := rfl
lemma len_code7 : code7.length = 60 := rfl
lemma len_code8 : code8.length = 60 := rfl
lemma len_code9 : code9.length = 60 := rfl
lemma len_code10 : code10.length = 60 := rfl
lemma len_code11 : code11.length = 60 := rfl
lemma len_code12 : code12.length = 60 := rfl
lemma len_code13 : code13.length = 60 := rfl
lemma len_code14 : code14.length = 60 := rfl
lemma len_code15 : code15.length = 7 := rfl

lemma image_code_length : image.code.length = 907 := by
  unfold image; simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]

lemma get_code0 (k : Nat) (hk : k < 60) : image.code[k]? = code0[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]

lemma get_code1 (k : Nat) (hk : k < 60) : image.code[60 + k]? = code1[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code1[x]?) (by omega)

lemma get_code2 (k : Nat) (hk : k < 60) : image.code[120 + k]? = code2[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code2[x]?) (by omega)

lemma get_code3 (k : Nat) (hk : k < 60) : image.code[180 + k]? = code3[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code3[x]?) (by omega)

lemma get_code4 (k : Nat) (hk : k < 60) : image.code[240 + k]? = code4[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code4[x]?) (by omega)

lemma get_code5 (k : Nat) (hk : k < 60) : image.code[300 + k]? = code5[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code5[x]?) (by omega)

lemma get_code6 (k : Nat) (hk : k < 60) : image.code[360 + k]? = code6[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code6[x]?) (by omega)

lemma get_code7 (k : Nat) (hk : k < 60) : image.code[420 + k]? = code7[k]? := by
  unfold image
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code7[x]?) (by omega)

lemma get_code8 (k : Nat) (hk : k < 60) : image.code[480 + k]? = code8[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code8[x]?) (by omega)

lemma get_code9 (k : Nat) (hk : k < 60) : image.code[540 + k]? = code9[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code9[x]?) (by omega)

lemma get_code10 (k : Nat) (hk : k < 60) : image.code[600 + k]? = code10[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code10[x]?) (by omega)

lemma get_code11 (k : Nat) (hk : k < 60) : image.code[660 + k]? = code11[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code11[x]?) (by omega)

lemma get_code12 (k : Nat) (hk : k < 60) : image.code[720 + k]? = code12[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code12[x]?) (by omega)

lemma get_code13 (k : Nat) (hk : k < 60) : image.code[780 + k]? = code13[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code13[x]?) (by omega)

lemma get_code14 (k : Nat) (hk : k < 60) : image.code[840 + k]? = code14[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code14[x]?) (by omega)

lemma get_code15 (k : Nat) (hk : k < 7) : image.code[900 + k]? = code15[k]? := by
  unfold image
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]; omega)]
  simp only [List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4, len_code5, len_code6, len_code7, len_code8, len_code9, len_code10, len_code11, len_code12, len_code13, len_code14, len_code15]
  exact congrArg (fun x => code15[x]?) (by omega)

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
  else if idx < 660 then code10[idx - 600]?
  else if idx < 720 then code11[idx - 660]?
  else if idx < 780 then code12[idx - 720]?
  else if idx < 840 then code13[idx - 780]?
  else if idx < 900 then code14[idx - 840]?
  else if idx < 907 then code15[idx - 900]?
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
                      by_cases h10 : idx < 660
                      · simp only [h10, ↓reduceIte]
                        have := get_code10 (idx - 600) (by omega)
                        rwa [show 600 + (idx - 600) = idx by omega] at this
                      · simp only [h10, ↓reduceIte]
                        by_cases h11 : idx < 720
                        · simp only [h11, ↓reduceIte]
                          have := get_code11 (idx - 660) (by omega)
                          rwa [show 660 + (idx - 660) = idx by omega] at this
                        · simp only [h11, ↓reduceIte]
                          by_cases h12 : idx < 780
                          · simp only [h12, ↓reduceIte]
                            have := get_code12 (idx - 720) (by omega)
                            rwa [show 720 + (idx - 720) = idx by omega] at this
                          · simp only [h12, ↓reduceIte]
                            by_cases h13 : idx < 840
                            · simp only [h13, ↓reduceIte]
                              have := get_code13 (idx - 780) (by omega)
                              rwa [show 780 + (idx - 780) = idx by omega] at this
                            · simp only [h13, ↓reduceIte]
                              by_cases h14 : idx < 900
                              · simp only [h14, ↓reduceIte]
                                have := get_code14 (idx - 840) (by omega)
                                rwa [show 840 + (idx - 840) = idx by omega] at this
                              · simp only [h14, ↓reduceIte]
                                by_cases h15 : idx < 907
                                · simp only [h15, ↓reduceIte]
                                  have := get_code15 (idx - 900) (by omega)
                                  rwa [show 900 + (idx - 900) = idx by omega] at this
                                · simp only [h15, ↓reduceIte]
                                  exact List.getElem?_eq_none (by rw [image_code_length]; omega)

end HermiteSVP.Fast209
