import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride in bytes (`a2 * 8`). The entry `beq` dispatches on the output
slot width, comparing it against the input limb count in `a3`, which is one at every covered
precision: one-limb slots take the compact tail loop, two-limb slots a fully unrolled sixty-four
row straight line whose output pointer never moves, so every store uses a fixed immediate offset
and no trip counter, back edge or pointer bump is needed at all. The last row omits the stride
bump, which is dead.

The straight line always runs all sixty-four rows. With fewer than sixty-four rows the extra
"phantom" rows load on by the same `8 * n` stride, so they read the first words of the output
region and then the reserved scratch bytes above it, and they store into the reserved scratch
bytes just above the output region. Because the claimed space bound is exactly the bound forced
by the largest layout, the input, output and scratch regions together always end at
`DIMENSION_INPUT_BASE + 33800`, which is above every phantom address: the furthest phantom load
sits at `DIMENSION_INPUT_BASE + 8 + 8 * n * i` with `n ≤ 63` and `i ≤ 63`, and the furthest
phantom store at `DIMENSION_INPUT_BASE + 8 + 8 * n * n + 16 * i` with the same bounds. Nothing
outside the permitted regions is touched and no real slot is disturbed. At `n = 64` there is no
phantom row at all. The one-limb loop advances by exactly one slot per iteration and overshoots
nothing. Both paths reach the same final ECALL, a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --   0 slli x6,  a2, 3            -- x6 = 8*k
  0x50d70663, --   1 beq  a4,  a3, +1292          -- ONE at pc 0x1510
  0x00853383, --   2 ld   x7,  8(a0)            -- row 0
  0x43f3de13, --   3 srai x28, x7, 63
  0x0075b023, --   4 sd   x7,  0(a1)
  0x01c5b423, --   5 sd   x28, 8(a1)
  0x00650533, --   6 add  a0,  a0, x6
  0x00853383, --   7 ld   x7,  8(a0)            -- row 1
  0x43f3de13, --   8 srai x28, x7, 63
  0x0075b823, --   9 sd   x7,  16(a1)
  0x01c5bc23, --  10 sd   x28, 24(a1)
  0x00650533, --  11 add  a0,  a0, x6
  0x00853383, --  12 ld   x7,  8(a0)            -- row 2
  0x43f3de13, --  13 srai x28, x7, 63
  0x0275b023, --  14 sd   x7,  32(a1)
  0x03c5b423, --  15 sd   x28, 40(a1)
  0x00650533, --  16 add  a0,  a0, x6
  0x00853383, --  17 ld   x7,  8(a0)            -- row 3
  0x43f3de13, --  18 srai x28, x7, 63
  0x0275b823, --  19 sd   x7,  48(a1)
  0x03c5bc23, --  20 sd   x28, 56(a1)
  0x00650533, --  21 add  a0,  a0, x6
  0x00853383, --  22 ld   x7,  8(a0)            -- row 4
  0x43f3de13, --  23 srai x28, x7, 63
  0x0475b023, --  24 sd   x7,  64(a1)
  0x05c5b423, --  25 sd   x28, 72(a1)
  0x00650533, --  26 add  a0,  a0, x6
  0x00853383, --  27 ld   x7,  8(a0)            -- row 5
  0x43f3de13, --  28 srai x28, x7, 63
  0x0475b823, --  29 sd   x7,  80(a1)
  0x05c5bc23, --  30 sd   x28, 88(a1)
  0x00650533, --  31 add  a0,  a0, x6
  0x00853383, --  32 ld   x7,  8(a0)            -- row 6
  0x43f3de13, --  33 srai x28, x7, 63
  0x0675b023, --  34 sd   x7,  96(a1)
  0x07c5b423, --  35 sd   x28, 104(a1)
  0x00650533, --  36 add  a0,  a0, x6
  0x00853383, --  37 ld   x7,  8(a0)            -- row 7
  0x43f3de13, --  38 srai x28, x7, 63
  0x0675b823, --  39 sd   x7,  112(a1)
  0x07c5bc23, --  40 sd   x28, 120(a1)
  0x00650533, --  41 add  a0,  a0, x6
  0x00853383, --  42 ld   x7,  8(a0)            -- row 8
  0x43f3de13, --  43 srai x28, x7, 63
  0x0875b023, --  44 sd   x7,  128(a1)
  0x09c5b423, --  45 sd   x28, 136(a1)
  0x00650533, --  46 add  a0,  a0, x6
  0x00853383, --  47 ld   x7,  8(a0)            -- row 9
  0x43f3de13, --  48 srai x28, x7, 63
  0x0875b823, --  49 sd   x7,  144(a1)
  0x09c5bc23, --  50 sd   x28, 152(a1)
  0x00650533, --  51 add  a0,  a0, x6
  0x00853383, --  52 ld   x7,  8(a0)            -- row 10
  0x43f3de13, --  53 srai x28, x7, 63
  0x0a75b023, --  54 sd   x7,  160(a1)
  0x0bc5b423, --  55 sd   x28, 168(a1)
  0x00650533, --  56 add  a0,  a0, x6
  0x00853383, --  57 ld   x7,  8(a0)            -- row 11
  0x43f3de13, --  58 srai x28, x7, 63
  0x0a75b823, --  59 sd   x7,  176(a1)
  0x0bc5bc23, --  60 sd   x28, 184(a1)
  0x00650533, --  61 add  a0,  a0, x6
  0x00853383, --  62 ld   x7,  8(a0)            -- row 12
  0x43f3de13, --  63 srai x28, x7, 63
  0x0c75b023, --  64 sd   x7,  192(a1)
  0x0dc5b423, --  65 sd   x28, 200(a1)
  0x00650533, --  66 add  a0,  a0, x6
  0x00853383, --  67 ld   x7,  8(a0)            -- row 13
  0x43f3de13, --  68 srai x28, x7, 63
  0x0c75b823, --  69 sd   x7,  208(a1)
  0x0dc5bc23, --  70 sd   x28, 216(a1)
  0x00650533, --  71 add  a0,  a0, x6
  0x00853383, --  72 ld   x7,  8(a0)            -- row 14
  0x43f3de13, --  73 srai x28, x7, 63
  0x0e75b023, --  74 sd   x7,  224(a1)
  0x0fc5b423, --  75 sd   x28, 232(a1)
  0x00650533, --  76 add  a0,  a0, x6
  0x00853383, --  77 ld   x7,  8(a0)            -- row 15
  0x43f3de13, --  78 srai x28, x7, 63
  0x0e75b823, --  79 sd   x7,  240(a1)
  0x0fc5bc23, --  80 sd   x28, 248(a1)
  0x00650533, --  81 add  a0,  a0, x6
  0x00853383, --  82 ld   x7,  8(a0)            -- row 16
  0x43f3de13, --  83 srai x28, x7, 63
  0x1075b023, --  84 sd   x7,  256(a1)
  0x11c5b423, --  85 sd   x28, 264(a1)
  0x00650533, --  86 add  a0,  a0, x6
  0x00853383, --  87 ld   x7,  8(a0)            -- row 17
  0x43f3de13, --  88 srai x28, x7, 63
  0x1075b823, --  89 sd   x7,  272(a1)
  0x11c5bc23, --  90 sd   x28, 280(a1)
  0x00650533, --  91 add  a0,  a0, x6
  0x00853383, --  92 ld   x7,  8(a0)            -- row 18
  0x43f3de13, --  93 srai x28, x7, 63
  0x1275b023, --  94 sd   x7,  288(a1)
  0x13c5b423, --  95 sd   x28, 296(a1)
  0x00650533, --  96 add  a0,  a0, x6
  0x00853383, --  97 ld   x7,  8(a0)            -- row 19
  0x43f3de13, --  98 srai x28, x7, 63
  0x1275b823, --  99 sd   x7,  304(a1)
  0x13c5bc23, -- 100 sd   x28, 312(a1)
  0x00650533, -- 101 add  a0,  a0, x6
  0x00853383, -- 102 ld   x7,  8(a0)            -- row 20
  0x43f3de13, -- 103 srai x28, x7, 63
  0x1475b023, -- 104 sd   x7,  320(a1)
  0x15c5b423, -- 105 sd   x28, 328(a1)
  0x00650533, -- 106 add  a0,  a0, x6
  0x00853383, -- 107 ld   x7,  8(a0)            -- row 21
  0x43f3de13, -- 108 srai x28, x7, 63
  0x1475b823, -- 109 sd   x7,  336(a1)
  0x15c5bc23, -- 110 sd   x28, 344(a1)
  0x00650533, -- 111 add  a0,  a0, x6
  0x00853383, -- 112 ld   x7,  8(a0)            -- row 22
  0x43f3de13, -- 113 srai x28, x7, 63
  0x1675b023, -- 114 sd   x7,  352(a1)
  0x17c5b423, -- 115 sd   x28, 360(a1)
  0x00650533, -- 116 add  a0,  a0, x6
  0x00853383, -- 117 ld   x7,  8(a0)            -- row 23
  0x43f3de13, -- 118 srai x28, x7, 63
  0x1675b823, -- 119 sd   x7,  368(a1)
  0x17c5bc23, -- 120 sd   x28, 376(a1)
  0x00650533, -- 121 add  a0,  a0, x6
  0x00853383, -- 122 ld   x7,  8(a0)            -- row 24
  0x43f3de13, -- 123 srai x28, x7, 63
  0x1875b023, -- 124 sd   x7,  384(a1)
  0x19c5b423, -- 125 sd   x28, 392(a1)
  0x00650533, -- 126 add  a0,  a0, x6
  0x00853383, -- 127 ld   x7,  8(a0)            -- row 25
  0x43f3de13, -- 128 srai x28, x7, 63
  0x1875b823, -- 129 sd   x7,  400(a1)
  0x19c5bc23, -- 130 sd   x28, 408(a1)
  0x00650533, -- 131 add  a0,  a0, x6
  0x00853383, -- 132 ld   x7,  8(a0)            -- row 26
  0x43f3de13, -- 133 srai x28, x7, 63
  0x1a75b023, -- 134 sd   x7,  416(a1)
  0x1bc5b423, -- 135 sd   x28, 424(a1)
  0x00650533, -- 136 add  a0,  a0, x6
  0x00853383, -- 137 ld   x7,  8(a0)            -- row 27
  0x43f3de13, -- 138 srai x28, x7, 63
  0x1a75b823, -- 139 sd   x7,  432(a1)
  0x1bc5bc23, -- 140 sd   x28, 440(a1)
  0x00650533, -- 141 add  a0,  a0, x6
  0x00853383, -- 142 ld   x7,  8(a0)            -- row 28
  0x43f3de13, -- 143 srai x28, x7, 63
  0x1c75b023, -- 144 sd   x7,  448(a1)
  0x1dc5b423, -- 145 sd   x28, 456(a1)
  0x00650533, -- 146 add  a0,  a0, x6
  0x00853383, -- 147 ld   x7,  8(a0)            -- row 29
  0x43f3de13, -- 148 srai x28, x7, 63
  0x1c75b823, -- 149 sd   x7,  464(a1)
  0x1dc5bc23, -- 150 sd   x28, 472(a1)
  0x00650533, -- 151 add  a0,  a0, x6
  0x00853383, -- 152 ld   x7,  8(a0)            -- row 30
  0x43f3de13, -- 153 srai x28, x7, 63
  0x1e75b023, -- 154 sd   x7,  480(a1)
  0x1fc5b423, -- 155 sd   x28, 488(a1)
  0x00650533, -- 156 add  a0,  a0, x6
  0x00853383, -- 157 ld   x7,  8(a0)            -- row 31
  0x43f3de13, -- 158 srai x28, x7, 63
  0x1e75b823, -- 159 sd   x7,  496(a1)
  0x1fc5bc23, -- 160 sd   x28, 504(a1)
  0x00650533, -- 161 add  a0,  a0, x6
  0x00853383, -- 162 ld   x7,  8(a0)            -- row 32
  0x43f3de13, -- 163 srai x28, x7, 63
  0x2075b023, -- 164 sd   x7,  512(a1)
  0x21c5b423, -- 165 sd   x28, 520(a1)
  0x00650533, -- 166 add  a0,  a0, x6
  0x00853383, -- 167 ld   x7,  8(a0)            -- row 33
  0x43f3de13, -- 168 srai x28, x7, 63
  0x2075b823, -- 169 sd   x7,  528(a1)
  0x21c5bc23, -- 170 sd   x28, 536(a1)
  0x00650533, -- 171 add  a0,  a0, x6
  0x00853383, -- 172 ld   x7,  8(a0)            -- row 34
  0x43f3de13, -- 173 srai x28, x7, 63
  0x2275b023, -- 174 sd   x7,  544(a1)
  0x23c5b423, -- 175 sd   x28, 552(a1)
  0x00650533, -- 176 add  a0,  a0, x6
  0x00853383, -- 177 ld   x7,  8(a0)            -- row 35
  0x43f3de13, -- 178 srai x28, x7, 63
  0x2275b823, -- 179 sd   x7,  560(a1)
  0x23c5bc23, -- 180 sd   x28, 568(a1)
  0x00650533, -- 181 add  a0,  a0, x6
  0x00853383, -- 182 ld   x7,  8(a0)            -- row 36
  0x43f3de13, -- 183 srai x28, x7, 63
  0x2475b023, -- 184 sd   x7,  576(a1)
  0x25c5b423, -- 185 sd   x28, 584(a1)
  0x00650533, -- 186 add  a0,  a0, x6
  0x00853383, -- 187 ld   x7,  8(a0)            -- row 37
  0x43f3de13, -- 188 srai x28, x7, 63
  0x2475b823, -- 189 sd   x7,  592(a1)
  0x25c5bc23, -- 190 sd   x28, 600(a1)
  0x00650533, -- 191 add  a0,  a0, x6
  0x00853383, -- 192 ld   x7,  8(a0)            -- row 38
  0x43f3de13, -- 193 srai x28, x7, 63
  0x2675b023, -- 194 sd   x7,  608(a1)
  0x27c5b423, -- 195 sd   x28, 616(a1)
  0x00650533, -- 196 add  a0,  a0, x6
  0x00853383, -- 197 ld   x7,  8(a0)            -- row 39
  0x43f3de13, -- 198 srai x28, x7, 63
  0x2675b823, -- 199 sd   x7,  624(a1)
  0x27c5bc23, -- 200 sd   x28, 632(a1)
  0x00650533, -- 201 add  a0,  a0, x6
  0x00853383, -- 202 ld   x7,  8(a0)            -- row 40
  0x43f3de13, -- 203 srai x28, x7, 63
  0x2875b023, -- 204 sd   x7,  640(a1)
  0x29c5b423, -- 205 sd   x28, 648(a1)
  0x00650533, -- 206 add  a0,  a0, x6
  0x00853383, -- 207 ld   x7,  8(a0)            -- row 41
  0x43f3de13, -- 208 srai x28, x7, 63
  0x2875b823, -- 209 sd   x7,  656(a1)
  0x29c5bc23, -- 210 sd   x28, 664(a1)
  0x00650533, -- 211 add  a0,  a0, x6
  0x00853383, -- 212 ld   x7,  8(a0)            -- row 42
  0x43f3de13, -- 213 srai x28, x7, 63
  0x2a75b023, -- 214 sd   x7,  672(a1)
  0x2bc5b423, -- 215 sd   x28, 680(a1)
  0x00650533, -- 216 add  a0,  a0, x6
  0x00853383, -- 217 ld   x7,  8(a0)            -- row 43
  0x43f3de13, -- 218 srai x28, x7, 63
  0x2a75b823, -- 219 sd   x7,  688(a1)
  0x2bc5bc23, -- 220 sd   x28, 696(a1)
  0x00650533, -- 221 add  a0,  a0, x6
  0x00853383, -- 222 ld   x7,  8(a0)            -- row 44
  0x43f3de13, -- 223 srai x28, x7, 63
  0x2c75b023, -- 224 sd   x7,  704(a1)
  0x2dc5b423, -- 225 sd   x28, 712(a1)
  0x00650533, -- 226 add  a0,  a0, x6
  0x00853383, -- 227 ld   x7,  8(a0)            -- row 45
  0x43f3de13, -- 228 srai x28, x7, 63
  0x2c75b823, -- 229 sd   x7,  720(a1)
  0x2dc5bc23, -- 230 sd   x28, 728(a1)
  0x00650533, -- 231 add  a0,  a0, x6
  0x00853383, -- 232 ld   x7,  8(a0)            -- row 46
  0x43f3de13, -- 233 srai x28, x7, 63
  0x2e75b023, -- 234 sd   x7,  736(a1)
  0x2fc5b423, -- 235 sd   x28, 744(a1)
  0x00650533, -- 236 add  a0,  a0, x6
  0x00853383, -- 237 ld   x7,  8(a0)            -- row 47
  0x43f3de13, -- 238 srai x28, x7, 63
  0x2e75b823, -- 239 sd   x7,  752(a1)
  0x2fc5bc23, -- 240 sd   x28, 760(a1)
  0x00650533, -- 241 add  a0,  a0, x6
  0x00853383, -- 242 ld   x7,  8(a0)            -- row 48
  0x43f3de13, -- 243 srai x28, x7, 63
  0x3075b023, -- 244 sd   x7,  768(a1)
  0x31c5b423, -- 245 sd   x28, 776(a1)
  0x00650533, -- 246 add  a0,  a0, x6
  0x00853383, -- 247 ld   x7,  8(a0)            -- row 49
  0x43f3de13, -- 248 srai x28, x7, 63
  0x3075b823, -- 249 sd   x7,  784(a1)
  0x31c5bc23, -- 250 sd   x28, 792(a1)
  0x00650533, -- 251 add  a0,  a0, x6
  0x00853383, -- 252 ld   x7,  8(a0)            -- row 50
  0x43f3de13, -- 253 srai x28, x7, 63
  0x3275b023, -- 254 sd   x7,  800(a1)
  0x33c5b423, -- 255 sd   x28, 808(a1)
  0x00650533, -- 256 add  a0,  a0, x6
  0x00853383, -- 257 ld   x7,  8(a0)            -- row 51
  0x43f3de13, -- 258 srai x28, x7, 63
  0x3275b823, -- 259 sd   x7,  816(a1)
  0x33c5bc23, -- 260 sd   x28, 824(a1)
  0x00650533, -- 261 add  a0,  a0, x6
  0x00853383, -- 262 ld   x7,  8(a0)            -- row 52
  0x43f3de13, -- 263 srai x28, x7, 63
  0x3475b023, -- 264 sd   x7,  832(a1)
  0x35c5b423, -- 265 sd   x28, 840(a1)
  0x00650533, -- 266 add  a0,  a0, x6
  0x00853383, -- 267 ld   x7,  8(a0)            -- row 53
  0x43f3de13, -- 268 srai x28, x7, 63
  0x3475b823, -- 269 sd   x7,  848(a1)
  0x35c5bc23, -- 270 sd   x28, 856(a1)
  0x00650533, -- 271 add  a0,  a0, x6
  0x00853383, -- 272 ld   x7,  8(a0)            -- row 54
  0x43f3de13, -- 273 srai x28, x7, 63
  0x3675b023, -- 274 sd   x7,  864(a1)
  0x37c5b423, -- 275 sd   x28, 872(a1)
  0x00650533, -- 276 add  a0,  a0, x6
  0x00853383, -- 277 ld   x7,  8(a0)            -- row 55
  0x43f3de13, -- 278 srai x28, x7, 63
  0x3675b823, -- 279 sd   x7,  880(a1)
  0x37c5bc23, -- 280 sd   x28, 888(a1)
  0x00650533, -- 281 add  a0,  a0, x6
  0x00853383, -- 282 ld   x7,  8(a0)            -- row 56
  0x43f3de13, -- 283 srai x28, x7, 63
  0x3875b023, -- 284 sd   x7,  896(a1)
  0x39c5b423, -- 285 sd   x28, 904(a1)
  0x00650533, -- 286 add  a0,  a0, x6
  0x00853383, -- 287 ld   x7,  8(a0)            -- row 57
  0x43f3de13, -- 288 srai x28, x7, 63
  0x3875b823, -- 289 sd   x7,  912(a1)
  0x39c5bc23, -- 290 sd   x28, 920(a1)
  0x00650533, -- 291 add  a0,  a0, x6
  0x00853383, -- 292 ld   x7,  8(a0)            -- row 58
  0x43f3de13, -- 293 srai x28, x7, 63
  0x3a75b023, -- 294 sd   x7,  928(a1)
  0x3bc5b423, -- 295 sd   x28, 936(a1)
  0x00650533, -- 296 add  a0,  a0, x6
  0x00853383, -- 297 ld   x7,  8(a0)            -- row 59
  0x43f3de13, -- 298 srai x28, x7, 63
  0x3a75b823, -- 299 sd   x7,  944(a1)
  0x3bc5bc23, -- 300 sd   x28, 952(a1)
  0x00650533, -- 301 add  a0,  a0, x6
  0x00853383, -- 302 ld   x7,  8(a0)            -- row 60
  0x43f3de13, -- 303 srai x28, x7, 63
  0x3c75b023, -- 304 sd   x7,  960(a1)
  0x3dc5b423, -- 305 sd   x28, 968(a1)
  0x00650533, -- 306 add  a0,  a0, x6
  0x00853383, -- 307 ld   x7,  8(a0)            -- row 61
  0x43f3de13, -- 308 srai x28, x7, 63
  0x3c75b823, -- 309 sd   x7,  976(a1)
  0x3dc5bc23, -- 310 sd   x28, 984(a1)
  0x00650533, -- 311 add  a0,  a0, x6
  0x00853383, -- 312 ld   x7,  8(a0)            -- row 62
  0x43f3de13, -- 313 srai x28, x7, 63
  0x3e75b023, -- 314 sd   x7,  992(a1)
  0x3fc5b423, -- 315 sd   x28, 1000(a1)
  0x00650533, -- 316 add  a0,  a0, x6
  0x00853383, -- 317 ld   x7,  8(a0)            -- row 63 (no stride bump)
  0x43f3de13, -- 318 srai x28, x7, 63
  0x3e75b823, -- 319 sd   x7,  1008(a1)
  0x3fc5bc23, -- 320 sd   x28, 1016(a1)
  0x00100293, -- 321 addi t0,  zero, 1          -- EXIT
  0x00000513, -- 322 addi a0,  zero, 0
  0x00000073, -- 323 ecall
  0x00853383, -- 324 ld   x7,  8(a0)            -- ONE
  0x0075b023, -- 325 sd   x7,  0(a1)
  0x00650533, -- 326 add  a0,  a0, x6
  0x00858593, -- 327 addi a1,  a1, 8
  0xfef5e8e3, -- 328 bltu a1,  a5, -16           -- back to ONE
  0xfe1ff06f -- 329 jal  x0,  -32           -- EXIT
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n L row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n)
    (hj : j ≤ 63) :
    source n i + 8 ≤ destination n L j ∧ destination n L j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hLj : L * j ≤ 2 * 63 := Nat.mul_le_mul hL (by omega)
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem source_bound {n i : Nat} (dims : n ≤ 64) (hi : i ≤ 63) :
    source n i + 8 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims (show i ≤ 63 by omega)
  unfold source MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE; omega

private theorem destination_bound {n L i : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i ≤ 64) :
    destination n L i + 16 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have hLi : L * i ≤ 2 * 64 := Nat.mul_le_mul hL (by omega)
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem destination_aligned (n L row : Nat) : destination n L row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_lt {n L i j : Nat} (hL : 0 < L) (h : i < j) :
    destination n L i + 8 ≤ destination n L j := by
  have := Nat.mul_lt_mul_of_pos_left h hL
  unfold destination; omega

private theorem destination_gap {n i j : Nat} (h : i < j) :
    destination n 2 i + 16 ≤ destination n 2 j := by
  have := Nat.mul_lt_mul_of_pos_left h (show 0 < 2 by omega)
  unfold destination; omega

private theorem destination_end {n L i : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i ≤ 64) :
    destination n L i < 2 ^ 64 := by
  have := destination_bound (n := n) (L := L) (i := i) dims hL hi
  unfold MEMORY_BYTES at this; omega

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem inputBytes_eq {p n : Nat} (iw : inputLimbs p = 1) :
    inputBytes p n = 8 * (1 + n * n) := by
  unfold inputBytes; rw [iw, Nat.mul_one]

private theorem outputBytes_eq {p n L : Nat} (hl : outputLimbs p 2251799813152769 65536 = L) :
    outputBytes p n 2251799813152769 65536 = 8 * (L * n) := by
  unfold outputBytes; rw [hl, Nat.mul_assoc, Nat.mul_comm n L]

private theorem outputBase_eq {p n : Nat} (iw : inputLimbs p = 1) :
    riscvDimensionOutputBase p n = DIMENSION_INPUT_BASE + 8 * (1 + n * n) := by
  unfold riscvDimensionOutputBase; rw [inputBytes_eq iw]

/-- Nonnegative twelve-bit immediates sign-extend to themselves. -/
private theorem signExtend12_small {m : Nat} (h : m < 2048) :
    signExtend12 (BitVec.ofNat 12 m) = word m := by
  have hm : (BitVec.ofNat 12 m).toNat = m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 m).msb = false := by
    rw [BitVec.msb_eq_decide, hm]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12, BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hm,
    BitVec.toNat_ofNat]

/-! ## Permitted accesses

`Access` collects the addresses of the unrolled straight line and `AccessOne` those of the
one-limb loop.
-/

private structure Access (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < 64, regions.permits image (word (source n i)).toNat 8 false = true
  low : ∀ i < 64, regions.permits image (word (destination n 2 i)).toNat 8 true = true
  high : ∀ i < 64, regions.permits image (word (destination n 2 i + 8)).toNat 8 true = true

private structure AccessOne (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  low : ∀ i < n, regions.permits image (word (destination n 1 i)).toNat 8 true = true

/-- A reach of `33792` bytes past the first input word covers every two-limb overshoot: with
fewer than sixty-four rows the phantom rows store at most one hundred and twenty-eight words
above the output region and the phantom loads walk the `8 * n` stride no further than row `63` of
a basis with at most `63` rows. Sixty-four rows overshoot nothing and need no reach at all. -/
private theorem access {p n : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n < 64 → 33792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    Access n (dimensionRegions p n image S 2251799813152769 65536) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have dims : n ≤ 64 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hle : i ≤ 63 := by omega
    have haddr : source n i < 2 ^ 64 := by
      have := source_bound (n := n) (i := i) dims hle
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · -- Real rows read the input region.
      have hrow := Nat.mul_lt_mul_of_pos_left hin (show 0 < n by omega)
      have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [inputBytes_eq iw]
        unfold source
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have hn63 : n ≤ 63 := by omega
      have hi63 : i ≤ 63 := hle
      rcases Nat.lt_or_ge i (n + 2) with near | far
      · -- The first two phantom loads read the output region.
        have hrow : n * i ≤ n * n + n := by
          have : n * i ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
          omega
        have allowed : regionContains (riscvDimensionOutputBase p n,
            outputBytes p n 2251799813152769 65536) (source n i) 8 = true := by
          simp only [regionContains, decide_eq_true_eq]
          rw [outputBase_eq iw, outputBytes_eq hl]
          have hrow' : n * n ≤ n * i := Nat.mul_le_mul_left n hin
          unfold source
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
      · -- The remaining phantom loads read reserved scratch bytes.
        have scratch := hs (by omega)
        have reach : n * i ≤ 3969 := Nat.mul_le_mul hn63 hi63
        have hrow : n * (n + 2) ≤ n * i := Nat.mul_le_mul_left n far
        have allowed : regionContains (riscvDimensionOutputBase p n +
            outputBytes p n 2251799813152769 65536,
            (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) (source n i) 8 = true := by
          simp only [regionContains, decide_eq_true_eq]
          rw [outputBase_eq iw, outputBytes_eq hl]
          have expand : n * (n + 2) = n * n + 2 * n := by ring
          unfold source
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ 63 := by omega
    have haddr : destination n 2 i < 2 ^ 64 := destination_end dims (by omega) (by omega)
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (destination n 2 i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have scratch := hs (by omega)
      have hn63 : n ≤ 63 := by omega
      have hi63 : i ≤ 63 := hle
      have square : n * n ≤ 3969 := Nat.mul_le_mul hn63 hn63
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 2251799813152769 65536,
          (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
          (destination n 2 i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have hge : 2 * n ≤ 2 * i := Nat.mul_le_mul_left 2 hin
        have hlt : 2 * i ≤ 2 * 63 := Nat.mul_le_mul_left 2 hi63
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ 63 := by omega
    have haddr : destination n 2 i + 8 < 2 ^ 64 := by
      have := destination_bound (n := n) (L := 2) (i := i) dims (by omega) (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (destination n 2 i + 8) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have scratch := hs (by omega)
      have hn63 : n ≤ 63 := by omega
      have hi63 : i ≤ 63 := hle
      have square : n * n ≤ 3969 := Nat.mul_le_mul hn63 hn63
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 2251799813152769 65536,
          (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
          (destination n 2 i + 8) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have hge : 2 * n ≤ 2 * i := Nat.mul_le_mul_left 2 hin
        have hlt : 2 * i ≤ 2 * 63 := Nat.mul_le_mul_left 2 hi63
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- One-limb slots are written exactly once each, so the compact loop stays inside the input and
output regions and needs no scratch at all. -/
private theorem accessOne {p n : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 2251799813152769 65536 = 1) :
    AccessOne n (dimensionRegions p n image S 2251799813152769 65536) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have dims : n ≤ 64 := by omega
  refine ⟨?_, ?_⟩
  · intro i hi
    have haddr : source n i < 2 ^ 64 := by
      have := source_bound (n := n) (i := i) dims (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      rw [inputBytes_eq iw]
      unfold source
      omega
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have haddr : destination n 1 i < 2 ^ 64 := destination_end dims (by omega) (by omega)
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have allowed : regionContains (riscvDimensionOutputBase p n,
        outputBytes p n 2251799813152769 65536) (destination n 1 i) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      rw [outputBase_eq iw, outputBytes_eq hl]
      unfold destination
      omega
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-! ## Machine-state plumbing -/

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

private theorem read_write_separate {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n)
    (hj : j ≤ 63) :
    word (source n i) ≠ word (destination n L j) ∧
      word (source n i) ≠ word (destination n L j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hL hi hj
  unfold MEMORY_BYTES at h64
  exact ⟨encoded_ne (by omega) (by omega) (by omega), encoded_ne (by omega) (by omega) (by omega)⟩

private theorem setPC_getReg (s : State) (v : Word) (r : Reg) :
    (s.setPC v).getReg r = s.getReg r := by
  cases r <;> rfl

private theorem setPC_getMem (s : State) (v : Word) (a : Word) :
    (s.setPC v).getMem a = s.getMem a := rfl

private theorem branch_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem beq_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem beq_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem branch_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem pc_step (m : Nat) : word m + 4 = word (m + 4) := by
  rw [show (4 : BitVec 64) = word 4 from rfl, ← BitVec.ofNat_add]

/-! ## The unrolled straight line

The output pointer never moves, so `a1` keeps the address of row zero throughout and every store
uses a fixed immediate. `src` counts the rows the *input* pointer has already stepped past and
`index` the rows already copied; the four-instruction body raises `index` and the stride bump
raises `src`, which is why the dead bump on the final row can simply be dropped.
-/

private structure Rows (n walked index : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * walked))
  dst : s.getReg .x11 = word (destination n 2 0)
  endp : s.getReg .x15 = word (destination n 2 n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n 2 i.val)) = input i
  highs : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n 2 i.val + 8)) = BitVec.sshiftRight (input i) 63

set_option maxHeartbeats 2000000 in
/-- The four-instruction body of one row at code offset `j`: load, sign word, two stores. -/
private theorem row_body {n index j : Nat} {low high : BitVec 12} {input : Fin n → Word}
    {s : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64)
    (hi : index < 64)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x7 low)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x28 high)))
    (hj : j + 3 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (hlow : s.getReg .x11 + signExtend12 low = word (destination n 2 index))
    (hhigh : s.getReg .x11 + signExtend12 high = word (destination n 2 index + 8))
    (row : Rows n index index input s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧ Rows n index (index + 1) input next ∧
      next.pc = word (4096 + 4 * (j + 4)) := by
  have hle : index ≤ 63 := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 low)
  let next := execInstrBr s3 (.SD .x11 .x28 high)

  have at1 : s1.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : s2.pc = word (4096 + 4 * (j + 2)) := by
    change s1.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : s3.pc = word (4096 + 4 * (j + 3)) := by
    change s2.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have at4 : next.pc = word (4096 + 4 * (j + 4)) := by
    change s3.pc + 4 = _; rw [at3, pc_step]; congr 1 <;> omega

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have inMemory := destination_bound (n := n) (L := 2) (i := index) dims (by omega) (by omega)
  have inMem64 : destination n 2 index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; exact access_word (source_bound dims hle) (source_aligned n index)
  have lowAddr : s2.getReg .x11 + signExtend12 low = word (destination n 2 index) := hlow
  have highAddr : s3.getReg .x11 + signExtend12 high = word (destination n 2 index + 8) := hhigh
  have storeLowOK : accessValid (s2.getReg .x11 + signExtend12 low) 8 = true := by
    rw [lowAddr]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have storeHighOK : accessValid (s3.getReg .x11 + signExtend12 high) 8 = true := by
    rw [highAddr]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n 2 index
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n index)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 .x10 8)) (by omega) pc c0)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 (j + 2) (.base (.SD .x11 .x7 low)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x11 + signExtend12 low).toNat 8 true = true
      rw [lowAddr]; exact acc.low index hi
    change (if accessValid (s2.getReg .x11 + signExtend12 low) 8 then some s3 else none) = _
    rw [storeLowOK]; rfl
  have storeHigh : GuardedRuns regions image s3 next 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 (j + 3) (.base (.SD .x11 .x28 high)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x11 + signExtend12 high).toNat 8 true = true
      rw [highAddr]; exact acc.high index hi
    change (if accessValid (s3.getReg .x11 + signExtend12 high) 8 then some next else none) = _
    rw [storeHighOK]; rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh, ?_, at4⟩

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 2 index + 8) then
        BitVec.sshiftRight (s.getMem (word (source n index))) 63
      else if a = word (destination n 2 index) then s.getMem (word (source n index))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x11 + signExtend12 high) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, highAddr]
    have hsign : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n index))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [hsign]
    change (if a = word (destination n 2 index + 8) then _ else
      (s2.setMem (s2.getReg .x11 + signExtend12 low) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, lowAddr, show s2.getReg .x7 = s.getMem (word (source n index)) from loaded]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 = _; exact row.src
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x15 = _; exact row.endp
  · intro i
    have sep := read_write_separate (L := 2) dims (by omega) i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst same
      have ne : word (destination n 2 i.val) ≠ word (destination n 2 i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have lt := destination_gap (n := n) (show i.val < index by omega)
      have ne1 : word (destination n 2 i.val) ≠ word (destination n 2 index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n 2 i.val) ≠ word (destination n 2 index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have lt := destination_gap (n := n) (show i.val < index by omega)
      have al := destination_aligned n 2 i.val
      have al2 := destination_aligned n 2 index
      have ne1 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i (by omega)]

/-- The two fixed store offsets of row `index`, from the immovable output pointer. -/
private theorem store_offsets {n index : Nat} {s : State}
    (h : s.getReg .x11 = word (destination n 2 0)) (hi : index ≤ 63) :
    s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * index)) =
        word (destination n 2 index) ∧
      s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * index + 8)) =
        word (destination n 2 index + 8) := by
  constructor
  · rw [h, signExtend12_small (show 16 * index < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega
  · rw [h, signExtend12_small (show 16 * index + 8 < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega

/-- The stride bump that ends every row but the last. -/
private theorem row_bump {n index j : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions}
    (c4 : (image.code[j]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n index (index + 1) input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ Rows n (index + 1) (index + 1) input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.ADD .x10 .x10 .x6)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have advance : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADD .x10 .x10 .x6)) hj pc c4) rfl rfl
  have memSame (a : Word) : next.getMem a = s.getMem a := rfl
  refine ⟨next, advance, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x15 = _; exact row.endp
  · intro i; rw [memSame]; exact row.inputs i
  · intro i earlier; rw [memSame]; exact row.lows i earlier
  · intro i earlier; rw [memSame]; exact row.highs i earlier

/-! ### Code lookups for the repeated block

Each of the sixty-three bumped rows sits at code offset `2 + 5 * i`, so one bounded case split
settles the five fetches once and for all instead of unrolling them into the chain.
-/

private theorem block_ld (i : Nat) (hi : i < 63) :
    (image.code[2 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem block_srai (i : Nat) (hi : i < 63) :
    (image.code[2 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem block_low (i : Nat) (hi : i < 63) :
    (image.code[2 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * i)))) := by
  interval_cases i <;> rfl

private theorem block_high (i : Nat) (hi : i < 63) :
    (image.code[2 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * i + 8)))) := by
  interval_cases i <;> rfl

private theorem block_add (i : Nat) (hi : i < 63) :
    (image.code[2 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-- The first sixty-three rows, five instructions each, composed by induction on the row index. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64)
    (pc : start.pc = word (4096 + 4 * 2)) (initial : Rows n 0 0 input start) (t : Nat)
    (ht : t ≤ 63) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      Rows n t t input finish ∧ finish.pc = word (4096 + 4 * (2 + 5 * t)) := by
  induction t with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial, by rw [pc]⟩
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨hlow, hhigh⟩ := store_offsets row.dst (show t ≤ 63 by omega)
    obtain ⟨body, bodyRun, bodyRow, bodyPc⟩ :=
      row_body acc dims (show t < 64 by omega) (block_ld t (by omega)) (block_srai t (by omega))
        (block_low t (by omega)) (block_high t (by omega)) (by omega) pcMid hlow hhigh row
    obtain ⟨finish, bumpRun, bumpRow, bumpPc⟩ :=
      row_bump (block_add t (by omega)) (by omega) bodyPc bodyRow
    refine ⟨finish, ?_, bumpRow, ?_⟩
    · rw [show 5 * (t + 1) = 5 * t + (4 + 1) from by omega]
      exact previous.thenDo (bodyRun.thenDo bumpRun)
    · rw [bumpPc]; apply congrArg word; omega

/-! ## The one-limb loop -/

private structure RowsOne (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n 1 index)
  endp : s.getReg .x15 = word (destination n 1 n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n 1 i.val)) = input i

/-- One five-instruction iteration of the compact loop, including its back edge. -/
private theorem one_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (acc : AccessOne n regions) (dims : n ≤ 64) (hi : index < n)
    (pc : s.pc = word 0x1510) (row : RowsOne n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ RowsOne n (index + 1) input next ∧
      next.pc = if index + 1 < n then word 0x1510 else word 0x1524 := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BLTU .x11 .x15 (-16))

  have at1 : s1.pc = word 0x1514 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = word 0x1518 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = word 0x151c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = word 0x1520 := by change s3.pc + 4 = _; rw [at3]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have inMemory := destination_bound (n := n) (L := 1) (i := index) dims (by omega) (by omega)
  have inMem64 : destination n 1 index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; exact access_word (source_bound dims (by omega)) (source_aligned n index)
  have lowAddr : s1.getReg .x11 = word (destination n 1 index) := row.dst
  have storeOK : accessValid (s1.getReg .x11 + 0#64) 8 = true := by
    rw [BitVec.add_zero, lowAddr]
    exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have loaded : s1.getReg .x7 = s.getMem (word (source n index)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 324 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 325 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, lowAddr]; exact acc.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 326 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 327 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 328 (.base (.BLTU .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = s4.getReg r := branch_regs s4 .x11 .x15 (-16) r
  have nextMem (a : Word) : next.getMem a = s4.getMem a := branch_mem s4 .x11 .x15 (-16) a
  have memAfter (a : Word) : s4.getMem a =
      if a = word (destination n 1 index) then s.getMem (word (source n index))
      else s.getMem a := by
    change (s1.setMem (s1.getReg .x11 + 0#64) (s1.getReg .x7)).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, lowAddr, loaded]
    rfl
  have dstAfter : s4.getReg .x11 = word (destination n 1 (index + 1)) := by
    change s3.getReg .x11 + signExtend12 8 = _
    rw [show s3.getReg .x11 = word (destination n 1 index) from row.dst,
      show signExtend12 (8 : BitVec 12) = word 8 from by decide, ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega
  have srcAfter : s4.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 1))) := by
    change s2.getReg .x10 + s2.getReg .x6 = _
    rw [show s2.getReg .x10 = s.getReg .x10 from rfl, show s2.getReg .x6 = s.getReg .x6 from rfl,
      row.src, row.stride, ← BitVec.ofNat_add]
    apply congrArg word
    ring
  have strideAfter : s4.getReg .x6 = word (8 * n) := row.stride
  have endAfter : s4.getReg .x15 = word (destination n 1 n) := row.endp
  refine ⟨next, load.thenDo store |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch,
    ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nextRegs]; exact strideAfter
    · rw [nextRegs]; exact srcAfter
    · rw [nextRegs]; exact dstAfter
    · rw [nextRegs]; exact endAfter
    · intro i
      have sep := read_write_separate (L := 1) dims (by omega) i.isLt (show index ≤ 63 by omega)
      rw [nextMem, memAfter, if_neg sep.1, row.inputs]
    · intro i earlier
      by_cases same : i.val = index
      · subst same
        rw [nextMem, memAfter, if_pos rfl]
        exact row.inputs i
      · have lt := destination_lt (n := n) (L := 1) (by omega) (show i.val < index by omega)
        have bound := destination_bound (n := n) (L := 1) (i := index) dims (by omega) (by omega)
        unfold MEMORY_BYTES at bound
        have ne : word (destination n 1 i.val) ≠ word (destination n 1 index) :=
          encoded_ne (by omega) (by omega) (by omega)
        rw [nextMem, memAfter, if_neg ne]
        exact row.lows i (by omega)
  · have hereBound : destination n 1 (index + 1) < 2 ^ 64 :=
      destination_end dims (by omega) (by omega)
    have endBound : destination n 1 n < 2 ^ 64 := destination_end dims (by omega) (by omega)
    have nextPc : next.pc =
        if BitVec.ult (s4.getReg .x11) (s4.getReg .x15) = true
        then word 0x1510 else word 0x1524 := by
      dsimp only [next, execInstrBr]
      by_cases taken : BitVec.ult (s4.getReg .x11) (s4.getReg .x15) = true
      · rw [if_pos taken, if_pos taken]
        change s4.pc + signExtend13 (-16) = _
        rw [at4]; decide
      · rw [if_neg taken, if_neg taken]
        change s4.pc + 4 = _
        rw [at4]; decide
    rw [nextPc, dstAfter, endAfter]
    by_cases more : index + 1 < n
    · have ult : BitVec.ult (word (destination n 1 (index + 1))) (word (destination n 1 n)) = true := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq]
        unfold destination
        omega
      rw [if_pos ult, if_pos more]
    · have ult : ¬ (BitVec.ult (word (destination n 1 (index + 1)))
          (word (destination n 1 n)) = true) := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq, Nat.not_lt]
        unfold destination
        omega
      rw [if_neg ult, if_neg more]

private theorem copy_ones {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (acc : AccessOne n regions) (dims : n ≤ 64) (hpos : 0 < n)
    (pc : start.pc = word 0x1510) (initial : RowsOne n 0 input start) (t : Nat) (ht : t ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      RowsOne n t input finish ∧
      finish.pc = if t < n then word 0x1510 else word 0x1524 := by
  induction t with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial, by rw [pc, if_pos (by omega)]⟩
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    have hlt : t < n := by omega
    rw [if_pos hlt] at pcMid
    obtain ⟨finish, step, row', pc'⟩ := one_step acc dims hlt pcMid row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row', pc'⟩

/-! ## Whole runs -/

private theorem sign_extension_decode (y : BitVec 64) :
    (y.toNat : Int) + 2 ^ 64 * ((BitVec.sshiftRight y 63).toInt) = y.toInt := by
  have h1 := BitVec.toInt_eq_msb_cond y
  have h2 : (BitVec.sshiftRight y 63).toInt = y.toInt >>> (63 : Nat) := by
    rw [BitVec.toInt_sshiftRight]
  have lo := BitVec.le_toInt y
  have hi := BitVec.toInt_lt (x := y)
  rw [h2, Int.shiftRight_eq_div_pow]
  push_cast
  cases hm : y.msb
  · simp [hm] at h1
    omega
  · simp [hm] at h1
    omega

private theorem execute_two {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 324 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x13 = word 1) (slot : s.getReg .x14 = word 2)
    (endReg : s.getReg .x15 = word (destination n 2 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 324 := by
  let first := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr first (.BEQ .x14 .x13 1292)
  have at1 : first.pc = word 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have firstSlot : first.getReg .x14 = word 2 := slot
  have firstLimbs : first.getReg .x13 = word 1 := limbs
  have at2 : start.pc = word (4096 + 4 * 2) := by
    dsimp only [start, execInstrBr]
    rw [if_neg (show ¬((first.getReg .x14 == first.getReg .x13) = true) by
      rw [firstSlot, firstLimbs]; decide)]
    change first.pc + 4 = _
    rw [at1]; rfl
  have entry1 : GuardedRuns regions image s first 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image first start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image first 1 (.base (.BEQ .x14 .x13 1292)) (by decide) at1 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = first.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = first.getMem a := beq_mem ..
  have atZero : Rows n 0 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · rw [startRegs]
      change s.getReg .x12 <<< 3 = _
      rw [count, stride_shift]
    · rw [startRegs]
      change s.getReg .x10 = word _
      simpa using src
    · rw [startRegs]; exact dst
    · rw [startRegs]; exact endReg
    · intro i
      rw [startMem]
      exact inputs i
  obtain ⟨chain, rows, row63, pcChain⟩ := copy_rows acc dims at2 atZero 63 (le_refl _)
  have pc317 : chain.pc = word (4096 + 4 * 317) := by rw [pcChain]
  -- The sixty-fourth row has no stride bump: its four instructions run straight into EXIT.
  obtain ⟨lastLow, lastHigh⟩ := store_offsets row63.dst (show (63 : Nat) ≤ 63 by omega)
  obtain ⟨finish, lastRun, lastRow, pcEnd⟩ :=
    row_body acc dims (show (63 : Nat) < 64 by omega)
      (show (image.code[317]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) from rfl)
      (show (image.code[317 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[317 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 63)))) from rfl)
      (show (image.code[317 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 63 + 8)))) from rfl)
      (by omega) pc317 lastLow lastHigh row63
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have atExit : finish.pc = word (4096 + 4 * 321) := by rw [pcEnd]
  have at3 : s1.pc = word (4096 + 4 * 322) := by
    change finish.pc + 4 = _; rw [atExit]; rfl
  have at4 : s2.pc = word (4096 + 4 * 323) := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 321 (.base (.ADDI .x5 .x0 1)) (by decide) atExit rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 322 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo rows |>.thenDo lastRun |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 323 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - 324)
  dsimp only
  rw [show fuel = (1 + 1 + 5 * 63 + 4 + 1 + 1) + (fuel - 324 + 1) by omega, halted]
  refine ⟨rfl, fun i => lastRow.lows i ?_, fun i => lastRow.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

private theorem execute_one {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : AccessOne n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 5 * n + 6 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 1 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x13 = word 1) (slot : s.getReg .x14 = word 1)
    (endReg : s.getReg .x15 = word (destination n 1 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 1 i.val)) = input i) ∧
      result.cycles = 5 * n + 6 := by
  let first := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr first (.BEQ .x14 .x13 1292)
  have at1 : first.pc = word 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have firstSlot : first.getReg .x14 = word 1 := slot
  have firstLimbs : first.getReg .x13 = word 1 := limbs
  have at2 : start.pc = word 0x1510 := by
    dsimp only [start, execInstrBr]
    rw [if_pos (show (first.getReg .x14 == first.getReg .x13) = true by
      rw [firstSlot, firstLimbs]; decide)]
    change first.pc + signExtend13 1292 = _
    rw [at1]; decide
  have entry1 : GuardedRuns regions image s first 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image first start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image first 1 (.base (.BEQ .x14 .x13 1292)) (by decide) at1 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = first.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = first.getMem a := beq_mem ..
  have atZero : RowsOne n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
    · rw [startRegs]
      change s.getReg .x12 <<< 3 = _
      rw [count, stride_shift]
    · rw [startRegs]
      change s.getReg .x10 = word _
      simpa using src
    · rw [startRegs]; exact dst
    · rw [startRegs]; exact endReg
    · intro i
      rw [startMem]
      exact inputs i
  obtain ⟨loopEnd, loop, copied, pcLoop⟩ := copy_ones acc dims pos at2 atZero n (le_refl _)
  rw [if_neg (by omega)] at pcLoop
  let j0 := execInstrBr loopEnd (.JAL .x0 (-32))
  have atJ : j0.pc = word (4096 + 4 * 321) := by
    change loopEnd.pc + signExtend21 (-32) = _
    rw [pcLoop]; decide
  have jump : GuardedRuns regions image loopEnd j0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image loopEnd 329 (.base (.JAL .x0 (-32))) (by decide) pcLoop rfl) rfl rfl
  have jumpRegs (r : Reg) : j0.getReg r = loopEnd.getReg r := by
    change (loopEnd.setPC _).getReg r = _; exact setPC_getReg ..
  have jumpMem (a : Word) : j0.getMem a = loopEnd.getMem a := by
    change (loopEnd.setPC _).getMem a = _; exact setPC_getMem ..
  let s1 := execInstrBr j0 (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at3 : s1.pc = word (4096 + 4 * 322) := by change j0.pc + 4 = _; rw [atJ]; rfl
  have at4 : s2.pc = word (4096 + 4 * 323) := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image j0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image j0 321 (.base (.ADDI .x5 .x0 1)) (by decide) atJ rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 322 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo loop |>.thenDo jump |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 323 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - (5 * n + 6))
  dsimp only
  rw [show fuel = (1 + 1 + 5 * n + 1 + 1 + 1) + (fuel - (5 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.lows i i.isLt, by dsimp; omega⟩

/-- The two-limb straight line. -/
theorem run_two {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 324 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n < 64 → 33792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 324 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : (dimensionRegions p n image S 2251799813152769 65536).scratch.1
      = destination n 2 n := by
    have hcomm : 8 * n * 2 = 8 * (2 * n) := by ring
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
      destination, Nat.mul_one]
    omega
  obtain ⟨succeeded, lows, highs, cycles⟩ :=
    execute_two (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos (by omega)
      enough rfl rfl (congrArg word base) rfl (congrArg word iw) (congrArg word hl)
      (congrArg word endBase) (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entries : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 := by
    have width : riscvDimensionEntryBits p ≤ 32 := by
      have : 0 < p := by omega
      interval_cases p <;> decide
    exact (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by omega) width)
  have range : -(2 : Int) ^ 63 ≤ basis i ⟨0, pos⟩ ∧ basis i ⟨0, pos⟩ < 2 ^ 63 := by
    omega
  have exact := BitVec.toInt_ofInt_eq_self (w := 64) (by decide) range.1 range.2
  have lowAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n 2 i.val := by
    rw [base]; unfold destination; omega
  have highAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n 2 i.val + 8 := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr, highAddr, Nat.add_zero]
  rw [lows i, highs i]
  have wide := sign_extension_decode (BitVec.ofInt 64 (basis i ⟨0, pos⟩))
  rw [wide, exact]

/-- The one-limb copy loop. -/
theorem run_one {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 5 * n + 6 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 1) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 5 * n + 6 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 1 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : (dimensionRegions p n image S 2251799813152769 65536).scratch.1
      = destination n 1 n := by
    have hcomm : 8 * n * 1 = 8 * (1 * n) := by ring
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
      destination, Nat.mul_one]
    omega
  obtain ⟨succeeded, lows, cycles⟩ :=
    execute_one (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (accessOne hn pos hp S hl) pos (by omega)
      enough rfl rfl (congrArg word base) rfl (congrArg word iw) (congrArg word hl)
      (congrArg word endBase) (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entries : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 := by
    have width : riscvDimensionEntryBits p ≤ 32 := by
      have : 0 < p := by omega
      interval_cases p <;> decide
    exact (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by omega) width)
  have range : -(2 : Int) ^ 63 ≤ basis i ⟨0, pos⟩ ∧ basis i ⟨0, pos⟩ < 2 ^ 63 := by
    omega
  have exact := BitVec.toInt_ofInt_eq_self (w := 64) (by decide) range.1 range.2
  have lowAddr : riscvDimensionOutputBase p n + 8 * i.val = destination n 1 i.val := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [show riscvDimensionOutputBase p n + 8 * i.val = destination n 1 i.val from lowAddr, lows i]
  exact exact

end HermiteSVP.FirstColumnCopy
