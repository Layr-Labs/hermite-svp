import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- The image is a three-hundred-and-forty-six word list, so the `rfl` code lookups walk a list
-- that is longer than the default unfolding limit.
set_option maxRecDepth 100000

/-- `x6` holds the input row stride in bytes (`a2 * 8`) and `t0 = a4 - 1` is both the HALT
selector on the two-limb paths and the one-limb dispatch flag, because the output slot width is
one or two at every covered precision. The claimed space bound is exactly the bound forced by the
largest layout, so the reserved scratch byte count in `a6` is zero precisely at `k = 64` — the
only layout that forces all sixty-four rows — and `beq a6, x0` is a one-word test for it.

Three straight-line paths share one body. The generic two-limb path `G` copies rows zero to two,
jumps into the shared chain for rows three to sixty-one and ends with row sixty-two: sixty-three
rows, enough for every `k ≤ 63`, with the rows at or above `k` loading and storing harmlessly into
the tail of the output region and the reserved scratch bytes above it. The `K64` path copies rows
zero to two with immediate load offsets, reads row sixty-three through `a1 - 512`, advances `a0`
by three rows of stride `512` and then runs the same chain and tail, so all sixty-four rows are
real. The one-limb loop advances by exactly one slot per iteration and overshoots nothing.

Because the three regions are consecutive and the bound is tight, they always end at
`DIMENSION_INPUT_BASE + 33800`, which is above every address either two-limb path touches: the
furthest load sits at `DIMENSION_INPUT_BASE + 8 + 8 * n * i` with `i ≤ 63` and the furthest store
at `DIMENSION_INPUT_BASE + 8 + 8 * n * n + 16 * i` with the same bound. At `n = 64` the last store
ends on the last permitted byte. Nothing outside the permitted regions is touched, no real slot is
disturbed, and all three paths reach a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --   0 slli x6,  a2, 3            -- x6 = 8*k
  0xfff70293, --   1 addi t0,  a4, -1           -- t0 = outputLimbs - 1
  0x04080463, --   2 beq  a6,  x0, +72            -- K64 at pc 0x1050
  0x52028e63, --   3 beq  t0,  x0, +1340          -- ONE at pc 0x1548
  0x00853383, --   4 ld   x7,  8(a0)            -- G row 0
  0x43f3de13, --   5 srai x28, x7, 63
  0x0075b023, --   6 sd   x7,  0(a1)
  0x01c5b423, --   7 sd   x28, 8(a1)
  0x00650533, --   8 add  a0,  a0, x6
  0x00853383, --   9 ld   x7,  8(a0)            -- G row 1
  0x43f3de13, --  10 srai x28, x7, 63
  0x0075b823, --  11 sd   x7,  16(a1)
  0x01c5bc23, --  12 sd   x28, 24(a1)
  0x00650533, --  13 add  a0,  a0, x6
  0x00853383, --  14 ld   x7,  8(a0)            -- G row 2
  0x43f3de13, --  15 srai x28, x7, 63
  0x0275b023, --  16 sd   x7,  32(a1)
  0x03c5b423, --  17 sd   x28, 40(a1)
  0x00650533, --  18 add  a0,  a0, x6
  0x0480006f, --  19 jal  x0,  +72            -- B3 at pc 0x1094
  0x00853383, --  20 ld   x7,  8(a0)         -- K64 row 0
  0x43f3de13, --  21 srai x28, x7, 63
  0x0075b023, --  22 sd   x7,  0(a1)
  0x01c5b423, --  23 sd   x28, 8(a1)
  0x20853383, --  24 ld   x7,  520(a0)         -- K64 row 1
  0x43f3de13, --  25 srai x28, x7, 63
  0x0075b823, --  26 sd   x7,  16(a1)
  0x01c5bc23, --  27 sd   x28, 24(a1)
  0x40853383, --  28 ld   x7,  1032(a0)         -- K64 row 2
  0x43f3de13, --  29 srai x28, x7, 63
  0x0275b023, --  30 sd   x7,  32(a1)
  0x03c5b423, --  31 sd   x28, 40(a1)
  0xe005b383, --  32 ld   x7,  -512(a1)         -- K64 row 63 (a1 - 512 = a0 + 8 + 512*63)
  0x43f3de13, --  33 srai x28, x7, 63
  0x3e75b823, --  34 sd   x7,  1008(a1)
  0x3fc5bc23, --  35 sd   x28, 1016(a1)
  0x60050513, --  36 addi a0,  a0, 1536         -- three walked rows at stride 512
  0x00853383, --  37 ld   x7,  8(a0)            -- shared row 3
  0x43f3de13, --  38 srai x28, x7, 63
  0x0275b823, --  39 sd   x7,  48(a1)
  0x03c5bc23, --  40 sd   x28, 56(a1)
  0x00650533, --  41 add  a0,  a0, x6
  0x00853383, --  42 ld   x7,  8(a0)            -- shared row 4
  0x43f3de13, --  43 srai x28, x7, 63
  0x0475b023, --  44 sd   x7,  64(a1)
  0x05c5b423, --  45 sd   x28, 72(a1)
  0x00650533, --  46 add  a0,  a0, x6
  0x00853383, --  47 ld   x7,  8(a0)            -- shared row 5
  0x43f3de13, --  48 srai x28, x7, 63
  0x0475b823, --  49 sd   x7,  80(a1)
  0x05c5bc23, --  50 sd   x28, 88(a1)
  0x00650533, --  51 add  a0,  a0, x6
  0x00853383, --  52 ld   x7,  8(a0)            -- shared row 6
  0x43f3de13, --  53 srai x28, x7, 63
  0x0675b023, --  54 sd   x7,  96(a1)
  0x07c5b423, --  55 sd   x28, 104(a1)
  0x00650533, --  56 add  a0,  a0, x6
  0x00853383, --  57 ld   x7,  8(a0)            -- shared row 7
  0x43f3de13, --  58 srai x28, x7, 63
  0x0675b823, --  59 sd   x7,  112(a1)
  0x07c5bc23, --  60 sd   x28, 120(a1)
  0x00650533, --  61 add  a0,  a0, x6
  0x00853383, --  62 ld   x7,  8(a0)            -- shared row 8
  0x43f3de13, --  63 srai x28, x7, 63
  0x0875b023, --  64 sd   x7,  128(a1)
  0x09c5b423, --  65 sd   x28, 136(a1)
  0x00650533, --  66 add  a0,  a0, x6
  0x00853383, --  67 ld   x7,  8(a0)            -- shared row 9
  0x43f3de13, --  68 srai x28, x7, 63
  0x0875b823, --  69 sd   x7,  144(a1)
  0x09c5bc23, --  70 sd   x28, 152(a1)
  0x00650533, --  71 add  a0,  a0, x6
  0x00853383, --  72 ld   x7,  8(a0)            -- shared row 10
  0x43f3de13, --  73 srai x28, x7, 63
  0x0a75b023, --  74 sd   x7,  160(a1)
  0x0bc5b423, --  75 sd   x28, 168(a1)
  0x00650533, --  76 add  a0,  a0, x6
  0x00853383, --  77 ld   x7,  8(a0)            -- shared row 11
  0x43f3de13, --  78 srai x28, x7, 63
  0x0a75b823, --  79 sd   x7,  176(a1)
  0x0bc5bc23, --  80 sd   x28, 184(a1)
  0x00650533, --  81 add  a0,  a0, x6
  0x00853383, --  82 ld   x7,  8(a0)            -- shared row 12
  0x43f3de13, --  83 srai x28, x7, 63
  0x0c75b023, --  84 sd   x7,  192(a1)
  0x0dc5b423, --  85 sd   x28, 200(a1)
  0x00650533, --  86 add  a0,  a0, x6
  0x00853383, --  87 ld   x7,  8(a0)            -- shared row 13
  0x43f3de13, --  88 srai x28, x7, 63
  0x0c75b823, --  89 sd   x7,  208(a1)
  0x0dc5bc23, --  90 sd   x28, 216(a1)
  0x00650533, --  91 add  a0,  a0, x6
  0x00853383, --  92 ld   x7,  8(a0)            -- shared row 14
  0x43f3de13, --  93 srai x28, x7, 63
  0x0e75b023, --  94 sd   x7,  224(a1)
  0x0fc5b423, --  95 sd   x28, 232(a1)
  0x00650533, --  96 add  a0,  a0, x6
  0x00853383, --  97 ld   x7,  8(a0)            -- shared row 15
  0x43f3de13, --  98 srai x28, x7, 63
  0x0e75b823, --  99 sd   x7,  240(a1)
  0x0fc5bc23, -- 100 sd   x28, 248(a1)
  0x00650533, -- 101 add  a0,  a0, x6
  0x00853383, -- 102 ld   x7,  8(a0)            -- shared row 16
  0x43f3de13, -- 103 srai x28, x7, 63
  0x1075b023, -- 104 sd   x7,  256(a1)
  0x11c5b423, -- 105 sd   x28, 264(a1)
  0x00650533, -- 106 add  a0,  a0, x6
  0x00853383, -- 107 ld   x7,  8(a0)            -- shared row 17
  0x43f3de13, -- 108 srai x28, x7, 63
  0x1075b823, -- 109 sd   x7,  272(a1)
  0x11c5bc23, -- 110 sd   x28, 280(a1)
  0x00650533, -- 111 add  a0,  a0, x6
  0x00853383, -- 112 ld   x7,  8(a0)            -- shared row 18
  0x43f3de13, -- 113 srai x28, x7, 63
  0x1275b023, -- 114 sd   x7,  288(a1)
  0x13c5b423, -- 115 sd   x28, 296(a1)
  0x00650533, -- 116 add  a0,  a0, x6
  0x00853383, -- 117 ld   x7,  8(a0)            -- shared row 19
  0x43f3de13, -- 118 srai x28, x7, 63
  0x1275b823, -- 119 sd   x7,  304(a1)
  0x13c5bc23, -- 120 sd   x28, 312(a1)
  0x00650533, -- 121 add  a0,  a0, x6
  0x00853383, -- 122 ld   x7,  8(a0)            -- shared row 20
  0x43f3de13, -- 123 srai x28, x7, 63
  0x1475b023, -- 124 sd   x7,  320(a1)
  0x15c5b423, -- 125 sd   x28, 328(a1)
  0x00650533, -- 126 add  a0,  a0, x6
  0x00853383, -- 127 ld   x7,  8(a0)            -- shared row 21
  0x43f3de13, -- 128 srai x28, x7, 63
  0x1475b823, -- 129 sd   x7,  336(a1)
  0x15c5bc23, -- 130 sd   x28, 344(a1)
  0x00650533, -- 131 add  a0,  a0, x6
  0x00853383, -- 132 ld   x7,  8(a0)            -- shared row 22
  0x43f3de13, -- 133 srai x28, x7, 63
  0x1675b023, -- 134 sd   x7,  352(a1)
  0x17c5b423, -- 135 sd   x28, 360(a1)
  0x00650533, -- 136 add  a0,  a0, x6
  0x00853383, -- 137 ld   x7,  8(a0)            -- shared row 23
  0x43f3de13, -- 138 srai x28, x7, 63
  0x1675b823, -- 139 sd   x7,  368(a1)
  0x17c5bc23, -- 140 sd   x28, 376(a1)
  0x00650533, -- 141 add  a0,  a0, x6
  0x00853383, -- 142 ld   x7,  8(a0)            -- shared row 24
  0x43f3de13, -- 143 srai x28, x7, 63
  0x1875b023, -- 144 sd   x7,  384(a1)
  0x19c5b423, -- 145 sd   x28, 392(a1)
  0x00650533, -- 146 add  a0,  a0, x6
  0x00853383, -- 147 ld   x7,  8(a0)            -- shared row 25
  0x43f3de13, -- 148 srai x28, x7, 63
  0x1875b823, -- 149 sd   x7,  400(a1)
  0x19c5bc23, -- 150 sd   x28, 408(a1)
  0x00650533, -- 151 add  a0,  a0, x6
  0x00853383, -- 152 ld   x7,  8(a0)            -- shared row 26
  0x43f3de13, -- 153 srai x28, x7, 63
  0x1a75b023, -- 154 sd   x7,  416(a1)
  0x1bc5b423, -- 155 sd   x28, 424(a1)
  0x00650533, -- 156 add  a0,  a0, x6
  0x00853383, -- 157 ld   x7,  8(a0)            -- shared row 27
  0x43f3de13, -- 158 srai x28, x7, 63
  0x1a75b823, -- 159 sd   x7,  432(a1)
  0x1bc5bc23, -- 160 sd   x28, 440(a1)
  0x00650533, -- 161 add  a0,  a0, x6
  0x00853383, -- 162 ld   x7,  8(a0)            -- shared row 28
  0x43f3de13, -- 163 srai x28, x7, 63
  0x1c75b023, -- 164 sd   x7,  448(a1)
  0x1dc5b423, -- 165 sd   x28, 456(a1)
  0x00650533, -- 166 add  a0,  a0, x6
  0x00853383, -- 167 ld   x7,  8(a0)            -- shared row 29
  0x43f3de13, -- 168 srai x28, x7, 63
  0x1c75b823, -- 169 sd   x7,  464(a1)
  0x1dc5bc23, -- 170 sd   x28, 472(a1)
  0x00650533, -- 171 add  a0,  a0, x6
  0x00853383, -- 172 ld   x7,  8(a0)            -- shared row 30
  0x43f3de13, -- 173 srai x28, x7, 63
  0x1e75b023, -- 174 sd   x7,  480(a1)
  0x1fc5b423, -- 175 sd   x28, 488(a1)
  0x00650533, -- 176 add  a0,  a0, x6
  0x00853383, -- 177 ld   x7,  8(a0)            -- shared row 31
  0x43f3de13, -- 178 srai x28, x7, 63
  0x1e75b823, -- 179 sd   x7,  496(a1)
  0x1fc5bc23, -- 180 sd   x28, 504(a1)
  0x00650533, -- 181 add  a0,  a0, x6
  0x00853383, -- 182 ld   x7,  8(a0)            -- shared row 32
  0x43f3de13, -- 183 srai x28, x7, 63
  0x2075b023, -- 184 sd   x7,  512(a1)
  0x21c5b423, -- 185 sd   x28, 520(a1)
  0x00650533, -- 186 add  a0,  a0, x6
  0x00853383, -- 187 ld   x7,  8(a0)            -- shared row 33
  0x43f3de13, -- 188 srai x28, x7, 63
  0x2075b823, -- 189 sd   x7,  528(a1)
  0x21c5bc23, -- 190 sd   x28, 536(a1)
  0x00650533, -- 191 add  a0,  a0, x6
  0x00853383, -- 192 ld   x7,  8(a0)            -- shared row 34
  0x43f3de13, -- 193 srai x28, x7, 63
  0x2275b023, -- 194 sd   x7,  544(a1)
  0x23c5b423, -- 195 sd   x28, 552(a1)
  0x00650533, -- 196 add  a0,  a0, x6
  0x00853383, -- 197 ld   x7,  8(a0)            -- shared row 35
  0x43f3de13, -- 198 srai x28, x7, 63
  0x2275b823, -- 199 sd   x7,  560(a1)
  0x23c5bc23, -- 200 sd   x28, 568(a1)
  0x00650533, -- 201 add  a0,  a0, x6
  0x00853383, -- 202 ld   x7,  8(a0)            -- shared row 36
  0x43f3de13, -- 203 srai x28, x7, 63
  0x2475b023, -- 204 sd   x7,  576(a1)
  0x25c5b423, -- 205 sd   x28, 584(a1)
  0x00650533, -- 206 add  a0,  a0, x6
  0x00853383, -- 207 ld   x7,  8(a0)            -- shared row 37
  0x43f3de13, -- 208 srai x28, x7, 63
  0x2475b823, -- 209 sd   x7,  592(a1)
  0x25c5bc23, -- 210 sd   x28, 600(a1)
  0x00650533, -- 211 add  a0,  a0, x6
  0x00853383, -- 212 ld   x7,  8(a0)            -- shared row 38
  0x43f3de13, -- 213 srai x28, x7, 63
  0x2675b023, -- 214 sd   x7,  608(a1)
  0x27c5b423, -- 215 sd   x28, 616(a1)
  0x00650533, -- 216 add  a0,  a0, x6
  0x00853383, -- 217 ld   x7,  8(a0)            -- shared row 39
  0x43f3de13, -- 218 srai x28, x7, 63
  0x2675b823, -- 219 sd   x7,  624(a1)
  0x27c5bc23, -- 220 sd   x28, 632(a1)
  0x00650533, -- 221 add  a0,  a0, x6
  0x00853383, -- 222 ld   x7,  8(a0)            -- shared row 40
  0x43f3de13, -- 223 srai x28, x7, 63
  0x2875b023, -- 224 sd   x7,  640(a1)
  0x29c5b423, -- 225 sd   x28, 648(a1)
  0x00650533, -- 226 add  a0,  a0, x6
  0x00853383, -- 227 ld   x7,  8(a0)            -- shared row 41
  0x43f3de13, -- 228 srai x28, x7, 63
  0x2875b823, -- 229 sd   x7,  656(a1)
  0x29c5bc23, -- 230 sd   x28, 664(a1)
  0x00650533, -- 231 add  a0,  a0, x6
  0x00853383, -- 232 ld   x7,  8(a0)            -- shared row 42
  0x43f3de13, -- 233 srai x28, x7, 63
  0x2a75b023, -- 234 sd   x7,  672(a1)
  0x2bc5b423, -- 235 sd   x28, 680(a1)
  0x00650533, -- 236 add  a0,  a0, x6
  0x00853383, -- 237 ld   x7,  8(a0)            -- shared row 43
  0x43f3de13, -- 238 srai x28, x7, 63
  0x2a75b823, -- 239 sd   x7,  688(a1)
  0x2bc5bc23, -- 240 sd   x28, 696(a1)
  0x00650533, -- 241 add  a0,  a0, x6
  0x00853383, -- 242 ld   x7,  8(a0)            -- shared row 44
  0x43f3de13, -- 243 srai x28, x7, 63
  0x2c75b023, -- 244 sd   x7,  704(a1)
  0x2dc5b423, -- 245 sd   x28, 712(a1)
  0x00650533, -- 246 add  a0,  a0, x6
  0x00853383, -- 247 ld   x7,  8(a0)            -- shared row 45
  0x43f3de13, -- 248 srai x28, x7, 63
  0x2c75b823, -- 249 sd   x7,  720(a1)
  0x2dc5bc23, -- 250 sd   x28, 728(a1)
  0x00650533, -- 251 add  a0,  a0, x6
  0x00853383, -- 252 ld   x7,  8(a0)            -- shared row 46
  0x43f3de13, -- 253 srai x28, x7, 63
  0x2e75b023, -- 254 sd   x7,  736(a1)
  0x2fc5b423, -- 255 sd   x28, 744(a1)
  0x00650533, -- 256 add  a0,  a0, x6
  0x00853383, -- 257 ld   x7,  8(a0)            -- shared row 47
  0x43f3de13, -- 258 srai x28, x7, 63
  0x2e75b823, -- 259 sd   x7,  752(a1)
  0x2fc5bc23, -- 260 sd   x28, 760(a1)
  0x00650533, -- 261 add  a0,  a0, x6
  0x00853383, -- 262 ld   x7,  8(a0)            -- shared row 48
  0x43f3de13, -- 263 srai x28, x7, 63
  0x3075b023, -- 264 sd   x7,  768(a1)
  0x31c5b423, -- 265 sd   x28, 776(a1)
  0x00650533, -- 266 add  a0,  a0, x6
  0x00853383, -- 267 ld   x7,  8(a0)            -- shared row 49
  0x43f3de13, -- 268 srai x28, x7, 63
  0x3075b823, -- 269 sd   x7,  784(a1)
  0x31c5bc23, -- 270 sd   x28, 792(a1)
  0x00650533, -- 271 add  a0,  a0, x6
  0x00853383, -- 272 ld   x7,  8(a0)            -- shared row 50
  0x43f3de13, -- 273 srai x28, x7, 63
  0x3275b023, -- 274 sd   x7,  800(a1)
  0x33c5b423, -- 275 sd   x28, 808(a1)
  0x00650533, -- 276 add  a0,  a0, x6
  0x00853383, -- 277 ld   x7,  8(a0)            -- shared row 51
  0x43f3de13, -- 278 srai x28, x7, 63
  0x3275b823, -- 279 sd   x7,  816(a1)
  0x33c5bc23, -- 280 sd   x28, 824(a1)
  0x00650533, -- 281 add  a0,  a0, x6
  0x00853383, -- 282 ld   x7,  8(a0)            -- shared row 52
  0x43f3de13, -- 283 srai x28, x7, 63
  0x3475b023, -- 284 sd   x7,  832(a1)
  0x35c5b423, -- 285 sd   x28, 840(a1)
  0x00650533, -- 286 add  a0,  a0, x6
  0x00853383, -- 287 ld   x7,  8(a0)            -- shared row 53
  0x43f3de13, -- 288 srai x28, x7, 63
  0x3475b823, -- 289 sd   x7,  848(a1)
  0x35c5bc23, -- 290 sd   x28, 856(a1)
  0x00650533, -- 291 add  a0,  a0, x6
  0x00853383, -- 292 ld   x7,  8(a0)            -- shared row 54
  0x43f3de13, -- 293 srai x28, x7, 63
  0x3675b023, -- 294 sd   x7,  864(a1)
  0x37c5b423, -- 295 sd   x28, 872(a1)
  0x00650533, -- 296 add  a0,  a0, x6
  0x00853383, -- 297 ld   x7,  8(a0)            -- shared row 55
  0x43f3de13, -- 298 srai x28, x7, 63
  0x3675b823, -- 299 sd   x7,  880(a1)
  0x37c5bc23, -- 300 sd   x28, 888(a1)
  0x00650533, -- 301 add  a0,  a0, x6
  0x00853383, -- 302 ld   x7,  8(a0)            -- shared row 56
  0x43f3de13, -- 303 srai x28, x7, 63
  0x3875b023, -- 304 sd   x7,  896(a1)
  0x39c5b423, -- 305 sd   x28, 904(a1)
  0x00650533, -- 306 add  a0,  a0, x6
  0x00853383, -- 307 ld   x7,  8(a0)            -- shared row 57
  0x43f3de13, -- 308 srai x28, x7, 63
  0x3875b823, -- 309 sd   x7,  912(a1)
  0x39c5bc23, -- 310 sd   x28, 920(a1)
  0x00650533, -- 311 add  a0,  a0, x6
  0x00853383, -- 312 ld   x7,  8(a0)            -- shared row 58
  0x43f3de13, -- 313 srai x28, x7, 63
  0x3a75b023, -- 314 sd   x7,  928(a1)
  0x3bc5b423, -- 315 sd   x28, 936(a1)
  0x00650533, -- 316 add  a0,  a0, x6
  0x00853383, -- 317 ld   x7,  8(a0)            -- shared row 59
  0x43f3de13, -- 318 srai x28, x7, 63
  0x3a75b823, -- 319 sd   x7,  944(a1)
  0x3bc5bc23, -- 320 sd   x28, 952(a1)
  0x00650533, -- 321 add  a0,  a0, x6
  0x00853383, -- 322 ld   x7,  8(a0)            -- shared row 60
  0x43f3de13, -- 323 srai x28, x7, 63
  0x3c75b023, -- 324 sd   x7,  960(a1)
  0x3dc5b423, -- 325 sd   x28, 968(a1)
  0x00650533, -- 326 add  a0,  a0, x6
  0x00853383, -- 327 ld   x7,  8(a0)            -- shared row 61
  0x43f3de13, -- 328 srai x28, x7, 63
  0x3c75b823, -- 329 sd   x7,  976(a1)
  0x3dc5bc23, -- 330 sd   x28, 984(a1)
  0x00650533, -- 331 add  a0,  a0, x6
  0x00853383, -- 332 ld   x7,  8(a0)            -- shared row 62 (no stride bump)
  0x43f3de13, -- 333 srai x28, x7, 63
  0x3e75b023, -- 334 sd   x7,  992(a1)
  0x3fc5b423, -- 335 sd   x28, 1000(a1)
  0x00000513, -- 336 addi a0,  zero, 0
  0x00000073, -- 337 ecall
  0x00853383, -- 338 ld   x7,  8(a0)            -- ONE
  0x0075b023, -- 339 sd   x7,  0(a1)
  0x00650533, -- 340 add  a0,  a0, x6
  0x00858593, -- 341 addi a1,  a1, 8
  0xfef5e8e3, -- 342 bltu a1,  a5, -16           -- back to ONE
  0x00100293, -- 343 addi t0,  zero, 1
  0x00000513, -- 344 addi a0,  zero, 0
  0x00000073 -- 345 ecall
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

private theorem destination_val (n i : Nat) :
    destination n 2 i = DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * i := by
  unfold destination; omega

private theorem destination_lt {n L i j : Nat} (hL : 0 < L) (h : i < j) :
    destination n L i + 8 ≤ destination n L j := by
  have := Nat.mul_lt_mul_of_pos_left h hL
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

`Access` collects the addresses of the two-limb straight lines and `AccessOne` those of the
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

private theorem word_ne_zero {m : Nat} (h0 : 0 < m) (h1 : m < 2 ^ 64) :
    word m ≠ (0 : Word) := by
  have hzero : ((0 : Word)) = word 0 := rfl
  rw [hzero]
  exact encoded_ne (by omega) (by omega) (by omega)

/-- Distinct rows own disjoint pairs of output words. -/
private theorem dest_ne {n i j : Nat} (dims : n ≤ 64) (hi : i ≤ 63) (hj : j ≤ 63) (h : i ≠ j) :
    word (destination n 2 i) ≠ word (destination n 2 j) ∧
      word (destination n 2 i) ≠ word (destination n 2 j + 8) ∧
      word (destination n 2 i + 8) ≠ word (destination n 2 j) ∧
      word (destination n 2 i + 8) ≠ word (destination n 2 j + 8) := by
  have hbi := destination_bound (n := n) (L := 2) (i := i) dims (by omega) (by omega)
  have hbj := destination_bound (n := n) (L := 2) (i := j) dims (by omega) (by omega)
  have ei := destination_val n i
  have ej := destination_val n j
  unfold MEMORY_BYTES at hbi hbj
  exact ⟨encoded_ne (by omega) (by omega) (by omega),
    encoded_ne (by omega) (by omega) (by omega),
    encoded_ne (by omega) (by omega) (by omega),
    encoded_ne (by omega) (by omega) (by omega)⟩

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

/-! ## The shared two-limb body

The output pointer never moves, so `a1` keeps the address of row zero throughout and every store
uses a fixed immediate. `walked` counts the rows the *input* pointer has already stepped past and
`done` records which rows have been copied; the four-instruction body adds a row to `done` and the
stride bump raises `walked`. Keeping the two independent is what lets the `K64` path copy row
sixty-three out of order and still enter the shared chain.
-/

private structure Rows (n walked : Nat) (done : Nat → Prop) (input : Fin n → Word)
    (s : State) : Prop where
  halt : s.getReg .x5 = 1
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * walked))
  dst : s.getReg .x11 = word (destination n 2 0)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, done i.val → s.getMem (word (destination n 2 i.val)) = input i
  highs : ∀ i : Fin n, done i.val →
    s.getMem (word (destination n 2 i.val + 8)) = BitVec.sshiftRight (input i) 63

private theorem Rows.weaken {n walked : Nat} {P Q : Nat → Prop} {input : Fin n → Word} {s : State}
    (row : Rows n walked P input s) (h : ∀ m, Q m → P m) : Rows n walked Q input s :=
  ⟨row.halt, row.stride, row.src, row.dst, row.inputs,
    fun i hq => row.lows i (h _ hq), fun i hq => row.highs i (h _ hq)⟩

set_option maxHeartbeats 2000000 in
/-- The four-instruction body of one row at code offset `j`: load, sign word, two stores. -/
private theorem row_body {n walked idx j : Nat} {base : Reg} {loadImm low high : BitVec 12}
    {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions} (acc : Access n regions)
    (dims : n ≤ 64) (hi : idx < 64)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 base loadImm)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x7 low)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x28 high)))
    (hj : j + 3 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (hload : s.getReg base + signExtend12 loadImm = word (source n idx))
    (hlow : s.getReg .x11 + signExtend12 low = word (destination n 2 idx))
    (hhigh : s.getReg .x11 + signExtend12 high = word (destination n 2 idx + 8))
    (row : Rows n walked done input s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧
      Rows n walked (fun m => done m ∨ m = idx) input next ∧
      next.pc = word (4096 + 4 * (j + 4)) := by
  have hle : idx ≤ 63 := by omega
  let s1 := execInstrBr s (.LD .x7 base loadImm)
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

  have inMemory := destination_bound (n := n) (L := 2) (i := idx) dims (by omega) (by omega)
  have inMem64 : destination n 2 idx + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg base + signExtend12 loadImm) 8 = true := by
    rw [hload]; exact access_word (source_bound dims hle) (source_aligned n idx)
  have lowAddr : s2.getReg .x11 + signExtend12 low = word (destination n 2 idx) := hlow
  have highAddr : s3.getReg .x11 + signExtend12 high = word (destination n 2 idx + 8) := hhigh
  have storeLowOK : accessValid (s2.getReg .x11 + signExtend12 low) 8 = true := by
    rw [lowAddr]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have storeHighOK : accessValid (s3.getReg .x11 + signExtend12 high) 8 = true := by
    rw [highAddr]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n 2 idx
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n idx)) := by
    change s.getMem (s.getReg base + signExtend12 loadImm) = _
    rw [hload]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 base loadImm)) (by omega)
      pc c0)
    · change regions.permits image (s.getReg base + signExtend12 loadImm).toNat 8 false = true
      rw [hload]; exact acc.load idx hi
    change (if accessValid (s.getReg base + signExtend12 loadImm) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 (j + 2) (.base (.SD .x11 .x7 low)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x11 + signExtend12 low).toNat 8 true = true
      rw [lowAddr]; exact acc.low idx hi
    change (if accessValid (s2.getReg .x11 + signExtend12 low) 8 then some s3 else none) = _
    rw [storeLowOK]; rfl
  have storeHigh : GuardedRuns regions image s3 next 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 (j + 3) (.base (.SD .x11 .x28 high)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x11 + signExtend12 high).toNat 8 true = true
      rw [highAddr]; exact acc.high idx hi
    change (if accessValid (s3.getReg .x11 + signExtend12 high) 8 then some next else none) = _
    rw [storeHighOK]; rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh, ?_, at4⟩

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 2 idx + 8) then
        BitVec.sshiftRight (s.getMem (word (source n idx))) 63
      else if a = word (destination n 2 idx) then s.getMem (word (source n idx))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x11 + signExtend12 high) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, highAddr]
    have hsign : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n idx))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [hsign]
    change (if a = word (destination n 2 idx + 8) then _ else
      (s2.setMem (s2.getReg .x11 + signExtend12 low) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, lowAddr, show s2.getReg .x7 = s.getMem (word (source n idx)) from loaded]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 = _; exact row.src
  · change s.getReg .x11 = _; exact row.dst
  · intro i
    have sep := read_write_separate (L := 2) dims (by omega) i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      have ne : word (destination n 2 i.val) ≠ word (destination n 2 i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨ne2, ne1, _, _⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i hd]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨_, _, ne2, ne1⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i hd]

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

/-- The `8(a0)` load offset reaches exactly the row the input pointer currently sits on. -/
private theorem walked_load {n walked : Nat} {s : State}
    (h : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * walked))) :
    s.getReg .x10 + signExtend12 8 = word (source n walked) := by
  rw [h, show signExtend12 (8 : BitVec 12) = word 8 from rfl, ← BitVec.ofNat_add]
  apply congrArg word
  unfold source
  omega

/-- The stride bump that ends every row of the shared chain. -/
private theorem row_bump {n walked j : Nat} {done : Nat → Prop} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions}
    (c4 : (image.code[j]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n walked done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ Rows n (walked + 1) done input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.ADD .x10 .x10 .x6)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have advance : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADD .x10 .x10 .x6)) hj pc c4) rfl rfl
  have memSame (a : Word) : next.getMem a = s.getMem a := rfl
  refine ⟨next, advance, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · change s.getReg .x11 = _; exact row.dst
  · intro i; rw [memSame]; exact row.inputs i
  · intro i hd; rw [memSame]; exact row.lows i hd
  · intro i hd; rw [memSame]; exact row.highs i hd

/-- The `K64` prefix advances the input pointer by three rows of stride `512` in one
instruction. -/
private theorem k64_bump {n j : Nat} {done : Nat → Prop} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (hn : n = 64)
    (c : (image.code[j]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 1536)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n 0 done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ Rows n 3 done input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.ADDI .x10 .x10 1536)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have advance : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADDI .x10 .x10 1536)) hj pc c) rfl rfl
  have memSame (a : Word) : next.getMem a = s.getMem a := rfl
  refine ⟨next, advance, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 + signExtend12 1536 = _
    rw [row.src, show signExtend12 (1536 : BitVec 12) = word 1536 from rfl, ← BitVec.ofNat_add]
    apply congrArg word
    subst hn; omega
  · change s.getReg .x11 = _; exact row.dst
  · intro i; rw [memSame]; exact row.inputs i
  · intro i hd; rw [memSame]; exact row.lows i hd
  · intro i hd; rw [memSame]; exact row.highs i hd

/-! ### The shared chain

Both two-limb paths run the same five-instruction block repeatedly, so one induction over the
block index covers the `G` prefix (three rows from code offset four) and the shared chain
(fifty-nine rows from code offset thirty-seven).
-/

private theorem chain {n r0 c0 len : Nat} {done : Nat → Prop} {input : Fin n → Word}
    {start : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64)
    (hrow : r0 + len ≤ 64) (hcode : c0 + 5 * len < 2 ^ 40)
    (fld : ∀ i, i < len →
      (image.code[c0 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (fsr : ∀ i, i < len →
      (image.code[c0 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i, i < len → (image.code[c0 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (r0 + i))))))
    (fhi : ∀ i, i < len → (image.code[c0 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (r0 + i) + 8)))))
    (fad : ∀ i, i < len →
      (image.code[c0 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (pc : start.pc = word (4096 + 4 * c0)) (initial : Rows n r0 done input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      Rows n (r0 + t) (fun m => done m ∨ (r0 ≤ m ∧ m < r0 + t)) input finish ∧
      finish.pc = word (4096 + 4 * (c0 + 5 * t)) := by
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, initial.weaken ?_, ?_⟩
    · intro m hm
      rcases hm with h | h
      · exact h
      · exact absurd h.2 (by omega)
    · rw [pc]; apply congrArg word; omega
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨hlow, hhigh⟩ := store_offsets row.dst (show r0 + t ≤ 63 by omega)
    obtain ⟨body, bodyRun, bodyRow, bodyPc⟩ :=
      row_body acc dims (show r0 + t < 64 by omega) (fld t (by omega)) (fsr t (by omega))
        (flo t (by omega)) (fhi t (by omega)) (by omega) pcMid (walked_load row.src) hlow hhigh row
    obtain ⟨finish, bumpRun, bumpRow, bumpPc⟩ :=
      row_bump (fad t (by omega)) (by omega) bodyPc bodyRow
    refine ⟨finish, ?_, ?_, ?_⟩
    · rw [show 5 * (t + 1) = 5 * t + (4 + 1) from by omega]
      exact previous.thenDo (bodyRun.thenDo bumpRun)
    · refine bumpRow.weaken ?_
      intro m hm
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · by_cases he : m = r0 + t
        · exact Or.inr he
        · exact Or.inl (Or.inr ⟨h.1, by omega⟩)
    · rw [bumpPc]; apply congrArg word; omega

/-! ## The one-limb loop -/

private structure RowsOne (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n 1 index)
  endp : s.getReg .x15 = word (destination n 1 n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n 1 i.val)) = input i

set_option maxHeartbeats 2000000 in
/-- One five-instruction iteration of the compact loop, including its back edge. -/
private theorem one_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (acc : AccessOne n regions) (dims : n ≤ 64) (hi : index < n)
    (pc : s.pc = word 0x1548) (row : RowsOne n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ RowsOne n (index + 1) input next ∧
      next.pc = if index + 1 < n then word 0x1548 else word 0x155c := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BLTU .x11 .x15 (-16))

  have at1 : s1.pc = word 0x154c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = word 0x1550 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = word 0x1554 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = word 0x1558 := by change s3.pc + 4 = _; rw [at3]; rfl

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
      (fetch_of_code image s 338 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 339 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, lowAddr]; exact acc.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 340 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 341 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 342 (.base (.BLTU .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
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
        then word 0x1548 else word 0x155c := by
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
    (pc : start.pc = word 0x1548) (initial : RowsOne n 0 input start) (t : Nat) (ht : t ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      RowsOne n t input finish ∧
      finish.pc = if t < n then word 0x1548 else word 0x155c := by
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

/-! ### Code lookups -/

private theorem g_ld (i : Nat) (hi : i < 3) :
    (image.code[4 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem g_srai (i : Nat) (hi : i < 3) :
    (image.code[4 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem g_low (i : Nat) (hi : i < 3) :
    (image.code[4 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + i))))) := by
  interval_cases i <;> rfl

private theorem g_high (i : Nat) (hi : i < 3) :
    (image.code[4 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + i) + 8)))) := by
  interval_cases i <;> rfl

private theorem g_add (i : Nat) (hi : i < 3) :
    (image.code[4 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem block_ld (i : Nat) (hi : i < 59) :
    (image.code[37 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem block_srai (i : Nat) (hi : i < 59) :
    (image.code[37 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem block_low (i : Nat) (hi : i < 59) :
    (image.code[37 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 + i))))) := by
  interval_cases i <;> rfl

private theorem block_high (i : Nat) (hi : i < 59) :
    (image.code[37 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 + i) + 8)))) := by
  interval_cases i <;> rfl

private theorem block_add (i : Nat) (hi : i < 59) :
    (image.code[37 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem k64_ld (i : Nat) (hi : i < 3) :
    (image.code[20 + 4 * i]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 512 * i)))) := by
  interval_cases i <;> rfl

private theorem k64_srai (i : Nat) (hi : i < 3) :
    (image.code[20 + 4 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem k64_low (i : Nat) (hi : i < 3) :
    (image.code[20 + 4 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * i)))) := by
  interval_cases i <;> rfl

private theorem k64_high (i : Nat) (hi : i < 3) :
    (image.code[20 + 4 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * i + 8)))) := by
  interval_cases i <;> rfl

/-- At `k = 64` the three immediate load offsets of the prefix reach rows zero to two. -/
private theorem k64_prefix_load {n i : Nat} {s : State} (hn : n = 64) (hi : i < 3)
    (h : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 0))) :
    s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 512 * i)) = word (source n i) := by
  subst hn
  rw [h, signExtend12_small (show 8 + 512 * i < 2048 by omega), ← BitVec.ofNat_add]
  apply congrArg word
  unfold source
  omega

/-- `a1 - 512` is exactly column zero of row sixty-three when `k = 64`. -/
private theorem k64_row63_load {n : Nat} {s : State} (hn : n = 64)
    (h : s.getReg .x11 = word (destination n 2 0)) :
    s.getReg .x11 + signExtend12 3584 = word (source n 63) := by
  subst hn
  rw [h, show destination 64 2 0 = 2129928 from by unfold destination DIMENSION_INPUT_BASE; rfl,
    show source 64 63 = 2129416 from by unfold source DIMENSION_INPUT_BASE; rfl]
  decide

/-! ### The common prologue

Two instructions set the row stride and the HALT selector, which is also the one-limb flag. -/

private theorem prologue {n L : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word 0x1000) (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word L)
    (hL : L = 1 ∨ L = 2) :
    ∃ mid, GuardedRuns regions image s mid 2 2 ∧ mid.pc = word (4096 + 4 * 2) ∧
      mid.getReg .x5 = word (L - 1) ∧ mid.getReg .x6 = word (8 * n) ∧
      mid.getReg .x10 = s.getReg .x10 ∧ mid.getReg .x11 = s.getReg .x11 ∧
      mid.getReg .x15 = s.getReg .x15 ∧ mid.getReg .x16 = s.getReg .x16 ∧
      (∀ a : Word, mid.getMem a = s.getMem a) := by
  let t0 := execInstrBr s (.SLLI .x6 .x12 3)
  let t1 := execInstrBr t0 (.ADDI .x5 .x14 4095)
  have at1 : t0.pc = word (4096 + 4 * 1) := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : t1.pc = word (4096 + 4 * 2) := by change t0.pc + 4 = _; rw [at1]; rfl
  have e0 : GuardedRuns regions image s t0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have e1 : GuardedRuns regions image t0 t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t0 1 (.base (.ADDI .x5 .x14 4095)) (by decide) at1 rfl) rfl rfl
  refine ⟨t1, e0.thenDo e1, at2, ?_, ?_, rfl, rfl, rfl, rfl, fun a => rfl⟩
  · change t0.getReg .x14 + signExtend12 4095 = _
    rw [show t0.getReg .x14 = s.getReg .x14 from rfl, slot]
    rcases hL with h | h <;> subst h <;> decide
  · change t0.getReg .x6 = _
    change s.getReg .x12 <<< 3 = _
    rw [count, stride_shift]

/-! ### The generic two-limb path -/

set_option maxHeartbeats 1000000 in
private theorem execute_g {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (dims : n ≤ 63)
    (enough : 321 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2) (scratch : s.getReg .x16 ≠ (0 : Word))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 321 := by
  have dims64 : n ≤ 64 := by omega
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, midScratch, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.BEQ .x16 .x0 72)
  let start := execInstrBr t2 (.BEQ .x5 .x0 1340)
  have notK64 : ¬((mid.getReg .x16 == mid.getReg .x0) = true) := by
    rw [show mid.getReg .x0 = (0 : Word) from rfl, midScratch, beq_iff_eq]
    exact scratch
  have at3 : t2.pc = word (4096 + 4 * 3) := by
    dsimp only [t2, execInstrBr]
    rw [if_neg notK64]
    change mid.pc + 4 = _
    rw [midPc]; rfl
  have halt2 : t2.getReg .x5 = 1 := by rw [beq_regs]; rw [midHalt]; rfl
  have notOne : ¬((t2.getReg .x5 == t2.getReg .x0) = true) := by
    rw [show t2.getReg .x0 = (0 : Word) from rfl, halt2]
    decide
  have at4 : start.pc = word (4096 + 4 * 4) := by
    dsimp only [start, execInstrBr]
    rw [if_neg notOne]
    change t2.pc + 4 = _
    rw [at3]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.BEQ .x16 .x0 72)) (by decide) midPc rfl) rfl rfl
  have e3 : GuardedRuns regions image t2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BEQ .x5 .x0 1340)) (by decide) at3 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = t2.getReg r := beq_regs ..
  have t2Regs (r : Reg) : t2.getReg r = mid.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = s.getMem a := by
    rw [beq_mem, beq_mem, midMem]
  have atZero : Rows n 0 (fun _ => False) input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [startRegs, t2Regs, midHalt]; rfl
    · rw [startRegs, t2Regs, midStride]
    · rw [startRegs, t2Regs, midSrc, src]
      apply congrArg word; omega
    · rw [startRegs, t2Regs, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterG, gRun, gRow0, gPc⟩ :=
    chain acc dims64 (by omega) (by omega) g_ld g_srai g_low g_high g_add at4 atZero 3 (le_refl _)
  have gRow : Rows n 3 (fun m => m < 3) input afterG := by
    refine gRow0.weaken ?_
    intro m hm
    exact Or.inr ⟨by omega, by omega⟩
  have gPc' : afterG.pc = word (4096 + 4 * 19) := by rw [gPc]
  -- The jump into the shared chain writes no register, because its link register is `x0`.
  let jumped := execInstrBr afterG (.JAL .x0 72)
  have atJump : jumped.pc = word (4096 + 4 * 37) := by
    change afterG.pc + signExtend21 72 = _
    rw [gPc']; decide
  have jump : GuardedRuns regions image afterG jumped 1 1 := GuardedRuns.ordinary
    (fetch_of_code image afterG 19 (.base (.JAL .x0 72)) (by decide) gPc' rfl) rfl rfl
  have jumpRow : Rows n 3 (fun m => m < 3) input jumped := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change afterG.getReg .x5 = _; exact gRow.halt
    · change afterG.getReg .x6 = _; exact gRow.stride
    · change afterG.getReg .x10 = _; exact gRow.src
    · change afterG.getReg .x11 = _; exact gRow.dst
    · intro i; change afterG.getMem _ = _; exact gRow.inputs i
    · intro i h; change afterG.getMem _ = _; exact gRow.lows i h
    · intro i h; change afterG.getMem _ = _; exact gRow.highs i h
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    chain acc dims64 (by omega) (by omega) block_ld block_srai block_low block_high block_add
      atJump jumpRow 59 (le_refl _)
  have chainRow : Rows n 62 (fun m => m < 62) input afterChain := by
    refine chainRow0.weaken ?_
    intro m hm
    by_cases h : m < 3
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have chainPc' : afterChain.pc = word (4096 + 4 * 332) := by rw [chainPc]
  obtain ⟨hlow, hhigh⟩ := store_offsets chainRow.dst (show (62 : Nat) ≤ 63 by omega)
  obtain ⟨afterLast, lastRun, lastRow, lastPc⟩ :=
    row_body acc dims64 (show (62 : Nat) < 64 by omega)
      (show (image.code[332]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) from rfl)
      (show (image.code[332 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[332 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 62)))) from rfl)
      (show (image.code[332 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 62 + 8)))) from rfl)
      (by omega) chainPc' (walked_load chainRow.src) hlow hhigh chainRow
  have lastPc' : afterLast.pc = word (4096 + 4 * 336) := by rw [lastPc]
  let z := execInstrBr afterLast (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 337) := by change afterLast.pc + 4 = _; rw [lastPc']; rfl
  have setStatus : GuardedRuns regions image afterLast z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image afterLast 336 (.base (.ADDI .x10 .x0 0)) (by decide) lastPc' rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo gRun |>.thenDo jump
    |>.thenDo chainRun |>.thenDo lastRun |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change afterLast.getReg .x5 = _; exact lastRow.halt
  have halted := steps.halt_success
    (fetch_of_code image z 337 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 321)
  dsimp only
  rw [show fuel = (2 + 1 + 1 + 5 * 3 + 1 + 5 * 59 + 4 + 1) + (fuel - 321 + 1) by omega, halted]
  refine ⟨rfl, fun i => lastRow.lows i ?_, fun i => lastRow.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h62 : i.val = 62
    · exact Or.inr h62
    · exact Or.inl (by omega)
  · have := i.isLt
    by_cases h62 : i.val = 62
    · exact Or.inr h62
    · exact Or.inl (by omega)

/-! ### The `k = 64` path -/

set_option maxHeartbeats 1000000 in
private theorem execute_k64 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 64)
    (enough : 321 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2) (scratch : s.getReg .x16 = (0 : Word))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 321 := by
  have dims64 : n ≤ 64 := by omega
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, midScratch, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let start := execInstrBr mid (.BEQ .x16 .x0 72)
  have isK64 : (mid.getReg .x16 == mid.getReg .x0) = true := by
    rw [show mid.getReg .x0 = (0 : Word) from rfl, midScratch, scratch, beq_self_eq_true]
  have at3 : start.pc = word (4096 + 4 * 20) := by
    dsimp only [start, execInstrBr]
    rw [if_pos isK64]
    change mid.pc + signExtend13 72 = _
    rw [midPc]; decide
  have e2 : GuardedRuns regions image mid start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.BEQ .x16 .x0 72)) (by decide) midPc rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = mid.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = s.getMem a := by rw [beq_mem, midMem]
  have atZero : Rows n 0 (fun _ => False) input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [startRegs, midHalt]; rfl
    · rw [startRegs, midStride]
    · rw [startRegs, midSrc, src]
      apply congrArg word; omega
    · rw [startRegs, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  -- Rows zero, one and two by immediate load offset; the output pointer never moves.
  obtain ⟨r0, run0, row0, pc0⟩ :=
    row_body acc dims64 (show (0 : Nat) < 64 by omega) (k64_ld 0 (by omega))
      (k64_srai 0 (by omega)) (k64_low 0 (by omega)) (k64_high 0 (by omega)) (by omega) at3
      (k64_prefix_load hn (by omega) atZero.src) (store_offsets atZero.dst (by omega)).1
      (store_offsets atZero.dst (by omega)).2 atZero
  obtain ⟨r1, run1, row1, pc1⟩ :=
    row_body acc dims64 (show (1 : Nat) < 64 by omega) (k64_ld 1 (by omega))
      (k64_srai 1 (by omega)) (k64_low 1 (by omega)) (k64_high 1 (by omega)) (by omega)
      (show r0.pc = word (4096 + 4 * 24) from by rw [pc0])
      (k64_prefix_load hn (by omega) row0.src) (store_offsets row0.dst (by omega)).1
      (store_offsets row0.dst (by omega)).2 row0
  obtain ⟨r2, run2, row2, pc2⟩ :=
    row_body acc dims64 (show (2 : Nat) < 64 by omega) (k64_ld 2 (by omega))
      (k64_srai 2 (by omega)) (k64_low 2 (by omega)) (k64_high 2 (by omega)) (by omega)
      (show r1.pc = word (4096 + 4 * 28) from by rw [pc1])
      (k64_prefix_load hn (by omega) row1.src) (store_offsets row1.dst (by omega)).1
      (store_offsets row1.dst (by omega)).2 row1
  -- Row sixty-three through `a1 - 512`.
  obtain ⟨r63, run63, row63, pc63⟩ :=
    row_body acc dims64 (show (63 : Nat) < 64 by omega)
      (show (image.code[32]?).bind decodeInstruction =
        some (.base (.LD .x7 .x11 3584)) from rfl)
      (show (image.code[32 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[32 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 63)))) from rfl)
      (show (image.code[32 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 63 + 8)))) from rfl)
      (by omega) (show r2.pc = word (4096 + 4 * 32) from by rw [pc2])
      (k64_row63_load hn row2.dst) (store_offsets row2.dst (by omega)).1
      (store_offsets row2.dst (by omega)).2 row2
  have prefixRow : Rows n 0 (fun m => m < 3 ∨ m = 63) input r63 := by
    refine row63.weaken ?_
    intro m hm
    rcases hm with h | h
    · by_cases h0 : m = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
      · by_cases h1 : m = 1
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr (by omega))
    · exact Or.inr h
  obtain ⟨bumped, bumpRun, bumpRow, bumpPc⟩ :=
    k64_bump hn
      (show (image.code[36]?).bind decodeInstruction =
        some (.base (.ADDI .x10 .x10 1536)) from rfl)
      (by omega) (show r63.pc = word (4096 + 4 * 36) from by rw [pc63]) prefixRow
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    chain acc dims64 (by omega) (by omega) block_ld block_srai block_low block_high block_add
      (show bumped.pc = word (4096 + 4 * 37) from by rw [bumpPc]) bumpRow 59 (le_refl _)
  have chainRow : Rows n 62 (fun m => m < 62 ∨ m = 63) input afterChain := by
    refine chainRow0.weaken ?_
    intro m hm
    rcases hm with h | h
    · by_cases h3 : m < 3
      · exact Or.inl (Or.inl h3)
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (Or.inr h)
  have chainPc' : afterChain.pc = word (4096 + 4 * 332) := by rw [chainPc]
  obtain ⟨hlow, hhigh⟩ := store_offsets chainRow.dst (show (62 : Nat) ≤ 63 by omega)
  obtain ⟨afterLast, lastRun, lastRow, lastPc⟩ :=
    row_body acc dims64 (show (62 : Nat) < 64 by omega)
      (show (image.code[332]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) from rfl)
      (show (image.code[332 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[332 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 62)))) from rfl)
      (show (image.code[332 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 62 + 8)))) from rfl)
      (by omega) chainPc' (walked_load chainRow.src) hlow hhigh chainRow
  have lastPc' : afterLast.pc = word (4096 + 4 * 336) := by rw [lastPc]
  let z := execInstrBr afterLast (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 337) := by change afterLast.pc + 4 = _; rw [lastPc']; rfl
  have setStatus : GuardedRuns regions image afterLast z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image afterLast 336 (.base (.ADDI .x10 .x0 0)) (by decide) lastPc' rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo run0 |>.thenDo run1 |>.thenDo run2 |>.thenDo run63
    |>.thenDo bumpRun |>.thenDo chainRun |>.thenDo lastRun |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change afterLast.getReg .x5 = _; exact lastRow.halt
  have halted := steps.halt_success
    (fetch_of_code image z 337 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 321)
  dsimp only
  rw [show fuel = (2 + 1 + 4 + 4 + 4 + 4 + 1 + 5 * 59 + 4 + 1) + (fuel - 321 + 1) by omega, halted]
  refine ⟨rfl, fun i => lastRow.lows i ?_, fun i => lastRow.highs i ?_, by dsimp⟩
  · have hlt := i.isLt
    by_cases h62 : i.val = 62
    · exact Or.inr h62
    · by_cases h63 : i.val = 63
      · exact Or.inl (Or.inr h63)
      · exact Or.inl (Or.inl (by omega))
  · have hlt := i.isLt
    by_cases h62 : i.val = 62
    · exact Or.inr h62
    · by_cases h63 : i.val = 63
      · exact Or.inl (Or.inr h63)
      · exact Or.inl (Or.inl (by omega))

/-! ### The one-limb path -/

set_option maxHeartbeats 1000000 in
private theorem execute_one {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : AccessOne n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 5 * n + 7 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 1 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 1) (scratch : s.getReg .x16 ≠ (0 : Word))
    (endReg : s.getReg .x15 = word (destination n 1 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 1 i.val)) = input i) ∧
      result.cycles = 5 * n + 7 := by
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midEnd, midScratch, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inl rfl)
  let t2 := execInstrBr mid (.BEQ .x16 .x0 72)
  let start := execInstrBr t2 (.BEQ .x5 .x0 1340)
  have notK64 : ¬((mid.getReg .x16 == mid.getReg .x0) = true) := by
    rw [show mid.getReg .x0 = (0 : Word) from rfl, midScratch, beq_iff_eq]
    exact scratch
  have at3 : t2.pc = word (4096 + 4 * 3) := by
    dsimp only [t2, execInstrBr]
    rw [if_neg notK64]
    change mid.pc + 4 = _
    rw [midPc]; rfl
  have isOne : (t2.getReg .x5 == t2.getReg .x0) = true := by
    rw [show t2.getReg .x0 = (0 : Word) from rfl, beq_regs, midHalt]
    decide
  have at4 : start.pc = word 0x1548 := by
    dsimp only [start, execInstrBr]
    rw [if_pos isOne]
    change t2.pc + signExtend13 1340 = _
    rw [at3]; decide
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.BEQ .x16 .x0 72)) (by decide) midPc rfl) rfl rfl
  have e3 : GuardedRuns regions image t2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BEQ .x5 .x0 1340)) (by decide) at3 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = t2.getReg r := beq_regs ..
  have t2Regs (r : Reg) : t2.getReg r = mid.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = s.getMem a := by
    rw [beq_mem, beq_mem, midMem]
  have atZero : RowsOne n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
    · rw [startRegs, t2Regs, midStride]
    · rw [startRegs, t2Regs, midSrc, src]
      apply congrArg word; omega
    · rw [startRegs, t2Regs, midDst]; exact dst
    · rw [startRegs, t2Regs, midEnd]; exact endReg
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨loopEnd, loop, copied, pcLoop⟩ := copy_ones acc dims pos at4 atZero n (le_refl _)
  rw [if_neg (by omega)] at pcLoop
  have pcLoop' : loopEnd.pc = word (4096 + 4 * 343) := by rw [pcLoop]
  let s1 := execInstrBr loopEnd (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at5 : s1.pc = word (4096 + 4 * 344) := by change loopEnd.pc + 4 = _; rw [pcLoop']; rfl
  have at6 : s2.pc = word (4096 + 4 * 345) := by change s1.pc + 4 = _; rw [at5]; rfl
  have setHalt : GuardedRuns regions image loopEnd s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image loopEnd 343 (.base (.ADDI .x5 .x0 1)) (by decide) pcLoop' rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 344 (.base (.ADDI .x10 .x0 0)) (by decide) at5 rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo loop |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image s2 345 (.base .ECALL) (by decide) at6 rfl) rfl rfl (fuel - (5 * n + 7))
  dsimp only
  rw [show fuel = (2 + 1 + 1 + 5 * n + 1 + 1) + (fuel - (5 * n + 7) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.lows i i.isLt, by dsimp; omega⟩

/-! ## The scored statements -/

/-- Two limbs per slot decode to the copied column. -/
private theorem output_two {p n : Nat} (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    {basis : Basis n} (input : RiscvDimensionInput p basis) (iw : inputLimbs p = 1)
    (hl : outputLimbs p 2251799813152769 65536 = 2) (st : State)
    (lows : ∀ i : Fin n,
      st.getMem (word (destination n 2 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (highs : ∀ i : Fin n, st.getMem (word (destination n 2 i.val + 8)) =
      BitVec.sshiftRight (BitVec.ofInt 64 (basis i ⟨0, pos⟩)) 63) :
    riscvDimensionOutput p n 2251799813152769 65536 st = (fun i : Fin n => basis i ⟨0, pos⟩) := by
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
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
  have highAddr :
      riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n 2 i.val + 8 := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr, highAddr, Nat.add_zero]
  rw [lows i, highs i]
  have wide := sign_extension_decode (BitVec.ofInt 64 (basis i ⟨0, pos⟩))
  rw [wide, exact]

/-- The two-limb paths: `G` for `k ≤ 63` and `K64` for `k = 64`, dispatched on the reserved
scratch byte count, which the tight space bound makes zero exactly at `k = 64`. -/
theorem run_two {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 321 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n < 64 → 33792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
    (hzero : n = 64 → (S - fixedSpaceBits p n image 2251799813152769 65536) / 8 = 0)
    (hroom : n < 64 → 0 < (S - fixedSpaceBits p n image 2251799813152769 65536) / 8 ∧
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8 < 2 ^ 64) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 321 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have scratchReg :
      (riscvDimensionInitial p image basis S 2251799813152769 65536).getReg .x16 =
        word ((S - fixedSpaceBits p n image 2251799813152769 65536) / 8) := rfl
  rcases Nat.lt_or_ge n 64 with small | large
  · obtain ⟨succeeded, lows, highs, cycles⟩ :=
      execute_g (n := n) (riscvDimensionInitial p image basis S 2251799813152769 65536)
        (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos (by omega)
        enough rfl rfl (congrArg word base) rfl (congrArg word hl)
        (by rw [scratchReg]; exact word_ne_zero (hroom small).1 (hroom small).2)
        (Starter.initial_firstColumn image basis hn hp S)
    exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, cycles⟩
  · have hn64 : n = 64 := by omega
    obtain ⟨succeeded, lows, highs, cycles⟩ :=
      execute_k64 (n := n) (riscvDimensionInitial p image basis S 2251799813152769 65536)
        (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) hn64
        enough rfl rfl (congrArg word base) rfl (congrArg word hl)
        (by rw [scratchReg, hzero hn64]; rfl)
        (Starter.initial_firstColumn image basis hn hp S)
    exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, cycles⟩

/-- The one-limb copy loop. -/
theorem run_one {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 5 * n + 7 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 1)
    (hroom : 0 < (S - fixedSpaceBits p n image 2251799813152769 65536) / 8 ∧
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8 < 2 ^ 64) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 5 * n + 7 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 1 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : (dimensionRegions p n image S 2251799813152769 65536).scratch.1
      = destination n 1 n := by
    have hcomm : 8 * n * 1 = 8 * (1 * n) := by ring
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
      destination, Nat.mul_one]
    omega
  have scratchReg :
      (riscvDimensionInitial p image basis S 2251799813152769 65536).getReg .x16 =
        word ((S - fixedSpaceBits p n image 2251799813152769 65536) / 8) := rfl
  obtain ⟨succeeded, lows, cycles⟩ :=
    execute_one (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (accessOne hn pos hp S hl) pos (by omega)
      enough rfl rfl (congrArg word base) rfl (congrArg word hl)
      (by rw [scratchReg]; exact word_ne_zero hroom.1 hroom.2)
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
