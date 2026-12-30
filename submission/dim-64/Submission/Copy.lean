import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- The image is one thousand four hundred and nine words, so the `rfl` code lookups walk a list
-- that is far longer than the default unfolding limit.
set_option maxRecDepth 100000

/-- `x6` holds the input row stride in bytes (`a2 * 8`) and `t0 = a4 - 1` is the HALT selector on
the two-limb paths and the one-limb dispatch flag, because the output slot width is one or two at
every covered precision. The row stride is only a *runtime* constant on the generic path, which is
what makes that path cost five cycles a row: one `add a0, a0, x6` per row on top of the four-word
body. Where the dimension is pinned the stride is a *compile-time* constant, the load offsets fit
the signed twelve-bit window, and three rows share one pointer bump — four and a third cycles a
row.

So the four largest dimensions are peeled off. `addi x30, x0, 60` and `bltu x30, a2` send every
`k ≥ 61` to its own straight-line body, and two-word tests on `a2` pick between them. Each peeled
body copies exactly its own `k` rows, through load offsets `8`, `8 + 8k` and `8 + 16k` from `a0`,
with one `addi a0, a0, 24k` per three-row window. The generic path `G` then only has to cover
`k ≤ 60`: sixty rows, five cycles each, with the rows at or above `k` loading and storing
harmlessly into the tail of the output region and the reserved scratch bytes above it. The
one-limb loop advances by exactly one slot per iteration and overshoots nothing.

The dispatch reads the dimension register, never the reserved scratch count, so it does not depend
on the claimed space bound. Because the three regions are consecutive and the bound is tight, they
always end at `DIMENSION_INPUT_BASE + 33800`, which is above every address any path touches: the
furthest load sits at `DIMENSION_INPUT_BASE + 8 + 8 * n * i` with `i ≤ 63` and the furthest store
at `DIMENSION_INPUT_BASE + 8 + 8 * n * n + 16 * i` with the same bound. At `n = 64` the last store
ends on the last permitted byte. Nothing outside the permitted regions is touched, no real slot is
disturbed, and all six paths reach a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --    0 slli x6, a2, 3            -- x6 = 8k, the input row stride
  0xfff70293, --    1 addi t0, a4, -1           -- t0 = outputLimbs - 1
  0x03c00f13, --    2 addi x30, x0, 60
  0x4ccf6e63, --    3 bltu x30, a2, +1244   -- k > 60: peeled body
  0x4a028c63, --    4 beq  t0, x0, +1208    -- one-limb loop
  0x00853383, --    5 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --    6 srai x28, x7, 63
  0x0075b023, --    7 sd   x7, 0(a1)
  0x01c5b423, --    8 sd   x28, 8(a1)
  0x00650533, --    9 add  a0, a0, x6
  0x00853383, --   10 ld   x7, 8(x10)   -- row 1
  0x43f3de13, --   11 srai x28, x7, 63
  0x0075b823, --   12 sd   x7, 16(a1)
  0x01c5bc23, --   13 sd   x28, 24(a1)
  0x00650533, --   14 add  a0, a0, x6
  0x00853383, --   15 ld   x7, 8(x10)   -- row 2
  0x43f3de13, --   16 srai x28, x7, 63
  0x0275b023, --   17 sd   x7, 32(a1)
  0x03c5b423, --   18 sd   x28, 40(a1)
  0x00650533, --   19 add  a0, a0, x6
  0x00853383, --   20 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --   21 srai x28, x7, 63
  0x0275b823, --   22 sd   x7, 48(a1)
  0x03c5bc23, --   23 sd   x28, 56(a1)
  0x00650533, --   24 add  a0, a0, x6
  0x00853383, --   25 ld   x7, 8(x10)   -- row 4
  0x43f3de13, --   26 srai x28, x7, 63
  0x0475b023, --   27 sd   x7, 64(a1)
  0x05c5b423, --   28 sd   x28, 72(a1)
  0x00650533, --   29 add  a0, a0, x6
  0x00853383, --   30 ld   x7, 8(x10)   -- row 5
  0x43f3de13, --   31 srai x28, x7, 63
  0x0475b823, --   32 sd   x7, 80(a1)
  0x05c5bc23, --   33 sd   x28, 88(a1)
  0x00650533, --   34 add  a0, a0, x6
  0x00853383, --   35 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --   36 srai x28, x7, 63
  0x0675b023, --   37 sd   x7, 96(a1)
  0x07c5b423, --   38 sd   x28, 104(a1)
  0x00650533, --   39 add  a0, a0, x6
  0x00853383, --   40 ld   x7, 8(x10)   -- row 7
  0x43f3de13, --   41 srai x28, x7, 63
  0x0675b823, --   42 sd   x7, 112(a1)
  0x07c5bc23, --   43 sd   x28, 120(a1)
  0x00650533, --   44 add  a0, a0, x6
  0x00853383, --   45 ld   x7, 8(x10)   -- row 8
  0x43f3de13, --   46 srai x28, x7, 63
  0x0875b023, --   47 sd   x7, 128(a1)
  0x09c5b423, --   48 sd   x28, 136(a1)
  0x00650533, --   49 add  a0, a0, x6
  0x00853383, --   50 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --   51 srai x28, x7, 63
  0x0875b823, --   52 sd   x7, 144(a1)
  0x09c5bc23, --   53 sd   x28, 152(a1)
  0x00650533, --   54 add  a0, a0, x6
  0x00853383, --   55 ld   x7, 8(x10)   -- row 10
  0x43f3de13, --   56 srai x28, x7, 63
  0x0a75b023, --   57 sd   x7, 160(a1)
  0x0bc5b423, --   58 sd   x28, 168(a1)
  0x00650533, --   59 add  a0, a0, x6
  0x00853383, --   60 ld   x7, 8(x10)   -- row 11
  0x43f3de13, --   61 srai x28, x7, 63
  0x0a75b823, --   62 sd   x7, 176(a1)
  0x0bc5bc23, --   63 sd   x28, 184(a1)
  0x00650533, --   64 add  a0, a0, x6
  0x00853383, --   65 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --   66 srai x28, x7, 63
  0x0c75b023, --   67 sd   x7, 192(a1)
  0x0dc5b423, --   68 sd   x28, 200(a1)
  0x00650533, --   69 add  a0, a0, x6
  0x00853383, --   70 ld   x7, 8(x10)   -- row 13
  0x43f3de13, --   71 srai x28, x7, 63
  0x0c75b823, --   72 sd   x7, 208(a1)
  0x0dc5bc23, --   73 sd   x28, 216(a1)
  0x00650533, --   74 add  a0, a0, x6
  0x00853383, --   75 ld   x7, 8(x10)   -- row 14
  0x43f3de13, --   76 srai x28, x7, 63
  0x0e75b023, --   77 sd   x7, 224(a1)
  0x0fc5b423, --   78 sd   x28, 232(a1)
  0x00650533, --   79 add  a0, a0, x6
  0x00853383, --   80 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --   81 srai x28, x7, 63
  0x0e75b823, --   82 sd   x7, 240(a1)
  0x0fc5bc23, --   83 sd   x28, 248(a1)
  0x00650533, --   84 add  a0, a0, x6
  0x00853383, --   85 ld   x7, 8(x10)   -- row 16
  0x43f3de13, --   86 srai x28, x7, 63
  0x1075b023, --   87 sd   x7, 256(a1)
  0x11c5b423, --   88 sd   x28, 264(a1)
  0x00650533, --   89 add  a0, a0, x6
  0x00853383, --   90 ld   x7, 8(x10)   -- row 17
  0x43f3de13, --   91 srai x28, x7, 63
  0x1075b823, --   92 sd   x7, 272(a1)
  0x11c5bc23, --   93 sd   x28, 280(a1)
  0x00650533, --   94 add  a0, a0, x6
  0x00853383, --   95 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --   96 srai x28, x7, 63
  0x1275b023, --   97 sd   x7, 288(a1)
  0x13c5b423, --   98 sd   x28, 296(a1)
  0x00650533, --   99 add  a0, a0, x6
  0x00853383, --  100 ld   x7, 8(x10)   -- row 19
  0x43f3de13, --  101 srai x28, x7, 63
  0x1275b823, --  102 sd   x7, 304(a1)
  0x13c5bc23, --  103 sd   x28, 312(a1)
  0x00650533, --  104 add  a0, a0, x6
  0x00853383, --  105 ld   x7, 8(x10)   -- row 20
  0x43f3de13, --  106 srai x28, x7, 63
  0x1475b023, --  107 sd   x7, 320(a1)
  0x15c5b423, --  108 sd   x28, 328(a1)
  0x00650533, --  109 add  a0, a0, x6
  0x00853383, --  110 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  111 srai x28, x7, 63
  0x1475b823, --  112 sd   x7, 336(a1)
  0x15c5bc23, --  113 sd   x28, 344(a1)
  0x00650533, --  114 add  a0, a0, x6
  0x00853383, --  115 ld   x7, 8(x10)   -- row 22
  0x43f3de13, --  116 srai x28, x7, 63
  0x1675b023, --  117 sd   x7, 352(a1)
  0x17c5b423, --  118 sd   x28, 360(a1)
  0x00650533, --  119 add  a0, a0, x6
  0x00853383, --  120 ld   x7, 8(x10)   -- row 23
  0x43f3de13, --  121 srai x28, x7, 63
  0x1675b823, --  122 sd   x7, 368(a1)
  0x17c5bc23, --  123 sd   x28, 376(a1)
  0x00650533, --  124 add  a0, a0, x6
  0x00853383, --  125 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  126 srai x28, x7, 63
  0x1875b023, --  127 sd   x7, 384(a1)
  0x19c5b423, --  128 sd   x28, 392(a1)
  0x00650533, --  129 add  a0, a0, x6
  0x00853383, --  130 ld   x7, 8(x10)   -- row 25
  0x43f3de13, --  131 srai x28, x7, 63
  0x1875b823, --  132 sd   x7, 400(a1)
  0x19c5bc23, --  133 sd   x28, 408(a1)
  0x00650533, --  134 add  a0, a0, x6
  0x00853383, --  135 ld   x7, 8(x10)   -- row 26
  0x43f3de13, --  136 srai x28, x7, 63
  0x1a75b023, --  137 sd   x7, 416(a1)
  0x1bc5b423, --  138 sd   x28, 424(a1)
  0x00650533, --  139 add  a0, a0, x6
  0x00853383, --  140 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  141 srai x28, x7, 63
  0x1a75b823, --  142 sd   x7, 432(a1)
  0x1bc5bc23, --  143 sd   x28, 440(a1)
  0x00650533, --  144 add  a0, a0, x6
  0x00853383, --  145 ld   x7, 8(x10)   -- row 28
  0x43f3de13, --  146 srai x28, x7, 63
  0x1c75b023, --  147 sd   x7, 448(a1)
  0x1dc5b423, --  148 sd   x28, 456(a1)
  0x00650533, --  149 add  a0, a0, x6
  0x00853383, --  150 ld   x7, 8(x10)   -- row 29
  0x43f3de13, --  151 srai x28, x7, 63
  0x1c75b823, --  152 sd   x7, 464(a1)
  0x1dc5bc23, --  153 sd   x28, 472(a1)
  0x00650533, --  154 add  a0, a0, x6
  0x00853383, --  155 ld   x7, 8(x10)   -- row 30
  0x43f3de13, --  156 srai x28, x7, 63
  0x1e75b023, --  157 sd   x7, 480(a1)
  0x1fc5b423, --  158 sd   x28, 488(a1)
  0x00650533, --  159 add  a0, a0, x6
  0x00853383, --  160 ld   x7, 8(x10)   -- row 31
  0x43f3de13, --  161 srai x28, x7, 63
  0x1e75b823, --  162 sd   x7, 496(a1)
  0x1fc5bc23, --  163 sd   x28, 504(a1)
  0x00650533, --  164 add  a0, a0, x6
  0x00853383, --  165 ld   x7, 8(x10)   -- row 32
  0x43f3de13, --  166 srai x28, x7, 63
  0x2075b023, --  167 sd   x7, 512(a1)
  0x21c5b423, --  168 sd   x28, 520(a1)
  0x00650533, --  169 add  a0, a0, x6
  0x00853383, --  170 ld   x7, 8(x10)   -- row 33
  0x43f3de13, --  171 srai x28, x7, 63
  0x2075b823, --  172 sd   x7, 528(a1)
  0x21c5bc23, --  173 sd   x28, 536(a1)
  0x00650533, --  174 add  a0, a0, x6
  0x00853383, --  175 ld   x7, 8(x10)   -- row 34
  0x43f3de13, --  176 srai x28, x7, 63
  0x2275b023, --  177 sd   x7, 544(a1)
  0x23c5b423, --  178 sd   x28, 552(a1)
  0x00650533, --  179 add  a0, a0, x6
  0x00853383, --  180 ld   x7, 8(x10)   -- row 35
  0x43f3de13, --  181 srai x28, x7, 63
  0x2275b823, --  182 sd   x7, 560(a1)
  0x23c5bc23, --  183 sd   x28, 568(a1)
  0x00650533, --  184 add  a0, a0, x6
  0x00853383, --  185 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  186 srai x28, x7, 63
  0x2475b023, --  187 sd   x7, 576(a1)
  0x25c5b423, --  188 sd   x28, 584(a1)
  0x00650533, --  189 add  a0, a0, x6
  0x00853383, --  190 ld   x7, 8(x10)   -- row 37
  0x43f3de13, --  191 srai x28, x7, 63
  0x2475b823, --  192 sd   x7, 592(a1)
  0x25c5bc23, --  193 sd   x28, 600(a1)
  0x00650533, --  194 add  a0, a0, x6
  0x00853383, --  195 ld   x7, 8(x10)   -- row 38
  0x43f3de13, --  196 srai x28, x7, 63
  0x2675b023, --  197 sd   x7, 608(a1)
  0x27c5b423, --  198 sd   x28, 616(a1)
  0x00650533, --  199 add  a0, a0, x6
  0x00853383, --  200 ld   x7, 8(x10)   -- row 39
  0x43f3de13, --  201 srai x28, x7, 63
  0x2675b823, --  202 sd   x7, 624(a1)
  0x27c5bc23, --  203 sd   x28, 632(a1)
  0x00650533, --  204 add  a0, a0, x6
  0x00853383, --  205 ld   x7, 8(x10)   -- row 40
  0x43f3de13, --  206 srai x28, x7, 63
  0x2875b023, --  207 sd   x7, 640(a1)
  0x29c5b423, --  208 sd   x28, 648(a1)
  0x00650533, --  209 add  a0, a0, x6
  0x00853383, --  210 ld   x7, 8(x10)   -- row 41
  0x43f3de13, --  211 srai x28, x7, 63
  0x2875b823, --  212 sd   x7, 656(a1)
  0x29c5bc23, --  213 sd   x28, 664(a1)
  0x00650533, --  214 add  a0, a0, x6
  0x00853383, --  215 ld   x7, 8(x10)   -- row 42
  0x43f3de13, --  216 srai x28, x7, 63
  0x2a75b023, --  217 sd   x7, 672(a1)
  0x2bc5b423, --  218 sd   x28, 680(a1)
  0x00650533, --  219 add  a0, a0, x6
  0x00853383, --  220 ld   x7, 8(x10)   -- row 43
  0x43f3de13, --  221 srai x28, x7, 63
  0x2a75b823, --  222 sd   x7, 688(a1)
  0x2bc5bc23, --  223 sd   x28, 696(a1)
  0x00650533, --  224 add  a0, a0, x6
  0x00853383, --  225 ld   x7, 8(x10)   -- row 44
  0x43f3de13, --  226 srai x28, x7, 63
  0x2c75b023, --  227 sd   x7, 704(a1)
  0x2dc5b423, --  228 sd   x28, 712(a1)
  0x00650533, --  229 add  a0, a0, x6
  0x00853383, --  230 ld   x7, 8(x10)   -- row 45
  0x43f3de13, --  231 srai x28, x7, 63
  0x2c75b823, --  232 sd   x7, 720(a1)
  0x2dc5bc23, --  233 sd   x28, 728(a1)
  0x00650533, --  234 add  a0, a0, x6
  0x00853383, --  235 ld   x7, 8(x10)   -- row 46
  0x43f3de13, --  236 srai x28, x7, 63
  0x2e75b023, --  237 sd   x7, 736(a1)
  0x2fc5b423, --  238 sd   x28, 744(a1)
  0x00650533, --  239 add  a0, a0, x6
  0x00853383, --  240 ld   x7, 8(x10)   -- row 47
  0x43f3de13, --  241 srai x28, x7, 63
  0x2e75b823, --  242 sd   x7, 752(a1)
  0x2fc5bc23, --  243 sd   x28, 760(a1)
  0x00650533, --  244 add  a0, a0, x6
  0x00853383, --  245 ld   x7, 8(x10)   -- row 48
  0x43f3de13, --  246 srai x28, x7, 63
  0x3075b023, --  247 sd   x7, 768(a1)
  0x31c5b423, --  248 sd   x28, 776(a1)
  0x00650533, --  249 add  a0, a0, x6
  0x00853383, --  250 ld   x7, 8(x10)   -- row 49
  0x43f3de13, --  251 srai x28, x7, 63
  0x3075b823, --  252 sd   x7, 784(a1)
  0x31c5bc23, --  253 sd   x28, 792(a1)
  0x00650533, --  254 add  a0, a0, x6
  0x00853383, --  255 ld   x7, 8(x10)   -- row 50
  0x43f3de13, --  256 srai x28, x7, 63
  0x3275b023, --  257 sd   x7, 800(a1)
  0x33c5b423, --  258 sd   x28, 808(a1)
  0x00650533, --  259 add  a0, a0, x6
  0x00853383, --  260 ld   x7, 8(x10)   -- row 51
  0x43f3de13, --  261 srai x28, x7, 63
  0x3275b823, --  262 sd   x7, 816(a1)
  0x33c5bc23, --  263 sd   x28, 824(a1)
  0x00650533, --  264 add  a0, a0, x6
  0x00853383, --  265 ld   x7, 8(x10)   -- row 52
  0x43f3de13, --  266 srai x28, x7, 63
  0x3475b023, --  267 sd   x7, 832(a1)
  0x35c5b423, --  268 sd   x28, 840(a1)
  0x00650533, --  269 add  a0, a0, x6
  0x00853383, --  270 ld   x7, 8(x10)   -- row 53
  0x43f3de13, --  271 srai x28, x7, 63
  0x3475b823, --  272 sd   x7, 848(a1)
  0x35c5bc23, --  273 sd   x28, 856(a1)
  0x00650533, --  274 add  a0, a0, x6
  0x00853383, --  275 ld   x7, 8(x10)   -- row 54
  0x43f3de13, --  276 srai x28, x7, 63
  0x3675b023, --  277 sd   x7, 864(a1)
  0x37c5b423, --  278 sd   x28, 872(a1)
  0x00650533, --  279 add  a0, a0, x6
  0x00853383, --  280 ld   x7, 8(x10)   -- row 55
  0x43f3de13, --  281 srai x28, x7, 63
  0x3675b823, --  282 sd   x7, 880(a1)
  0x37c5bc23, --  283 sd   x28, 888(a1)
  0x00650533, --  284 add  a0, a0, x6
  0x00853383, --  285 ld   x7, 8(x10)   -- row 56
  0x43f3de13, --  286 srai x28, x7, 63
  0x3875b023, --  287 sd   x7, 896(a1)
  0x39c5b423, --  288 sd   x28, 904(a1)
  0x00650533, --  289 add  a0, a0, x6
  0x00853383, --  290 ld   x7, 8(x10)   -- row 57
  0x43f3de13, --  291 srai x28, x7, 63
  0x3875b823, --  292 sd   x7, 912(a1)
  0x39c5bc23, --  293 sd   x28, 920(a1)
  0x00650533, --  294 add  a0, a0, x6
  0x00853383, --  295 ld   x7, 8(x10)   -- row 58
  0x43f3de13, --  296 srai x28, x7, 63
  0x3a75b023, --  297 sd   x7, 928(a1)
  0x3bc5b423, --  298 sd   x28, 936(a1)
  0x00650533, --  299 add  a0, a0, x6
  0x00853383, --  300 ld   x7, 8(x10)   -- row 59
  0x43f3de13, --  301 srai x28, x7, 63
  0x3a75b823, --  302 sd   x7, 944(a1)
  0x3bc5bc23, --  303 sd   x28, 952(a1)
  0x00000513, --  304 addi a0, x0, 0            -- exit status
  0x00000073, --  305 ecall
  0x00853383, --  306 ld   x7, 8(a0)            -- ONE loop
  0x0075b023, --  307 sd   x7, 0(a1)
  0x00650533, --  308 add  a0, a0, x6
  0x00858593, --  309 addi a1, a1, 8
  0xfef5e8e3, --  310 bltu a1, a5, -16
  0x00100293, --  311 addi t0, x0, 1            -- HALT selector
  0x00000513, --  312 addi a0, x0, 0
  0x00000073, --  313 ecall
  0x03d00f13, --  314 addi x30, x0, 61
  0x4fe608e3, --  315 beq  a2, x30, +3312   -- k = 61
  0x03e00f13, --  316 addi x30, x0, 62
  0x0be608e3, --  317 beq  a2, x30, +2224   -- k = 62
  0x03f00f13, --  318 addi x30, x0, 63
  0x47e60063, --  319 beq  a2, x30, +1120   -- k = 63
  0x00853383, --  320 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --  321 srai x28, x7, 63
  0x0075b023, --  322 sd   x7, 0(a1)
  0x01c5b423, --  323 sd   x28, 8(a1)
  0x20853383, --  324 ld   x7, 520(x10)   -- row 1
  0x43f3de13, --  325 srai x28, x7, 63
  0x0075b823, --  326 sd   x7, 16(a1)
  0x01c5bc23, --  327 sd   x28, 24(a1)
  0x40853383, --  328 ld   x7, 1032(x10)   -- row 2
  0x43f3de13, --  329 srai x28, x7, 63
  0x0275b023, --  330 sd   x7, 32(a1)
  0x03c5b423, --  331 sd   x28, 40(a1)
  0x60050513, --  332 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  333 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --  334 srai x28, x7, 63
  0x0275b823, --  335 sd   x7, 48(a1)
  0x03c5bc23, --  336 sd   x28, 56(a1)
  0x20853383, --  337 ld   x7, 520(x10)   -- row 4
  0x43f3de13, --  338 srai x28, x7, 63
  0x0475b023, --  339 sd   x7, 64(a1)
  0x05c5b423, --  340 sd   x28, 72(a1)
  0x40853383, --  341 ld   x7, 1032(x10)   -- row 5
  0x43f3de13, --  342 srai x28, x7, 63
  0x0475b823, --  343 sd   x7, 80(a1)
  0x05c5bc23, --  344 sd   x28, 88(a1)
  0x60050513, --  345 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  346 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --  347 srai x28, x7, 63
  0x0675b023, --  348 sd   x7, 96(a1)
  0x07c5b423, --  349 sd   x28, 104(a1)
  0x20853383, --  350 ld   x7, 520(x10)   -- row 7
  0x43f3de13, --  351 srai x28, x7, 63
  0x0675b823, --  352 sd   x7, 112(a1)
  0x07c5bc23, --  353 sd   x28, 120(a1)
  0x40853383, --  354 ld   x7, 1032(x10)   -- row 8
  0x43f3de13, --  355 srai x28, x7, 63
  0x0875b023, --  356 sd   x7, 128(a1)
  0x09c5b423, --  357 sd   x28, 136(a1)
  0x60050513, --  358 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  359 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --  360 srai x28, x7, 63
  0x0875b823, --  361 sd   x7, 144(a1)
  0x09c5bc23, --  362 sd   x28, 152(a1)
  0x20853383, --  363 ld   x7, 520(x10)   -- row 10
  0x43f3de13, --  364 srai x28, x7, 63
  0x0a75b023, --  365 sd   x7, 160(a1)
  0x0bc5b423, --  366 sd   x28, 168(a1)
  0x40853383, --  367 ld   x7, 1032(x10)   -- row 11
  0x43f3de13, --  368 srai x28, x7, 63
  0x0a75b823, --  369 sd   x7, 176(a1)
  0x0bc5bc23, --  370 sd   x28, 184(a1)
  0x60050513, --  371 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  372 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  373 srai x28, x7, 63
  0x0c75b023, --  374 sd   x7, 192(a1)
  0x0dc5b423, --  375 sd   x28, 200(a1)
  0x20853383, --  376 ld   x7, 520(x10)   -- row 13
  0x43f3de13, --  377 srai x28, x7, 63
  0x0c75b823, --  378 sd   x7, 208(a1)
  0x0dc5bc23, --  379 sd   x28, 216(a1)
  0x40853383, --  380 ld   x7, 1032(x10)   -- row 14
  0x43f3de13, --  381 srai x28, x7, 63
  0x0e75b023, --  382 sd   x7, 224(a1)
  0x0fc5b423, --  383 sd   x28, 232(a1)
  0x60050513, --  384 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  385 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --  386 srai x28, x7, 63
  0x0e75b823, --  387 sd   x7, 240(a1)
  0x0fc5bc23, --  388 sd   x28, 248(a1)
  0x20853383, --  389 ld   x7, 520(x10)   -- row 16
  0x43f3de13, --  390 srai x28, x7, 63
  0x1075b023, --  391 sd   x7, 256(a1)
  0x11c5b423, --  392 sd   x28, 264(a1)
  0x40853383, --  393 ld   x7, 1032(x10)   -- row 17
  0x43f3de13, --  394 srai x28, x7, 63
  0x1075b823, --  395 sd   x7, 272(a1)
  0x11c5bc23, --  396 sd   x28, 280(a1)
  0x60050513, --  397 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  398 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --  399 srai x28, x7, 63
  0x1275b023, --  400 sd   x7, 288(a1)
  0x13c5b423, --  401 sd   x28, 296(a1)
  0x20853383, --  402 ld   x7, 520(x10)   -- row 19
  0x43f3de13, --  403 srai x28, x7, 63
  0x1275b823, --  404 sd   x7, 304(a1)
  0x13c5bc23, --  405 sd   x28, 312(a1)
  0x40853383, --  406 ld   x7, 1032(x10)   -- row 20
  0x43f3de13, --  407 srai x28, x7, 63
  0x1475b023, --  408 sd   x7, 320(a1)
  0x15c5b423, --  409 sd   x28, 328(a1)
  0x60050513, --  410 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  411 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  412 srai x28, x7, 63
  0x1475b823, --  413 sd   x7, 336(a1)
  0x15c5bc23, --  414 sd   x28, 344(a1)
  0x20853383, --  415 ld   x7, 520(x10)   -- row 22
  0x43f3de13, --  416 srai x28, x7, 63
  0x1675b023, --  417 sd   x7, 352(a1)
  0x17c5b423, --  418 sd   x28, 360(a1)
  0x40853383, --  419 ld   x7, 1032(x10)   -- row 23
  0x43f3de13, --  420 srai x28, x7, 63
  0x1675b823, --  421 sd   x7, 368(a1)
  0x17c5bc23, --  422 sd   x28, 376(a1)
  0x60050513, --  423 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  424 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  425 srai x28, x7, 63
  0x1875b023, --  426 sd   x7, 384(a1)
  0x19c5b423, --  427 sd   x28, 392(a1)
  0x20853383, --  428 ld   x7, 520(x10)   -- row 25
  0x43f3de13, --  429 srai x28, x7, 63
  0x1875b823, --  430 sd   x7, 400(a1)
  0x19c5bc23, --  431 sd   x28, 408(a1)
  0x40853383, --  432 ld   x7, 1032(x10)   -- row 26
  0x43f3de13, --  433 srai x28, x7, 63
  0x1a75b023, --  434 sd   x7, 416(a1)
  0x1bc5b423, --  435 sd   x28, 424(a1)
  0x60050513, --  436 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  437 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  438 srai x28, x7, 63
  0x1a75b823, --  439 sd   x7, 432(a1)
  0x1bc5bc23, --  440 sd   x28, 440(a1)
  0x20853383, --  441 ld   x7, 520(x10)   -- row 28
  0x43f3de13, --  442 srai x28, x7, 63
  0x1c75b023, --  443 sd   x7, 448(a1)
  0x1dc5b423, --  444 sd   x28, 456(a1)
  0x40853383, --  445 ld   x7, 1032(x10)   -- row 29
  0x43f3de13, --  446 srai x28, x7, 63
  0x1c75b823, --  447 sd   x7, 464(a1)
  0x1dc5bc23, --  448 sd   x28, 472(a1)
  0x60050513, --  449 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  450 ld   x7, 8(x10)   -- row 30
  0x43f3de13, --  451 srai x28, x7, 63
  0x1e75b023, --  452 sd   x7, 480(a1)
  0x1fc5b423, --  453 sd   x28, 488(a1)
  0x20853383, --  454 ld   x7, 520(x10)   -- row 31
  0x43f3de13, --  455 srai x28, x7, 63
  0x1e75b823, --  456 sd   x7, 496(a1)
  0x1fc5bc23, --  457 sd   x28, 504(a1)
  0x40853383, --  458 ld   x7, 1032(x10)   -- row 32
  0x43f3de13, --  459 srai x28, x7, 63
  0x2075b023, --  460 sd   x7, 512(a1)
  0x21c5b423, --  461 sd   x28, 520(a1)
  0x60050513, --  462 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  463 ld   x7, 8(x10)   -- row 33
  0x43f3de13, --  464 srai x28, x7, 63
  0x2075b823, --  465 sd   x7, 528(a1)
  0x21c5bc23, --  466 sd   x28, 536(a1)
  0x20853383, --  467 ld   x7, 520(x10)   -- row 34
  0x43f3de13, --  468 srai x28, x7, 63
  0x2275b023, --  469 sd   x7, 544(a1)
  0x23c5b423, --  470 sd   x28, 552(a1)
  0x40853383, --  471 ld   x7, 1032(x10)   -- row 35
  0x43f3de13, --  472 srai x28, x7, 63
  0x2275b823, --  473 sd   x7, 560(a1)
  0x23c5bc23, --  474 sd   x28, 568(a1)
  0x60050513, --  475 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  476 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  477 srai x28, x7, 63
  0x2475b023, --  478 sd   x7, 576(a1)
  0x25c5b423, --  479 sd   x28, 584(a1)
  0x20853383, --  480 ld   x7, 520(x10)   -- row 37
  0x43f3de13, --  481 srai x28, x7, 63
  0x2475b823, --  482 sd   x7, 592(a1)
  0x25c5bc23, --  483 sd   x28, 600(a1)
  0x40853383, --  484 ld   x7, 1032(x10)   -- row 38
  0x43f3de13, --  485 srai x28, x7, 63
  0x2675b023, --  486 sd   x7, 608(a1)
  0x27c5b423, --  487 sd   x28, 616(a1)
  0x60050513, --  488 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  489 ld   x7, 8(x10)   -- row 39
  0x43f3de13, --  490 srai x28, x7, 63
  0x2675b823, --  491 sd   x7, 624(a1)
  0x27c5bc23, --  492 sd   x28, 632(a1)
  0x20853383, --  493 ld   x7, 520(x10)   -- row 40
  0x43f3de13, --  494 srai x28, x7, 63
  0x2875b023, --  495 sd   x7, 640(a1)
  0x29c5b423, --  496 sd   x28, 648(a1)
  0x40853383, --  497 ld   x7, 1032(x10)   -- row 41
  0x43f3de13, --  498 srai x28, x7, 63
  0x2875b823, --  499 sd   x7, 656(a1)
  0x29c5bc23, --  500 sd   x28, 664(a1)
  0x60050513, --  501 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  502 ld   x7, 8(x10)   -- row 42
  0x43f3de13, --  503 srai x28, x7, 63
  0x2a75b023, --  504 sd   x7, 672(a1)
  0x2bc5b423, --  505 sd   x28, 680(a1)
  0x20853383, --  506 ld   x7, 520(x10)   -- row 43
  0x43f3de13, --  507 srai x28, x7, 63
  0x2a75b823, --  508 sd   x7, 688(a1)
  0x2bc5bc23, --  509 sd   x28, 696(a1)
  0x40853383, --  510 ld   x7, 1032(x10)   -- row 44
  0x43f3de13, --  511 srai x28, x7, 63
  0x2c75b023, --  512 sd   x7, 704(a1)
  0x2dc5b423, --  513 sd   x28, 712(a1)
  0x60050513, --  514 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  515 ld   x7, 8(x10)   -- row 45
  0x43f3de13, --  516 srai x28, x7, 63
  0x2c75b823, --  517 sd   x7, 720(a1)
  0x2dc5bc23, --  518 sd   x28, 728(a1)
  0x20853383, --  519 ld   x7, 520(x10)   -- row 46
  0x43f3de13, --  520 srai x28, x7, 63
  0x2e75b023, --  521 sd   x7, 736(a1)
  0x2fc5b423, --  522 sd   x28, 744(a1)
  0x40853383, --  523 ld   x7, 1032(x10)   -- row 47
  0x43f3de13, --  524 srai x28, x7, 63
  0x2e75b823, --  525 sd   x7, 752(a1)
  0x2fc5bc23, --  526 sd   x28, 760(a1)
  0x60050513, --  527 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  528 ld   x7, 8(x10)   -- row 48
  0x43f3de13, --  529 srai x28, x7, 63
  0x3075b023, --  530 sd   x7, 768(a1)
  0x31c5b423, --  531 sd   x28, 776(a1)
  0x20853383, --  532 ld   x7, 520(x10)   -- row 49
  0x43f3de13, --  533 srai x28, x7, 63
  0x3075b823, --  534 sd   x7, 784(a1)
  0x31c5bc23, --  535 sd   x28, 792(a1)
  0x40853383, --  536 ld   x7, 1032(x10)   -- row 50
  0x43f3de13, --  537 srai x28, x7, 63
  0x3275b023, --  538 sd   x7, 800(a1)
  0x33c5b423, --  539 sd   x28, 808(a1)
  0x60050513, --  540 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  541 ld   x7, 8(x10)   -- row 51
  0x43f3de13, --  542 srai x28, x7, 63
  0x3275b823, --  543 sd   x7, 816(a1)
  0x33c5bc23, --  544 sd   x28, 824(a1)
  0x20853383, --  545 ld   x7, 520(x10)   -- row 52
  0x43f3de13, --  546 srai x28, x7, 63
  0x3475b023, --  547 sd   x7, 832(a1)
  0x35c5b423, --  548 sd   x28, 840(a1)
  0x40853383, --  549 ld   x7, 1032(x10)   -- row 53
  0x43f3de13, --  550 srai x28, x7, 63
  0x3475b823, --  551 sd   x7, 848(a1)
  0x35c5bc23, --  552 sd   x28, 856(a1)
  0x60050513, --  553 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  554 ld   x7, 8(x10)   -- row 54
  0x43f3de13, --  555 srai x28, x7, 63
  0x3675b023, --  556 sd   x7, 864(a1)
  0x37c5b423, --  557 sd   x28, 872(a1)
  0x20853383, --  558 ld   x7, 520(x10)   -- row 55
  0x43f3de13, --  559 srai x28, x7, 63
  0x3675b823, --  560 sd   x7, 880(a1)
  0x37c5bc23, --  561 sd   x28, 888(a1)
  0x40853383, --  562 ld   x7, 1032(x10)   -- row 56
  0x43f3de13, --  563 srai x28, x7, 63
  0x3875b023, --  564 sd   x7, 896(a1)
  0x39c5b423, --  565 sd   x28, 904(a1)
  0x60050513, --  566 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  567 ld   x7, 8(x10)   -- row 57
  0x43f3de13, --  568 srai x28, x7, 63
  0x3875b823, --  569 sd   x7, 912(a1)
  0x39c5bc23, --  570 sd   x28, 920(a1)
  0x20853383, --  571 ld   x7, 520(x10)   -- row 58
  0x43f3de13, --  572 srai x28, x7, 63
  0x3a75b023, --  573 sd   x7, 928(a1)
  0x3bc5b423, --  574 sd   x28, 936(a1)
  0x40853383, --  575 ld   x7, 1032(x10)   -- row 59
  0x43f3de13, --  576 srai x28, x7, 63
  0x3a75b823, --  577 sd   x7, 944(a1)
  0x3bc5bc23, --  578 sd   x28, 952(a1)
  0x60050513, --  579 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  580 ld   x7, 8(x10)   -- row 60
  0x43f3de13, --  581 srai x28, x7, 63
  0x3c75b023, --  582 sd   x7, 960(a1)
  0x3dc5b423, --  583 sd   x28, 968(a1)
  0x20853383, --  584 ld   x7, 520(x10)   -- row 61
  0x43f3de13, --  585 srai x28, x7, 63
  0x3c75b823, --  586 sd   x7, 976(a1)
  0x3dc5bc23, --  587 sd   x28, 984(a1)
  0x40853383, --  588 ld   x7, 1032(x10)   -- row 62
  0x43f3de13, --  589 srai x28, x7, 63
  0x3e75b023, --  590 sd   x7, 992(a1)
  0x3fc5b423, --  591 sd   x28, 1000(a1)
  0x60050513, --  592 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  593 ld   x7, 8(x10)   -- row 63
  0x43f3de13, --  594 srai x28, x7, 63
  0x3e75b823, --  595 sd   x7, 1008(a1)
  0x3fc5bc23, --  596 sd   x28, 1016(a1)
  0x00000513, --  597 addi a0, x0, 0
  0x00000073, --  598 ecall
  0x00853383, --  599 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --  600 srai x28, x7, 63
  0x0075b023, --  601 sd   x7, 0(a1)
  0x01c5b423, --  602 sd   x28, 8(a1)
  0x20053383, --  603 ld   x7, 512(x10)   -- row 1
  0x43f3de13, --  604 srai x28, x7, 63
  0x0075b823, --  605 sd   x7, 16(a1)
  0x01c5bc23, --  606 sd   x28, 24(a1)
  0x3f853383, --  607 ld   x7, 1016(x10)   -- row 2
  0x43f3de13, --  608 srai x28, x7, 63
  0x0275b023, --  609 sd   x7, 32(a1)
  0x03c5b423, --  610 sd   x28, 40(a1)
  0x5e850513, --  611 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  612 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --  613 srai x28, x7, 63
  0x0275b823, --  614 sd   x7, 48(a1)
  0x03c5bc23, --  615 sd   x28, 56(a1)
  0x20053383, --  616 ld   x7, 512(x10)   -- row 4
  0x43f3de13, --  617 srai x28, x7, 63
  0x0475b023, --  618 sd   x7, 64(a1)
  0x05c5b423, --  619 sd   x28, 72(a1)
  0x3f853383, --  620 ld   x7, 1016(x10)   -- row 5
  0x43f3de13, --  621 srai x28, x7, 63
  0x0475b823, --  622 sd   x7, 80(a1)
  0x05c5bc23, --  623 sd   x28, 88(a1)
  0x5e850513, --  624 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  625 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --  626 srai x28, x7, 63
  0x0675b023, --  627 sd   x7, 96(a1)
  0x07c5b423, --  628 sd   x28, 104(a1)
  0x20053383, --  629 ld   x7, 512(x10)   -- row 7
  0x43f3de13, --  630 srai x28, x7, 63
  0x0675b823, --  631 sd   x7, 112(a1)
  0x07c5bc23, --  632 sd   x28, 120(a1)
  0x3f853383, --  633 ld   x7, 1016(x10)   -- row 8
  0x43f3de13, --  634 srai x28, x7, 63
  0x0875b023, --  635 sd   x7, 128(a1)
  0x09c5b423, --  636 sd   x28, 136(a1)
  0x5e850513, --  637 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  638 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --  639 srai x28, x7, 63
  0x0875b823, --  640 sd   x7, 144(a1)
  0x09c5bc23, --  641 sd   x28, 152(a1)
  0x20053383, --  642 ld   x7, 512(x10)   -- row 10
  0x43f3de13, --  643 srai x28, x7, 63
  0x0a75b023, --  644 sd   x7, 160(a1)
  0x0bc5b423, --  645 sd   x28, 168(a1)
  0x3f853383, --  646 ld   x7, 1016(x10)   -- row 11
  0x43f3de13, --  647 srai x28, x7, 63
  0x0a75b823, --  648 sd   x7, 176(a1)
  0x0bc5bc23, --  649 sd   x28, 184(a1)
  0x5e850513, --  650 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  651 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  652 srai x28, x7, 63
  0x0c75b023, --  653 sd   x7, 192(a1)
  0x0dc5b423, --  654 sd   x28, 200(a1)
  0x20053383, --  655 ld   x7, 512(x10)   -- row 13
  0x43f3de13, --  656 srai x28, x7, 63
  0x0c75b823, --  657 sd   x7, 208(a1)
  0x0dc5bc23, --  658 sd   x28, 216(a1)
  0x3f853383, --  659 ld   x7, 1016(x10)   -- row 14
  0x43f3de13, --  660 srai x28, x7, 63
  0x0e75b023, --  661 sd   x7, 224(a1)
  0x0fc5b423, --  662 sd   x28, 232(a1)
  0x5e850513, --  663 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  664 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --  665 srai x28, x7, 63
  0x0e75b823, --  666 sd   x7, 240(a1)
  0x0fc5bc23, --  667 sd   x28, 248(a1)
  0x20053383, --  668 ld   x7, 512(x10)   -- row 16
  0x43f3de13, --  669 srai x28, x7, 63
  0x1075b023, --  670 sd   x7, 256(a1)
  0x11c5b423, --  671 sd   x28, 264(a1)
  0x3f853383, --  672 ld   x7, 1016(x10)   -- row 17
  0x43f3de13, --  673 srai x28, x7, 63
  0x1075b823, --  674 sd   x7, 272(a1)
  0x11c5bc23, --  675 sd   x28, 280(a1)
  0x5e850513, --  676 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  677 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --  678 srai x28, x7, 63
  0x1275b023, --  679 sd   x7, 288(a1)
  0x13c5b423, --  680 sd   x28, 296(a1)
  0x20053383, --  681 ld   x7, 512(x10)   -- row 19
  0x43f3de13, --  682 srai x28, x7, 63
  0x1275b823, --  683 sd   x7, 304(a1)
  0x13c5bc23, --  684 sd   x28, 312(a1)
  0x3f853383, --  685 ld   x7, 1016(x10)   -- row 20
  0x43f3de13, --  686 srai x28, x7, 63
  0x1475b023, --  687 sd   x7, 320(a1)
  0x15c5b423, --  688 sd   x28, 328(a1)
  0x5e850513, --  689 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  690 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  691 srai x28, x7, 63
  0x1475b823, --  692 sd   x7, 336(a1)
  0x15c5bc23, --  693 sd   x28, 344(a1)
  0x20053383, --  694 ld   x7, 512(x10)   -- row 22
  0x43f3de13, --  695 srai x28, x7, 63
  0x1675b023, --  696 sd   x7, 352(a1)
  0x17c5b423, --  697 sd   x28, 360(a1)
  0x3f853383, --  698 ld   x7, 1016(x10)   -- row 23
  0x43f3de13, --  699 srai x28, x7, 63
  0x1675b823, --  700 sd   x7, 368(a1)
  0x17c5bc23, --  701 sd   x28, 376(a1)
  0x5e850513, --  702 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  703 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  704 srai x28, x7, 63
  0x1875b023, --  705 sd   x7, 384(a1)
  0x19c5b423, --  706 sd   x28, 392(a1)
  0x20053383, --  707 ld   x7, 512(x10)   -- row 25
  0x43f3de13, --  708 srai x28, x7, 63
  0x1875b823, --  709 sd   x7, 400(a1)
  0x19c5bc23, --  710 sd   x28, 408(a1)
  0x3f853383, --  711 ld   x7, 1016(x10)   -- row 26
  0x43f3de13, --  712 srai x28, x7, 63
  0x1a75b023, --  713 sd   x7, 416(a1)
  0x1bc5b423, --  714 sd   x28, 424(a1)
  0x5e850513, --  715 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  716 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  717 srai x28, x7, 63
  0x1a75b823, --  718 sd   x7, 432(a1)
  0x1bc5bc23, --  719 sd   x28, 440(a1)
  0x20053383, --  720 ld   x7, 512(x10)   -- row 28
  0x43f3de13, --  721 srai x28, x7, 63
  0x1c75b023, --  722 sd   x7, 448(a1)
  0x1dc5b423, --  723 sd   x28, 456(a1)
  0x3f853383, --  724 ld   x7, 1016(x10)   -- row 29
  0x43f3de13, --  725 srai x28, x7, 63
  0x1c75b823, --  726 sd   x7, 464(a1)
  0x1dc5bc23, --  727 sd   x28, 472(a1)
  0x5e850513, --  728 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  729 ld   x7, 8(x10)   -- row 30
  0x43f3de13, --  730 srai x28, x7, 63
  0x1e75b023, --  731 sd   x7, 480(a1)
  0x1fc5b423, --  732 sd   x28, 488(a1)
  0x20053383, --  733 ld   x7, 512(x10)   -- row 31
  0x43f3de13, --  734 srai x28, x7, 63
  0x1e75b823, --  735 sd   x7, 496(a1)
  0x1fc5bc23, --  736 sd   x28, 504(a1)
  0x3f853383, --  737 ld   x7, 1016(x10)   -- row 32
  0x43f3de13, --  738 srai x28, x7, 63
  0x2075b023, --  739 sd   x7, 512(a1)
  0x21c5b423, --  740 sd   x28, 520(a1)
  0x5e850513, --  741 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  742 ld   x7, 8(x10)   -- row 33
  0x43f3de13, --  743 srai x28, x7, 63
  0x2075b823, --  744 sd   x7, 528(a1)
  0x21c5bc23, --  745 sd   x28, 536(a1)
  0x20053383, --  746 ld   x7, 512(x10)   -- row 34
  0x43f3de13, --  747 srai x28, x7, 63
  0x2275b023, --  748 sd   x7, 544(a1)
  0x23c5b423, --  749 sd   x28, 552(a1)
  0x3f853383, --  750 ld   x7, 1016(x10)   -- row 35
  0x43f3de13, --  751 srai x28, x7, 63
  0x2275b823, --  752 sd   x7, 560(a1)
  0x23c5bc23, --  753 sd   x28, 568(a1)
  0x5e850513, --  754 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  755 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  756 srai x28, x7, 63
  0x2475b023, --  757 sd   x7, 576(a1)
  0x25c5b423, --  758 sd   x28, 584(a1)
  0x20053383, --  759 ld   x7, 512(x10)   -- row 37
  0x43f3de13, --  760 srai x28, x7, 63
  0x2475b823, --  761 sd   x7, 592(a1)
  0x25c5bc23, --  762 sd   x28, 600(a1)
  0x3f853383, --  763 ld   x7, 1016(x10)   -- row 38
  0x43f3de13, --  764 srai x28, x7, 63
  0x2675b023, --  765 sd   x7, 608(a1)
  0x27c5b423, --  766 sd   x28, 616(a1)
  0x5e850513, --  767 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  768 ld   x7, 8(x10)   -- row 39
  0x43f3de13, --  769 srai x28, x7, 63
  0x2675b823, --  770 sd   x7, 624(a1)
  0x27c5bc23, --  771 sd   x28, 632(a1)
  0x20053383, --  772 ld   x7, 512(x10)   -- row 40
  0x43f3de13, --  773 srai x28, x7, 63
  0x2875b023, --  774 sd   x7, 640(a1)
  0x29c5b423, --  775 sd   x28, 648(a1)
  0x3f853383, --  776 ld   x7, 1016(x10)   -- row 41
  0x43f3de13, --  777 srai x28, x7, 63
  0x2875b823, --  778 sd   x7, 656(a1)
  0x29c5bc23, --  779 sd   x28, 664(a1)
  0x5e850513, --  780 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  781 ld   x7, 8(x10)   -- row 42
  0x43f3de13, --  782 srai x28, x7, 63
  0x2a75b023, --  783 sd   x7, 672(a1)
  0x2bc5b423, --  784 sd   x28, 680(a1)
  0x20053383, --  785 ld   x7, 512(x10)   -- row 43
  0x43f3de13, --  786 srai x28, x7, 63
  0x2a75b823, --  787 sd   x7, 688(a1)
  0x2bc5bc23, --  788 sd   x28, 696(a1)
  0x3f853383, --  789 ld   x7, 1016(x10)   -- row 44
  0x43f3de13, --  790 srai x28, x7, 63
  0x2c75b023, --  791 sd   x7, 704(a1)
  0x2dc5b423, --  792 sd   x28, 712(a1)
  0x5e850513, --  793 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  794 ld   x7, 8(x10)   -- row 45
  0x43f3de13, --  795 srai x28, x7, 63
  0x2c75b823, --  796 sd   x7, 720(a1)
  0x2dc5bc23, --  797 sd   x28, 728(a1)
  0x20053383, --  798 ld   x7, 512(x10)   -- row 46
  0x43f3de13, --  799 srai x28, x7, 63
  0x2e75b023, --  800 sd   x7, 736(a1)
  0x2fc5b423, --  801 sd   x28, 744(a1)
  0x3f853383, --  802 ld   x7, 1016(x10)   -- row 47
  0x43f3de13, --  803 srai x28, x7, 63
  0x2e75b823, --  804 sd   x7, 752(a1)
  0x2fc5bc23, --  805 sd   x28, 760(a1)
  0x5e850513, --  806 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  807 ld   x7, 8(x10)   -- row 48
  0x43f3de13, --  808 srai x28, x7, 63
  0x3075b023, --  809 sd   x7, 768(a1)
  0x31c5b423, --  810 sd   x28, 776(a1)
  0x20053383, --  811 ld   x7, 512(x10)   -- row 49
  0x43f3de13, --  812 srai x28, x7, 63
  0x3075b823, --  813 sd   x7, 784(a1)
  0x31c5bc23, --  814 sd   x28, 792(a1)
  0x3f853383, --  815 ld   x7, 1016(x10)   -- row 50
  0x43f3de13, --  816 srai x28, x7, 63
  0x3275b023, --  817 sd   x7, 800(a1)
  0x33c5b423, --  818 sd   x28, 808(a1)
  0x5e850513, --  819 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  820 ld   x7, 8(x10)   -- row 51
  0x43f3de13, --  821 srai x28, x7, 63
  0x3275b823, --  822 sd   x7, 816(a1)
  0x33c5bc23, --  823 sd   x28, 824(a1)
  0x20053383, --  824 ld   x7, 512(x10)   -- row 52
  0x43f3de13, --  825 srai x28, x7, 63
  0x3475b023, --  826 sd   x7, 832(a1)
  0x35c5b423, --  827 sd   x28, 840(a1)
  0x3f853383, --  828 ld   x7, 1016(x10)   -- row 53
  0x43f3de13, --  829 srai x28, x7, 63
  0x3475b823, --  830 sd   x7, 848(a1)
  0x35c5bc23, --  831 sd   x28, 856(a1)
  0x5e850513, --  832 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  833 ld   x7, 8(x10)   -- row 54
  0x43f3de13, --  834 srai x28, x7, 63
  0x3675b023, --  835 sd   x7, 864(a1)
  0x37c5b423, --  836 sd   x28, 872(a1)
  0x20053383, --  837 ld   x7, 512(x10)   -- row 55
  0x43f3de13, --  838 srai x28, x7, 63
  0x3675b823, --  839 sd   x7, 880(a1)
  0x37c5bc23, --  840 sd   x28, 888(a1)
  0x3f853383, --  841 ld   x7, 1016(x10)   -- row 56
  0x43f3de13, --  842 srai x28, x7, 63
  0x3875b023, --  843 sd   x7, 896(a1)
  0x39c5b423, --  844 sd   x28, 904(a1)
  0x5e850513, --  845 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  846 ld   x7, 8(x10)   -- row 57
  0x43f3de13, --  847 srai x28, x7, 63
  0x3875b823, --  848 sd   x7, 912(a1)
  0x39c5bc23, --  849 sd   x28, 920(a1)
  0x20053383, --  850 ld   x7, 512(x10)   -- row 58
  0x43f3de13, --  851 srai x28, x7, 63
  0x3a75b023, --  852 sd   x7, 928(a1)
  0x3bc5b423, --  853 sd   x28, 936(a1)
  0x3f853383, --  854 ld   x7, 1016(x10)   -- row 59
  0x43f3de13, --  855 srai x28, x7, 63
  0x3a75b823, --  856 sd   x7, 944(a1)
  0x3bc5bc23, --  857 sd   x28, 952(a1)
  0x5e850513, --  858 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  859 ld   x7, 8(x10)   -- row 60
  0x43f3de13, --  860 srai x28, x7, 63
  0x3c75b023, --  861 sd   x7, 960(a1)
  0x3dc5b423, --  862 sd   x28, 968(a1)
  0x20053383, --  863 ld   x7, 512(x10)   -- row 61
  0x43f3de13, --  864 srai x28, x7, 63
  0x3c75b823, --  865 sd   x7, 976(a1)
  0x3dc5bc23, --  866 sd   x28, 984(a1)
  0x3f853383, --  867 ld   x7, 1016(x10)   -- row 62
  0x43f3de13, --  868 srai x28, x7, 63
  0x3e75b023, --  869 sd   x7, 992(a1)
  0x3fc5b423, --  870 sd   x28, 1000(a1)
  0x00000513, --  871 addi a0, x0, 0
  0x00000073, --  872 ecall
  0x00853383, --  873 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --  874 srai x28, x7, 63
  0x0075b023, --  875 sd   x7, 0(a1)
  0x01c5b423, --  876 sd   x28, 8(a1)
  0x1f853383, --  877 ld   x7, 504(x10)   -- row 1
  0x43f3de13, --  878 srai x28, x7, 63
  0x0075b823, --  879 sd   x7, 16(a1)
  0x01c5bc23, --  880 sd   x28, 24(a1)
  0x3e853383, --  881 ld   x7, 1000(x10)   -- row 2
  0x43f3de13, --  882 srai x28, x7, 63
  0x0275b023, --  883 sd   x7, 32(a1)
  0x03c5b423, --  884 sd   x28, 40(a1)
  0x5d050513, --  885 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  886 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --  887 srai x28, x7, 63
  0x0275b823, --  888 sd   x7, 48(a1)
  0x03c5bc23, --  889 sd   x28, 56(a1)
  0x1f853383, --  890 ld   x7, 504(x10)   -- row 4
  0x43f3de13, --  891 srai x28, x7, 63
  0x0475b023, --  892 sd   x7, 64(a1)
  0x05c5b423, --  893 sd   x28, 72(a1)
  0x3e853383, --  894 ld   x7, 1000(x10)   -- row 5
  0x43f3de13, --  895 srai x28, x7, 63
  0x0475b823, --  896 sd   x7, 80(a1)
  0x05c5bc23, --  897 sd   x28, 88(a1)
  0x5d050513, --  898 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  899 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --  900 srai x28, x7, 63
  0x0675b023, --  901 sd   x7, 96(a1)
  0x07c5b423, --  902 sd   x28, 104(a1)
  0x1f853383, --  903 ld   x7, 504(x10)   -- row 7
  0x43f3de13, --  904 srai x28, x7, 63
  0x0675b823, --  905 sd   x7, 112(a1)
  0x07c5bc23, --  906 sd   x28, 120(a1)
  0x3e853383, --  907 ld   x7, 1000(x10)   -- row 8
  0x43f3de13, --  908 srai x28, x7, 63
  0x0875b023, --  909 sd   x7, 128(a1)
  0x09c5b423, --  910 sd   x28, 136(a1)
  0x5d050513, --  911 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  912 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --  913 srai x28, x7, 63
  0x0875b823, --  914 sd   x7, 144(a1)
  0x09c5bc23, --  915 sd   x28, 152(a1)
  0x1f853383, --  916 ld   x7, 504(x10)   -- row 10
  0x43f3de13, --  917 srai x28, x7, 63
  0x0a75b023, --  918 sd   x7, 160(a1)
  0x0bc5b423, --  919 sd   x28, 168(a1)
  0x3e853383, --  920 ld   x7, 1000(x10)   -- row 11
  0x43f3de13, --  921 srai x28, x7, 63
  0x0a75b823, --  922 sd   x7, 176(a1)
  0x0bc5bc23, --  923 sd   x28, 184(a1)
  0x5d050513, --  924 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  925 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  926 srai x28, x7, 63
  0x0c75b023, --  927 sd   x7, 192(a1)
  0x0dc5b423, --  928 sd   x28, 200(a1)
  0x1f853383, --  929 ld   x7, 504(x10)   -- row 13
  0x43f3de13, --  930 srai x28, x7, 63
  0x0c75b823, --  931 sd   x7, 208(a1)
  0x0dc5bc23, --  932 sd   x28, 216(a1)
  0x3e853383, --  933 ld   x7, 1000(x10)   -- row 14
  0x43f3de13, --  934 srai x28, x7, 63
  0x0e75b023, --  935 sd   x7, 224(a1)
  0x0fc5b423, --  936 sd   x28, 232(a1)
  0x5d050513, --  937 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  938 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --  939 srai x28, x7, 63
  0x0e75b823, --  940 sd   x7, 240(a1)
  0x0fc5bc23, --  941 sd   x28, 248(a1)
  0x1f853383, --  942 ld   x7, 504(x10)   -- row 16
  0x43f3de13, --  943 srai x28, x7, 63
  0x1075b023, --  944 sd   x7, 256(a1)
  0x11c5b423, --  945 sd   x28, 264(a1)
  0x3e853383, --  946 ld   x7, 1000(x10)   -- row 17
  0x43f3de13, --  947 srai x28, x7, 63
  0x1075b823, --  948 sd   x7, 272(a1)
  0x11c5bc23, --  949 sd   x28, 280(a1)
  0x5d050513, --  950 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  951 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --  952 srai x28, x7, 63
  0x1275b023, --  953 sd   x7, 288(a1)
  0x13c5b423, --  954 sd   x28, 296(a1)
  0x1f853383, --  955 ld   x7, 504(x10)   -- row 19
  0x43f3de13, --  956 srai x28, x7, 63
  0x1275b823, --  957 sd   x7, 304(a1)
  0x13c5bc23, --  958 sd   x28, 312(a1)
  0x3e853383, --  959 ld   x7, 1000(x10)   -- row 20
  0x43f3de13, --  960 srai x28, x7, 63
  0x1475b023, --  961 sd   x7, 320(a1)
  0x15c5b423, --  962 sd   x28, 328(a1)
  0x5d050513, --  963 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  964 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  965 srai x28, x7, 63
  0x1475b823, --  966 sd   x7, 336(a1)
  0x15c5bc23, --  967 sd   x28, 344(a1)
  0x1f853383, --  968 ld   x7, 504(x10)   -- row 22
  0x43f3de13, --  969 srai x28, x7, 63
  0x1675b023, --  970 sd   x7, 352(a1)
  0x17c5b423, --  971 sd   x28, 360(a1)
  0x3e853383, --  972 ld   x7, 1000(x10)   -- row 23
  0x43f3de13, --  973 srai x28, x7, 63
  0x1675b823, --  974 sd   x7, 368(a1)
  0x17c5bc23, --  975 sd   x28, 376(a1)
  0x5d050513, --  976 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  977 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  978 srai x28, x7, 63
  0x1875b023, --  979 sd   x7, 384(a1)
  0x19c5b423, --  980 sd   x28, 392(a1)
  0x1f853383, --  981 ld   x7, 504(x10)   -- row 25
  0x43f3de13, --  982 srai x28, x7, 63
  0x1875b823, --  983 sd   x7, 400(a1)
  0x19c5bc23, --  984 sd   x28, 408(a1)
  0x3e853383, --  985 ld   x7, 1000(x10)   -- row 26
  0x43f3de13, --  986 srai x28, x7, 63
  0x1a75b023, --  987 sd   x7, 416(a1)
  0x1bc5b423, --  988 sd   x28, 424(a1)
  0x5d050513, --  989 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  990 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  991 srai x28, x7, 63
  0x1a75b823, --  992 sd   x7, 432(a1)
  0x1bc5bc23, --  993 sd   x28, 440(a1)
  0x1f853383, --  994 ld   x7, 504(x10)   -- row 28
  0x43f3de13, --  995 srai x28, x7, 63
  0x1c75b023, --  996 sd   x7, 448(a1)
  0x1dc5b423, --  997 sd   x28, 456(a1)
  0x3e853383, --  998 ld   x7, 1000(x10)   -- row 29
  0x43f3de13, --  999 srai x28, x7, 63
  0x1c75b823, -- 1000 sd   x7, 464(a1)
  0x1dc5bc23, -- 1001 sd   x28, 472(a1)
  0x5d050513, -- 1002 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1003 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 1004 srai x28, x7, 63
  0x1e75b023, -- 1005 sd   x7, 480(a1)
  0x1fc5b423, -- 1006 sd   x28, 488(a1)
  0x1f853383, -- 1007 ld   x7, 504(x10)   -- row 31
  0x43f3de13, -- 1008 srai x28, x7, 63
  0x1e75b823, -- 1009 sd   x7, 496(a1)
  0x1fc5bc23, -- 1010 sd   x28, 504(a1)
  0x3e853383, -- 1011 ld   x7, 1000(x10)   -- row 32
  0x43f3de13, -- 1012 srai x28, x7, 63
  0x2075b023, -- 1013 sd   x7, 512(a1)
  0x21c5b423, -- 1014 sd   x28, 520(a1)
  0x5d050513, -- 1015 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1016 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 1017 srai x28, x7, 63
  0x2075b823, -- 1018 sd   x7, 528(a1)
  0x21c5bc23, -- 1019 sd   x28, 536(a1)
  0x1f853383, -- 1020 ld   x7, 504(x10)   -- row 34
  0x43f3de13, -- 1021 srai x28, x7, 63
  0x2275b023, -- 1022 sd   x7, 544(a1)
  0x23c5b423, -- 1023 sd   x28, 552(a1)
  0x3e853383, -- 1024 ld   x7, 1000(x10)   -- row 35
  0x43f3de13, -- 1025 srai x28, x7, 63
  0x2275b823, -- 1026 sd   x7, 560(a1)
  0x23c5bc23, -- 1027 sd   x28, 568(a1)
  0x5d050513, -- 1028 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1029 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1030 srai x28, x7, 63
  0x2475b023, -- 1031 sd   x7, 576(a1)
  0x25c5b423, -- 1032 sd   x28, 584(a1)
  0x1f853383, -- 1033 ld   x7, 504(x10)   -- row 37
  0x43f3de13, -- 1034 srai x28, x7, 63
  0x2475b823, -- 1035 sd   x7, 592(a1)
  0x25c5bc23, -- 1036 sd   x28, 600(a1)
  0x3e853383, -- 1037 ld   x7, 1000(x10)   -- row 38
  0x43f3de13, -- 1038 srai x28, x7, 63
  0x2675b023, -- 1039 sd   x7, 608(a1)
  0x27c5b423, -- 1040 sd   x28, 616(a1)
  0x5d050513, -- 1041 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1042 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 1043 srai x28, x7, 63
  0x2675b823, -- 1044 sd   x7, 624(a1)
  0x27c5bc23, -- 1045 sd   x28, 632(a1)
  0x1f853383, -- 1046 ld   x7, 504(x10)   -- row 40
  0x43f3de13, -- 1047 srai x28, x7, 63
  0x2875b023, -- 1048 sd   x7, 640(a1)
  0x29c5b423, -- 1049 sd   x28, 648(a1)
  0x3e853383, -- 1050 ld   x7, 1000(x10)   -- row 41
  0x43f3de13, -- 1051 srai x28, x7, 63
  0x2875b823, -- 1052 sd   x7, 656(a1)
  0x29c5bc23, -- 1053 sd   x28, 664(a1)
  0x5d050513, -- 1054 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1055 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 1056 srai x28, x7, 63
  0x2a75b023, -- 1057 sd   x7, 672(a1)
  0x2bc5b423, -- 1058 sd   x28, 680(a1)
  0x1f853383, -- 1059 ld   x7, 504(x10)   -- row 43
  0x43f3de13, -- 1060 srai x28, x7, 63
  0x2a75b823, -- 1061 sd   x7, 688(a1)
  0x2bc5bc23, -- 1062 sd   x28, 696(a1)
  0x3e853383, -- 1063 ld   x7, 1000(x10)   -- row 44
  0x43f3de13, -- 1064 srai x28, x7, 63
  0x2c75b023, -- 1065 sd   x7, 704(a1)
  0x2dc5b423, -- 1066 sd   x28, 712(a1)
  0x5d050513, -- 1067 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1068 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 1069 srai x28, x7, 63
  0x2c75b823, -- 1070 sd   x7, 720(a1)
  0x2dc5bc23, -- 1071 sd   x28, 728(a1)
  0x1f853383, -- 1072 ld   x7, 504(x10)   -- row 46
  0x43f3de13, -- 1073 srai x28, x7, 63
  0x2e75b023, -- 1074 sd   x7, 736(a1)
  0x2fc5b423, -- 1075 sd   x28, 744(a1)
  0x3e853383, -- 1076 ld   x7, 1000(x10)   -- row 47
  0x43f3de13, -- 1077 srai x28, x7, 63
  0x2e75b823, -- 1078 sd   x7, 752(a1)
  0x2fc5bc23, -- 1079 sd   x28, 760(a1)
  0x5d050513, -- 1080 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1081 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 1082 srai x28, x7, 63
  0x3075b023, -- 1083 sd   x7, 768(a1)
  0x31c5b423, -- 1084 sd   x28, 776(a1)
  0x1f853383, -- 1085 ld   x7, 504(x10)   -- row 49
  0x43f3de13, -- 1086 srai x28, x7, 63
  0x3075b823, -- 1087 sd   x7, 784(a1)
  0x31c5bc23, -- 1088 sd   x28, 792(a1)
  0x3e853383, -- 1089 ld   x7, 1000(x10)   -- row 50
  0x43f3de13, -- 1090 srai x28, x7, 63
  0x3275b023, -- 1091 sd   x7, 800(a1)
  0x33c5b423, -- 1092 sd   x28, 808(a1)
  0x5d050513, -- 1093 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1094 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 1095 srai x28, x7, 63
  0x3275b823, -- 1096 sd   x7, 816(a1)
  0x33c5bc23, -- 1097 sd   x28, 824(a1)
  0x1f853383, -- 1098 ld   x7, 504(x10)   -- row 52
  0x43f3de13, -- 1099 srai x28, x7, 63
  0x3475b023, -- 1100 sd   x7, 832(a1)
  0x35c5b423, -- 1101 sd   x28, 840(a1)
  0x3e853383, -- 1102 ld   x7, 1000(x10)   -- row 53
  0x43f3de13, -- 1103 srai x28, x7, 63
  0x3475b823, -- 1104 sd   x7, 848(a1)
  0x35c5bc23, -- 1105 sd   x28, 856(a1)
  0x5d050513, -- 1106 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1107 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 1108 srai x28, x7, 63
  0x3675b023, -- 1109 sd   x7, 864(a1)
  0x37c5b423, -- 1110 sd   x28, 872(a1)
  0x1f853383, -- 1111 ld   x7, 504(x10)   -- row 55
  0x43f3de13, -- 1112 srai x28, x7, 63
  0x3675b823, -- 1113 sd   x7, 880(a1)
  0x37c5bc23, -- 1114 sd   x28, 888(a1)
  0x3e853383, -- 1115 ld   x7, 1000(x10)   -- row 56
  0x43f3de13, -- 1116 srai x28, x7, 63
  0x3875b023, -- 1117 sd   x7, 896(a1)
  0x39c5b423, -- 1118 sd   x28, 904(a1)
  0x5d050513, -- 1119 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1120 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 1121 srai x28, x7, 63
  0x3875b823, -- 1122 sd   x7, 912(a1)
  0x39c5bc23, -- 1123 sd   x28, 920(a1)
  0x1f853383, -- 1124 ld   x7, 504(x10)   -- row 58
  0x43f3de13, -- 1125 srai x28, x7, 63
  0x3a75b023, -- 1126 sd   x7, 928(a1)
  0x3bc5b423, -- 1127 sd   x28, 936(a1)
  0x3e853383, -- 1128 ld   x7, 1000(x10)   -- row 59
  0x43f3de13, -- 1129 srai x28, x7, 63
  0x3a75b823, -- 1130 sd   x7, 944(a1)
  0x3bc5bc23, -- 1131 sd   x28, 952(a1)
  0x5d050513, -- 1132 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1133 ld   x7, 8(x10)   -- row 60
  0x43f3de13, -- 1134 srai x28, x7, 63
  0x3c75b023, -- 1135 sd   x7, 960(a1)
  0x3dc5b423, -- 1136 sd   x28, 968(a1)
  0x1f853383, -- 1137 ld   x7, 504(x10)   -- row 61
  0x43f3de13, -- 1138 srai x28, x7, 63
  0x3c75b823, -- 1139 sd   x7, 976(a1)
  0x3dc5bc23, -- 1140 sd   x28, 984(a1)
  0x00000513, -- 1141 addi a0, x0, 0
  0x00000073, -- 1142 ecall
  0x00853383, -- 1143 ld   x7, 8(x10)   -- row 0
  0x43f3de13, -- 1144 srai x28, x7, 63
  0x0075b023, -- 1145 sd   x7, 0(a1)
  0x01c5b423, -- 1146 sd   x28, 8(a1)
  0x1f053383, -- 1147 ld   x7, 496(x10)   -- row 1
  0x43f3de13, -- 1148 srai x28, x7, 63
  0x0075b823, -- 1149 sd   x7, 16(a1)
  0x01c5bc23, -- 1150 sd   x28, 24(a1)
  0x3d853383, -- 1151 ld   x7, 984(x10)   -- row 2
  0x43f3de13, -- 1152 srai x28, x7, 63
  0x0275b023, -- 1153 sd   x7, 32(a1)
  0x03c5b423, -- 1154 sd   x28, 40(a1)
  0x5b850513, -- 1155 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1156 ld   x7, 8(x10)   -- row 3
  0x43f3de13, -- 1157 srai x28, x7, 63
  0x0275b823, -- 1158 sd   x7, 48(a1)
  0x03c5bc23, -- 1159 sd   x28, 56(a1)
  0x1f053383, -- 1160 ld   x7, 496(x10)   -- row 4
  0x43f3de13, -- 1161 srai x28, x7, 63
  0x0475b023, -- 1162 sd   x7, 64(a1)
  0x05c5b423, -- 1163 sd   x28, 72(a1)
  0x3d853383, -- 1164 ld   x7, 984(x10)   -- row 5
  0x43f3de13, -- 1165 srai x28, x7, 63
  0x0475b823, -- 1166 sd   x7, 80(a1)
  0x05c5bc23, -- 1167 sd   x28, 88(a1)
  0x5b850513, -- 1168 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1169 ld   x7, 8(x10)   -- row 6
  0x43f3de13, -- 1170 srai x28, x7, 63
  0x0675b023, -- 1171 sd   x7, 96(a1)
  0x07c5b423, -- 1172 sd   x28, 104(a1)
  0x1f053383, -- 1173 ld   x7, 496(x10)   -- row 7
  0x43f3de13, -- 1174 srai x28, x7, 63
  0x0675b823, -- 1175 sd   x7, 112(a1)
  0x07c5bc23, -- 1176 sd   x28, 120(a1)
  0x3d853383, -- 1177 ld   x7, 984(x10)   -- row 8
  0x43f3de13, -- 1178 srai x28, x7, 63
  0x0875b023, -- 1179 sd   x7, 128(a1)
  0x09c5b423, -- 1180 sd   x28, 136(a1)
  0x5b850513, -- 1181 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1182 ld   x7, 8(x10)   -- row 9
  0x43f3de13, -- 1183 srai x28, x7, 63
  0x0875b823, -- 1184 sd   x7, 144(a1)
  0x09c5bc23, -- 1185 sd   x28, 152(a1)
  0x1f053383, -- 1186 ld   x7, 496(x10)   -- row 10
  0x43f3de13, -- 1187 srai x28, x7, 63
  0x0a75b023, -- 1188 sd   x7, 160(a1)
  0x0bc5b423, -- 1189 sd   x28, 168(a1)
  0x3d853383, -- 1190 ld   x7, 984(x10)   -- row 11
  0x43f3de13, -- 1191 srai x28, x7, 63
  0x0a75b823, -- 1192 sd   x7, 176(a1)
  0x0bc5bc23, -- 1193 sd   x28, 184(a1)
  0x5b850513, -- 1194 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1195 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1196 srai x28, x7, 63
  0x0c75b023, -- 1197 sd   x7, 192(a1)
  0x0dc5b423, -- 1198 sd   x28, 200(a1)
  0x1f053383, -- 1199 ld   x7, 496(x10)   -- row 13
  0x43f3de13, -- 1200 srai x28, x7, 63
  0x0c75b823, -- 1201 sd   x7, 208(a1)
  0x0dc5bc23, -- 1202 sd   x28, 216(a1)
  0x3d853383, -- 1203 ld   x7, 984(x10)   -- row 14
  0x43f3de13, -- 1204 srai x28, x7, 63
  0x0e75b023, -- 1205 sd   x7, 224(a1)
  0x0fc5b423, -- 1206 sd   x28, 232(a1)
  0x5b850513, -- 1207 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1208 ld   x7, 8(x10)   -- row 15
  0x43f3de13, -- 1209 srai x28, x7, 63
  0x0e75b823, -- 1210 sd   x7, 240(a1)
  0x0fc5bc23, -- 1211 sd   x28, 248(a1)
  0x1f053383, -- 1212 ld   x7, 496(x10)   -- row 16
  0x43f3de13, -- 1213 srai x28, x7, 63
  0x1075b023, -- 1214 sd   x7, 256(a1)
  0x11c5b423, -- 1215 sd   x28, 264(a1)
  0x3d853383, -- 1216 ld   x7, 984(x10)   -- row 17
  0x43f3de13, -- 1217 srai x28, x7, 63
  0x1075b823, -- 1218 sd   x7, 272(a1)
  0x11c5bc23, -- 1219 sd   x28, 280(a1)
  0x5b850513, -- 1220 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1221 ld   x7, 8(x10)   -- row 18
  0x43f3de13, -- 1222 srai x28, x7, 63
  0x1275b023, -- 1223 sd   x7, 288(a1)
  0x13c5b423, -- 1224 sd   x28, 296(a1)
  0x1f053383, -- 1225 ld   x7, 496(x10)   -- row 19
  0x43f3de13, -- 1226 srai x28, x7, 63
  0x1275b823, -- 1227 sd   x7, 304(a1)
  0x13c5bc23, -- 1228 sd   x28, 312(a1)
  0x3d853383, -- 1229 ld   x7, 984(x10)   -- row 20
  0x43f3de13, -- 1230 srai x28, x7, 63
  0x1475b023, -- 1231 sd   x7, 320(a1)
  0x15c5b423, -- 1232 sd   x28, 328(a1)
  0x5b850513, -- 1233 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1234 ld   x7, 8(x10)   -- row 21
  0x43f3de13, -- 1235 srai x28, x7, 63
  0x1475b823, -- 1236 sd   x7, 336(a1)
  0x15c5bc23, -- 1237 sd   x28, 344(a1)
  0x1f053383, -- 1238 ld   x7, 496(x10)   -- row 22
  0x43f3de13, -- 1239 srai x28, x7, 63
  0x1675b023, -- 1240 sd   x7, 352(a1)
  0x17c5b423, -- 1241 sd   x28, 360(a1)
  0x3d853383, -- 1242 ld   x7, 984(x10)   -- row 23
  0x43f3de13, -- 1243 srai x28, x7, 63
  0x1675b823, -- 1244 sd   x7, 368(a1)
  0x17c5bc23, -- 1245 sd   x28, 376(a1)
  0x5b850513, -- 1246 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1247 ld   x7, 8(x10)   -- row 24
  0x43f3de13, -- 1248 srai x28, x7, 63
  0x1875b023, -- 1249 sd   x7, 384(a1)
  0x19c5b423, -- 1250 sd   x28, 392(a1)
  0x1f053383, -- 1251 ld   x7, 496(x10)   -- row 25
  0x43f3de13, -- 1252 srai x28, x7, 63
  0x1875b823, -- 1253 sd   x7, 400(a1)
  0x19c5bc23, -- 1254 sd   x28, 408(a1)
  0x3d853383, -- 1255 ld   x7, 984(x10)   -- row 26
  0x43f3de13, -- 1256 srai x28, x7, 63
  0x1a75b023, -- 1257 sd   x7, 416(a1)
  0x1bc5b423, -- 1258 sd   x28, 424(a1)
  0x5b850513, -- 1259 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1260 ld   x7, 8(x10)   -- row 27
  0x43f3de13, -- 1261 srai x28, x7, 63
  0x1a75b823, -- 1262 sd   x7, 432(a1)
  0x1bc5bc23, -- 1263 sd   x28, 440(a1)
  0x1f053383, -- 1264 ld   x7, 496(x10)   -- row 28
  0x43f3de13, -- 1265 srai x28, x7, 63
  0x1c75b023, -- 1266 sd   x7, 448(a1)
  0x1dc5b423, -- 1267 sd   x28, 456(a1)
  0x3d853383, -- 1268 ld   x7, 984(x10)   -- row 29
  0x43f3de13, -- 1269 srai x28, x7, 63
  0x1c75b823, -- 1270 sd   x7, 464(a1)
  0x1dc5bc23, -- 1271 sd   x28, 472(a1)
  0x5b850513, -- 1272 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1273 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 1274 srai x28, x7, 63
  0x1e75b023, -- 1275 sd   x7, 480(a1)
  0x1fc5b423, -- 1276 sd   x28, 488(a1)
  0x1f053383, -- 1277 ld   x7, 496(x10)   -- row 31
  0x43f3de13, -- 1278 srai x28, x7, 63
  0x1e75b823, -- 1279 sd   x7, 496(a1)
  0x1fc5bc23, -- 1280 sd   x28, 504(a1)
  0x3d853383, -- 1281 ld   x7, 984(x10)   -- row 32
  0x43f3de13, -- 1282 srai x28, x7, 63
  0x2075b023, -- 1283 sd   x7, 512(a1)
  0x21c5b423, -- 1284 sd   x28, 520(a1)
  0x5b850513, -- 1285 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1286 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 1287 srai x28, x7, 63
  0x2075b823, -- 1288 sd   x7, 528(a1)
  0x21c5bc23, -- 1289 sd   x28, 536(a1)
  0x1f053383, -- 1290 ld   x7, 496(x10)   -- row 34
  0x43f3de13, -- 1291 srai x28, x7, 63
  0x2275b023, -- 1292 sd   x7, 544(a1)
  0x23c5b423, -- 1293 sd   x28, 552(a1)
  0x3d853383, -- 1294 ld   x7, 984(x10)   -- row 35
  0x43f3de13, -- 1295 srai x28, x7, 63
  0x2275b823, -- 1296 sd   x7, 560(a1)
  0x23c5bc23, -- 1297 sd   x28, 568(a1)
  0x5b850513, -- 1298 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1299 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1300 srai x28, x7, 63
  0x2475b023, -- 1301 sd   x7, 576(a1)
  0x25c5b423, -- 1302 sd   x28, 584(a1)
  0x1f053383, -- 1303 ld   x7, 496(x10)   -- row 37
  0x43f3de13, -- 1304 srai x28, x7, 63
  0x2475b823, -- 1305 sd   x7, 592(a1)
  0x25c5bc23, -- 1306 sd   x28, 600(a1)
  0x3d853383, -- 1307 ld   x7, 984(x10)   -- row 38
  0x43f3de13, -- 1308 srai x28, x7, 63
  0x2675b023, -- 1309 sd   x7, 608(a1)
  0x27c5b423, -- 1310 sd   x28, 616(a1)
  0x5b850513, -- 1311 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1312 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 1313 srai x28, x7, 63
  0x2675b823, -- 1314 sd   x7, 624(a1)
  0x27c5bc23, -- 1315 sd   x28, 632(a1)
  0x1f053383, -- 1316 ld   x7, 496(x10)   -- row 40
  0x43f3de13, -- 1317 srai x28, x7, 63
  0x2875b023, -- 1318 sd   x7, 640(a1)
  0x29c5b423, -- 1319 sd   x28, 648(a1)
  0x3d853383, -- 1320 ld   x7, 984(x10)   -- row 41
  0x43f3de13, -- 1321 srai x28, x7, 63
  0x2875b823, -- 1322 sd   x7, 656(a1)
  0x29c5bc23, -- 1323 sd   x28, 664(a1)
  0x5b850513, -- 1324 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1325 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 1326 srai x28, x7, 63
  0x2a75b023, -- 1327 sd   x7, 672(a1)
  0x2bc5b423, -- 1328 sd   x28, 680(a1)
  0x1f053383, -- 1329 ld   x7, 496(x10)   -- row 43
  0x43f3de13, -- 1330 srai x28, x7, 63
  0x2a75b823, -- 1331 sd   x7, 688(a1)
  0x2bc5bc23, -- 1332 sd   x28, 696(a1)
  0x3d853383, -- 1333 ld   x7, 984(x10)   -- row 44
  0x43f3de13, -- 1334 srai x28, x7, 63
  0x2c75b023, -- 1335 sd   x7, 704(a1)
  0x2dc5b423, -- 1336 sd   x28, 712(a1)
  0x5b850513, -- 1337 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1338 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 1339 srai x28, x7, 63
  0x2c75b823, -- 1340 sd   x7, 720(a1)
  0x2dc5bc23, -- 1341 sd   x28, 728(a1)
  0x1f053383, -- 1342 ld   x7, 496(x10)   -- row 46
  0x43f3de13, -- 1343 srai x28, x7, 63
  0x2e75b023, -- 1344 sd   x7, 736(a1)
  0x2fc5b423, -- 1345 sd   x28, 744(a1)
  0x3d853383, -- 1346 ld   x7, 984(x10)   -- row 47
  0x43f3de13, -- 1347 srai x28, x7, 63
  0x2e75b823, -- 1348 sd   x7, 752(a1)
  0x2fc5bc23, -- 1349 sd   x28, 760(a1)
  0x5b850513, -- 1350 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1351 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 1352 srai x28, x7, 63
  0x3075b023, -- 1353 sd   x7, 768(a1)
  0x31c5b423, -- 1354 sd   x28, 776(a1)
  0x1f053383, -- 1355 ld   x7, 496(x10)   -- row 49
  0x43f3de13, -- 1356 srai x28, x7, 63
  0x3075b823, -- 1357 sd   x7, 784(a1)
  0x31c5bc23, -- 1358 sd   x28, 792(a1)
  0x3d853383, -- 1359 ld   x7, 984(x10)   -- row 50
  0x43f3de13, -- 1360 srai x28, x7, 63
  0x3275b023, -- 1361 sd   x7, 800(a1)
  0x33c5b423, -- 1362 sd   x28, 808(a1)
  0x5b850513, -- 1363 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1364 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 1365 srai x28, x7, 63
  0x3275b823, -- 1366 sd   x7, 816(a1)
  0x33c5bc23, -- 1367 sd   x28, 824(a1)
  0x1f053383, -- 1368 ld   x7, 496(x10)   -- row 52
  0x43f3de13, -- 1369 srai x28, x7, 63
  0x3475b023, -- 1370 sd   x7, 832(a1)
  0x35c5b423, -- 1371 sd   x28, 840(a1)
  0x3d853383, -- 1372 ld   x7, 984(x10)   -- row 53
  0x43f3de13, -- 1373 srai x28, x7, 63
  0x3475b823, -- 1374 sd   x7, 848(a1)
  0x35c5bc23, -- 1375 sd   x28, 856(a1)
  0x5b850513, -- 1376 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1377 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 1378 srai x28, x7, 63
  0x3675b023, -- 1379 sd   x7, 864(a1)
  0x37c5b423, -- 1380 sd   x28, 872(a1)
  0x1f053383, -- 1381 ld   x7, 496(x10)   -- row 55
  0x43f3de13, -- 1382 srai x28, x7, 63
  0x3675b823, -- 1383 sd   x7, 880(a1)
  0x37c5bc23, -- 1384 sd   x28, 888(a1)
  0x3d853383, -- 1385 ld   x7, 984(x10)   -- row 56
  0x43f3de13, -- 1386 srai x28, x7, 63
  0x3875b023, -- 1387 sd   x7, 896(a1)
  0x39c5b423, -- 1388 sd   x28, 904(a1)
  0x5b850513, -- 1389 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1390 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 1391 srai x28, x7, 63
  0x3875b823, -- 1392 sd   x7, 912(a1)
  0x39c5bc23, -- 1393 sd   x28, 920(a1)
  0x1f053383, -- 1394 ld   x7, 496(x10)   -- row 58
  0x43f3de13, -- 1395 srai x28, x7, 63
  0x3a75b023, -- 1396 sd   x7, 928(a1)
  0x3bc5b423, -- 1397 sd   x28, 936(a1)
  0x3d853383, -- 1398 ld   x7, 984(x10)   -- row 59
  0x43f3de13, -- 1399 srai x28, x7, 63
  0x3a75b823, -- 1400 sd   x7, 944(a1)
  0x3bc5bc23, -- 1401 sd   x28, 952(a1)
  0x5b850513, -- 1402 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1403 ld   x7, 8(x10)   -- row 60
  0x43f3de13, -- 1404 srai x28, x7, 63
  0x3c75b023, -- 1405 sd   x7, 960(a1)
  0x3dc5b423, -- 1406 sd   x28, 968(a1)
  0x00000513, -- 1407 addi a0, x0, 0
  0x00000073, -- 1408 ecall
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

/-- Inside a peeled body the row stride is a compile-time constant, so three consecutive rows are
reached by immediate offsets `8`, `8 + 8n` and `8 + 16n` from one input pointer. -/
private theorem group_load {n walked j : Nat} {s : State} (dims : n ≤ 64) (hj : j < 3)
    (h : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * walked))) :
    s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * n * j)) =
      word (source n (walked + j)) := by
  have hnj : n * j ≤ 64 * 2 := Nat.mul_le_mul dims (by omega)
  have hassoc : 8 * n * j = 8 * (n * j) := by ring
  have hsplit : n * (walked + j) = n * walked + n * j := by ring
  rw [h, signExtend12_small (show 8 + 8 * n * j < 2048 by omega), ← BitVec.ofNat_add]
  apply congrArg word
  unfold source
  omega

/-- The three-row window closes with one `addi a0, a0, 24n`. -/
private theorem group_bump {n walked j : Nat} {done : Nat → Prop} {input : Fin n → Word}
    {s : State} {regions : MemoryRegions} (dims : n ≤ 64)
    (c : (image.code[j]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * n)))))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n walked done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ Rows n (walked + 3) done input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * n)))
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have advance : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * n)))) hj pc c) rfl rfl
  have memSame (a : Word) : next.getMem a = s.getMem a := rfl
  refine ⟨next, advance, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (24 * n)) = _
    have hsplit : n * (walked + 3) = n * walked + 3 * n := by ring
    rw [row.src, signExtend12_small (show 24 * n < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    omega
  · change s.getReg .x11 = _; exact row.dst
  · intro i; rw [memSame]; exact row.inputs i
  · intro i hd; rw [memSame]; exact row.lows i hd
  · intro i hd; rw [memSame]; exact row.highs i hd

/-- Unsigned comparison of two encoded byte counts is the comparison of the counts. -/
private theorem ult_word {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ult (word a) (word b) = true) ↔ a < b := by
  simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]

/-! ### The generic chain

The generic path repeats one five-instruction block, so a single induction over the block index
covers its first fifty-nine rows (from code offset five).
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

/-! ### The peeled three-row window

Every peeled body repeats one thirteen-word block: three four-word rows reached by the immediate
offsets `8`, `8 + 8n`, `8 + 16n`, then a single pointer bump. One induction over the block index
serves all four bodies. -/

private theorem kchain {n c0 len : Nat} {input : Fin n → Word}
    {start : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64)
    (hrow : 3 * len ≤ 64) (hcode : c0 + 13 * len < 2 ^ 40)
    (fld : ∀ i j, i < len → j < 3 → (image.code[c0 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * n * j)))))
    (fsr : ∀ i j, i < len → j < 3 →
      (image.code[c0 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i j, i < len → j < 3 →
      (image.code[c0 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))))
    (fhi : ∀ i j, i < len → j < 3 →
      (image.code[c0 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))))
    (fbp : ∀ i, i < len → (image.code[c0 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * n)))))
    (pc : start.pc = word (4096 + 4 * c0))
    (initial : Rows n 0 (fun _ => False) input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (13 * t) (13 * t) ∧
      Rows n (3 * t) (fun m => m < 3 * t) input finish ∧
      finish.pc = word (4096 + 4 * (c0 + 13 * t)) := by
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, initial.weaken ?_, ?_⟩
    · intro m hm; exact absurd hm (by omega)
    · rw [pc]; apply congrArg word; omega
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨hlow0, hhigh0⟩ := store_offsets row.dst (show 3 * t + 0 ≤ 63 by omega)
    obtain ⟨r0, run0, row0, pc0⟩ :=
      row_body acc dims (show 3 * t + 0 < 64 by omega) (fld t 0 (by omega) (by omega))
        (fsr t 0 (by omega) (by omega)) (flo t 0 (by omega) (by omega))
        (fhi t 0 (by omega) (by omega)) (by omega)
        (show middle.pc = word (4096 + 4 * (c0 + 13 * t + 4 * 0)) from by
          rw [pcMid]; apply congrArg word; omega)
        (group_load dims (by omega) row.src) hlow0 hhigh0 row
    obtain ⟨hlow1, hhigh1⟩ := store_offsets row0.dst (show 3 * t + 1 ≤ 63 by omega)
    obtain ⟨r1, run1, row1, pc1⟩ :=
      row_body acc dims (show 3 * t + 1 < 64 by omega) (fld t 1 (by omega) (by omega))
        (fsr t 1 (by omega) (by omega)) (flo t 1 (by omega) (by omega))
        (fhi t 1 (by omega) (by omega)) (by omega)
        (show r0.pc = word (4096 + 4 * (c0 + 13 * t + 4 * 1)) from by
          rw [pc0])
        (group_load dims (by omega) row0.src) hlow1 hhigh1 row0
    obtain ⟨hlow2, hhigh2⟩ := store_offsets row1.dst (show 3 * t + 2 ≤ 63 by omega)
    obtain ⟨r2, run2, row2, pc2⟩ :=
      row_body acc dims (show 3 * t + 2 < 64 by omega) (fld t 2 (by omega) (by omega))
        (fsr t 2 (by omega) (by omega)) (flo t 2 (by omega) (by omega))
        (fhi t 2 (by omega) (by omega)) (by omega)
        (show r1.pc = word (4096 + 4 * (c0 + 13 * t + 4 * 2)) from by
          rw [pc1])
        (group_load dims (by omega) row1.src) hlow2 hhigh2 row1
    obtain ⟨finish, bumpRun, bumpRow, bumpPc⟩ :=
      group_bump dims (fbp t (by omega)) (by omega)
        (show r2.pc = word (4096 + 4 * (c0 + 13 * t + 12)) from by
          rw [pc2])
        row2
    refine ⟨finish, ?_, ?_, ?_⟩
    · rw [show 13 * (t + 1) = 13 * t + (4 + (4 + (4 + 1))) from by omega]
      exact previous.thenDo (run0.thenDo (run1.thenDo (run2.thenDo bumpRun)))
    · rw [show 3 * (t + 1) = 3 * t + 3 from by omega]
      refine bumpRow.weaken ?_
      intro m hm
      by_cases h0 : m = 3 * t + 0
      · exact Or.inl (Or.inl (Or.inr h0))
      · by_cases h1 : m = 3 * t + 1
        · exact Or.inl (Or.inr h1)
        · by_cases h2 : m = 3 * t + 2
          · exact Or.inr h2
          · exact Or.inl (Or.inl (Or.inl (by omega)))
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
    (pc : s.pc = word 0x14c8) (row : RowsOne n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ RowsOne n (index + 1) input next ∧
      next.pc = if index + 1 < n then word 0x14c8 else word 0x14dc := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BLTU .x11 .x15 (-16))

  have at1 : s1.pc = word 0x14cc := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = word 0x14d0 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = word 0x14d4 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = word 0x14d8 := by change s3.pc + 4 = _; rw [at3]; rfl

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
      (fetch_of_code image s 306 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 307 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, lowAddr]; exact acc.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 308 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 309 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 310 (.base (.BLTU .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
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
        then word 0x14c8 else word 0x14dc := by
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
    (pc : start.pc = word 0x14c8) (initial : RowsOne n 0 input start) (t : Nat) (ht : t ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      RowsOne n t input finish ∧
      finish.pc = if t < n then word 0x14c8 else word 0x14dc := by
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

private theorem g_ld (i : Nat) (hi : i < 59) :
    (image.code[5 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem g_srai (i : Nat) (hi : i < 59) :
    (image.code[5 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem g_low (i : Nat) (hi : i < 59) :
    (image.code[5 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + i))))) := by
  interval_cases i <;> rfl

private theorem g_high (i : Nat) (hi : i < 59) :
    (image.code[5 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + i) + 8)))) := by
  interval_cases i <;> rfl

private theorem g_add (i : Nat) (hi : i < 59) :
    (image.code[5 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 64` body: 21 three-row windows from code offset 320, then 1 tail row(s). -/

private theorem k64_ld (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[320 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 64 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_srai (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[320 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_low (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[320 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_high (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[320 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_bump (i : Nat) (hi : i < 21) :
    (image.code[320 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 64)))) := by
  interval_cases i <;> rfl

/-! The `k = 63` body: 20 three-row windows from code offset 599, then 3 tail row(s). -/

private theorem k63_ld (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[599 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_srai (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[599 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_low (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[599 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_high (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[599 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_bump (i : Nat) (hi : i < 20) :
    (image.code[599 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 63)))) := by
  interval_cases i <;> rfl

/-! The `k = 62` body: 20 three-row windows from code offset 873, then 2 tail row(s). -/

private theorem k62_ld (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[873 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 62 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_srai (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[873 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_low (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[873 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_high (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[873 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_bump (i : Nat) (hi : i < 20) :
    (image.code[873 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 62)))) := by
  interval_cases i <;> rfl

/-! The `k = 61` body: 20 three-row windows from code offset 1143, then 1 tail row(s). -/

private theorem k61_ld (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1143 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 61 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_srai (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1143 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_low (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1143 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_high (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1143 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_bump (i : Nat) (hi : i < 20) :
    (image.code[1143 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 61)))) := by
  interval_cases i <;> rfl

/-! ### The common prologue

Two instructions set the row stride and the HALT selector, which is also the one-limb flag. -/

private theorem prologue {n L : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word 0x1000) (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word L)
    (hL : L = 1 ∨ L = 2) :
    ∃ mid, GuardedRuns regions image s mid 2 2 ∧ mid.pc = word (4096 + 4 * 2) ∧
      mid.getReg .x5 = word (L - 1) ∧ mid.getReg .x6 = word (8 * n) ∧
      mid.getReg .x10 = s.getReg .x10 ∧ mid.getReg .x11 = s.getReg .x11 ∧
      mid.getReg .x15 = s.getReg .x15 ∧ mid.getReg .x16 = s.getReg .x16 ∧
      mid.getReg .x12 = s.getReg .x12 ∧ (∀ a : Word, mid.getMem a = s.getMem a) := by
  let t0 := execInstrBr s (.SLLI .x6 .x12 3)
  let t1 := execInstrBr t0 (.ADDI .x5 .x14 4095)
  have at1 : t0.pc = word (4096 + 4 * 1) := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : t1.pc = word (4096 + 4 * 2) := by change t0.pc + 4 = _; rw [at1]; rfl
  have e0 : GuardedRuns regions image s t0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have e1 : GuardedRuns regions image t0 t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t0 1 (.base (.ADDI .x5 .x14 4095)) (by decide) at1 rfl) rfl rfl
  refine ⟨t1, e0.thenDo e1, at2, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun a => rfl⟩
  · change t0.getReg .x14 + signExtend12 4095 = _
    rw [show t0.getReg .x14 = s.getReg .x14 from rfl, slot]
    rcases hL with h | h <;> subst h <;> decide
  · change t0.getReg .x6 = _
    change s.getReg .x12 <<< 3 = _
    rw [count, stride_shift]

/-! ### The generic two-limb path -/

set_option maxHeartbeats 1000000 in
private theorem execute_g {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (dims : n ≤ 60)
    (enough : 306 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 306 := by
  have dims64 : n ≤ 64 := by omega
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 60)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1244)
  let start := execInstrBr t3 (.BEQ .x5 .x0 1208)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 60)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 60 := by
    change mid.getReg .x0 + signExtend12 60 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have hx12 : t2.getReg .x12 = word n := by
    change mid.getReg .x12 = _; exact midCount.trans count
  have notPeel : ¬((BitVec.ult (t2.getReg .x30) (t2.getReg .x12)) = true) := by
    rw [hx30, hx12, ult_word (by omega) (by omega)]
    omega
  have at4 : t3.pc = word (4096 + 4 * 4) := by
    dsimp only [t3, execInstrBr]
    rw [if_neg notPeel]
    change t2.pc + 4 = _
    rw [at3]; rfl
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1244)) (by decide) at3 rfl) rfl rfl
  have halt3 : t3.getReg .x5 = 1 := by
    rw [branch_regs]
    change mid.getReg .x5 = _
    rw [midHalt]; rfl
  have notOne : ¬((t3.getReg .x5 == t3.getReg .x0) = true) := by
    rw [show t3.getReg .x0 = (0 : Word) from rfl, halt3]
    decide
  have at5 : start.pc = word (4096 + 4 * 5) := by
    dsimp only [start, execInstrBr]
    rw [if_neg notOne]
    change t3.pc + 4 = _
    rw [at4]; rfl
  have e4 : GuardedRuns regions image t3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t3 4 (.base (.BEQ .x5 .x0 1208)) (by decide) at4 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = t3.getReg r := beq_regs ..
  have t3Regs (r : Reg) : t3.getReg r = t2.getReg r := branch_regs ..
  have startMem (a : Word) : start.getMem a = s.getMem a := by
    rw [beq_mem, branch_mem, show t2.getMem a = mid.getMem a from rfl, midMem]
  have atZero : Rows n 0 (fun _ => False) input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [startRegs]; exact halt3
    · rw [startRegs, t3Regs, show t2.getReg .x6 = mid.getReg .x6 from rfl, midStride]
    · rw [startRegs, t3Regs, show t2.getReg .x10 = mid.getReg .x10 from rfl, midSrc, src]
      apply congrArg word; omega
    · rw [startRegs, t3Regs, show t2.getReg .x11 = mid.getReg .x11 from rfl, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    chain acc dims64 (by omega) (by omega) g_ld g_srai g_low g_high g_add at5 atZero 59
      (le_refl _)
  have chainRow : Rows n 59 (fun m => m < 59) input afterChain := by
    refine chainRow0.weaken ?_
    intro m hm
    exact Or.inr ⟨by omega, by omega⟩
  have chainPc' : afterChain.pc = word (4096 + 4 * 300) := by rw [chainPc]
  obtain ⟨hlow, hhigh⟩ := store_offsets chainRow.dst (show (59 : Nat) ≤ 63 by omega)
  obtain ⟨afterLast, lastRun, lastRow, lastPc⟩ :=
    row_body acc dims64 (show (59 : Nat) < 64 by omega)
      (show (image.code[300]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) from rfl)
      (show (image.code[300 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[300 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 59)))) from rfl)
      (show (image.code[300 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 59 + 8)))) from rfl)
      (by omega) chainPc' (walked_load chainRow.src) hlow hhigh chainRow
  have lastPc' : afterLast.pc = word (4096 + 4 * 304) := by rw [lastPc]
  let z := execInstrBr afterLast (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 305) := by change afterLast.pc + 4 = _; rw [lastPc']; rfl
  have setStatus : GuardedRuns regions image afterLast z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image afterLast 304 (.base (.ADDI .x10 .x0 0)) (by decide) lastPc' rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo chainRun |>.thenDo lastRun
    |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change afterLast.getReg .x5 = _; exact lastRow.halt
  have halted := steps.halt_success
    (fetch_of_code image z 305 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 306)
  dsimp only
  rw [show fuel = (2 + 1 + 1 + 1 + 5 * 59 + 4 + 1) + (fuel - 306 + 1) by omega, halted]
  refine ⟨rfl, fun i => lastRow.lows i ?_, fun i => lastRow.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h59 : i.val = 59
    · exact Or.inr h59
    · exact Or.inl (by omega)
  · have := i.isLt
    by_cases h59 : i.val = 59
    · exact Or.inr h59
    · exact Or.inl (by omega)

/-! ### Leaving the generic path

The four peeled dimensions share the prologue and the peel test. -/

private theorem kentry {n : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word 0x1000) (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word 2)
    (h61 : 61 ≤ n) (h64 : n ≤ 64) :
    ∃ mid, GuardedRuns regions image s mid 4 4 ∧ mid.pc = word (4096 + 4 * 314) ∧
      mid.getReg .x5 = 1 ∧ mid.getReg .x6 = word (8 * n) ∧
      mid.getReg .x10 = s.getReg .x10 ∧ mid.getReg .x11 = s.getReg .x11 ∧
      mid.getReg .x12 = word n ∧ (∀ a : Word, mid.getMem a = s.getMem a) := by
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 60)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1244)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 60)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 60 := by
    change mid.getReg .x0 + signExtend12 60 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have hx12 : t2.getReg .x12 = word n := by
    change mid.getReg .x12 = _; exact midCount.trans count
  have isPeel : (BitVec.ult (t2.getReg .x30) (t2.getReg .x12)) = true := by
    rw [hx30, hx12, ult_word (by omega) (by omega)]
    omega
  have at4 : t3.pc = word (4096 + 4 * 314) := by
    dsimp only [t3, execInstrBr]
    rw [if_pos isPeel]
    change t2.pc + signExtend13 1244 = _
    rw [at3]; decide
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1244)) (by decide) at3 rfl) rfl rfl
  refine ⟨t3, by simpa using entry.thenDo (e2.thenDo e3), at4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [branch_regs]; change mid.getReg .x5 = _; rw [midHalt]; rfl
  · rw [branch_regs]; change mid.getReg .x6 = _; exact midStride
  · rw [branch_regs]; change mid.getReg .x10 = _; exact midSrc
  · rw [branch_regs]; change mid.getReg .x11 = _; exact midDst
  · rw [branch_regs]; exact hx12
  · intro a; rw [branch_mem, show t2.getMem a = mid.getMem a from rfl, midMem]

/-! ### The peeled `k = 64` body: 21 three-row windows then 1 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k64 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 64)
    (enough : 289 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 289 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  let d61a := execInstrBr mid (.ADDI .x30 .x0 61)
  have d61aPc : d61a.pc = word (4096 + 4 * 315) := by
    change mid.pc + 4 = _; rw [midPc]; rfl
  have d61aRun : GuardedRuns regions image mid d61a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 314 (.base (.ADDI .x30 .x0 61)) (by decide) midPc rfl) rfl rfl
  have d61aX30 : d61a.getReg .x30 = word 61 := by
    change mid.getReg .x0 + signExtend12 61 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have d61aX12 : d61a.getReg .x12 = word 64 := by
    change mid.getReg .x12 = _; exact midCount
  let d61b := execInstrBr d61a (.BEQ .x12 .x30 3312)
  have d61bCond : ¬((d61a.getReg .x12 == d61a.getReg .x30) = true) := by
    rw [d61aX12, d61aX30]; decide
  have d61bPc : d61b.pc = word (4096 + 4 * 316) := by
    dsimp only [d61b, execInstrBr]
    rw [if_neg d61bCond]
    change d61a.pc + 4 = _
    rw [d61aPc]; rfl
  have d61bRun : GuardedRuns regions image d61a d61b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61a 315 (.base (.BEQ .x12 .x30 3312)) (by decide) d61aPc rfl) rfl rfl
  have d61bRegs (r : Reg) : d61b.getReg r = d61a.getReg r := beq_regs ..
  have d61bMem (a : Word) : d61b.getMem a = mid.getMem a := by
    rw [beq_mem, show d61a.getMem a = mid.getMem a from rfl]
  have d61bX12 : d61b.getReg .x12 = word 64 := by
    rw [d61bRegs]; exact d61aX12
  let d62a := execInstrBr d61b (.ADDI .x30 .x0 62)
  have d62aPc : d62a.pc = word (4096 + 4 * 317) := by
    change d61b.pc + 4 = _; rw [d61bPc]; rfl
  have d62aRun : GuardedRuns regions image d61b d62a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61b 316 (.base (.ADDI .x30 .x0 62)) (by decide) d61bPc rfl) rfl rfl
  have d62aX30 : d62a.getReg .x30 = word 62 := by
    change d61b.getReg .x0 + signExtend12 62 = _
    rw [show d61b.getReg .x0 = (0 : Word) from rfl]; decide
  have d62aX12 : d62a.getReg .x12 = word 64 := by
    change d61b.getReg .x12 = _; exact d61bX12
  let d62b := execInstrBr d62a (.BEQ .x12 .x30 2224)
  have d62bCond : ¬((d62a.getReg .x12 == d62a.getReg .x30) = true) := by
    rw [d62aX12, d62aX30]; decide
  have d62bPc : d62b.pc = word (4096 + 4 * 318) := by
    dsimp only [d62b, execInstrBr]
    rw [if_neg d62bCond]
    change d62a.pc + 4 = _
    rw [d62aPc]; rfl
  have d62bRun : GuardedRuns regions image d62a d62b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d62a 317 (.base (.BEQ .x12 .x30 2224)) (by decide) d62aPc rfl) rfl rfl
  have d62bRegs (r : Reg) : d62b.getReg r = d62a.getReg r := beq_regs ..
  have d62bMem (a : Word) : d62b.getMem a = d61b.getMem a := by
    rw [beq_mem, show d62a.getMem a = d61b.getMem a from rfl]
  have d62bX12 : d62b.getReg .x12 = word 64 := by
    rw [d62bRegs]; exact d62aX12
  let d63a := execInstrBr d62b (.ADDI .x30 .x0 63)
  have d63aPc : d63a.pc = word (4096 + 4 * 319) := by
    change d62b.pc + 4 = _; rw [d62bPc]; rfl
  have d63aRun : GuardedRuns regions image d62b d63a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d62b 318 (.base (.ADDI .x30 .x0 63)) (by decide) d62bPc rfl) rfl rfl
  have d63aX30 : d63a.getReg .x30 = word 63 := by
    change d62b.getReg .x0 + signExtend12 63 = _
    rw [show d62b.getReg .x0 = (0 : Word) from rfl]; decide
  have d63aX12 : d63a.getReg .x12 = word 64 := by
    change d62b.getReg .x12 = _; exact d62bX12
  let d63b := execInstrBr d63a (.BEQ .x12 .x30 1120)
  have d63bCond : ¬((d63a.getReg .x12 == d63a.getReg .x30) = true) := by
    rw [d63aX12, d63aX30]; decide
  have d63bPc : d63b.pc = word (4096 + 4 * 320) := by
    dsimp only [d63b, execInstrBr]
    rw [if_neg d63bCond]
    change d63a.pc + 4 = _
    rw [d63aPc]; rfl
  have d63bRun : GuardedRuns regions image d63a d63b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d63a 319 (.base (.BEQ .x12 .x30 1120)) (by decide) d63aPc rfl) rfl rfl
  have d63bRegs (r : Reg) : d63b.getReg r = d63a.getReg r := beq_regs ..
  have d63bMem (a : Word) : d63b.getMem a = d62b.getMem a := by
    rw [beq_mem, show d63a.getMem a = d62b.getMem a from rfl]
  have d63bX12 : d63b.getReg .x12 = word 64 := by
    rw [d63bRegs]; exact d63aX12
  have start_x5 : d63b.getReg .x5 = mid.getReg .x5 := by
    rw [d63bRegs]
    change d62b.getReg .x5 = _
    rw [d62bRegs]
    change d61b.getReg .x5 = _
    rw [d61bRegs]
    rfl
  have start_x6 : d63b.getReg .x6 = mid.getReg .x6 := by
    rw [d63bRegs]
    change d62b.getReg .x6 = _
    rw [d62bRegs]
    change d61b.getReg .x6 = _
    rw [d61bRegs]
    rfl
  have start_x10 : d63b.getReg .x10 = mid.getReg .x10 := by
    rw [d63bRegs]
    change d62b.getReg .x10 = _
    rw [d62bRegs]
    change d61b.getReg .x10 = _
    rw [d61bRegs]
    rfl
  have start_x11 : d63b.getReg .x11 = mid.getReg .x11 := by
    rw [d63bRegs]
    change d62b.getReg .x11 = _
    rw [d62bRegs]
    change d61b.getReg .x11 = _
    rw [d61bRegs]
    rfl
  have startMem (a : Word) : d63b.getMem a = s.getMem a := by
    rw [d63bMem, d62bMem, d61bMem, midMem]
  have atZero : Rows 64 0 (fun _ => False) input d63b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [start_x5]; exact midHalt
    · rw [start_x6]; exact midStride
    · rw [start_x10, midSrc, src]; apply congrArg word; omega
    · rw [start_x11, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k64_ld k64_srai k64_low k64_high
      k64_bump d63bPc atZero 21 (le_refl _)
  have chainRow : Rows 64 63 (fun m => m < 63) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 593) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (63 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (63 : Nat) < 64 by omega)
      (show (image.code[593]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 64 * 0)))) from rfl)
      (show (image.code[593 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[593 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 63)))) from rfl)
      (show (image.code[593 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 63 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 593) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 64 * 0))
          = word (source 64 63) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 597) := by rw [tail0Pc]
  let z := execInstrBr tail0 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 598) := by
    change tail0.pc + 4 = _; rw [tail0Pc']; rfl
  have setStatus : GuardedRuns regions image tail0 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail0 597 (.base (.ADDI .x10 .x0 0)) (by decide) tail0Pc' rfl) rfl rfl
  have steps := entry |>.thenDo d61aRun |>.thenDo d61bRun |>.thenDo d62aRun |>.thenDo d62bRun |>.thenDo d63aRun |>.thenDo d63bRun |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail0.getReg .x5 = _; exact tail0Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 598 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 289)
  dsimp only
  rw [show fuel = (4 + 1 + 1 + 1 + 1 + 1 + 1 + 13 * 21 + 4 + 1) + (fuel - 289 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail0Row.lows i ?_, fun i => tail0Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h63 : i.val = 63
    · exact Or.inr h63
    · exact Or.inl (show i.val < 63 by omega)
  · have := i.isLt
    by_cases h63 : i.val = 63
    · exact Or.inr h63
    · exact Or.inl (show i.val < 63 by omega)

/-! ### The peeled `k = 63` body: 20 three-row windows then 3 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k63 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 63)
    (enough : 284 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 284 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  let d61a := execInstrBr mid (.ADDI .x30 .x0 61)
  have d61aPc : d61a.pc = word (4096 + 4 * 315) := by
    change mid.pc + 4 = _; rw [midPc]; rfl
  have d61aRun : GuardedRuns regions image mid d61a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 314 (.base (.ADDI .x30 .x0 61)) (by decide) midPc rfl) rfl rfl
  have d61aX30 : d61a.getReg .x30 = word 61 := by
    change mid.getReg .x0 + signExtend12 61 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have d61aX12 : d61a.getReg .x12 = word 63 := by
    change mid.getReg .x12 = _; exact midCount
  let d61b := execInstrBr d61a (.BEQ .x12 .x30 3312)
  have d61bCond : ¬((d61a.getReg .x12 == d61a.getReg .x30) = true) := by
    rw [d61aX12, d61aX30]; decide
  have d61bPc : d61b.pc = word (4096 + 4 * 316) := by
    dsimp only [d61b, execInstrBr]
    rw [if_neg d61bCond]
    change d61a.pc + 4 = _
    rw [d61aPc]; rfl
  have d61bRun : GuardedRuns regions image d61a d61b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61a 315 (.base (.BEQ .x12 .x30 3312)) (by decide) d61aPc rfl) rfl rfl
  have d61bRegs (r : Reg) : d61b.getReg r = d61a.getReg r := beq_regs ..
  have d61bMem (a : Word) : d61b.getMem a = mid.getMem a := by
    rw [beq_mem, show d61a.getMem a = mid.getMem a from rfl]
  have d61bX12 : d61b.getReg .x12 = word 63 := by
    rw [d61bRegs]; exact d61aX12
  let d62a := execInstrBr d61b (.ADDI .x30 .x0 62)
  have d62aPc : d62a.pc = word (4096 + 4 * 317) := by
    change d61b.pc + 4 = _; rw [d61bPc]; rfl
  have d62aRun : GuardedRuns regions image d61b d62a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61b 316 (.base (.ADDI .x30 .x0 62)) (by decide) d61bPc rfl) rfl rfl
  have d62aX30 : d62a.getReg .x30 = word 62 := by
    change d61b.getReg .x0 + signExtend12 62 = _
    rw [show d61b.getReg .x0 = (0 : Word) from rfl]; decide
  have d62aX12 : d62a.getReg .x12 = word 63 := by
    change d61b.getReg .x12 = _; exact d61bX12
  let d62b := execInstrBr d62a (.BEQ .x12 .x30 2224)
  have d62bCond : ¬((d62a.getReg .x12 == d62a.getReg .x30) = true) := by
    rw [d62aX12, d62aX30]; decide
  have d62bPc : d62b.pc = word (4096 + 4 * 318) := by
    dsimp only [d62b, execInstrBr]
    rw [if_neg d62bCond]
    change d62a.pc + 4 = _
    rw [d62aPc]; rfl
  have d62bRun : GuardedRuns regions image d62a d62b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d62a 317 (.base (.BEQ .x12 .x30 2224)) (by decide) d62aPc rfl) rfl rfl
  have d62bRegs (r : Reg) : d62b.getReg r = d62a.getReg r := beq_regs ..
  have d62bMem (a : Word) : d62b.getMem a = d61b.getMem a := by
    rw [beq_mem, show d62a.getMem a = d61b.getMem a from rfl]
  have d62bX12 : d62b.getReg .x12 = word 63 := by
    rw [d62bRegs]; exact d62aX12
  let d63a := execInstrBr d62b (.ADDI .x30 .x0 63)
  have d63aPc : d63a.pc = word (4096 + 4 * 319) := by
    change d62b.pc + 4 = _; rw [d62bPc]; rfl
  have d63aRun : GuardedRuns regions image d62b d63a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d62b 318 (.base (.ADDI .x30 .x0 63)) (by decide) d62bPc rfl) rfl rfl
  have d63aX30 : d63a.getReg .x30 = word 63 := by
    change d62b.getReg .x0 + signExtend12 63 = _
    rw [show d62b.getReg .x0 = (0 : Word) from rfl]; decide
  have d63aX12 : d63a.getReg .x12 = word 63 := by
    change d62b.getReg .x12 = _; exact d62bX12
  let d63b := execInstrBr d63a (.BEQ .x12 .x30 1120)
  have d63bCond : ((d63a.getReg .x12 == d63a.getReg .x30) = true) := by
    rw [d63aX12, d63aX30]; decide
  have d63bPc : d63b.pc = word (4096 + 4 * 599) := by
    dsimp only [d63b, execInstrBr]
    rw [if_pos d63bCond]
    change d63a.pc + signExtend13 1120 = _
    rw [d63aPc]; decide
  have d63bRun : GuardedRuns regions image d63a d63b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d63a 319 (.base (.BEQ .x12 .x30 1120)) (by decide) d63aPc rfl) rfl rfl
  have d63bRegs (r : Reg) : d63b.getReg r = d63a.getReg r := beq_regs ..
  have d63bMem (a : Word) : d63b.getMem a = d62b.getMem a := by
    rw [beq_mem, show d63a.getMem a = d62b.getMem a from rfl]
  have d63bX12 : d63b.getReg .x12 = word 63 := by
    rw [d63bRegs]; exact d63aX12
  have start_x5 : d63b.getReg .x5 = mid.getReg .x5 := by
    rw [d63bRegs]
    change d62b.getReg .x5 = _
    rw [d62bRegs]
    change d61b.getReg .x5 = _
    rw [d61bRegs]
    rfl
  have start_x6 : d63b.getReg .x6 = mid.getReg .x6 := by
    rw [d63bRegs]
    change d62b.getReg .x6 = _
    rw [d62bRegs]
    change d61b.getReg .x6 = _
    rw [d61bRegs]
    rfl
  have start_x10 : d63b.getReg .x10 = mid.getReg .x10 := by
    rw [d63bRegs]
    change d62b.getReg .x10 = _
    rw [d62bRegs]
    change d61b.getReg .x10 = _
    rw [d61bRegs]
    rfl
  have start_x11 : d63b.getReg .x11 = mid.getReg .x11 := by
    rw [d63bRegs]
    change d62b.getReg .x11 = _
    rw [d62bRegs]
    change d61b.getReg .x11 = _
    rw [d61bRegs]
    rfl
  have startMem (a : Word) : d63b.getMem a = s.getMem a := by
    rw [d63bMem, d62bMem, d61bMem, midMem]
  have atZero : Rows 63 0 (fun _ => False) input d63b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [start_x5]; exact midHalt
    · rw [start_x6]; exact midStride
    · rw [start_x10, midSrc, src]; apply congrArg word; omega
    · rw [start_x11, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k63_ld k63_srai k63_low k63_high
      k63_bump d63bPc atZero 20 (le_refl _)
  have chainRow : Rows 63 60 (fun m => m < 60) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 859) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (60 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (60 : Nat) < 64 by omega)
      (show (image.code[859]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * 0)))) from rfl)
      (show (image.code[859 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[859 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 60)))) from rfl)
      (show (image.code[859 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 60 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 859) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 63 * 0))
          = word (source 63 60) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 863) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (61 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (61 : Nat) < 64 by omega)
      (show (image.code[863]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * 1)))) from rfl)
      (show (image.code[863 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[863 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 61)))) from rfl)
      (show (image.code[863 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 61 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 863) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 63 * 1))
          = word (source 63 61) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 867) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (62 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (62 : Nat) < 64 by omega)
      (show (image.code[867]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * 2)))) from rfl)
      (show (image.code[867 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[867 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 62)))) from rfl)
      (show (image.code[867 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 62 + 8)))) from rfl)
      (by omega) (show tail1.pc = word (4096 + 4 * 867) from by rw [tail1Pc'])
      (show tail1.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 63 * 2))
          = word (source 63 62) from
        group_load (by omega) (show (2 : Nat) < 3 by omega) tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 871) := by rw [tail2Pc]
  let z := execInstrBr tail2 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 872) := by
    change tail2.pc + 4 = _; rw [tail2Pc']; rfl
  have setStatus : GuardedRuns regions image tail2 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail2 871 (.base (.ADDI .x10 .x0 0)) (by decide) tail2Pc' rfl) rfl rfl
  have steps := entry |>.thenDo d61aRun |>.thenDo d61bRun |>.thenDo d62aRun |>.thenDo d62bRun |>.thenDo d63aRun |>.thenDo d63bRun |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail2.getReg .x5 = _; exact tail2Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 872 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 284)
  dsimp only
  rw [show fuel = (4 + 1 + 1 + 1 + 1 + 1 + 1 + 13 * 20 + 4 + 4 + 4 + 1) + (fuel - 284 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail2Row.lows i ?_, fun i => tail2Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h62 : i.val = 62
    · exact Or.inr h62
    · by_cases h61 : i.val = 61
      · exact Or.inl (Or.inr h61)
      · by_cases h60 : i.val = 60
        · exact Or.inl (Or.inl (Or.inr h60))
        · exact Or.inl (Or.inl (Or.inl (show i.val < 60 by omega)))
  · have := i.isLt
    by_cases h62 : i.val = 62
    · exact Or.inr h62
    · by_cases h61 : i.val = 61
      · exact Or.inl (Or.inr h61)
      · by_cases h60 : i.val = 60
        · exact Or.inl (Or.inl (Or.inr h60))
        · exact Or.inl (Or.inl (Or.inl (show i.val < 60 by omega)))

/-! ### The peeled `k = 62` body: 20 three-row windows then 2 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k62 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 62)
    (enough : 278 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 278 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  let d61a := execInstrBr mid (.ADDI .x30 .x0 61)
  have d61aPc : d61a.pc = word (4096 + 4 * 315) := by
    change mid.pc + 4 = _; rw [midPc]; rfl
  have d61aRun : GuardedRuns regions image mid d61a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 314 (.base (.ADDI .x30 .x0 61)) (by decide) midPc rfl) rfl rfl
  have d61aX30 : d61a.getReg .x30 = word 61 := by
    change mid.getReg .x0 + signExtend12 61 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have d61aX12 : d61a.getReg .x12 = word 62 := by
    change mid.getReg .x12 = _; exact midCount
  let d61b := execInstrBr d61a (.BEQ .x12 .x30 3312)
  have d61bCond : ¬((d61a.getReg .x12 == d61a.getReg .x30) = true) := by
    rw [d61aX12, d61aX30]; decide
  have d61bPc : d61b.pc = word (4096 + 4 * 316) := by
    dsimp only [d61b, execInstrBr]
    rw [if_neg d61bCond]
    change d61a.pc + 4 = _
    rw [d61aPc]; rfl
  have d61bRun : GuardedRuns regions image d61a d61b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61a 315 (.base (.BEQ .x12 .x30 3312)) (by decide) d61aPc rfl) rfl rfl
  have d61bRegs (r : Reg) : d61b.getReg r = d61a.getReg r := beq_regs ..
  have d61bMem (a : Word) : d61b.getMem a = mid.getMem a := by
    rw [beq_mem, show d61a.getMem a = mid.getMem a from rfl]
  have d61bX12 : d61b.getReg .x12 = word 62 := by
    rw [d61bRegs]; exact d61aX12
  let d62a := execInstrBr d61b (.ADDI .x30 .x0 62)
  have d62aPc : d62a.pc = word (4096 + 4 * 317) := by
    change d61b.pc + 4 = _; rw [d61bPc]; rfl
  have d62aRun : GuardedRuns regions image d61b d62a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61b 316 (.base (.ADDI .x30 .x0 62)) (by decide) d61bPc rfl) rfl rfl
  have d62aX30 : d62a.getReg .x30 = word 62 := by
    change d61b.getReg .x0 + signExtend12 62 = _
    rw [show d61b.getReg .x0 = (0 : Word) from rfl]; decide
  have d62aX12 : d62a.getReg .x12 = word 62 := by
    change d61b.getReg .x12 = _; exact d61bX12
  let d62b := execInstrBr d62a (.BEQ .x12 .x30 2224)
  have d62bCond : ((d62a.getReg .x12 == d62a.getReg .x30) = true) := by
    rw [d62aX12, d62aX30]; decide
  have d62bPc : d62b.pc = word (4096 + 4 * 873) := by
    dsimp only [d62b, execInstrBr]
    rw [if_pos d62bCond]
    change d62a.pc + signExtend13 2224 = _
    rw [d62aPc]; decide
  have d62bRun : GuardedRuns regions image d62a d62b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d62a 317 (.base (.BEQ .x12 .x30 2224)) (by decide) d62aPc rfl) rfl rfl
  have d62bRegs (r : Reg) : d62b.getReg r = d62a.getReg r := beq_regs ..
  have d62bMem (a : Word) : d62b.getMem a = d61b.getMem a := by
    rw [beq_mem, show d62a.getMem a = d61b.getMem a from rfl]
  have d62bX12 : d62b.getReg .x12 = word 62 := by
    rw [d62bRegs]; exact d62aX12
  have start_x5 : d62b.getReg .x5 = mid.getReg .x5 := by
    rw [d62bRegs]
    change d61b.getReg .x5 = _
    rw [d61bRegs]
    rfl
  have start_x6 : d62b.getReg .x6 = mid.getReg .x6 := by
    rw [d62bRegs]
    change d61b.getReg .x6 = _
    rw [d61bRegs]
    rfl
  have start_x10 : d62b.getReg .x10 = mid.getReg .x10 := by
    rw [d62bRegs]
    change d61b.getReg .x10 = _
    rw [d61bRegs]
    rfl
  have start_x11 : d62b.getReg .x11 = mid.getReg .x11 := by
    rw [d62bRegs]
    change d61b.getReg .x11 = _
    rw [d61bRegs]
    rfl
  have startMem (a : Word) : d62b.getMem a = s.getMem a := by
    rw [d62bMem, d61bMem, midMem]
  have atZero : Rows 62 0 (fun _ => False) input d62b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [start_x5]; exact midHalt
    · rw [start_x6]; exact midStride
    · rw [start_x10, midSrc, src]; apply congrArg word; omega
    · rw [start_x11, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k62_ld k62_srai k62_low k62_high
      k62_bump d62bPc atZero 20 (le_refl _)
  have chainRow : Rows 62 60 (fun m => m < 60) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1133) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (60 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (60 : Nat) < 64 by omega)
      (show (image.code[1133]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 62 * 0)))) from rfl)
      (show (image.code[1133 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1133 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 60)))) from rfl)
      (show (image.code[1133 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 60 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 1133) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 62 * 0))
          = word (source 62 60) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1137) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (61 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (61 : Nat) < 64 by omega)
      (show (image.code[1137]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 62 * 1)))) from rfl)
      (show (image.code[1137 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1137 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 61)))) from rfl)
      (show (image.code[1137 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 61 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 1137) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 62 * 1))
          = word (source 62 61) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1141) := by rw [tail1Pc]
  let z := execInstrBr tail1 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1142) := by
    change tail1.pc + 4 = _; rw [tail1Pc']; rfl
  have setStatus : GuardedRuns regions image tail1 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail1 1141 (.base (.ADDI .x10 .x0 0)) (by decide) tail1Pc' rfl) rfl rfl
  have steps := entry |>.thenDo d61aRun |>.thenDo d61bRun |>.thenDo d62aRun |>.thenDo d62bRun |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail1.getReg .x5 = _; exact tail1Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1142 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 278)
  dsimp only
  rw [show fuel = (4 + 1 + 1 + 1 + 1 + 13 * 20 + 4 + 4 + 1) + (fuel - 278 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail1Row.lows i ?_, fun i => tail1Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h61 : i.val = 61
    · exact Or.inr h61
    · by_cases h60 : i.val = 60
      · exact Or.inl (Or.inr h60)
      · exact Or.inl (Or.inl (show i.val < 60 by omega))
  · have := i.isLt
    by_cases h61 : i.val = 61
    · exact Or.inr h61
    · by_cases h60 : i.val = 60
      · exact Or.inl (Or.inr h60)
      · exact Or.inl (Or.inl (show i.val < 60 by omega))

/-! ### The peeled `k = 61` body: 20 three-row windows then 1 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k61 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 61)
    (enough : 272 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 272 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  let d61a := execInstrBr mid (.ADDI .x30 .x0 61)
  have d61aPc : d61a.pc = word (4096 + 4 * 315) := by
    change mid.pc + 4 = _; rw [midPc]; rfl
  have d61aRun : GuardedRuns regions image mid d61a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 314 (.base (.ADDI .x30 .x0 61)) (by decide) midPc rfl) rfl rfl
  have d61aX30 : d61a.getReg .x30 = word 61 := by
    change mid.getReg .x0 + signExtend12 61 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have d61aX12 : d61a.getReg .x12 = word 61 := by
    change mid.getReg .x12 = _; exact midCount
  let d61b := execInstrBr d61a (.BEQ .x12 .x30 3312)
  have d61bCond : ((d61a.getReg .x12 == d61a.getReg .x30) = true) := by
    rw [d61aX12, d61aX30]; decide
  have d61bPc : d61b.pc = word (4096 + 4 * 1143) := by
    dsimp only [d61b, execInstrBr]
    rw [if_pos d61bCond]
    change d61a.pc + signExtend13 3312 = _
    rw [d61aPc]; decide
  have d61bRun : GuardedRuns regions image d61a d61b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d61a 315 (.base (.BEQ .x12 .x30 3312)) (by decide) d61aPc rfl) rfl rfl
  have d61bRegs (r : Reg) : d61b.getReg r = d61a.getReg r := beq_regs ..
  have d61bMem (a : Word) : d61b.getMem a = mid.getMem a := by
    rw [beq_mem, show d61a.getMem a = mid.getMem a from rfl]
  have d61bX12 : d61b.getReg .x12 = word 61 := by
    rw [d61bRegs]; exact d61aX12
  have start_x5 : d61b.getReg .x5 = mid.getReg .x5 := by
    rw [d61bRegs]
    rfl
  have start_x6 : d61b.getReg .x6 = mid.getReg .x6 := by
    rw [d61bRegs]
    rfl
  have start_x10 : d61b.getReg .x10 = mid.getReg .x10 := by
    rw [d61bRegs]
    rfl
  have start_x11 : d61b.getReg .x11 = mid.getReg .x11 := by
    rw [d61bRegs]
    rfl
  have startMem (a : Word) : d61b.getMem a = s.getMem a := by
    rw [d61bMem, midMem]
  have atZero : Rows 61 0 (fun _ => False) input d61b := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [start_x5]; exact midHalt
    · rw [start_x6]; exact midStride
    · rw [start_x10, midSrc, src]; apply congrArg word; omega
    · rw [start_x11, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k61_ld k61_srai k61_low k61_high
      k61_bump d61bPc atZero 20 (le_refl _)
  have chainRow : Rows 61 60 (fun m => m < 60) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1403) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (60 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (60 : Nat) < 64 by omega)
      (show (image.code[1403]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 61 * 0)))) from rfl)
      (show (image.code[1403 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1403 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 60)))) from rfl)
      (show (image.code[1403 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 60 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 1403) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 61 * 0))
          = word (source 61 60) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1407) := by rw [tail0Pc]
  let z := execInstrBr tail0 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1408) := by
    change tail0.pc + 4 = _; rw [tail0Pc']; rfl
  have setStatus : GuardedRuns regions image tail0 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail0 1407 (.base (.ADDI .x10 .x0 0)) (by decide) tail0Pc' rfl) rfl rfl
  have steps := entry |>.thenDo d61aRun |>.thenDo d61bRun |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail0.getReg .x5 = _; exact tail0Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1408 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 272)
  dsimp only
  rw [show fuel = (4 + 1 + 1 + 13 * 20 + 4 + 1) + (fuel - 272 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail0Row.lows i ?_, fun i => tail0Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h60 : i.val = 60
    · exact Or.inr h60
    · exact Or.inl (show i.val < 60 by omega)
  · have := i.isLt
    by_cases h60 : i.val = 60
    · exact Or.inr h60
    · exact Or.inl (show i.val < 60 by omega)

/-! ### The one-limb path -/

set_option maxHeartbeats 1000000 in
private theorem execute_one {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : AccessOne n regions) (pos : 0 < n) (dims : n ≤ 60)
    (enough : 5 * n + 8 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 1 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 1)
    (endReg : s.getReg .x15 = word (destination n 1 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 1 i.val)) = input i) ∧
      result.cycles = 5 * n + 8 := by
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midEnd, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inl rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 60)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1244)
  let start := execInstrBr t3 (.BEQ .x5 .x0 1208)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 60)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 60 := by
    change mid.getReg .x0 + signExtend12 60 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have hx12 : t2.getReg .x12 = word n := by
    change mid.getReg .x12 = _; exact midCount.trans count
  have notPeel : ¬((BitVec.ult (t2.getReg .x30) (t2.getReg .x12)) = true) := by
    rw [hx30, hx12, ult_word (by omega) (by omega)]
    omega
  have at4 : t3.pc = word (4096 + 4 * 4) := by
    dsimp only [t3, execInstrBr]
    rw [if_neg notPeel]
    change t2.pc + 4 = _
    rw [at3]; rfl
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1244)) (by decide) at3 rfl) rfl rfl
  have isOne : ((t3.getReg .x5 == t3.getReg .x0) = true) := by
    rw [show t3.getReg .x0 = (0 : Word) from rfl, branch_regs,
      show t2.getReg .x5 = mid.getReg .x5 from rfl, midHalt]
    decide
  have at5 : start.pc = word 0x14c8 := by
    dsimp only [start, execInstrBr]
    rw [if_pos isOne]
    change t3.pc + signExtend13 1208 = _
    rw [at4]; decide
  have e4 : GuardedRuns regions image t3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t3 4 (.base (.BEQ .x5 .x0 1208)) (by decide) at4 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = t3.getReg r := beq_regs ..
  have t3Regs (r : Reg) : t3.getReg r = t2.getReg r := branch_regs ..
  have startMem (a : Word) : start.getMem a = s.getMem a := by
    rw [beq_mem, branch_mem, show t2.getMem a = mid.getMem a from rfl, midMem]
  have atZero : RowsOne n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
    · rw [startRegs, t3Regs, show t2.getReg .x6 = mid.getReg .x6 from rfl, midStride]
    · rw [startRegs, t3Regs, show t2.getReg .x10 = mid.getReg .x10 from rfl, midSrc, src]
      apply congrArg word; omega
    · rw [startRegs, t3Regs, show t2.getReg .x11 = mid.getReg .x11 from rfl, midDst]; exact dst
    · rw [startRegs, t3Regs, show t2.getReg .x15 = mid.getReg .x15 from rfl, midEnd]; exact endReg
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨loopEnd, loop, copied, pcLoop⟩ := copy_ones acc (by omega) pos at5 atZero n (le_refl _)
  rw [if_neg (by omega)] at pcLoop
  have pcLoop' : loopEnd.pc = word (4096 + 4 * 311) := by rw [pcLoop]
  let s1 := execInstrBr loopEnd (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at6 : s1.pc = word (4096 + 4 * 312) := by change loopEnd.pc + 4 = _; rw [pcLoop']; rfl
  have at7 : s2.pc = word (4096 + 4 * 313) := by change s1.pc + 4 = _; rw [at6]; rfl
  have setHalt : GuardedRuns regions image loopEnd s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image loopEnd 311 (.base (.ADDI .x5 .x0 1)) (by decide) pcLoop' rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 312 (.base (.ADDI .x10 .x0 0)) (by decide) at6 rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo loop |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image s2 313 (.base .ECALL) (by decide) at7 rfl) rfl rfl (fuel - (5 * n + 8))
  dsimp only
  rw [show fuel = (2 + 1 + 1 + 1 + 5 * n + 1 + 1) + (fuel - (5 * n + 8) + 1) by omega, halted]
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

/-- The two-limb paths: the generic `G` for `k ≤ 60` and one peeled straight line for each of
`k = 61, 62, 63, 64`, dispatched on the dimension register alone. -/
theorem run_two {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 306 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n < 64 → 33792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 306 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  rcases Nat.lt_or_ge n 61 with small | large
  · obtain ⟨succeeded, lows, highs, cycles⟩ :=
      execute_g (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
        (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos (by omega)
        (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
        (Starter.initial_firstColumn image basis hn hp S)
    exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]⟩
  · have cases : n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 := by omega
    rcases cases with h | h | h | h
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k61 (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k62 (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k63 (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k64 (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩

/-- The one-limb copy loop. -/
theorem run_one {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (hpeel : n ≤ 60) (S : Nat) (enough : 5 * n + 8 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 1) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 5 * n + 8 := by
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
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (accessOne hn pos hp S hl) pos hpeel
      enough rfl rfl (congrArg word base) rfl (congrArg word hl)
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
