import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- The image is 2416 words, so the `rfl` code lookups walk a list that is far longer
-- than the default unfolding limit.
set_option maxRecDepth 100000

/-- `x6` holds the input row stride in bytes (`a2 * 8`) and `t0 = a4 - 1` is the HALT selector on
the two-limb paths and the one-limb dispatch flag, because the output slot width is one or two at
every covered precision. The row stride is only a *runtime* constant on the generic path, which is
what makes that path cost five cycles a row: one `add a0, a0, x6` per row on top of the four-word
body. Where the dimension is pinned the stride is a *compile-time* constant, the load offsets fit
the signed twelve-bit window, and three rows share one pointer bump — four and a third cycles a
row.

So the 8 largest dimensions are peeled off. `addi x30, x0, 56` and `bltu x30, a2`
send every `k ≥ 57` into the peeled region, where each body is preceded by its own two-word
test `addi x30, x0, k` / `bltu a2, x30, <past this body>`, in descending `k`. At the test for `k`
every larger test has already branched away, so `a2 ≤ k`; not branching means `k ≤ a2`; with the
peel test that pins `a2 = k`. Because every one of those branches jumps at most one body forward,
the whole dispatch stays inside the twelve-bit B-type reach even though the image is
2416 words long. The smallest peeled dimension needs no test of its own: the last taken
branch lands on its body.

Each peeled body copies exactly its own `k` rows, through load offsets `8`, `8 + 8k` and `8 + 16k`
from `a0`, with one `addi a0, a0, 24k` per three-row window. The generic path `G` then only has to
cover `k ≤ 56`: 56 rows, five cycles each, with the rows at or above `k` loading and
storing harmlessly into the tail of the output region and the reserved scratch bytes above it. The
one-limb loop advances by exactly one slot per iteration and overshoots nothing.

The dispatch reads the dimension register, never the reserved scratch count, so it does not depend
on the claimed space bound. Because the three regions are consecutive and the bound is tight, they
always end at `DIMENSION_INPUT_BASE + 33800`, which is above every address any path touches: the
furthest load sits at `DIMENSION_INPUT_BASE + 8 + 8 * n * i` with `i ≤ 63` and the furthest store
at `DIMENSION_INPUT_BASE + 8 + 8 * n * n + 16 * i` with the same bound. At `n = 64` the last store
ends on the last permitted byte. Nothing outside the permitted regions is touched, no real slot is
disturbed, and all 10 paths reach a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --    0 slli x6, a2, 3            -- x6 = 8k, the input row stride
  0xfff70293, --    1 addi t0, a4, -1           -- t0 = outputLimbs - 1
  0x03800f13, --    2 addi x30, x0, 56
  0x48cf6663, --    3 bltu x30, a2, +1164   -- k > 56: peeled
  0x46028463, --    4 beq  t0, x0, +1128    -- one-limb loop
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
  0x00000513, --  284 addi a0, x0, 0            -- exit status
  0x00000073, --  285 ecall
  0x00853383, --  286 ld   x7, 8(a0)            -- ONE loop
  0x0075b023, --  287 sd   x7, 0(a1)
  0x00650533, --  288 add  a0, a0, x6
  0x00858593, --  289 addi a1, a1, 8
  0xfef5e8e3, --  290 bltu a1, a5, -16
  0x00100293, --  291 addi t0, x0, 1            -- HALT selector
  0x00000513, --  292 addi a0, x0, 0
  0x00000073, --  293 ecall
  0x04000f13, --  294 addi x30, x0, 64
  0x47e66063, --  295 bltu a2, x30, +1120   -- k < 64: next test
  0x00853383, --  296 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --  297 srai x28, x7, 63
  0x0075b023, --  298 sd   x7, 0(a1)
  0x01c5b423, --  299 sd   x28, 8(a1)
  0x20853383, --  300 ld   x7, 520(x10)   -- row 1
  0x43f3de13, --  301 srai x28, x7, 63
  0x0075b823, --  302 sd   x7, 16(a1)
  0x01c5bc23, --  303 sd   x28, 24(a1)
  0x40853383, --  304 ld   x7, 1032(x10)   -- row 2
  0x43f3de13, --  305 srai x28, x7, 63
  0x0275b023, --  306 sd   x7, 32(a1)
  0x03c5b423, --  307 sd   x28, 40(a1)
  0x60050513, --  308 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  309 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --  310 srai x28, x7, 63
  0x0275b823, --  311 sd   x7, 48(a1)
  0x03c5bc23, --  312 sd   x28, 56(a1)
  0x20853383, --  313 ld   x7, 520(x10)   -- row 4
  0x43f3de13, --  314 srai x28, x7, 63
  0x0475b023, --  315 sd   x7, 64(a1)
  0x05c5b423, --  316 sd   x28, 72(a1)
  0x40853383, --  317 ld   x7, 1032(x10)   -- row 5
  0x43f3de13, --  318 srai x28, x7, 63
  0x0475b823, --  319 sd   x7, 80(a1)
  0x05c5bc23, --  320 sd   x28, 88(a1)
  0x60050513, --  321 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  322 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --  323 srai x28, x7, 63
  0x0675b023, --  324 sd   x7, 96(a1)
  0x07c5b423, --  325 sd   x28, 104(a1)
  0x20853383, --  326 ld   x7, 520(x10)   -- row 7
  0x43f3de13, --  327 srai x28, x7, 63
  0x0675b823, --  328 sd   x7, 112(a1)
  0x07c5bc23, --  329 sd   x28, 120(a1)
  0x40853383, --  330 ld   x7, 1032(x10)   -- row 8
  0x43f3de13, --  331 srai x28, x7, 63
  0x0875b023, --  332 sd   x7, 128(a1)
  0x09c5b423, --  333 sd   x28, 136(a1)
  0x60050513, --  334 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  335 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --  336 srai x28, x7, 63
  0x0875b823, --  337 sd   x7, 144(a1)
  0x09c5bc23, --  338 sd   x28, 152(a1)
  0x20853383, --  339 ld   x7, 520(x10)   -- row 10
  0x43f3de13, --  340 srai x28, x7, 63
  0x0a75b023, --  341 sd   x7, 160(a1)
  0x0bc5b423, --  342 sd   x28, 168(a1)
  0x40853383, --  343 ld   x7, 1032(x10)   -- row 11
  0x43f3de13, --  344 srai x28, x7, 63
  0x0a75b823, --  345 sd   x7, 176(a1)
  0x0bc5bc23, --  346 sd   x28, 184(a1)
  0x60050513, --  347 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  348 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  349 srai x28, x7, 63
  0x0c75b023, --  350 sd   x7, 192(a1)
  0x0dc5b423, --  351 sd   x28, 200(a1)
  0x20853383, --  352 ld   x7, 520(x10)   -- row 13
  0x43f3de13, --  353 srai x28, x7, 63
  0x0c75b823, --  354 sd   x7, 208(a1)
  0x0dc5bc23, --  355 sd   x28, 216(a1)
  0x40853383, --  356 ld   x7, 1032(x10)   -- row 14
  0x43f3de13, --  357 srai x28, x7, 63
  0x0e75b023, --  358 sd   x7, 224(a1)
  0x0fc5b423, --  359 sd   x28, 232(a1)
  0x60050513, --  360 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  361 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --  362 srai x28, x7, 63
  0x0e75b823, --  363 sd   x7, 240(a1)
  0x0fc5bc23, --  364 sd   x28, 248(a1)
  0x20853383, --  365 ld   x7, 520(x10)   -- row 16
  0x43f3de13, --  366 srai x28, x7, 63
  0x1075b023, --  367 sd   x7, 256(a1)
  0x11c5b423, --  368 sd   x28, 264(a1)
  0x40853383, --  369 ld   x7, 1032(x10)   -- row 17
  0x43f3de13, --  370 srai x28, x7, 63
  0x1075b823, --  371 sd   x7, 272(a1)
  0x11c5bc23, --  372 sd   x28, 280(a1)
  0x60050513, --  373 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  374 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --  375 srai x28, x7, 63
  0x1275b023, --  376 sd   x7, 288(a1)
  0x13c5b423, --  377 sd   x28, 296(a1)
  0x20853383, --  378 ld   x7, 520(x10)   -- row 19
  0x43f3de13, --  379 srai x28, x7, 63
  0x1275b823, --  380 sd   x7, 304(a1)
  0x13c5bc23, --  381 sd   x28, 312(a1)
  0x40853383, --  382 ld   x7, 1032(x10)   -- row 20
  0x43f3de13, --  383 srai x28, x7, 63
  0x1475b023, --  384 sd   x7, 320(a1)
  0x15c5b423, --  385 sd   x28, 328(a1)
  0x60050513, --  386 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  387 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  388 srai x28, x7, 63
  0x1475b823, --  389 sd   x7, 336(a1)
  0x15c5bc23, --  390 sd   x28, 344(a1)
  0x20853383, --  391 ld   x7, 520(x10)   -- row 22
  0x43f3de13, --  392 srai x28, x7, 63
  0x1675b023, --  393 sd   x7, 352(a1)
  0x17c5b423, --  394 sd   x28, 360(a1)
  0x40853383, --  395 ld   x7, 1032(x10)   -- row 23
  0x43f3de13, --  396 srai x28, x7, 63
  0x1675b823, --  397 sd   x7, 368(a1)
  0x17c5bc23, --  398 sd   x28, 376(a1)
  0x60050513, --  399 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  400 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  401 srai x28, x7, 63
  0x1875b023, --  402 sd   x7, 384(a1)
  0x19c5b423, --  403 sd   x28, 392(a1)
  0x20853383, --  404 ld   x7, 520(x10)   -- row 25
  0x43f3de13, --  405 srai x28, x7, 63
  0x1875b823, --  406 sd   x7, 400(a1)
  0x19c5bc23, --  407 sd   x28, 408(a1)
  0x40853383, --  408 ld   x7, 1032(x10)   -- row 26
  0x43f3de13, --  409 srai x28, x7, 63
  0x1a75b023, --  410 sd   x7, 416(a1)
  0x1bc5b423, --  411 sd   x28, 424(a1)
  0x60050513, --  412 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  413 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  414 srai x28, x7, 63
  0x1a75b823, --  415 sd   x7, 432(a1)
  0x1bc5bc23, --  416 sd   x28, 440(a1)
  0x20853383, --  417 ld   x7, 520(x10)   -- row 28
  0x43f3de13, --  418 srai x28, x7, 63
  0x1c75b023, --  419 sd   x7, 448(a1)
  0x1dc5b423, --  420 sd   x28, 456(a1)
  0x40853383, --  421 ld   x7, 1032(x10)   -- row 29
  0x43f3de13, --  422 srai x28, x7, 63
  0x1c75b823, --  423 sd   x7, 464(a1)
  0x1dc5bc23, --  424 sd   x28, 472(a1)
  0x60050513, --  425 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  426 ld   x7, 8(x10)   -- row 30
  0x43f3de13, --  427 srai x28, x7, 63
  0x1e75b023, --  428 sd   x7, 480(a1)
  0x1fc5b423, --  429 sd   x28, 488(a1)
  0x20853383, --  430 ld   x7, 520(x10)   -- row 31
  0x43f3de13, --  431 srai x28, x7, 63
  0x1e75b823, --  432 sd   x7, 496(a1)
  0x1fc5bc23, --  433 sd   x28, 504(a1)
  0x40853383, --  434 ld   x7, 1032(x10)   -- row 32
  0x43f3de13, --  435 srai x28, x7, 63
  0x2075b023, --  436 sd   x7, 512(a1)
  0x21c5b423, --  437 sd   x28, 520(a1)
  0x60050513, --  438 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  439 ld   x7, 8(x10)   -- row 33
  0x43f3de13, --  440 srai x28, x7, 63
  0x2075b823, --  441 sd   x7, 528(a1)
  0x21c5bc23, --  442 sd   x28, 536(a1)
  0x20853383, --  443 ld   x7, 520(x10)   -- row 34
  0x43f3de13, --  444 srai x28, x7, 63
  0x2275b023, --  445 sd   x7, 544(a1)
  0x23c5b423, --  446 sd   x28, 552(a1)
  0x40853383, --  447 ld   x7, 1032(x10)   -- row 35
  0x43f3de13, --  448 srai x28, x7, 63
  0x2275b823, --  449 sd   x7, 560(a1)
  0x23c5bc23, --  450 sd   x28, 568(a1)
  0x60050513, --  451 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  452 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  453 srai x28, x7, 63
  0x2475b023, --  454 sd   x7, 576(a1)
  0x25c5b423, --  455 sd   x28, 584(a1)
  0x20853383, --  456 ld   x7, 520(x10)   -- row 37
  0x43f3de13, --  457 srai x28, x7, 63
  0x2475b823, --  458 sd   x7, 592(a1)
  0x25c5bc23, --  459 sd   x28, 600(a1)
  0x40853383, --  460 ld   x7, 1032(x10)   -- row 38
  0x43f3de13, --  461 srai x28, x7, 63
  0x2675b023, --  462 sd   x7, 608(a1)
  0x27c5b423, --  463 sd   x28, 616(a1)
  0x60050513, --  464 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  465 ld   x7, 8(x10)   -- row 39
  0x43f3de13, --  466 srai x28, x7, 63
  0x2675b823, --  467 sd   x7, 624(a1)
  0x27c5bc23, --  468 sd   x28, 632(a1)
  0x20853383, --  469 ld   x7, 520(x10)   -- row 40
  0x43f3de13, --  470 srai x28, x7, 63
  0x2875b023, --  471 sd   x7, 640(a1)
  0x29c5b423, --  472 sd   x28, 648(a1)
  0x40853383, --  473 ld   x7, 1032(x10)   -- row 41
  0x43f3de13, --  474 srai x28, x7, 63
  0x2875b823, --  475 sd   x7, 656(a1)
  0x29c5bc23, --  476 sd   x28, 664(a1)
  0x60050513, --  477 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  478 ld   x7, 8(x10)   -- row 42
  0x43f3de13, --  479 srai x28, x7, 63
  0x2a75b023, --  480 sd   x7, 672(a1)
  0x2bc5b423, --  481 sd   x28, 680(a1)
  0x20853383, --  482 ld   x7, 520(x10)   -- row 43
  0x43f3de13, --  483 srai x28, x7, 63
  0x2a75b823, --  484 sd   x7, 688(a1)
  0x2bc5bc23, --  485 sd   x28, 696(a1)
  0x40853383, --  486 ld   x7, 1032(x10)   -- row 44
  0x43f3de13, --  487 srai x28, x7, 63
  0x2c75b023, --  488 sd   x7, 704(a1)
  0x2dc5b423, --  489 sd   x28, 712(a1)
  0x60050513, --  490 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  491 ld   x7, 8(x10)   -- row 45
  0x43f3de13, --  492 srai x28, x7, 63
  0x2c75b823, --  493 sd   x7, 720(a1)
  0x2dc5bc23, --  494 sd   x28, 728(a1)
  0x20853383, --  495 ld   x7, 520(x10)   -- row 46
  0x43f3de13, --  496 srai x28, x7, 63
  0x2e75b023, --  497 sd   x7, 736(a1)
  0x2fc5b423, --  498 sd   x28, 744(a1)
  0x40853383, --  499 ld   x7, 1032(x10)   -- row 47
  0x43f3de13, --  500 srai x28, x7, 63
  0x2e75b823, --  501 sd   x7, 752(a1)
  0x2fc5bc23, --  502 sd   x28, 760(a1)
  0x60050513, --  503 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  504 ld   x7, 8(x10)   -- row 48
  0x43f3de13, --  505 srai x28, x7, 63
  0x3075b023, --  506 sd   x7, 768(a1)
  0x31c5b423, --  507 sd   x28, 776(a1)
  0x20853383, --  508 ld   x7, 520(x10)   -- row 49
  0x43f3de13, --  509 srai x28, x7, 63
  0x3075b823, --  510 sd   x7, 784(a1)
  0x31c5bc23, --  511 sd   x28, 792(a1)
  0x40853383, --  512 ld   x7, 1032(x10)   -- row 50
  0x43f3de13, --  513 srai x28, x7, 63
  0x3275b023, --  514 sd   x7, 800(a1)
  0x33c5b423, --  515 sd   x28, 808(a1)
  0x60050513, --  516 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  517 ld   x7, 8(x10)   -- row 51
  0x43f3de13, --  518 srai x28, x7, 63
  0x3275b823, --  519 sd   x7, 816(a1)
  0x33c5bc23, --  520 sd   x28, 824(a1)
  0x20853383, --  521 ld   x7, 520(x10)   -- row 52
  0x43f3de13, --  522 srai x28, x7, 63
  0x3475b023, --  523 sd   x7, 832(a1)
  0x35c5b423, --  524 sd   x28, 840(a1)
  0x40853383, --  525 ld   x7, 1032(x10)   -- row 53
  0x43f3de13, --  526 srai x28, x7, 63
  0x3475b823, --  527 sd   x7, 848(a1)
  0x35c5bc23, --  528 sd   x28, 856(a1)
  0x60050513, --  529 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  530 ld   x7, 8(x10)   -- row 54
  0x43f3de13, --  531 srai x28, x7, 63
  0x3675b023, --  532 sd   x7, 864(a1)
  0x37c5b423, --  533 sd   x28, 872(a1)
  0x20853383, --  534 ld   x7, 520(x10)   -- row 55
  0x43f3de13, --  535 srai x28, x7, 63
  0x3675b823, --  536 sd   x7, 880(a1)
  0x37c5bc23, --  537 sd   x28, 888(a1)
  0x40853383, --  538 ld   x7, 1032(x10)   -- row 56
  0x43f3de13, --  539 srai x28, x7, 63
  0x3875b023, --  540 sd   x7, 896(a1)
  0x39c5b423, --  541 sd   x28, 904(a1)
  0x60050513, --  542 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  543 ld   x7, 8(x10)   -- row 57
  0x43f3de13, --  544 srai x28, x7, 63
  0x3875b823, --  545 sd   x7, 912(a1)
  0x39c5bc23, --  546 sd   x28, 920(a1)
  0x20853383, --  547 ld   x7, 520(x10)   -- row 58
  0x43f3de13, --  548 srai x28, x7, 63
  0x3a75b023, --  549 sd   x7, 928(a1)
  0x3bc5b423, --  550 sd   x28, 936(a1)
  0x40853383, --  551 ld   x7, 1032(x10)   -- row 59
  0x43f3de13, --  552 srai x28, x7, 63
  0x3a75b823, --  553 sd   x7, 944(a1)
  0x3bc5bc23, --  554 sd   x28, 952(a1)
  0x60050513, --  555 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  556 ld   x7, 8(x10)   -- row 60
  0x43f3de13, --  557 srai x28, x7, 63
  0x3c75b023, --  558 sd   x7, 960(a1)
  0x3dc5b423, --  559 sd   x28, 968(a1)
  0x20853383, --  560 ld   x7, 520(x10)   -- row 61
  0x43f3de13, --  561 srai x28, x7, 63
  0x3c75b823, --  562 sd   x7, 976(a1)
  0x3dc5bc23, --  563 sd   x28, 984(a1)
  0x40853383, --  564 ld   x7, 1032(x10)   -- row 62
  0x43f3de13, --  565 srai x28, x7, 63
  0x3e75b023, --  566 sd   x7, 992(a1)
  0x3fc5b423, --  567 sd   x28, 1000(a1)
  0x60050513, --  568 addi a0, a0, 1536         -- three rows of stride 512
  0x00853383, --  569 ld   x7, 8(x10)   -- row 63
  0x43f3de13, --  570 srai x28, x7, 63
  0x3e75b823, --  571 sd   x7, 1008(a1)
  0x3fc5bc23, --  572 sd   x28, 1016(a1)
  0x00000513, --  573 addi a0, x0, 0
  0x00000073, --  574 ecall
  0x03f00f13, --  575 addi x30, x0, 63
  0x45e66663, --  576 bltu a2, x30, +1100   -- k < 63: next test
  0x00853383, --  577 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --  578 srai x28, x7, 63
  0x0075b023, --  579 sd   x7, 0(a1)
  0x01c5b423, --  580 sd   x28, 8(a1)
  0x20053383, --  581 ld   x7, 512(x10)   -- row 1
  0x43f3de13, --  582 srai x28, x7, 63
  0x0075b823, --  583 sd   x7, 16(a1)
  0x01c5bc23, --  584 sd   x28, 24(a1)
  0x3f853383, --  585 ld   x7, 1016(x10)   -- row 2
  0x43f3de13, --  586 srai x28, x7, 63
  0x0275b023, --  587 sd   x7, 32(a1)
  0x03c5b423, --  588 sd   x28, 40(a1)
  0x5e850513, --  589 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  590 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --  591 srai x28, x7, 63
  0x0275b823, --  592 sd   x7, 48(a1)
  0x03c5bc23, --  593 sd   x28, 56(a1)
  0x20053383, --  594 ld   x7, 512(x10)   -- row 4
  0x43f3de13, --  595 srai x28, x7, 63
  0x0475b023, --  596 sd   x7, 64(a1)
  0x05c5b423, --  597 sd   x28, 72(a1)
  0x3f853383, --  598 ld   x7, 1016(x10)   -- row 5
  0x43f3de13, --  599 srai x28, x7, 63
  0x0475b823, --  600 sd   x7, 80(a1)
  0x05c5bc23, --  601 sd   x28, 88(a1)
  0x5e850513, --  602 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  603 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --  604 srai x28, x7, 63
  0x0675b023, --  605 sd   x7, 96(a1)
  0x07c5b423, --  606 sd   x28, 104(a1)
  0x20053383, --  607 ld   x7, 512(x10)   -- row 7
  0x43f3de13, --  608 srai x28, x7, 63
  0x0675b823, --  609 sd   x7, 112(a1)
  0x07c5bc23, --  610 sd   x28, 120(a1)
  0x3f853383, --  611 ld   x7, 1016(x10)   -- row 8
  0x43f3de13, --  612 srai x28, x7, 63
  0x0875b023, --  613 sd   x7, 128(a1)
  0x09c5b423, --  614 sd   x28, 136(a1)
  0x5e850513, --  615 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  616 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --  617 srai x28, x7, 63
  0x0875b823, --  618 sd   x7, 144(a1)
  0x09c5bc23, --  619 sd   x28, 152(a1)
  0x20053383, --  620 ld   x7, 512(x10)   -- row 10
  0x43f3de13, --  621 srai x28, x7, 63
  0x0a75b023, --  622 sd   x7, 160(a1)
  0x0bc5b423, --  623 sd   x28, 168(a1)
  0x3f853383, --  624 ld   x7, 1016(x10)   -- row 11
  0x43f3de13, --  625 srai x28, x7, 63
  0x0a75b823, --  626 sd   x7, 176(a1)
  0x0bc5bc23, --  627 sd   x28, 184(a1)
  0x5e850513, --  628 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  629 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  630 srai x28, x7, 63
  0x0c75b023, --  631 sd   x7, 192(a1)
  0x0dc5b423, --  632 sd   x28, 200(a1)
  0x20053383, --  633 ld   x7, 512(x10)   -- row 13
  0x43f3de13, --  634 srai x28, x7, 63
  0x0c75b823, --  635 sd   x7, 208(a1)
  0x0dc5bc23, --  636 sd   x28, 216(a1)
  0x3f853383, --  637 ld   x7, 1016(x10)   -- row 14
  0x43f3de13, --  638 srai x28, x7, 63
  0x0e75b023, --  639 sd   x7, 224(a1)
  0x0fc5b423, --  640 sd   x28, 232(a1)
  0x5e850513, --  641 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  642 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --  643 srai x28, x7, 63
  0x0e75b823, --  644 sd   x7, 240(a1)
  0x0fc5bc23, --  645 sd   x28, 248(a1)
  0x20053383, --  646 ld   x7, 512(x10)   -- row 16
  0x43f3de13, --  647 srai x28, x7, 63
  0x1075b023, --  648 sd   x7, 256(a1)
  0x11c5b423, --  649 sd   x28, 264(a1)
  0x3f853383, --  650 ld   x7, 1016(x10)   -- row 17
  0x43f3de13, --  651 srai x28, x7, 63
  0x1075b823, --  652 sd   x7, 272(a1)
  0x11c5bc23, --  653 sd   x28, 280(a1)
  0x5e850513, --  654 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  655 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --  656 srai x28, x7, 63
  0x1275b023, --  657 sd   x7, 288(a1)
  0x13c5b423, --  658 sd   x28, 296(a1)
  0x20053383, --  659 ld   x7, 512(x10)   -- row 19
  0x43f3de13, --  660 srai x28, x7, 63
  0x1275b823, --  661 sd   x7, 304(a1)
  0x13c5bc23, --  662 sd   x28, 312(a1)
  0x3f853383, --  663 ld   x7, 1016(x10)   -- row 20
  0x43f3de13, --  664 srai x28, x7, 63
  0x1475b023, --  665 sd   x7, 320(a1)
  0x15c5b423, --  666 sd   x28, 328(a1)
  0x5e850513, --  667 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  668 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  669 srai x28, x7, 63
  0x1475b823, --  670 sd   x7, 336(a1)
  0x15c5bc23, --  671 sd   x28, 344(a1)
  0x20053383, --  672 ld   x7, 512(x10)   -- row 22
  0x43f3de13, --  673 srai x28, x7, 63
  0x1675b023, --  674 sd   x7, 352(a1)
  0x17c5b423, --  675 sd   x28, 360(a1)
  0x3f853383, --  676 ld   x7, 1016(x10)   -- row 23
  0x43f3de13, --  677 srai x28, x7, 63
  0x1675b823, --  678 sd   x7, 368(a1)
  0x17c5bc23, --  679 sd   x28, 376(a1)
  0x5e850513, --  680 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  681 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  682 srai x28, x7, 63
  0x1875b023, --  683 sd   x7, 384(a1)
  0x19c5b423, --  684 sd   x28, 392(a1)
  0x20053383, --  685 ld   x7, 512(x10)   -- row 25
  0x43f3de13, --  686 srai x28, x7, 63
  0x1875b823, --  687 sd   x7, 400(a1)
  0x19c5bc23, --  688 sd   x28, 408(a1)
  0x3f853383, --  689 ld   x7, 1016(x10)   -- row 26
  0x43f3de13, --  690 srai x28, x7, 63
  0x1a75b023, --  691 sd   x7, 416(a1)
  0x1bc5b423, --  692 sd   x28, 424(a1)
  0x5e850513, --  693 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  694 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  695 srai x28, x7, 63
  0x1a75b823, --  696 sd   x7, 432(a1)
  0x1bc5bc23, --  697 sd   x28, 440(a1)
  0x20053383, --  698 ld   x7, 512(x10)   -- row 28
  0x43f3de13, --  699 srai x28, x7, 63
  0x1c75b023, --  700 sd   x7, 448(a1)
  0x1dc5b423, --  701 sd   x28, 456(a1)
  0x3f853383, --  702 ld   x7, 1016(x10)   -- row 29
  0x43f3de13, --  703 srai x28, x7, 63
  0x1c75b823, --  704 sd   x7, 464(a1)
  0x1dc5bc23, --  705 sd   x28, 472(a1)
  0x5e850513, --  706 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  707 ld   x7, 8(x10)   -- row 30
  0x43f3de13, --  708 srai x28, x7, 63
  0x1e75b023, --  709 sd   x7, 480(a1)
  0x1fc5b423, --  710 sd   x28, 488(a1)
  0x20053383, --  711 ld   x7, 512(x10)   -- row 31
  0x43f3de13, --  712 srai x28, x7, 63
  0x1e75b823, --  713 sd   x7, 496(a1)
  0x1fc5bc23, --  714 sd   x28, 504(a1)
  0x3f853383, --  715 ld   x7, 1016(x10)   -- row 32
  0x43f3de13, --  716 srai x28, x7, 63
  0x2075b023, --  717 sd   x7, 512(a1)
  0x21c5b423, --  718 sd   x28, 520(a1)
  0x5e850513, --  719 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  720 ld   x7, 8(x10)   -- row 33
  0x43f3de13, --  721 srai x28, x7, 63
  0x2075b823, --  722 sd   x7, 528(a1)
  0x21c5bc23, --  723 sd   x28, 536(a1)
  0x20053383, --  724 ld   x7, 512(x10)   -- row 34
  0x43f3de13, --  725 srai x28, x7, 63
  0x2275b023, --  726 sd   x7, 544(a1)
  0x23c5b423, --  727 sd   x28, 552(a1)
  0x3f853383, --  728 ld   x7, 1016(x10)   -- row 35
  0x43f3de13, --  729 srai x28, x7, 63
  0x2275b823, --  730 sd   x7, 560(a1)
  0x23c5bc23, --  731 sd   x28, 568(a1)
  0x5e850513, --  732 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  733 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  734 srai x28, x7, 63
  0x2475b023, --  735 sd   x7, 576(a1)
  0x25c5b423, --  736 sd   x28, 584(a1)
  0x20053383, --  737 ld   x7, 512(x10)   -- row 37
  0x43f3de13, --  738 srai x28, x7, 63
  0x2475b823, --  739 sd   x7, 592(a1)
  0x25c5bc23, --  740 sd   x28, 600(a1)
  0x3f853383, --  741 ld   x7, 1016(x10)   -- row 38
  0x43f3de13, --  742 srai x28, x7, 63
  0x2675b023, --  743 sd   x7, 608(a1)
  0x27c5b423, --  744 sd   x28, 616(a1)
  0x5e850513, --  745 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  746 ld   x7, 8(x10)   -- row 39
  0x43f3de13, --  747 srai x28, x7, 63
  0x2675b823, --  748 sd   x7, 624(a1)
  0x27c5bc23, --  749 sd   x28, 632(a1)
  0x20053383, --  750 ld   x7, 512(x10)   -- row 40
  0x43f3de13, --  751 srai x28, x7, 63
  0x2875b023, --  752 sd   x7, 640(a1)
  0x29c5b423, --  753 sd   x28, 648(a1)
  0x3f853383, --  754 ld   x7, 1016(x10)   -- row 41
  0x43f3de13, --  755 srai x28, x7, 63
  0x2875b823, --  756 sd   x7, 656(a1)
  0x29c5bc23, --  757 sd   x28, 664(a1)
  0x5e850513, --  758 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  759 ld   x7, 8(x10)   -- row 42
  0x43f3de13, --  760 srai x28, x7, 63
  0x2a75b023, --  761 sd   x7, 672(a1)
  0x2bc5b423, --  762 sd   x28, 680(a1)
  0x20053383, --  763 ld   x7, 512(x10)   -- row 43
  0x43f3de13, --  764 srai x28, x7, 63
  0x2a75b823, --  765 sd   x7, 688(a1)
  0x2bc5bc23, --  766 sd   x28, 696(a1)
  0x3f853383, --  767 ld   x7, 1016(x10)   -- row 44
  0x43f3de13, --  768 srai x28, x7, 63
  0x2c75b023, --  769 sd   x7, 704(a1)
  0x2dc5b423, --  770 sd   x28, 712(a1)
  0x5e850513, --  771 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  772 ld   x7, 8(x10)   -- row 45
  0x43f3de13, --  773 srai x28, x7, 63
  0x2c75b823, --  774 sd   x7, 720(a1)
  0x2dc5bc23, --  775 sd   x28, 728(a1)
  0x20053383, --  776 ld   x7, 512(x10)   -- row 46
  0x43f3de13, --  777 srai x28, x7, 63
  0x2e75b023, --  778 sd   x7, 736(a1)
  0x2fc5b423, --  779 sd   x28, 744(a1)
  0x3f853383, --  780 ld   x7, 1016(x10)   -- row 47
  0x43f3de13, --  781 srai x28, x7, 63
  0x2e75b823, --  782 sd   x7, 752(a1)
  0x2fc5bc23, --  783 sd   x28, 760(a1)
  0x5e850513, --  784 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  785 ld   x7, 8(x10)   -- row 48
  0x43f3de13, --  786 srai x28, x7, 63
  0x3075b023, --  787 sd   x7, 768(a1)
  0x31c5b423, --  788 sd   x28, 776(a1)
  0x20053383, --  789 ld   x7, 512(x10)   -- row 49
  0x43f3de13, --  790 srai x28, x7, 63
  0x3075b823, --  791 sd   x7, 784(a1)
  0x31c5bc23, --  792 sd   x28, 792(a1)
  0x3f853383, --  793 ld   x7, 1016(x10)   -- row 50
  0x43f3de13, --  794 srai x28, x7, 63
  0x3275b023, --  795 sd   x7, 800(a1)
  0x33c5b423, --  796 sd   x28, 808(a1)
  0x5e850513, --  797 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  798 ld   x7, 8(x10)   -- row 51
  0x43f3de13, --  799 srai x28, x7, 63
  0x3275b823, --  800 sd   x7, 816(a1)
  0x33c5bc23, --  801 sd   x28, 824(a1)
  0x20053383, --  802 ld   x7, 512(x10)   -- row 52
  0x43f3de13, --  803 srai x28, x7, 63
  0x3475b023, --  804 sd   x7, 832(a1)
  0x35c5b423, --  805 sd   x28, 840(a1)
  0x3f853383, --  806 ld   x7, 1016(x10)   -- row 53
  0x43f3de13, --  807 srai x28, x7, 63
  0x3475b823, --  808 sd   x7, 848(a1)
  0x35c5bc23, --  809 sd   x28, 856(a1)
  0x5e850513, --  810 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  811 ld   x7, 8(x10)   -- row 54
  0x43f3de13, --  812 srai x28, x7, 63
  0x3675b023, --  813 sd   x7, 864(a1)
  0x37c5b423, --  814 sd   x28, 872(a1)
  0x20053383, --  815 ld   x7, 512(x10)   -- row 55
  0x43f3de13, --  816 srai x28, x7, 63
  0x3675b823, --  817 sd   x7, 880(a1)
  0x37c5bc23, --  818 sd   x28, 888(a1)
  0x3f853383, --  819 ld   x7, 1016(x10)   -- row 56
  0x43f3de13, --  820 srai x28, x7, 63
  0x3875b023, --  821 sd   x7, 896(a1)
  0x39c5b423, --  822 sd   x28, 904(a1)
  0x5e850513, --  823 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  824 ld   x7, 8(x10)   -- row 57
  0x43f3de13, --  825 srai x28, x7, 63
  0x3875b823, --  826 sd   x7, 912(a1)
  0x39c5bc23, --  827 sd   x28, 920(a1)
  0x20053383, --  828 ld   x7, 512(x10)   -- row 58
  0x43f3de13, --  829 srai x28, x7, 63
  0x3a75b023, --  830 sd   x7, 928(a1)
  0x3bc5b423, --  831 sd   x28, 936(a1)
  0x3f853383, --  832 ld   x7, 1016(x10)   -- row 59
  0x43f3de13, --  833 srai x28, x7, 63
  0x3a75b823, --  834 sd   x7, 944(a1)
  0x3bc5bc23, --  835 sd   x28, 952(a1)
  0x5e850513, --  836 addi a0, a0, 1512         -- three rows of stride 504
  0x00853383, --  837 ld   x7, 8(x10)   -- row 60
  0x43f3de13, --  838 srai x28, x7, 63
  0x3c75b023, --  839 sd   x7, 960(a1)
  0x3dc5b423, --  840 sd   x28, 968(a1)
  0x20053383, --  841 ld   x7, 512(x10)   -- row 61
  0x43f3de13, --  842 srai x28, x7, 63
  0x3c75b823, --  843 sd   x7, 976(a1)
  0x3dc5bc23, --  844 sd   x28, 984(a1)
  0x3f853383, --  845 ld   x7, 1016(x10)   -- row 62
  0x43f3de13, --  846 srai x28, x7, 63
  0x3e75b023, --  847 sd   x7, 992(a1)
  0x3fc5b423, --  848 sd   x28, 1000(a1)
  0x00000513, --  849 addi a0, x0, 0
  0x00000073, --  850 ecall
  0x03e00f13, --  851 addi x30, x0, 62
  0x43e66e63, --  852 bltu a2, x30, +1084   -- k < 62: next test
  0x00853383, --  853 ld   x7, 8(x10)   -- row 0
  0x43f3de13, --  854 srai x28, x7, 63
  0x0075b023, --  855 sd   x7, 0(a1)
  0x01c5b423, --  856 sd   x28, 8(a1)
  0x1f853383, --  857 ld   x7, 504(x10)   -- row 1
  0x43f3de13, --  858 srai x28, x7, 63
  0x0075b823, --  859 sd   x7, 16(a1)
  0x01c5bc23, --  860 sd   x28, 24(a1)
  0x3e853383, --  861 ld   x7, 1000(x10)   -- row 2
  0x43f3de13, --  862 srai x28, x7, 63
  0x0275b023, --  863 sd   x7, 32(a1)
  0x03c5b423, --  864 sd   x28, 40(a1)
  0x5d050513, --  865 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  866 ld   x7, 8(x10)   -- row 3
  0x43f3de13, --  867 srai x28, x7, 63
  0x0275b823, --  868 sd   x7, 48(a1)
  0x03c5bc23, --  869 sd   x28, 56(a1)
  0x1f853383, --  870 ld   x7, 504(x10)   -- row 4
  0x43f3de13, --  871 srai x28, x7, 63
  0x0475b023, --  872 sd   x7, 64(a1)
  0x05c5b423, --  873 sd   x28, 72(a1)
  0x3e853383, --  874 ld   x7, 1000(x10)   -- row 5
  0x43f3de13, --  875 srai x28, x7, 63
  0x0475b823, --  876 sd   x7, 80(a1)
  0x05c5bc23, --  877 sd   x28, 88(a1)
  0x5d050513, --  878 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  879 ld   x7, 8(x10)   -- row 6
  0x43f3de13, --  880 srai x28, x7, 63
  0x0675b023, --  881 sd   x7, 96(a1)
  0x07c5b423, --  882 sd   x28, 104(a1)
  0x1f853383, --  883 ld   x7, 504(x10)   -- row 7
  0x43f3de13, --  884 srai x28, x7, 63
  0x0675b823, --  885 sd   x7, 112(a1)
  0x07c5bc23, --  886 sd   x28, 120(a1)
  0x3e853383, --  887 ld   x7, 1000(x10)   -- row 8
  0x43f3de13, --  888 srai x28, x7, 63
  0x0875b023, --  889 sd   x7, 128(a1)
  0x09c5b423, --  890 sd   x28, 136(a1)
  0x5d050513, --  891 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  892 ld   x7, 8(x10)   -- row 9
  0x43f3de13, --  893 srai x28, x7, 63
  0x0875b823, --  894 sd   x7, 144(a1)
  0x09c5bc23, --  895 sd   x28, 152(a1)
  0x1f853383, --  896 ld   x7, 504(x10)   -- row 10
  0x43f3de13, --  897 srai x28, x7, 63
  0x0a75b023, --  898 sd   x7, 160(a1)
  0x0bc5b423, --  899 sd   x28, 168(a1)
  0x3e853383, --  900 ld   x7, 1000(x10)   -- row 11
  0x43f3de13, --  901 srai x28, x7, 63
  0x0a75b823, --  902 sd   x7, 176(a1)
  0x0bc5bc23, --  903 sd   x28, 184(a1)
  0x5d050513, --  904 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  905 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  906 srai x28, x7, 63
  0x0c75b023, --  907 sd   x7, 192(a1)
  0x0dc5b423, --  908 sd   x28, 200(a1)
  0x1f853383, --  909 ld   x7, 504(x10)   -- row 13
  0x43f3de13, --  910 srai x28, x7, 63
  0x0c75b823, --  911 sd   x7, 208(a1)
  0x0dc5bc23, --  912 sd   x28, 216(a1)
  0x3e853383, --  913 ld   x7, 1000(x10)   -- row 14
  0x43f3de13, --  914 srai x28, x7, 63
  0x0e75b023, --  915 sd   x7, 224(a1)
  0x0fc5b423, --  916 sd   x28, 232(a1)
  0x5d050513, --  917 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  918 ld   x7, 8(x10)   -- row 15
  0x43f3de13, --  919 srai x28, x7, 63
  0x0e75b823, --  920 sd   x7, 240(a1)
  0x0fc5bc23, --  921 sd   x28, 248(a1)
  0x1f853383, --  922 ld   x7, 504(x10)   -- row 16
  0x43f3de13, --  923 srai x28, x7, 63
  0x1075b023, --  924 sd   x7, 256(a1)
  0x11c5b423, --  925 sd   x28, 264(a1)
  0x3e853383, --  926 ld   x7, 1000(x10)   -- row 17
  0x43f3de13, --  927 srai x28, x7, 63
  0x1075b823, --  928 sd   x7, 272(a1)
  0x11c5bc23, --  929 sd   x28, 280(a1)
  0x5d050513, --  930 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  931 ld   x7, 8(x10)   -- row 18
  0x43f3de13, --  932 srai x28, x7, 63
  0x1275b023, --  933 sd   x7, 288(a1)
  0x13c5b423, --  934 sd   x28, 296(a1)
  0x1f853383, --  935 ld   x7, 504(x10)   -- row 19
  0x43f3de13, --  936 srai x28, x7, 63
  0x1275b823, --  937 sd   x7, 304(a1)
  0x13c5bc23, --  938 sd   x28, 312(a1)
  0x3e853383, --  939 ld   x7, 1000(x10)   -- row 20
  0x43f3de13, --  940 srai x28, x7, 63
  0x1475b023, --  941 sd   x7, 320(a1)
  0x15c5b423, --  942 sd   x28, 328(a1)
  0x5d050513, --  943 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  944 ld   x7, 8(x10)   -- row 21
  0x43f3de13, --  945 srai x28, x7, 63
  0x1475b823, --  946 sd   x7, 336(a1)
  0x15c5bc23, --  947 sd   x28, 344(a1)
  0x1f853383, --  948 ld   x7, 504(x10)   -- row 22
  0x43f3de13, --  949 srai x28, x7, 63
  0x1675b023, --  950 sd   x7, 352(a1)
  0x17c5b423, --  951 sd   x28, 360(a1)
  0x3e853383, --  952 ld   x7, 1000(x10)   -- row 23
  0x43f3de13, --  953 srai x28, x7, 63
  0x1675b823, --  954 sd   x7, 368(a1)
  0x17c5bc23, --  955 sd   x28, 376(a1)
  0x5d050513, --  956 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  957 ld   x7, 8(x10)   -- row 24
  0x43f3de13, --  958 srai x28, x7, 63
  0x1875b023, --  959 sd   x7, 384(a1)
  0x19c5b423, --  960 sd   x28, 392(a1)
  0x1f853383, --  961 ld   x7, 504(x10)   -- row 25
  0x43f3de13, --  962 srai x28, x7, 63
  0x1875b823, --  963 sd   x7, 400(a1)
  0x19c5bc23, --  964 sd   x28, 408(a1)
  0x3e853383, --  965 ld   x7, 1000(x10)   -- row 26
  0x43f3de13, --  966 srai x28, x7, 63
  0x1a75b023, --  967 sd   x7, 416(a1)
  0x1bc5b423, --  968 sd   x28, 424(a1)
  0x5d050513, --  969 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  970 ld   x7, 8(x10)   -- row 27
  0x43f3de13, --  971 srai x28, x7, 63
  0x1a75b823, --  972 sd   x7, 432(a1)
  0x1bc5bc23, --  973 sd   x28, 440(a1)
  0x1f853383, --  974 ld   x7, 504(x10)   -- row 28
  0x43f3de13, --  975 srai x28, x7, 63
  0x1c75b023, --  976 sd   x7, 448(a1)
  0x1dc5b423, --  977 sd   x28, 456(a1)
  0x3e853383, --  978 ld   x7, 1000(x10)   -- row 29
  0x43f3de13, --  979 srai x28, x7, 63
  0x1c75b823, --  980 sd   x7, 464(a1)
  0x1dc5bc23, --  981 sd   x28, 472(a1)
  0x5d050513, --  982 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  983 ld   x7, 8(x10)   -- row 30
  0x43f3de13, --  984 srai x28, x7, 63
  0x1e75b023, --  985 sd   x7, 480(a1)
  0x1fc5b423, --  986 sd   x28, 488(a1)
  0x1f853383, --  987 ld   x7, 504(x10)   -- row 31
  0x43f3de13, --  988 srai x28, x7, 63
  0x1e75b823, --  989 sd   x7, 496(a1)
  0x1fc5bc23, --  990 sd   x28, 504(a1)
  0x3e853383, --  991 ld   x7, 1000(x10)   -- row 32
  0x43f3de13, --  992 srai x28, x7, 63
  0x2075b023, --  993 sd   x7, 512(a1)
  0x21c5b423, --  994 sd   x28, 520(a1)
  0x5d050513, --  995 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, --  996 ld   x7, 8(x10)   -- row 33
  0x43f3de13, --  997 srai x28, x7, 63
  0x2075b823, --  998 sd   x7, 528(a1)
  0x21c5bc23, --  999 sd   x28, 536(a1)
  0x1f853383, -- 1000 ld   x7, 504(x10)   -- row 34
  0x43f3de13, -- 1001 srai x28, x7, 63
  0x2275b023, -- 1002 sd   x7, 544(a1)
  0x23c5b423, -- 1003 sd   x28, 552(a1)
  0x3e853383, -- 1004 ld   x7, 1000(x10)   -- row 35
  0x43f3de13, -- 1005 srai x28, x7, 63
  0x2275b823, -- 1006 sd   x7, 560(a1)
  0x23c5bc23, -- 1007 sd   x28, 568(a1)
  0x5d050513, -- 1008 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1009 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1010 srai x28, x7, 63
  0x2475b023, -- 1011 sd   x7, 576(a1)
  0x25c5b423, -- 1012 sd   x28, 584(a1)
  0x1f853383, -- 1013 ld   x7, 504(x10)   -- row 37
  0x43f3de13, -- 1014 srai x28, x7, 63
  0x2475b823, -- 1015 sd   x7, 592(a1)
  0x25c5bc23, -- 1016 sd   x28, 600(a1)
  0x3e853383, -- 1017 ld   x7, 1000(x10)   -- row 38
  0x43f3de13, -- 1018 srai x28, x7, 63
  0x2675b023, -- 1019 sd   x7, 608(a1)
  0x27c5b423, -- 1020 sd   x28, 616(a1)
  0x5d050513, -- 1021 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1022 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 1023 srai x28, x7, 63
  0x2675b823, -- 1024 sd   x7, 624(a1)
  0x27c5bc23, -- 1025 sd   x28, 632(a1)
  0x1f853383, -- 1026 ld   x7, 504(x10)   -- row 40
  0x43f3de13, -- 1027 srai x28, x7, 63
  0x2875b023, -- 1028 sd   x7, 640(a1)
  0x29c5b423, -- 1029 sd   x28, 648(a1)
  0x3e853383, -- 1030 ld   x7, 1000(x10)   -- row 41
  0x43f3de13, -- 1031 srai x28, x7, 63
  0x2875b823, -- 1032 sd   x7, 656(a1)
  0x29c5bc23, -- 1033 sd   x28, 664(a1)
  0x5d050513, -- 1034 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1035 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 1036 srai x28, x7, 63
  0x2a75b023, -- 1037 sd   x7, 672(a1)
  0x2bc5b423, -- 1038 sd   x28, 680(a1)
  0x1f853383, -- 1039 ld   x7, 504(x10)   -- row 43
  0x43f3de13, -- 1040 srai x28, x7, 63
  0x2a75b823, -- 1041 sd   x7, 688(a1)
  0x2bc5bc23, -- 1042 sd   x28, 696(a1)
  0x3e853383, -- 1043 ld   x7, 1000(x10)   -- row 44
  0x43f3de13, -- 1044 srai x28, x7, 63
  0x2c75b023, -- 1045 sd   x7, 704(a1)
  0x2dc5b423, -- 1046 sd   x28, 712(a1)
  0x5d050513, -- 1047 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1048 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 1049 srai x28, x7, 63
  0x2c75b823, -- 1050 sd   x7, 720(a1)
  0x2dc5bc23, -- 1051 sd   x28, 728(a1)
  0x1f853383, -- 1052 ld   x7, 504(x10)   -- row 46
  0x43f3de13, -- 1053 srai x28, x7, 63
  0x2e75b023, -- 1054 sd   x7, 736(a1)
  0x2fc5b423, -- 1055 sd   x28, 744(a1)
  0x3e853383, -- 1056 ld   x7, 1000(x10)   -- row 47
  0x43f3de13, -- 1057 srai x28, x7, 63
  0x2e75b823, -- 1058 sd   x7, 752(a1)
  0x2fc5bc23, -- 1059 sd   x28, 760(a1)
  0x5d050513, -- 1060 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1061 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 1062 srai x28, x7, 63
  0x3075b023, -- 1063 sd   x7, 768(a1)
  0x31c5b423, -- 1064 sd   x28, 776(a1)
  0x1f853383, -- 1065 ld   x7, 504(x10)   -- row 49
  0x43f3de13, -- 1066 srai x28, x7, 63
  0x3075b823, -- 1067 sd   x7, 784(a1)
  0x31c5bc23, -- 1068 sd   x28, 792(a1)
  0x3e853383, -- 1069 ld   x7, 1000(x10)   -- row 50
  0x43f3de13, -- 1070 srai x28, x7, 63
  0x3275b023, -- 1071 sd   x7, 800(a1)
  0x33c5b423, -- 1072 sd   x28, 808(a1)
  0x5d050513, -- 1073 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1074 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 1075 srai x28, x7, 63
  0x3275b823, -- 1076 sd   x7, 816(a1)
  0x33c5bc23, -- 1077 sd   x28, 824(a1)
  0x1f853383, -- 1078 ld   x7, 504(x10)   -- row 52
  0x43f3de13, -- 1079 srai x28, x7, 63
  0x3475b023, -- 1080 sd   x7, 832(a1)
  0x35c5b423, -- 1081 sd   x28, 840(a1)
  0x3e853383, -- 1082 ld   x7, 1000(x10)   -- row 53
  0x43f3de13, -- 1083 srai x28, x7, 63
  0x3475b823, -- 1084 sd   x7, 848(a1)
  0x35c5bc23, -- 1085 sd   x28, 856(a1)
  0x5d050513, -- 1086 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1087 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 1088 srai x28, x7, 63
  0x3675b023, -- 1089 sd   x7, 864(a1)
  0x37c5b423, -- 1090 sd   x28, 872(a1)
  0x1f853383, -- 1091 ld   x7, 504(x10)   -- row 55
  0x43f3de13, -- 1092 srai x28, x7, 63
  0x3675b823, -- 1093 sd   x7, 880(a1)
  0x37c5bc23, -- 1094 sd   x28, 888(a1)
  0x3e853383, -- 1095 ld   x7, 1000(x10)   -- row 56
  0x43f3de13, -- 1096 srai x28, x7, 63
  0x3875b023, -- 1097 sd   x7, 896(a1)
  0x39c5b423, -- 1098 sd   x28, 904(a1)
  0x5d050513, -- 1099 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1100 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 1101 srai x28, x7, 63
  0x3875b823, -- 1102 sd   x7, 912(a1)
  0x39c5bc23, -- 1103 sd   x28, 920(a1)
  0x1f853383, -- 1104 ld   x7, 504(x10)   -- row 58
  0x43f3de13, -- 1105 srai x28, x7, 63
  0x3a75b023, -- 1106 sd   x7, 928(a1)
  0x3bc5b423, -- 1107 sd   x28, 936(a1)
  0x3e853383, -- 1108 ld   x7, 1000(x10)   -- row 59
  0x43f3de13, -- 1109 srai x28, x7, 63
  0x3a75b823, -- 1110 sd   x7, 944(a1)
  0x3bc5bc23, -- 1111 sd   x28, 952(a1)
  0x5d050513, -- 1112 addi a0, a0, 1488         -- three rows of stride 496
  0x00853383, -- 1113 ld   x7, 8(x10)   -- row 60
  0x43f3de13, -- 1114 srai x28, x7, 63
  0x3c75b023, -- 1115 sd   x7, 960(a1)
  0x3dc5b423, -- 1116 sd   x28, 968(a1)
  0x1f853383, -- 1117 ld   x7, 504(x10)   -- row 61
  0x43f3de13, -- 1118 srai x28, x7, 63
  0x3c75b823, -- 1119 sd   x7, 976(a1)
  0x3dc5bc23, -- 1120 sd   x28, 984(a1)
  0x00000513, -- 1121 addi a0, x0, 0
  0x00000073, -- 1122 ecall
  0x03d00f13, -- 1123 addi x30, x0, 61
  0x43e66663, -- 1124 bltu a2, x30, +1068   -- k < 61: next test
  0x00853383, -- 1125 ld   x7, 8(x10)   -- row 0
  0x43f3de13, -- 1126 srai x28, x7, 63
  0x0075b023, -- 1127 sd   x7, 0(a1)
  0x01c5b423, -- 1128 sd   x28, 8(a1)
  0x1f053383, -- 1129 ld   x7, 496(x10)   -- row 1
  0x43f3de13, -- 1130 srai x28, x7, 63
  0x0075b823, -- 1131 sd   x7, 16(a1)
  0x01c5bc23, -- 1132 sd   x28, 24(a1)
  0x3d853383, -- 1133 ld   x7, 984(x10)   -- row 2
  0x43f3de13, -- 1134 srai x28, x7, 63
  0x0275b023, -- 1135 sd   x7, 32(a1)
  0x03c5b423, -- 1136 sd   x28, 40(a1)
  0x5b850513, -- 1137 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1138 ld   x7, 8(x10)   -- row 3
  0x43f3de13, -- 1139 srai x28, x7, 63
  0x0275b823, -- 1140 sd   x7, 48(a1)
  0x03c5bc23, -- 1141 sd   x28, 56(a1)
  0x1f053383, -- 1142 ld   x7, 496(x10)   -- row 4
  0x43f3de13, -- 1143 srai x28, x7, 63
  0x0475b023, -- 1144 sd   x7, 64(a1)
  0x05c5b423, -- 1145 sd   x28, 72(a1)
  0x3d853383, -- 1146 ld   x7, 984(x10)   -- row 5
  0x43f3de13, -- 1147 srai x28, x7, 63
  0x0475b823, -- 1148 sd   x7, 80(a1)
  0x05c5bc23, -- 1149 sd   x28, 88(a1)
  0x5b850513, -- 1150 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1151 ld   x7, 8(x10)   -- row 6
  0x43f3de13, -- 1152 srai x28, x7, 63
  0x0675b023, -- 1153 sd   x7, 96(a1)
  0x07c5b423, -- 1154 sd   x28, 104(a1)
  0x1f053383, -- 1155 ld   x7, 496(x10)   -- row 7
  0x43f3de13, -- 1156 srai x28, x7, 63
  0x0675b823, -- 1157 sd   x7, 112(a1)
  0x07c5bc23, -- 1158 sd   x28, 120(a1)
  0x3d853383, -- 1159 ld   x7, 984(x10)   -- row 8
  0x43f3de13, -- 1160 srai x28, x7, 63
  0x0875b023, -- 1161 sd   x7, 128(a1)
  0x09c5b423, -- 1162 sd   x28, 136(a1)
  0x5b850513, -- 1163 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1164 ld   x7, 8(x10)   -- row 9
  0x43f3de13, -- 1165 srai x28, x7, 63
  0x0875b823, -- 1166 sd   x7, 144(a1)
  0x09c5bc23, -- 1167 sd   x28, 152(a1)
  0x1f053383, -- 1168 ld   x7, 496(x10)   -- row 10
  0x43f3de13, -- 1169 srai x28, x7, 63
  0x0a75b023, -- 1170 sd   x7, 160(a1)
  0x0bc5b423, -- 1171 sd   x28, 168(a1)
  0x3d853383, -- 1172 ld   x7, 984(x10)   -- row 11
  0x43f3de13, -- 1173 srai x28, x7, 63
  0x0a75b823, -- 1174 sd   x7, 176(a1)
  0x0bc5bc23, -- 1175 sd   x28, 184(a1)
  0x5b850513, -- 1176 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1177 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1178 srai x28, x7, 63
  0x0c75b023, -- 1179 sd   x7, 192(a1)
  0x0dc5b423, -- 1180 sd   x28, 200(a1)
  0x1f053383, -- 1181 ld   x7, 496(x10)   -- row 13
  0x43f3de13, -- 1182 srai x28, x7, 63
  0x0c75b823, -- 1183 sd   x7, 208(a1)
  0x0dc5bc23, -- 1184 sd   x28, 216(a1)
  0x3d853383, -- 1185 ld   x7, 984(x10)   -- row 14
  0x43f3de13, -- 1186 srai x28, x7, 63
  0x0e75b023, -- 1187 sd   x7, 224(a1)
  0x0fc5b423, -- 1188 sd   x28, 232(a1)
  0x5b850513, -- 1189 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1190 ld   x7, 8(x10)   -- row 15
  0x43f3de13, -- 1191 srai x28, x7, 63
  0x0e75b823, -- 1192 sd   x7, 240(a1)
  0x0fc5bc23, -- 1193 sd   x28, 248(a1)
  0x1f053383, -- 1194 ld   x7, 496(x10)   -- row 16
  0x43f3de13, -- 1195 srai x28, x7, 63
  0x1075b023, -- 1196 sd   x7, 256(a1)
  0x11c5b423, -- 1197 sd   x28, 264(a1)
  0x3d853383, -- 1198 ld   x7, 984(x10)   -- row 17
  0x43f3de13, -- 1199 srai x28, x7, 63
  0x1075b823, -- 1200 sd   x7, 272(a1)
  0x11c5bc23, -- 1201 sd   x28, 280(a1)
  0x5b850513, -- 1202 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1203 ld   x7, 8(x10)   -- row 18
  0x43f3de13, -- 1204 srai x28, x7, 63
  0x1275b023, -- 1205 sd   x7, 288(a1)
  0x13c5b423, -- 1206 sd   x28, 296(a1)
  0x1f053383, -- 1207 ld   x7, 496(x10)   -- row 19
  0x43f3de13, -- 1208 srai x28, x7, 63
  0x1275b823, -- 1209 sd   x7, 304(a1)
  0x13c5bc23, -- 1210 sd   x28, 312(a1)
  0x3d853383, -- 1211 ld   x7, 984(x10)   -- row 20
  0x43f3de13, -- 1212 srai x28, x7, 63
  0x1475b023, -- 1213 sd   x7, 320(a1)
  0x15c5b423, -- 1214 sd   x28, 328(a1)
  0x5b850513, -- 1215 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1216 ld   x7, 8(x10)   -- row 21
  0x43f3de13, -- 1217 srai x28, x7, 63
  0x1475b823, -- 1218 sd   x7, 336(a1)
  0x15c5bc23, -- 1219 sd   x28, 344(a1)
  0x1f053383, -- 1220 ld   x7, 496(x10)   -- row 22
  0x43f3de13, -- 1221 srai x28, x7, 63
  0x1675b023, -- 1222 sd   x7, 352(a1)
  0x17c5b423, -- 1223 sd   x28, 360(a1)
  0x3d853383, -- 1224 ld   x7, 984(x10)   -- row 23
  0x43f3de13, -- 1225 srai x28, x7, 63
  0x1675b823, -- 1226 sd   x7, 368(a1)
  0x17c5bc23, -- 1227 sd   x28, 376(a1)
  0x5b850513, -- 1228 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1229 ld   x7, 8(x10)   -- row 24
  0x43f3de13, -- 1230 srai x28, x7, 63
  0x1875b023, -- 1231 sd   x7, 384(a1)
  0x19c5b423, -- 1232 sd   x28, 392(a1)
  0x1f053383, -- 1233 ld   x7, 496(x10)   -- row 25
  0x43f3de13, -- 1234 srai x28, x7, 63
  0x1875b823, -- 1235 sd   x7, 400(a1)
  0x19c5bc23, -- 1236 sd   x28, 408(a1)
  0x3d853383, -- 1237 ld   x7, 984(x10)   -- row 26
  0x43f3de13, -- 1238 srai x28, x7, 63
  0x1a75b023, -- 1239 sd   x7, 416(a1)
  0x1bc5b423, -- 1240 sd   x28, 424(a1)
  0x5b850513, -- 1241 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1242 ld   x7, 8(x10)   -- row 27
  0x43f3de13, -- 1243 srai x28, x7, 63
  0x1a75b823, -- 1244 sd   x7, 432(a1)
  0x1bc5bc23, -- 1245 sd   x28, 440(a1)
  0x1f053383, -- 1246 ld   x7, 496(x10)   -- row 28
  0x43f3de13, -- 1247 srai x28, x7, 63
  0x1c75b023, -- 1248 sd   x7, 448(a1)
  0x1dc5b423, -- 1249 sd   x28, 456(a1)
  0x3d853383, -- 1250 ld   x7, 984(x10)   -- row 29
  0x43f3de13, -- 1251 srai x28, x7, 63
  0x1c75b823, -- 1252 sd   x7, 464(a1)
  0x1dc5bc23, -- 1253 sd   x28, 472(a1)
  0x5b850513, -- 1254 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1255 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 1256 srai x28, x7, 63
  0x1e75b023, -- 1257 sd   x7, 480(a1)
  0x1fc5b423, -- 1258 sd   x28, 488(a1)
  0x1f053383, -- 1259 ld   x7, 496(x10)   -- row 31
  0x43f3de13, -- 1260 srai x28, x7, 63
  0x1e75b823, -- 1261 sd   x7, 496(a1)
  0x1fc5bc23, -- 1262 sd   x28, 504(a1)
  0x3d853383, -- 1263 ld   x7, 984(x10)   -- row 32
  0x43f3de13, -- 1264 srai x28, x7, 63
  0x2075b023, -- 1265 sd   x7, 512(a1)
  0x21c5b423, -- 1266 sd   x28, 520(a1)
  0x5b850513, -- 1267 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1268 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 1269 srai x28, x7, 63
  0x2075b823, -- 1270 sd   x7, 528(a1)
  0x21c5bc23, -- 1271 sd   x28, 536(a1)
  0x1f053383, -- 1272 ld   x7, 496(x10)   -- row 34
  0x43f3de13, -- 1273 srai x28, x7, 63
  0x2275b023, -- 1274 sd   x7, 544(a1)
  0x23c5b423, -- 1275 sd   x28, 552(a1)
  0x3d853383, -- 1276 ld   x7, 984(x10)   -- row 35
  0x43f3de13, -- 1277 srai x28, x7, 63
  0x2275b823, -- 1278 sd   x7, 560(a1)
  0x23c5bc23, -- 1279 sd   x28, 568(a1)
  0x5b850513, -- 1280 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1281 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1282 srai x28, x7, 63
  0x2475b023, -- 1283 sd   x7, 576(a1)
  0x25c5b423, -- 1284 sd   x28, 584(a1)
  0x1f053383, -- 1285 ld   x7, 496(x10)   -- row 37
  0x43f3de13, -- 1286 srai x28, x7, 63
  0x2475b823, -- 1287 sd   x7, 592(a1)
  0x25c5bc23, -- 1288 sd   x28, 600(a1)
  0x3d853383, -- 1289 ld   x7, 984(x10)   -- row 38
  0x43f3de13, -- 1290 srai x28, x7, 63
  0x2675b023, -- 1291 sd   x7, 608(a1)
  0x27c5b423, -- 1292 sd   x28, 616(a1)
  0x5b850513, -- 1293 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1294 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 1295 srai x28, x7, 63
  0x2675b823, -- 1296 sd   x7, 624(a1)
  0x27c5bc23, -- 1297 sd   x28, 632(a1)
  0x1f053383, -- 1298 ld   x7, 496(x10)   -- row 40
  0x43f3de13, -- 1299 srai x28, x7, 63
  0x2875b023, -- 1300 sd   x7, 640(a1)
  0x29c5b423, -- 1301 sd   x28, 648(a1)
  0x3d853383, -- 1302 ld   x7, 984(x10)   -- row 41
  0x43f3de13, -- 1303 srai x28, x7, 63
  0x2875b823, -- 1304 sd   x7, 656(a1)
  0x29c5bc23, -- 1305 sd   x28, 664(a1)
  0x5b850513, -- 1306 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1307 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 1308 srai x28, x7, 63
  0x2a75b023, -- 1309 sd   x7, 672(a1)
  0x2bc5b423, -- 1310 sd   x28, 680(a1)
  0x1f053383, -- 1311 ld   x7, 496(x10)   -- row 43
  0x43f3de13, -- 1312 srai x28, x7, 63
  0x2a75b823, -- 1313 sd   x7, 688(a1)
  0x2bc5bc23, -- 1314 sd   x28, 696(a1)
  0x3d853383, -- 1315 ld   x7, 984(x10)   -- row 44
  0x43f3de13, -- 1316 srai x28, x7, 63
  0x2c75b023, -- 1317 sd   x7, 704(a1)
  0x2dc5b423, -- 1318 sd   x28, 712(a1)
  0x5b850513, -- 1319 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1320 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 1321 srai x28, x7, 63
  0x2c75b823, -- 1322 sd   x7, 720(a1)
  0x2dc5bc23, -- 1323 sd   x28, 728(a1)
  0x1f053383, -- 1324 ld   x7, 496(x10)   -- row 46
  0x43f3de13, -- 1325 srai x28, x7, 63
  0x2e75b023, -- 1326 sd   x7, 736(a1)
  0x2fc5b423, -- 1327 sd   x28, 744(a1)
  0x3d853383, -- 1328 ld   x7, 984(x10)   -- row 47
  0x43f3de13, -- 1329 srai x28, x7, 63
  0x2e75b823, -- 1330 sd   x7, 752(a1)
  0x2fc5bc23, -- 1331 sd   x28, 760(a1)
  0x5b850513, -- 1332 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1333 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 1334 srai x28, x7, 63
  0x3075b023, -- 1335 sd   x7, 768(a1)
  0x31c5b423, -- 1336 sd   x28, 776(a1)
  0x1f053383, -- 1337 ld   x7, 496(x10)   -- row 49
  0x43f3de13, -- 1338 srai x28, x7, 63
  0x3075b823, -- 1339 sd   x7, 784(a1)
  0x31c5bc23, -- 1340 sd   x28, 792(a1)
  0x3d853383, -- 1341 ld   x7, 984(x10)   -- row 50
  0x43f3de13, -- 1342 srai x28, x7, 63
  0x3275b023, -- 1343 sd   x7, 800(a1)
  0x33c5b423, -- 1344 sd   x28, 808(a1)
  0x5b850513, -- 1345 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1346 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 1347 srai x28, x7, 63
  0x3275b823, -- 1348 sd   x7, 816(a1)
  0x33c5bc23, -- 1349 sd   x28, 824(a1)
  0x1f053383, -- 1350 ld   x7, 496(x10)   -- row 52
  0x43f3de13, -- 1351 srai x28, x7, 63
  0x3475b023, -- 1352 sd   x7, 832(a1)
  0x35c5b423, -- 1353 sd   x28, 840(a1)
  0x3d853383, -- 1354 ld   x7, 984(x10)   -- row 53
  0x43f3de13, -- 1355 srai x28, x7, 63
  0x3475b823, -- 1356 sd   x7, 848(a1)
  0x35c5bc23, -- 1357 sd   x28, 856(a1)
  0x5b850513, -- 1358 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1359 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 1360 srai x28, x7, 63
  0x3675b023, -- 1361 sd   x7, 864(a1)
  0x37c5b423, -- 1362 sd   x28, 872(a1)
  0x1f053383, -- 1363 ld   x7, 496(x10)   -- row 55
  0x43f3de13, -- 1364 srai x28, x7, 63
  0x3675b823, -- 1365 sd   x7, 880(a1)
  0x37c5bc23, -- 1366 sd   x28, 888(a1)
  0x3d853383, -- 1367 ld   x7, 984(x10)   -- row 56
  0x43f3de13, -- 1368 srai x28, x7, 63
  0x3875b023, -- 1369 sd   x7, 896(a1)
  0x39c5b423, -- 1370 sd   x28, 904(a1)
  0x5b850513, -- 1371 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1372 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 1373 srai x28, x7, 63
  0x3875b823, -- 1374 sd   x7, 912(a1)
  0x39c5bc23, -- 1375 sd   x28, 920(a1)
  0x1f053383, -- 1376 ld   x7, 496(x10)   -- row 58
  0x43f3de13, -- 1377 srai x28, x7, 63
  0x3a75b023, -- 1378 sd   x7, 928(a1)
  0x3bc5b423, -- 1379 sd   x28, 936(a1)
  0x3d853383, -- 1380 ld   x7, 984(x10)   -- row 59
  0x43f3de13, -- 1381 srai x28, x7, 63
  0x3a75b823, -- 1382 sd   x7, 944(a1)
  0x3bc5bc23, -- 1383 sd   x28, 952(a1)
  0x5b850513, -- 1384 addi a0, a0, 1464         -- three rows of stride 488
  0x00853383, -- 1385 ld   x7, 8(x10)   -- row 60
  0x43f3de13, -- 1386 srai x28, x7, 63
  0x3c75b023, -- 1387 sd   x7, 960(a1)
  0x3dc5b423, -- 1388 sd   x28, 968(a1)
  0x00000513, -- 1389 addi a0, x0, 0
  0x00000073, -- 1390 ecall
  0x03c00f13, -- 1391 addi x30, x0, 60
  0x41e66c63, -- 1392 bltu a2, x30, +1048   -- k < 60: next test
  0x00853383, -- 1393 ld   x7, 8(x10)   -- row 0
  0x43f3de13, -- 1394 srai x28, x7, 63
  0x0075b023, -- 1395 sd   x7, 0(a1)
  0x01c5b423, -- 1396 sd   x28, 8(a1)
  0x1e853383, -- 1397 ld   x7, 488(x10)   -- row 1
  0x43f3de13, -- 1398 srai x28, x7, 63
  0x0075b823, -- 1399 sd   x7, 16(a1)
  0x01c5bc23, -- 1400 sd   x28, 24(a1)
  0x3c853383, -- 1401 ld   x7, 968(x10)   -- row 2
  0x43f3de13, -- 1402 srai x28, x7, 63
  0x0275b023, -- 1403 sd   x7, 32(a1)
  0x03c5b423, -- 1404 sd   x28, 40(a1)
  0x5a050513, -- 1405 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1406 ld   x7, 8(x10)   -- row 3
  0x43f3de13, -- 1407 srai x28, x7, 63
  0x0275b823, -- 1408 sd   x7, 48(a1)
  0x03c5bc23, -- 1409 sd   x28, 56(a1)
  0x1e853383, -- 1410 ld   x7, 488(x10)   -- row 4
  0x43f3de13, -- 1411 srai x28, x7, 63
  0x0475b023, -- 1412 sd   x7, 64(a1)
  0x05c5b423, -- 1413 sd   x28, 72(a1)
  0x3c853383, -- 1414 ld   x7, 968(x10)   -- row 5
  0x43f3de13, -- 1415 srai x28, x7, 63
  0x0475b823, -- 1416 sd   x7, 80(a1)
  0x05c5bc23, -- 1417 sd   x28, 88(a1)
  0x5a050513, -- 1418 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1419 ld   x7, 8(x10)   -- row 6
  0x43f3de13, -- 1420 srai x28, x7, 63
  0x0675b023, -- 1421 sd   x7, 96(a1)
  0x07c5b423, -- 1422 sd   x28, 104(a1)
  0x1e853383, -- 1423 ld   x7, 488(x10)   -- row 7
  0x43f3de13, -- 1424 srai x28, x7, 63
  0x0675b823, -- 1425 sd   x7, 112(a1)
  0x07c5bc23, -- 1426 sd   x28, 120(a1)
  0x3c853383, -- 1427 ld   x7, 968(x10)   -- row 8
  0x43f3de13, -- 1428 srai x28, x7, 63
  0x0875b023, -- 1429 sd   x7, 128(a1)
  0x09c5b423, -- 1430 sd   x28, 136(a1)
  0x5a050513, -- 1431 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1432 ld   x7, 8(x10)   -- row 9
  0x43f3de13, -- 1433 srai x28, x7, 63
  0x0875b823, -- 1434 sd   x7, 144(a1)
  0x09c5bc23, -- 1435 sd   x28, 152(a1)
  0x1e853383, -- 1436 ld   x7, 488(x10)   -- row 10
  0x43f3de13, -- 1437 srai x28, x7, 63
  0x0a75b023, -- 1438 sd   x7, 160(a1)
  0x0bc5b423, -- 1439 sd   x28, 168(a1)
  0x3c853383, -- 1440 ld   x7, 968(x10)   -- row 11
  0x43f3de13, -- 1441 srai x28, x7, 63
  0x0a75b823, -- 1442 sd   x7, 176(a1)
  0x0bc5bc23, -- 1443 sd   x28, 184(a1)
  0x5a050513, -- 1444 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1445 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1446 srai x28, x7, 63
  0x0c75b023, -- 1447 sd   x7, 192(a1)
  0x0dc5b423, -- 1448 sd   x28, 200(a1)
  0x1e853383, -- 1449 ld   x7, 488(x10)   -- row 13
  0x43f3de13, -- 1450 srai x28, x7, 63
  0x0c75b823, -- 1451 sd   x7, 208(a1)
  0x0dc5bc23, -- 1452 sd   x28, 216(a1)
  0x3c853383, -- 1453 ld   x7, 968(x10)   -- row 14
  0x43f3de13, -- 1454 srai x28, x7, 63
  0x0e75b023, -- 1455 sd   x7, 224(a1)
  0x0fc5b423, -- 1456 sd   x28, 232(a1)
  0x5a050513, -- 1457 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1458 ld   x7, 8(x10)   -- row 15
  0x43f3de13, -- 1459 srai x28, x7, 63
  0x0e75b823, -- 1460 sd   x7, 240(a1)
  0x0fc5bc23, -- 1461 sd   x28, 248(a1)
  0x1e853383, -- 1462 ld   x7, 488(x10)   -- row 16
  0x43f3de13, -- 1463 srai x28, x7, 63
  0x1075b023, -- 1464 sd   x7, 256(a1)
  0x11c5b423, -- 1465 sd   x28, 264(a1)
  0x3c853383, -- 1466 ld   x7, 968(x10)   -- row 17
  0x43f3de13, -- 1467 srai x28, x7, 63
  0x1075b823, -- 1468 sd   x7, 272(a1)
  0x11c5bc23, -- 1469 sd   x28, 280(a1)
  0x5a050513, -- 1470 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1471 ld   x7, 8(x10)   -- row 18
  0x43f3de13, -- 1472 srai x28, x7, 63
  0x1275b023, -- 1473 sd   x7, 288(a1)
  0x13c5b423, -- 1474 sd   x28, 296(a1)
  0x1e853383, -- 1475 ld   x7, 488(x10)   -- row 19
  0x43f3de13, -- 1476 srai x28, x7, 63
  0x1275b823, -- 1477 sd   x7, 304(a1)
  0x13c5bc23, -- 1478 sd   x28, 312(a1)
  0x3c853383, -- 1479 ld   x7, 968(x10)   -- row 20
  0x43f3de13, -- 1480 srai x28, x7, 63
  0x1475b023, -- 1481 sd   x7, 320(a1)
  0x15c5b423, -- 1482 sd   x28, 328(a1)
  0x5a050513, -- 1483 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1484 ld   x7, 8(x10)   -- row 21
  0x43f3de13, -- 1485 srai x28, x7, 63
  0x1475b823, -- 1486 sd   x7, 336(a1)
  0x15c5bc23, -- 1487 sd   x28, 344(a1)
  0x1e853383, -- 1488 ld   x7, 488(x10)   -- row 22
  0x43f3de13, -- 1489 srai x28, x7, 63
  0x1675b023, -- 1490 sd   x7, 352(a1)
  0x17c5b423, -- 1491 sd   x28, 360(a1)
  0x3c853383, -- 1492 ld   x7, 968(x10)   -- row 23
  0x43f3de13, -- 1493 srai x28, x7, 63
  0x1675b823, -- 1494 sd   x7, 368(a1)
  0x17c5bc23, -- 1495 sd   x28, 376(a1)
  0x5a050513, -- 1496 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1497 ld   x7, 8(x10)   -- row 24
  0x43f3de13, -- 1498 srai x28, x7, 63
  0x1875b023, -- 1499 sd   x7, 384(a1)
  0x19c5b423, -- 1500 sd   x28, 392(a1)
  0x1e853383, -- 1501 ld   x7, 488(x10)   -- row 25
  0x43f3de13, -- 1502 srai x28, x7, 63
  0x1875b823, -- 1503 sd   x7, 400(a1)
  0x19c5bc23, -- 1504 sd   x28, 408(a1)
  0x3c853383, -- 1505 ld   x7, 968(x10)   -- row 26
  0x43f3de13, -- 1506 srai x28, x7, 63
  0x1a75b023, -- 1507 sd   x7, 416(a1)
  0x1bc5b423, -- 1508 sd   x28, 424(a1)
  0x5a050513, -- 1509 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1510 ld   x7, 8(x10)   -- row 27
  0x43f3de13, -- 1511 srai x28, x7, 63
  0x1a75b823, -- 1512 sd   x7, 432(a1)
  0x1bc5bc23, -- 1513 sd   x28, 440(a1)
  0x1e853383, -- 1514 ld   x7, 488(x10)   -- row 28
  0x43f3de13, -- 1515 srai x28, x7, 63
  0x1c75b023, -- 1516 sd   x7, 448(a1)
  0x1dc5b423, -- 1517 sd   x28, 456(a1)
  0x3c853383, -- 1518 ld   x7, 968(x10)   -- row 29
  0x43f3de13, -- 1519 srai x28, x7, 63
  0x1c75b823, -- 1520 sd   x7, 464(a1)
  0x1dc5bc23, -- 1521 sd   x28, 472(a1)
  0x5a050513, -- 1522 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1523 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 1524 srai x28, x7, 63
  0x1e75b023, -- 1525 sd   x7, 480(a1)
  0x1fc5b423, -- 1526 sd   x28, 488(a1)
  0x1e853383, -- 1527 ld   x7, 488(x10)   -- row 31
  0x43f3de13, -- 1528 srai x28, x7, 63
  0x1e75b823, -- 1529 sd   x7, 496(a1)
  0x1fc5bc23, -- 1530 sd   x28, 504(a1)
  0x3c853383, -- 1531 ld   x7, 968(x10)   -- row 32
  0x43f3de13, -- 1532 srai x28, x7, 63
  0x2075b023, -- 1533 sd   x7, 512(a1)
  0x21c5b423, -- 1534 sd   x28, 520(a1)
  0x5a050513, -- 1535 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1536 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 1537 srai x28, x7, 63
  0x2075b823, -- 1538 sd   x7, 528(a1)
  0x21c5bc23, -- 1539 sd   x28, 536(a1)
  0x1e853383, -- 1540 ld   x7, 488(x10)   -- row 34
  0x43f3de13, -- 1541 srai x28, x7, 63
  0x2275b023, -- 1542 sd   x7, 544(a1)
  0x23c5b423, -- 1543 sd   x28, 552(a1)
  0x3c853383, -- 1544 ld   x7, 968(x10)   -- row 35
  0x43f3de13, -- 1545 srai x28, x7, 63
  0x2275b823, -- 1546 sd   x7, 560(a1)
  0x23c5bc23, -- 1547 sd   x28, 568(a1)
  0x5a050513, -- 1548 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1549 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1550 srai x28, x7, 63
  0x2475b023, -- 1551 sd   x7, 576(a1)
  0x25c5b423, -- 1552 sd   x28, 584(a1)
  0x1e853383, -- 1553 ld   x7, 488(x10)   -- row 37
  0x43f3de13, -- 1554 srai x28, x7, 63
  0x2475b823, -- 1555 sd   x7, 592(a1)
  0x25c5bc23, -- 1556 sd   x28, 600(a1)
  0x3c853383, -- 1557 ld   x7, 968(x10)   -- row 38
  0x43f3de13, -- 1558 srai x28, x7, 63
  0x2675b023, -- 1559 sd   x7, 608(a1)
  0x27c5b423, -- 1560 sd   x28, 616(a1)
  0x5a050513, -- 1561 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1562 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 1563 srai x28, x7, 63
  0x2675b823, -- 1564 sd   x7, 624(a1)
  0x27c5bc23, -- 1565 sd   x28, 632(a1)
  0x1e853383, -- 1566 ld   x7, 488(x10)   -- row 40
  0x43f3de13, -- 1567 srai x28, x7, 63
  0x2875b023, -- 1568 sd   x7, 640(a1)
  0x29c5b423, -- 1569 sd   x28, 648(a1)
  0x3c853383, -- 1570 ld   x7, 968(x10)   -- row 41
  0x43f3de13, -- 1571 srai x28, x7, 63
  0x2875b823, -- 1572 sd   x7, 656(a1)
  0x29c5bc23, -- 1573 sd   x28, 664(a1)
  0x5a050513, -- 1574 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1575 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 1576 srai x28, x7, 63
  0x2a75b023, -- 1577 sd   x7, 672(a1)
  0x2bc5b423, -- 1578 sd   x28, 680(a1)
  0x1e853383, -- 1579 ld   x7, 488(x10)   -- row 43
  0x43f3de13, -- 1580 srai x28, x7, 63
  0x2a75b823, -- 1581 sd   x7, 688(a1)
  0x2bc5bc23, -- 1582 sd   x28, 696(a1)
  0x3c853383, -- 1583 ld   x7, 968(x10)   -- row 44
  0x43f3de13, -- 1584 srai x28, x7, 63
  0x2c75b023, -- 1585 sd   x7, 704(a1)
  0x2dc5b423, -- 1586 sd   x28, 712(a1)
  0x5a050513, -- 1587 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1588 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 1589 srai x28, x7, 63
  0x2c75b823, -- 1590 sd   x7, 720(a1)
  0x2dc5bc23, -- 1591 sd   x28, 728(a1)
  0x1e853383, -- 1592 ld   x7, 488(x10)   -- row 46
  0x43f3de13, -- 1593 srai x28, x7, 63
  0x2e75b023, -- 1594 sd   x7, 736(a1)
  0x2fc5b423, -- 1595 sd   x28, 744(a1)
  0x3c853383, -- 1596 ld   x7, 968(x10)   -- row 47
  0x43f3de13, -- 1597 srai x28, x7, 63
  0x2e75b823, -- 1598 sd   x7, 752(a1)
  0x2fc5bc23, -- 1599 sd   x28, 760(a1)
  0x5a050513, -- 1600 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1601 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 1602 srai x28, x7, 63
  0x3075b023, -- 1603 sd   x7, 768(a1)
  0x31c5b423, -- 1604 sd   x28, 776(a1)
  0x1e853383, -- 1605 ld   x7, 488(x10)   -- row 49
  0x43f3de13, -- 1606 srai x28, x7, 63
  0x3075b823, -- 1607 sd   x7, 784(a1)
  0x31c5bc23, -- 1608 sd   x28, 792(a1)
  0x3c853383, -- 1609 ld   x7, 968(x10)   -- row 50
  0x43f3de13, -- 1610 srai x28, x7, 63
  0x3275b023, -- 1611 sd   x7, 800(a1)
  0x33c5b423, -- 1612 sd   x28, 808(a1)
  0x5a050513, -- 1613 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1614 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 1615 srai x28, x7, 63
  0x3275b823, -- 1616 sd   x7, 816(a1)
  0x33c5bc23, -- 1617 sd   x28, 824(a1)
  0x1e853383, -- 1618 ld   x7, 488(x10)   -- row 52
  0x43f3de13, -- 1619 srai x28, x7, 63
  0x3475b023, -- 1620 sd   x7, 832(a1)
  0x35c5b423, -- 1621 sd   x28, 840(a1)
  0x3c853383, -- 1622 ld   x7, 968(x10)   -- row 53
  0x43f3de13, -- 1623 srai x28, x7, 63
  0x3475b823, -- 1624 sd   x7, 848(a1)
  0x35c5bc23, -- 1625 sd   x28, 856(a1)
  0x5a050513, -- 1626 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1627 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 1628 srai x28, x7, 63
  0x3675b023, -- 1629 sd   x7, 864(a1)
  0x37c5b423, -- 1630 sd   x28, 872(a1)
  0x1e853383, -- 1631 ld   x7, 488(x10)   -- row 55
  0x43f3de13, -- 1632 srai x28, x7, 63
  0x3675b823, -- 1633 sd   x7, 880(a1)
  0x37c5bc23, -- 1634 sd   x28, 888(a1)
  0x3c853383, -- 1635 ld   x7, 968(x10)   -- row 56
  0x43f3de13, -- 1636 srai x28, x7, 63
  0x3875b023, -- 1637 sd   x7, 896(a1)
  0x39c5b423, -- 1638 sd   x28, 904(a1)
  0x5a050513, -- 1639 addi a0, a0, 1440         -- three rows of stride 480
  0x00853383, -- 1640 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 1641 srai x28, x7, 63
  0x3875b823, -- 1642 sd   x7, 912(a1)
  0x39c5bc23, -- 1643 sd   x28, 920(a1)
  0x1e853383, -- 1644 ld   x7, 488(x10)   -- row 58
  0x43f3de13, -- 1645 srai x28, x7, 63
  0x3a75b023, -- 1646 sd   x7, 928(a1)
  0x3bc5b423, -- 1647 sd   x28, 936(a1)
  0x3c853383, -- 1648 ld   x7, 968(x10)   -- row 59
  0x43f3de13, -- 1649 srai x28, x7, 63
  0x3a75b823, -- 1650 sd   x7, 944(a1)
  0x3bc5bc23, -- 1651 sd   x28, 952(a1)
  0x00000513, -- 1652 addi a0, x0, 0
  0x00000073, -- 1653 ecall
  0x03b00f13, -- 1654 addi x30, x0, 59
  0x41e66463, -- 1655 bltu a2, x30, +1032   -- k < 59: next test
  0x00853383, -- 1656 ld   x7, 8(x10)   -- row 0
  0x43f3de13, -- 1657 srai x28, x7, 63
  0x0075b023, -- 1658 sd   x7, 0(a1)
  0x01c5b423, -- 1659 sd   x28, 8(a1)
  0x1e053383, -- 1660 ld   x7, 480(x10)   -- row 1
  0x43f3de13, -- 1661 srai x28, x7, 63
  0x0075b823, -- 1662 sd   x7, 16(a1)
  0x01c5bc23, -- 1663 sd   x28, 24(a1)
  0x3b853383, -- 1664 ld   x7, 952(x10)   -- row 2
  0x43f3de13, -- 1665 srai x28, x7, 63
  0x0275b023, -- 1666 sd   x7, 32(a1)
  0x03c5b423, -- 1667 sd   x28, 40(a1)
  0x58850513, -- 1668 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1669 ld   x7, 8(x10)   -- row 3
  0x43f3de13, -- 1670 srai x28, x7, 63
  0x0275b823, -- 1671 sd   x7, 48(a1)
  0x03c5bc23, -- 1672 sd   x28, 56(a1)
  0x1e053383, -- 1673 ld   x7, 480(x10)   -- row 4
  0x43f3de13, -- 1674 srai x28, x7, 63
  0x0475b023, -- 1675 sd   x7, 64(a1)
  0x05c5b423, -- 1676 sd   x28, 72(a1)
  0x3b853383, -- 1677 ld   x7, 952(x10)   -- row 5
  0x43f3de13, -- 1678 srai x28, x7, 63
  0x0475b823, -- 1679 sd   x7, 80(a1)
  0x05c5bc23, -- 1680 sd   x28, 88(a1)
  0x58850513, -- 1681 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1682 ld   x7, 8(x10)   -- row 6
  0x43f3de13, -- 1683 srai x28, x7, 63
  0x0675b023, -- 1684 sd   x7, 96(a1)
  0x07c5b423, -- 1685 sd   x28, 104(a1)
  0x1e053383, -- 1686 ld   x7, 480(x10)   -- row 7
  0x43f3de13, -- 1687 srai x28, x7, 63
  0x0675b823, -- 1688 sd   x7, 112(a1)
  0x07c5bc23, -- 1689 sd   x28, 120(a1)
  0x3b853383, -- 1690 ld   x7, 952(x10)   -- row 8
  0x43f3de13, -- 1691 srai x28, x7, 63
  0x0875b023, -- 1692 sd   x7, 128(a1)
  0x09c5b423, -- 1693 sd   x28, 136(a1)
  0x58850513, -- 1694 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1695 ld   x7, 8(x10)   -- row 9
  0x43f3de13, -- 1696 srai x28, x7, 63
  0x0875b823, -- 1697 sd   x7, 144(a1)
  0x09c5bc23, -- 1698 sd   x28, 152(a1)
  0x1e053383, -- 1699 ld   x7, 480(x10)   -- row 10
  0x43f3de13, -- 1700 srai x28, x7, 63
  0x0a75b023, -- 1701 sd   x7, 160(a1)
  0x0bc5b423, -- 1702 sd   x28, 168(a1)
  0x3b853383, -- 1703 ld   x7, 952(x10)   -- row 11
  0x43f3de13, -- 1704 srai x28, x7, 63
  0x0a75b823, -- 1705 sd   x7, 176(a1)
  0x0bc5bc23, -- 1706 sd   x28, 184(a1)
  0x58850513, -- 1707 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1708 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1709 srai x28, x7, 63
  0x0c75b023, -- 1710 sd   x7, 192(a1)
  0x0dc5b423, -- 1711 sd   x28, 200(a1)
  0x1e053383, -- 1712 ld   x7, 480(x10)   -- row 13
  0x43f3de13, -- 1713 srai x28, x7, 63
  0x0c75b823, -- 1714 sd   x7, 208(a1)
  0x0dc5bc23, -- 1715 sd   x28, 216(a1)
  0x3b853383, -- 1716 ld   x7, 952(x10)   -- row 14
  0x43f3de13, -- 1717 srai x28, x7, 63
  0x0e75b023, -- 1718 sd   x7, 224(a1)
  0x0fc5b423, -- 1719 sd   x28, 232(a1)
  0x58850513, -- 1720 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1721 ld   x7, 8(x10)   -- row 15
  0x43f3de13, -- 1722 srai x28, x7, 63
  0x0e75b823, -- 1723 sd   x7, 240(a1)
  0x0fc5bc23, -- 1724 sd   x28, 248(a1)
  0x1e053383, -- 1725 ld   x7, 480(x10)   -- row 16
  0x43f3de13, -- 1726 srai x28, x7, 63
  0x1075b023, -- 1727 sd   x7, 256(a1)
  0x11c5b423, -- 1728 sd   x28, 264(a1)
  0x3b853383, -- 1729 ld   x7, 952(x10)   -- row 17
  0x43f3de13, -- 1730 srai x28, x7, 63
  0x1075b823, -- 1731 sd   x7, 272(a1)
  0x11c5bc23, -- 1732 sd   x28, 280(a1)
  0x58850513, -- 1733 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1734 ld   x7, 8(x10)   -- row 18
  0x43f3de13, -- 1735 srai x28, x7, 63
  0x1275b023, -- 1736 sd   x7, 288(a1)
  0x13c5b423, -- 1737 sd   x28, 296(a1)
  0x1e053383, -- 1738 ld   x7, 480(x10)   -- row 19
  0x43f3de13, -- 1739 srai x28, x7, 63
  0x1275b823, -- 1740 sd   x7, 304(a1)
  0x13c5bc23, -- 1741 sd   x28, 312(a1)
  0x3b853383, -- 1742 ld   x7, 952(x10)   -- row 20
  0x43f3de13, -- 1743 srai x28, x7, 63
  0x1475b023, -- 1744 sd   x7, 320(a1)
  0x15c5b423, -- 1745 sd   x28, 328(a1)
  0x58850513, -- 1746 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1747 ld   x7, 8(x10)   -- row 21
  0x43f3de13, -- 1748 srai x28, x7, 63
  0x1475b823, -- 1749 sd   x7, 336(a1)
  0x15c5bc23, -- 1750 sd   x28, 344(a1)
  0x1e053383, -- 1751 ld   x7, 480(x10)   -- row 22
  0x43f3de13, -- 1752 srai x28, x7, 63
  0x1675b023, -- 1753 sd   x7, 352(a1)
  0x17c5b423, -- 1754 sd   x28, 360(a1)
  0x3b853383, -- 1755 ld   x7, 952(x10)   -- row 23
  0x43f3de13, -- 1756 srai x28, x7, 63
  0x1675b823, -- 1757 sd   x7, 368(a1)
  0x17c5bc23, -- 1758 sd   x28, 376(a1)
  0x58850513, -- 1759 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1760 ld   x7, 8(x10)   -- row 24
  0x43f3de13, -- 1761 srai x28, x7, 63
  0x1875b023, -- 1762 sd   x7, 384(a1)
  0x19c5b423, -- 1763 sd   x28, 392(a1)
  0x1e053383, -- 1764 ld   x7, 480(x10)   -- row 25
  0x43f3de13, -- 1765 srai x28, x7, 63
  0x1875b823, -- 1766 sd   x7, 400(a1)
  0x19c5bc23, -- 1767 sd   x28, 408(a1)
  0x3b853383, -- 1768 ld   x7, 952(x10)   -- row 26
  0x43f3de13, -- 1769 srai x28, x7, 63
  0x1a75b023, -- 1770 sd   x7, 416(a1)
  0x1bc5b423, -- 1771 sd   x28, 424(a1)
  0x58850513, -- 1772 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1773 ld   x7, 8(x10)   -- row 27
  0x43f3de13, -- 1774 srai x28, x7, 63
  0x1a75b823, -- 1775 sd   x7, 432(a1)
  0x1bc5bc23, -- 1776 sd   x28, 440(a1)
  0x1e053383, -- 1777 ld   x7, 480(x10)   -- row 28
  0x43f3de13, -- 1778 srai x28, x7, 63
  0x1c75b023, -- 1779 sd   x7, 448(a1)
  0x1dc5b423, -- 1780 sd   x28, 456(a1)
  0x3b853383, -- 1781 ld   x7, 952(x10)   -- row 29
  0x43f3de13, -- 1782 srai x28, x7, 63
  0x1c75b823, -- 1783 sd   x7, 464(a1)
  0x1dc5bc23, -- 1784 sd   x28, 472(a1)
  0x58850513, -- 1785 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1786 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 1787 srai x28, x7, 63
  0x1e75b023, -- 1788 sd   x7, 480(a1)
  0x1fc5b423, -- 1789 sd   x28, 488(a1)
  0x1e053383, -- 1790 ld   x7, 480(x10)   -- row 31
  0x43f3de13, -- 1791 srai x28, x7, 63
  0x1e75b823, -- 1792 sd   x7, 496(a1)
  0x1fc5bc23, -- 1793 sd   x28, 504(a1)
  0x3b853383, -- 1794 ld   x7, 952(x10)   -- row 32
  0x43f3de13, -- 1795 srai x28, x7, 63
  0x2075b023, -- 1796 sd   x7, 512(a1)
  0x21c5b423, -- 1797 sd   x28, 520(a1)
  0x58850513, -- 1798 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1799 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 1800 srai x28, x7, 63
  0x2075b823, -- 1801 sd   x7, 528(a1)
  0x21c5bc23, -- 1802 sd   x28, 536(a1)
  0x1e053383, -- 1803 ld   x7, 480(x10)   -- row 34
  0x43f3de13, -- 1804 srai x28, x7, 63
  0x2275b023, -- 1805 sd   x7, 544(a1)
  0x23c5b423, -- 1806 sd   x28, 552(a1)
  0x3b853383, -- 1807 ld   x7, 952(x10)   -- row 35
  0x43f3de13, -- 1808 srai x28, x7, 63
  0x2275b823, -- 1809 sd   x7, 560(a1)
  0x23c5bc23, -- 1810 sd   x28, 568(a1)
  0x58850513, -- 1811 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1812 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1813 srai x28, x7, 63
  0x2475b023, -- 1814 sd   x7, 576(a1)
  0x25c5b423, -- 1815 sd   x28, 584(a1)
  0x1e053383, -- 1816 ld   x7, 480(x10)   -- row 37
  0x43f3de13, -- 1817 srai x28, x7, 63
  0x2475b823, -- 1818 sd   x7, 592(a1)
  0x25c5bc23, -- 1819 sd   x28, 600(a1)
  0x3b853383, -- 1820 ld   x7, 952(x10)   -- row 38
  0x43f3de13, -- 1821 srai x28, x7, 63
  0x2675b023, -- 1822 sd   x7, 608(a1)
  0x27c5b423, -- 1823 sd   x28, 616(a1)
  0x58850513, -- 1824 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1825 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 1826 srai x28, x7, 63
  0x2675b823, -- 1827 sd   x7, 624(a1)
  0x27c5bc23, -- 1828 sd   x28, 632(a1)
  0x1e053383, -- 1829 ld   x7, 480(x10)   -- row 40
  0x43f3de13, -- 1830 srai x28, x7, 63
  0x2875b023, -- 1831 sd   x7, 640(a1)
  0x29c5b423, -- 1832 sd   x28, 648(a1)
  0x3b853383, -- 1833 ld   x7, 952(x10)   -- row 41
  0x43f3de13, -- 1834 srai x28, x7, 63
  0x2875b823, -- 1835 sd   x7, 656(a1)
  0x29c5bc23, -- 1836 sd   x28, 664(a1)
  0x58850513, -- 1837 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1838 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 1839 srai x28, x7, 63
  0x2a75b023, -- 1840 sd   x7, 672(a1)
  0x2bc5b423, -- 1841 sd   x28, 680(a1)
  0x1e053383, -- 1842 ld   x7, 480(x10)   -- row 43
  0x43f3de13, -- 1843 srai x28, x7, 63
  0x2a75b823, -- 1844 sd   x7, 688(a1)
  0x2bc5bc23, -- 1845 sd   x28, 696(a1)
  0x3b853383, -- 1846 ld   x7, 952(x10)   -- row 44
  0x43f3de13, -- 1847 srai x28, x7, 63
  0x2c75b023, -- 1848 sd   x7, 704(a1)
  0x2dc5b423, -- 1849 sd   x28, 712(a1)
  0x58850513, -- 1850 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1851 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 1852 srai x28, x7, 63
  0x2c75b823, -- 1853 sd   x7, 720(a1)
  0x2dc5bc23, -- 1854 sd   x28, 728(a1)
  0x1e053383, -- 1855 ld   x7, 480(x10)   -- row 46
  0x43f3de13, -- 1856 srai x28, x7, 63
  0x2e75b023, -- 1857 sd   x7, 736(a1)
  0x2fc5b423, -- 1858 sd   x28, 744(a1)
  0x3b853383, -- 1859 ld   x7, 952(x10)   -- row 47
  0x43f3de13, -- 1860 srai x28, x7, 63
  0x2e75b823, -- 1861 sd   x7, 752(a1)
  0x2fc5bc23, -- 1862 sd   x28, 760(a1)
  0x58850513, -- 1863 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1864 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 1865 srai x28, x7, 63
  0x3075b023, -- 1866 sd   x7, 768(a1)
  0x31c5b423, -- 1867 sd   x28, 776(a1)
  0x1e053383, -- 1868 ld   x7, 480(x10)   -- row 49
  0x43f3de13, -- 1869 srai x28, x7, 63
  0x3075b823, -- 1870 sd   x7, 784(a1)
  0x31c5bc23, -- 1871 sd   x28, 792(a1)
  0x3b853383, -- 1872 ld   x7, 952(x10)   -- row 50
  0x43f3de13, -- 1873 srai x28, x7, 63
  0x3275b023, -- 1874 sd   x7, 800(a1)
  0x33c5b423, -- 1875 sd   x28, 808(a1)
  0x58850513, -- 1876 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1877 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 1878 srai x28, x7, 63
  0x3275b823, -- 1879 sd   x7, 816(a1)
  0x33c5bc23, -- 1880 sd   x28, 824(a1)
  0x1e053383, -- 1881 ld   x7, 480(x10)   -- row 52
  0x43f3de13, -- 1882 srai x28, x7, 63
  0x3475b023, -- 1883 sd   x7, 832(a1)
  0x35c5b423, -- 1884 sd   x28, 840(a1)
  0x3b853383, -- 1885 ld   x7, 952(x10)   -- row 53
  0x43f3de13, -- 1886 srai x28, x7, 63
  0x3475b823, -- 1887 sd   x7, 848(a1)
  0x35c5bc23, -- 1888 sd   x28, 856(a1)
  0x58850513, -- 1889 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1890 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 1891 srai x28, x7, 63
  0x3675b023, -- 1892 sd   x7, 864(a1)
  0x37c5b423, -- 1893 sd   x28, 872(a1)
  0x1e053383, -- 1894 ld   x7, 480(x10)   -- row 55
  0x43f3de13, -- 1895 srai x28, x7, 63
  0x3675b823, -- 1896 sd   x7, 880(a1)
  0x37c5bc23, -- 1897 sd   x28, 888(a1)
  0x3b853383, -- 1898 ld   x7, 952(x10)   -- row 56
  0x43f3de13, -- 1899 srai x28, x7, 63
  0x3875b023, -- 1900 sd   x7, 896(a1)
  0x39c5b423, -- 1901 sd   x28, 904(a1)
  0x58850513, -- 1902 addi a0, a0, 1416         -- three rows of stride 472
  0x00853383, -- 1903 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 1904 srai x28, x7, 63
  0x3875b823, -- 1905 sd   x7, 912(a1)
  0x39c5bc23, -- 1906 sd   x28, 920(a1)
  0x1e053383, -- 1907 ld   x7, 480(x10)   -- row 58
  0x43f3de13, -- 1908 srai x28, x7, 63
  0x3a75b023, -- 1909 sd   x7, 928(a1)
  0x3bc5b423, -- 1910 sd   x28, 936(a1)
  0x00000513, -- 1911 addi a0, x0, 0
  0x00000073, -- 1912 ecall
  0x03a00f13, -- 1913 addi x30, x0, 58
  0x3fe66c63, -- 1914 bltu a2, x30, +1016   -- k < 58: next test
  0x00853383, -- 1915 ld   x7, 8(x10)   -- row 0
  0x43f3de13, -- 1916 srai x28, x7, 63
  0x0075b023, -- 1917 sd   x7, 0(a1)
  0x01c5b423, -- 1918 sd   x28, 8(a1)
  0x1d853383, -- 1919 ld   x7, 472(x10)   -- row 1
  0x43f3de13, -- 1920 srai x28, x7, 63
  0x0075b823, -- 1921 sd   x7, 16(a1)
  0x01c5bc23, -- 1922 sd   x28, 24(a1)
  0x3a853383, -- 1923 ld   x7, 936(x10)   -- row 2
  0x43f3de13, -- 1924 srai x28, x7, 63
  0x0275b023, -- 1925 sd   x7, 32(a1)
  0x03c5b423, -- 1926 sd   x28, 40(a1)
  0x57050513, -- 1927 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 1928 ld   x7, 8(x10)   -- row 3
  0x43f3de13, -- 1929 srai x28, x7, 63
  0x0275b823, -- 1930 sd   x7, 48(a1)
  0x03c5bc23, -- 1931 sd   x28, 56(a1)
  0x1d853383, -- 1932 ld   x7, 472(x10)   -- row 4
  0x43f3de13, -- 1933 srai x28, x7, 63
  0x0475b023, -- 1934 sd   x7, 64(a1)
  0x05c5b423, -- 1935 sd   x28, 72(a1)
  0x3a853383, -- 1936 ld   x7, 936(x10)   -- row 5
  0x43f3de13, -- 1937 srai x28, x7, 63
  0x0475b823, -- 1938 sd   x7, 80(a1)
  0x05c5bc23, -- 1939 sd   x28, 88(a1)
  0x57050513, -- 1940 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 1941 ld   x7, 8(x10)   -- row 6
  0x43f3de13, -- 1942 srai x28, x7, 63
  0x0675b023, -- 1943 sd   x7, 96(a1)
  0x07c5b423, -- 1944 sd   x28, 104(a1)
  0x1d853383, -- 1945 ld   x7, 472(x10)   -- row 7
  0x43f3de13, -- 1946 srai x28, x7, 63
  0x0675b823, -- 1947 sd   x7, 112(a1)
  0x07c5bc23, -- 1948 sd   x28, 120(a1)
  0x3a853383, -- 1949 ld   x7, 936(x10)   -- row 8
  0x43f3de13, -- 1950 srai x28, x7, 63
  0x0875b023, -- 1951 sd   x7, 128(a1)
  0x09c5b423, -- 1952 sd   x28, 136(a1)
  0x57050513, -- 1953 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 1954 ld   x7, 8(x10)   -- row 9
  0x43f3de13, -- 1955 srai x28, x7, 63
  0x0875b823, -- 1956 sd   x7, 144(a1)
  0x09c5bc23, -- 1957 sd   x28, 152(a1)
  0x1d853383, -- 1958 ld   x7, 472(x10)   -- row 10
  0x43f3de13, -- 1959 srai x28, x7, 63
  0x0a75b023, -- 1960 sd   x7, 160(a1)
  0x0bc5b423, -- 1961 sd   x28, 168(a1)
  0x3a853383, -- 1962 ld   x7, 936(x10)   -- row 11
  0x43f3de13, -- 1963 srai x28, x7, 63
  0x0a75b823, -- 1964 sd   x7, 176(a1)
  0x0bc5bc23, -- 1965 sd   x28, 184(a1)
  0x57050513, -- 1966 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 1967 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1968 srai x28, x7, 63
  0x0c75b023, -- 1969 sd   x7, 192(a1)
  0x0dc5b423, -- 1970 sd   x28, 200(a1)
  0x1d853383, -- 1971 ld   x7, 472(x10)   -- row 13
  0x43f3de13, -- 1972 srai x28, x7, 63
  0x0c75b823, -- 1973 sd   x7, 208(a1)
  0x0dc5bc23, -- 1974 sd   x28, 216(a1)
  0x3a853383, -- 1975 ld   x7, 936(x10)   -- row 14
  0x43f3de13, -- 1976 srai x28, x7, 63
  0x0e75b023, -- 1977 sd   x7, 224(a1)
  0x0fc5b423, -- 1978 sd   x28, 232(a1)
  0x57050513, -- 1979 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 1980 ld   x7, 8(x10)   -- row 15
  0x43f3de13, -- 1981 srai x28, x7, 63
  0x0e75b823, -- 1982 sd   x7, 240(a1)
  0x0fc5bc23, -- 1983 sd   x28, 248(a1)
  0x1d853383, -- 1984 ld   x7, 472(x10)   -- row 16
  0x43f3de13, -- 1985 srai x28, x7, 63
  0x1075b023, -- 1986 sd   x7, 256(a1)
  0x11c5b423, -- 1987 sd   x28, 264(a1)
  0x3a853383, -- 1988 ld   x7, 936(x10)   -- row 17
  0x43f3de13, -- 1989 srai x28, x7, 63
  0x1075b823, -- 1990 sd   x7, 272(a1)
  0x11c5bc23, -- 1991 sd   x28, 280(a1)
  0x57050513, -- 1992 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 1993 ld   x7, 8(x10)   -- row 18
  0x43f3de13, -- 1994 srai x28, x7, 63
  0x1275b023, -- 1995 sd   x7, 288(a1)
  0x13c5b423, -- 1996 sd   x28, 296(a1)
  0x1d853383, -- 1997 ld   x7, 472(x10)   -- row 19
  0x43f3de13, -- 1998 srai x28, x7, 63
  0x1275b823, -- 1999 sd   x7, 304(a1)
  0x13c5bc23, -- 2000 sd   x28, 312(a1)
  0x3a853383, -- 2001 ld   x7, 936(x10)   -- row 20
  0x43f3de13, -- 2002 srai x28, x7, 63
  0x1475b023, -- 2003 sd   x7, 320(a1)
  0x15c5b423, -- 2004 sd   x28, 328(a1)
  0x57050513, -- 2005 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2006 ld   x7, 8(x10)   -- row 21
  0x43f3de13, -- 2007 srai x28, x7, 63
  0x1475b823, -- 2008 sd   x7, 336(a1)
  0x15c5bc23, -- 2009 sd   x28, 344(a1)
  0x1d853383, -- 2010 ld   x7, 472(x10)   -- row 22
  0x43f3de13, -- 2011 srai x28, x7, 63
  0x1675b023, -- 2012 sd   x7, 352(a1)
  0x17c5b423, -- 2013 sd   x28, 360(a1)
  0x3a853383, -- 2014 ld   x7, 936(x10)   -- row 23
  0x43f3de13, -- 2015 srai x28, x7, 63
  0x1675b823, -- 2016 sd   x7, 368(a1)
  0x17c5bc23, -- 2017 sd   x28, 376(a1)
  0x57050513, -- 2018 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2019 ld   x7, 8(x10)   -- row 24
  0x43f3de13, -- 2020 srai x28, x7, 63
  0x1875b023, -- 2021 sd   x7, 384(a1)
  0x19c5b423, -- 2022 sd   x28, 392(a1)
  0x1d853383, -- 2023 ld   x7, 472(x10)   -- row 25
  0x43f3de13, -- 2024 srai x28, x7, 63
  0x1875b823, -- 2025 sd   x7, 400(a1)
  0x19c5bc23, -- 2026 sd   x28, 408(a1)
  0x3a853383, -- 2027 ld   x7, 936(x10)   -- row 26
  0x43f3de13, -- 2028 srai x28, x7, 63
  0x1a75b023, -- 2029 sd   x7, 416(a1)
  0x1bc5b423, -- 2030 sd   x28, 424(a1)
  0x57050513, -- 2031 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2032 ld   x7, 8(x10)   -- row 27
  0x43f3de13, -- 2033 srai x28, x7, 63
  0x1a75b823, -- 2034 sd   x7, 432(a1)
  0x1bc5bc23, -- 2035 sd   x28, 440(a1)
  0x1d853383, -- 2036 ld   x7, 472(x10)   -- row 28
  0x43f3de13, -- 2037 srai x28, x7, 63
  0x1c75b023, -- 2038 sd   x7, 448(a1)
  0x1dc5b423, -- 2039 sd   x28, 456(a1)
  0x3a853383, -- 2040 ld   x7, 936(x10)   -- row 29
  0x43f3de13, -- 2041 srai x28, x7, 63
  0x1c75b823, -- 2042 sd   x7, 464(a1)
  0x1dc5bc23, -- 2043 sd   x28, 472(a1)
  0x57050513, -- 2044 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2045 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 2046 srai x28, x7, 63
  0x1e75b023, -- 2047 sd   x7, 480(a1)
  0x1fc5b423, -- 2048 sd   x28, 488(a1)
  0x1d853383, -- 2049 ld   x7, 472(x10)   -- row 31
  0x43f3de13, -- 2050 srai x28, x7, 63
  0x1e75b823, -- 2051 sd   x7, 496(a1)
  0x1fc5bc23, -- 2052 sd   x28, 504(a1)
  0x3a853383, -- 2053 ld   x7, 936(x10)   -- row 32
  0x43f3de13, -- 2054 srai x28, x7, 63
  0x2075b023, -- 2055 sd   x7, 512(a1)
  0x21c5b423, -- 2056 sd   x28, 520(a1)
  0x57050513, -- 2057 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2058 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 2059 srai x28, x7, 63
  0x2075b823, -- 2060 sd   x7, 528(a1)
  0x21c5bc23, -- 2061 sd   x28, 536(a1)
  0x1d853383, -- 2062 ld   x7, 472(x10)   -- row 34
  0x43f3de13, -- 2063 srai x28, x7, 63
  0x2275b023, -- 2064 sd   x7, 544(a1)
  0x23c5b423, -- 2065 sd   x28, 552(a1)
  0x3a853383, -- 2066 ld   x7, 936(x10)   -- row 35
  0x43f3de13, -- 2067 srai x28, x7, 63
  0x2275b823, -- 2068 sd   x7, 560(a1)
  0x23c5bc23, -- 2069 sd   x28, 568(a1)
  0x57050513, -- 2070 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2071 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 2072 srai x28, x7, 63
  0x2475b023, -- 2073 sd   x7, 576(a1)
  0x25c5b423, -- 2074 sd   x28, 584(a1)
  0x1d853383, -- 2075 ld   x7, 472(x10)   -- row 37
  0x43f3de13, -- 2076 srai x28, x7, 63
  0x2475b823, -- 2077 sd   x7, 592(a1)
  0x25c5bc23, -- 2078 sd   x28, 600(a1)
  0x3a853383, -- 2079 ld   x7, 936(x10)   -- row 38
  0x43f3de13, -- 2080 srai x28, x7, 63
  0x2675b023, -- 2081 sd   x7, 608(a1)
  0x27c5b423, -- 2082 sd   x28, 616(a1)
  0x57050513, -- 2083 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2084 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 2085 srai x28, x7, 63
  0x2675b823, -- 2086 sd   x7, 624(a1)
  0x27c5bc23, -- 2087 sd   x28, 632(a1)
  0x1d853383, -- 2088 ld   x7, 472(x10)   -- row 40
  0x43f3de13, -- 2089 srai x28, x7, 63
  0x2875b023, -- 2090 sd   x7, 640(a1)
  0x29c5b423, -- 2091 sd   x28, 648(a1)
  0x3a853383, -- 2092 ld   x7, 936(x10)   -- row 41
  0x43f3de13, -- 2093 srai x28, x7, 63
  0x2875b823, -- 2094 sd   x7, 656(a1)
  0x29c5bc23, -- 2095 sd   x28, 664(a1)
  0x57050513, -- 2096 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2097 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 2098 srai x28, x7, 63
  0x2a75b023, -- 2099 sd   x7, 672(a1)
  0x2bc5b423, -- 2100 sd   x28, 680(a1)
  0x1d853383, -- 2101 ld   x7, 472(x10)   -- row 43
  0x43f3de13, -- 2102 srai x28, x7, 63
  0x2a75b823, -- 2103 sd   x7, 688(a1)
  0x2bc5bc23, -- 2104 sd   x28, 696(a1)
  0x3a853383, -- 2105 ld   x7, 936(x10)   -- row 44
  0x43f3de13, -- 2106 srai x28, x7, 63
  0x2c75b023, -- 2107 sd   x7, 704(a1)
  0x2dc5b423, -- 2108 sd   x28, 712(a1)
  0x57050513, -- 2109 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2110 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 2111 srai x28, x7, 63
  0x2c75b823, -- 2112 sd   x7, 720(a1)
  0x2dc5bc23, -- 2113 sd   x28, 728(a1)
  0x1d853383, -- 2114 ld   x7, 472(x10)   -- row 46
  0x43f3de13, -- 2115 srai x28, x7, 63
  0x2e75b023, -- 2116 sd   x7, 736(a1)
  0x2fc5b423, -- 2117 sd   x28, 744(a1)
  0x3a853383, -- 2118 ld   x7, 936(x10)   -- row 47
  0x43f3de13, -- 2119 srai x28, x7, 63
  0x2e75b823, -- 2120 sd   x7, 752(a1)
  0x2fc5bc23, -- 2121 sd   x28, 760(a1)
  0x57050513, -- 2122 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2123 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 2124 srai x28, x7, 63
  0x3075b023, -- 2125 sd   x7, 768(a1)
  0x31c5b423, -- 2126 sd   x28, 776(a1)
  0x1d853383, -- 2127 ld   x7, 472(x10)   -- row 49
  0x43f3de13, -- 2128 srai x28, x7, 63
  0x3075b823, -- 2129 sd   x7, 784(a1)
  0x31c5bc23, -- 2130 sd   x28, 792(a1)
  0x3a853383, -- 2131 ld   x7, 936(x10)   -- row 50
  0x43f3de13, -- 2132 srai x28, x7, 63
  0x3275b023, -- 2133 sd   x7, 800(a1)
  0x33c5b423, -- 2134 sd   x28, 808(a1)
  0x57050513, -- 2135 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2136 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 2137 srai x28, x7, 63
  0x3275b823, -- 2138 sd   x7, 816(a1)
  0x33c5bc23, -- 2139 sd   x28, 824(a1)
  0x1d853383, -- 2140 ld   x7, 472(x10)   -- row 52
  0x43f3de13, -- 2141 srai x28, x7, 63
  0x3475b023, -- 2142 sd   x7, 832(a1)
  0x35c5b423, -- 2143 sd   x28, 840(a1)
  0x3a853383, -- 2144 ld   x7, 936(x10)   -- row 53
  0x43f3de13, -- 2145 srai x28, x7, 63
  0x3475b823, -- 2146 sd   x7, 848(a1)
  0x35c5bc23, -- 2147 sd   x28, 856(a1)
  0x57050513, -- 2148 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2149 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 2150 srai x28, x7, 63
  0x3675b023, -- 2151 sd   x7, 864(a1)
  0x37c5b423, -- 2152 sd   x28, 872(a1)
  0x1d853383, -- 2153 ld   x7, 472(x10)   -- row 55
  0x43f3de13, -- 2154 srai x28, x7, 63
  0x3675b823, -- 2155 sd   x7, 880(a1)
  0x37c5bc23, -- 2156 sd   x28, 888(a1)
  0x3a853383, -- 2157 ld   x7, 936(x10)   -- row 56
  0x43f3de13, -- 2158 srai x28, x7, 63
  0x3875b023, -- 2159 sd   x7, 896(a1)
  0x39c5b423, -- 2160 sd   x28, 904(a1)
  0x57050513, -- 2161 addi a0, a0, 1392         -- three rows of stride 464
  0x00853383, -- 2162 ld   x7, 8(x10)   -- row 57
  0x43f3de13, -- 2163 srai x28, x7, 63
  0x3875b823, -- 2164 sd   x7, 912(a1)
  0x39c5bc23, -- 2165 sd   x28, 920(a1)
  0x00000513, -- 2166 addi a0, x0, 0
  0x00000073, -- 2167 ecall
  0x00853383, -- 2168 ld   x7, 8(x10)   -- row 0
  0x43f3de13, -- 2169 srai x28, x7, 63
  0x0075b023, -- 2170 sd   x7, 0(a1)
  0x01c5b423, -- 2171 sd   x28, 8(a1)
  0x1d053383, -- 2172 ld   x7, 464(x10)   -- row 1
  0x43f3de13, -- 2173 srai x28, x7, 63
  0x0075b823, -- 2174 sd   x7, 16(a1)
  0x01c5bc23, -- 2175 sd   x28, 24(a1)
  0x39853383, -- 2176 ld   x7, 920(x10)   -- row 2
  0x43f3de13, -- 2177 srai x28, x7, 63
  0x0275b023, -- 2178 sd   x7, 32(a1)
  0x03c5b423, -- 2179 sd   x28, 40(a1)
  0x55850513, -- 2180 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2181 ld   x7, 8(x10)   -- row 3
  0x43f3de13, -- 2182 srai x28, x7, 63
  0x0275b823, -- 2183 sd   x7, 48(a1)
  0x03c5bc23, -- 2184 sd   x28, 56(a1)
  0x1d053383, -- 2185 ld   x7, 464(x10)   -- row 4
  0x43f3de13, -- 2186 srai x28, x7, 63
  0x0475b023, -- 2187 sd   x7, 64(a1)
  0x05c5b423, -- 2188 sd   x28, 72(a1)
  0x39853383, -- 2189 ld   x7, 920(x10)   -- row 5
  0x43f3de13, -- 2190 srai x28, x7, 63
  0x0475b823, -- 2191 sd   x7, 80(a1)
  0x05c5bc23, -- 2192 sd   x28, 88(a1)
  0x55850513, -- 2193 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2194 ld   x7, 8(x10)   -- row 6
  0x43f3de13, -- 2195 srai x28, x7, 63
  0x0675b023, -- 2196 sd   x7, 96(a1)
  0x07c5b423, -- 2197 sd   x28, 104(a1)
  0x1d053383, -- 2198 ld   x7, 464(x10)   -- row 7
  0x43f3de13, -- 2199 srai x28, x7, 63
  0x0675b823, -- 2200 sd   x7, 112(a1)
  0x07c5bc23, -- 2201 sd   x28, 120(a1)
  0x39853383, -- 2202 ld   x7, 920(x10)   -- row 8
  0x43f3de13, -- 2203 srai x28, x7, 63
  0x0875b023, -- 2204 sd   x7, 128(a1)
  0x09c5b423, -- 2205 sd   x28, 136(a1)
  0x55850513, -- 2206 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2207 ld   x7, 8(x10)   -- row 9
  0x43f3de13, -- 2208 srai x28, x7, 63
  0x0875b823, -- 2209 sd   x7, 144(a1)
  0x09c5bc23, -- 2210 sd   x28, 152(a1)
  0x1d053383, -- 2211 ld   x7, 464(x10)   -- row 10
  0x43f3de13, -- 2212 srai x28, x7, 63
  0x0a75b023, -- 2213 sd   x7, 160(a1)
  0x0bc5b423, -- 2214 sd   x28, 168(a1)
  0x39853383, -- 2215 ld   x7, 920(x10)   -- row 11
  0x43f3de13, -- 2216 srai x28, x7, 63
  0x0a75b823, -- 2217 sd   x7, 176(a1)
  0x0bc5bc23, -- 2218 sd   x28, 184(a1)
  0x55850513, -- 2219 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2220 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 2221 srai x28, x7, 63
  0x0c75b023, -- 2222 sd   x7, 192(a1)
  0x0dc5b423, -- 2223 sd   x28, 200(a1)
  0x1d053383, -- 2224 ld   x7, 464(x10)   -- row 13
  0x43f3de13, -- 2225 srai x28, x7, 63
  0x0c75b823, -- 2226 sd   x7, 208(a1)
  0x0dc5bc23, -- 2227 sd   x28, 216(a1)
  0x39853383, -- 2228 ld   x7, 920(x10)   -- row 14
  0x43f3de13, -- 2229 srai x28, x7, 63
  0x0e75b023, -- 2230 sd   x7, 224(a1)
  0x0fc5b423, -- 2231 sd   x28, 232(a1)
  0x55850513, -- 2232 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2233 ld   x7, 8(x10)   -- row 15
  0x43f3de13, -- 2234 srai x28, x7, 63
  0x0e75b823, -- 2235 sd   x7, 240(a1)
  0x0fc5bc23, -- 2236 sd   x28, 248(a1)
  0x1d053383, -- 2237 ld   x7, 464(x10)   -- row 16
  0x43f3de13, -- 2238 srai x28, x7, 63
  0x1075b023, -- 2239 sd   x7, 256(a1)
  0x11c5b423, -- 2240 sd   x28, 264(a1)
  0x39853383, -- 2241 ld   x7, 920(x10)   -- row 17
  0x43f3de13, -- 2242 srai x28, x7, 63
  0x1075b823, -- 2243 sd   x7, 272(a1)
  0x11c5bc23, -- 2244 sd   x28, 280(a1)
  0x55850513, -- 2245 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2246 ld   x7, 8(x10)   -- row 18
  0x43f3de13, -- 2247 srai x28, x7, 63
  0x1275b023, -- 2248 sd   x7, 288(a1)
  0x13c5b423, -- 2249 sd   x28, 296(a1)
  0x1d053383, -- 2250 ld   x7, 464(x10)   -- row 19
  0x43f3de13, -- 2251 srai x28, x7, 63
  0x1275b823, -- 2252 sd   x7, 304(a1)
  0x13c5bc23, -- 2253 sd   x28, 312(a1)
  0x39853383, -- 2254 ld   x7, 920(x10)   -- row 20
  0x43f3de13, -- 2255 srai x28, x7, 63
  0x1475b023, -- 2256 sd   x7, 320(a1)
  0x15c5b423, -- 2257 sd   x28, 328(a1)
  0x55850513, -- 2258 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2259 ld   x7, 8(x10)   -- row 21
  0x43f3de13, -- 2260 srai x28, x7, 63
  0x1475b823, -- 2261 sd   x7, 336(a1)
  0x15c5bc23, -- 2262 sd   x28, 344(a1)
  0x1d053383, -- 2263 ld   x7, 464(x10)   -- row 22
  0x43f3de13, -- 2264 srai x28, x7, 63
  0x1675b023, -- 2265 sd   x7, 352(a1)
  0x17c5b423, -- 2266 sd   x28, 360(a1)
  0x39853383, -- 2267 ld   x7, 920(x10)   -- row 23
  0x43f3de13, -- 2268 srai x28, x7, 63
  0x1675b823, -- 2269 sd   x7, 368(a1)
  0x17c5bc23, -- 2270 sd   x28, 376(a1)
  0x55850513, -- 2271 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2272 ld   x7, 8(x10)   -- row 24
  0x43f3de13, -- 2273 srai x28, x7, 63
  0x1875b023, -- 2274 sd   x7, 384(a1)
  0x19c5b423, -- 2275 sd   x28, 392(a1)
  0x1d053383, -- 2276 ld   x7, 464(x10)   -- row 25
  0x43f3de13, -- 2277 srai x28, x7, 63
  0x1875b823, -- 2278 sd   x7, 400(a1)
  0x19c5bc23, -- 2279 sd   x28, 408(a1)
  0x39853383, -- 2280 ld   x7, 920(x10)   -- row 26
  0x43f3de13, -- 2281 srai x28, x7, 63
  0x1a75b023, -- 2282 sd   x7, 416(a1)
  0x1bc5b423, -- 2283 sd   x28, 424(a1)
  0x55850513, -- 2284 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2285 ld   x7, 8(x10)   -- row 27
  0x43f3de13, -- 2286 srai x28, x7, 63
  0x1a75b823, -- 2287 sd   x7, 432(a1)
  0x1bc5bc23, -- 2288 sd   x28, 440(a1)
  0x1d053383, -- 2289 ld   x7, 464(x10)   -- row 28
  0x43f3de13, -- 2290 srai x28, x7, 63
  0x1c75b023, -- 2291 sd   x7, 448(a1)
  0x1dc5b423, -- 2292 sd   x28, 456(a1)
  0x39853383, -- 2293 ld   x7, 920(x10)   -- row 29
  0x43f3de13, -- 2294 srai x28, x7, 63
  0x1c75b823, -- 2295 sd   x7, 464(a1)
  0x1dc5bc23, -- 2296 sd   x28, 472(a1)
  0x55850513, -- 2297 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2298 ld   x7, 8(x10)   -- row 30
  0x43f3de13, -- 2299 srai x28, x7, 63
  0x1e75b023, -- 2300 sd   x7, 480(a1)
  0x1fc5b423, -- 2301 sd   x28, 488(a1)
  0x1d053383, -- 2302 ld   x7, 464(x10)   -- row 31
  0x43f3de13, -- 2303 srai x28, x7, 63
  0x1e75b823, -- 2304 sd   x7, 496(a1)
  0x1fc5bc23, -- 2305 sd   x28, 504(a1)
  0x39853383, -- 2306 ld   x7, 920(x10)   -- row 32
  0x43f3de13, -- 2307 srai x28, x7, 63
  0x2075b023, -- 2308 sd   x7, 512(a1)
  0x21c5b423, -- 2309 sd   x28, 520(a1)
  0x55850513, -- 2310 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2311 ld   x7, 8(x10)   -- row 33
  0x43f3de13, -- 2312 srai x28, x7, 63
  0x2075b823, -- 2313 sd   x7, 528(a1)
  0x21c5bc23, -- 2314 sd   x28, 536(a1)
  0x1d053383, -- 2315 ld   x7, 464(x10)   -- row 34
  0x43f3de13, -- 2316 srai x28, x7, 63
  0x2275b023, -- 2317 sd   x7, 544(a1)
  0x23c5b423, -- 2318 sd   x28, 552(a1)
  0x39853383, -- 2319 ld   x7, 920(x10)   -- row 35
  0x43f3de13, -- 2320 srai x28, x7, 63
  0x2275b823, -- 2321 sd   x7, 560(a1)
  0x23c5bc23, -- 2322 sd   x28, 568(a1)
  0x55850513, -- 2323 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2324 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 2325 srai x28, x7, 63
  0x2475b023, -- 2326 sd   x7, 576(a1)
  0x25c5b423, -- 2327 sd   x28, 584(a1)
  0x1d053383, -- 2328 ld   x7, 464(x10)   -- row 37
  0x43f3de13, -- 2329 srai x28, x7, 63
  0x2475b823, -- 2330 sd   x7, 592(a1)
  0x25c5bc23, -- 2331 sd   x28, 600(a1)
  0x39853383, -- 2332 ld   x7, 920(x10)   -- row 38
  0x43f3de13, -- 2333 srai x28, x7, 63
  0x2675b023, -- 2334 sd   x7, 608(a1)
  0x27c5b423, -- 2335 sd   x28, 616(a1)
  0x55850513, -- 2336 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2337 ld   x7, 8(x10)   -- row 39
  0x43f3de13, -- 2338 srai x28, x7, 63
  0x2675b823, -- 2339 sd   x7, 624(a1)
  0x27c5bc23, -- 2340 sd   x28, 632(a1)
  0x1d053383, -- 2341 ld   x7, 464(x10)   -- row 40
  0x43f3de13, -- 2342 srai x28, x7, 63
  0x2875b023, -- 2343 sd   x7, 640(a1)
  0x29c5b423, -- 2344 sd   x28, 648(a1)
  0x39853383, -- 2345 ld   x7, 920(x10)   -- row 41
  0x43f3de13, -- 2346 srai x28, x7, 63
  0x2875b823, -- 2347 sd   x7, 656(a1)
  0x29c5bc23, -- 2348 sd   x28, 664(a1)
  0x55850513, -- 2349 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2350 ld   x7, 8(x10)   -- row 42
  0x43f3de13, -- 2351 srai x28, x7, 63
  0x2a75b023, -- 2352 sd   x7, 672(a1)
  0x2bc5b423, -- 2353 sd   x28, 680(a1)
  0x1d053383, -- 2354 ld   x7, 464(x10)   -- row 43
  0x43f3de13, -- 2355 srai x28, x7, 63
  0x2a75b823, -- 2356 sd   x7, 688(a1)
  0x2bc5bc23, -- 2357 sd   x28, 696(a1)
  0x39853383, -- 2358 ld   x7, 920(x10)   -- row 44
  0x43f3de13, -- 2359 srai x28, x7, 63
  0x2c75b023, -- 2360 sd   x7, 704(a1)
  0x2dc5b423, -- 2361 sd   x28, 712(a1)
  0x55850513, -- 2362 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2363 ld   x7, 8(x10)   -- row 45
  0x43f3de13, -- 2364 srai x28, x7, 63
  0x2c75b823, -- 2365 sd   x7, 720(a1)
  0x2dc5bc23, -- 2366 sd   x28, 728(a1)
  0x1d053383, -- 2367 ld   x7, 464(x10)   -- row 46
  0x43f3de13, -- 2368 srai x28, x7, 63
  0x2e75b023, -- 2369 sd   x7, 736(a1)
  0x2fc5b423, -- 2370 sd   x28, 744(a1)
  0x39853383, -- 2371 ld   x7, 920(x10)   -- row 47
  0x43f3de13, -- 2372 srai x28, x7, 63
  0x2e75b823, -- 2373 sd   x7, 752(a1)
  0x2fc5bc23, -- 2374 sd   x28, 760(a1)
  0x55850513, -- 2375 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2376 ld   x7, 8(x10)   -- row 48
  0x43f3de13, -- 2377 srai x28, x7, 63
  0x3075b023, -- 2378 sd   x7, 768(a1)
  0x31c5b423, -- 2379 sd   x28, 776(a1)
  0x1d053383, -- 2380 ld   x7, 464(x10)   -- row 49
  0x43f3de13, -- 2381 srai x28, x7, 63
  0x3075b823, -- 2382 sd   x7, 784(a1)
  0x31c5bc23, -- 2383 sd   x28, 792(a1)
  0x39853383, -- 2384 ld   x7, 920(x10)   -- row 50
  0x43f3de13, -- 2385 srai x28, x7, 63
  0x3275b023, -- 2386 sd   x7, 800(a1)
  0x33c5b423, -- 2387 sd   x28, 808(a1)
  0x55850513, -- 2388 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2389 ld   x7, 8(x10)   -- row 51
  0x43f3de13, -- 2390 srai x28, x7, 63
  0x3275b823, -- 2391 sd   x7, 816(a1)
  0x33c5bc23, -- 2392 sd   x28, 824(a1)
  0x1d053383, -- 2393 ld   x7, 464(x10)   -- row 52
  0x43f3de13, -- 2394 srai x28, x7, 63
  0x3475b023, -- 2395 sd   x7, 832(a1)
  0x35c5b423, -- 2396 sd   x28, 840(a1)
  0x39853383, -- 2397 ld   x7, 920(x10)   -- row 53
  0x43f3de13, -- 2398 srai x28, x7, 63
  0x3475b823, -- 2399 sd   x7, 848(a1)
  0x35c5bc23, -- 2400 sd   x28, 856(a1)
  0x55850513, -- 2401 addi a0, a0, 1368         -- three rows of stride 456
  0x00853383, -- 2402 ld   x7, 8(x10)   -- row 54
  0x43f3de13, -- 2403 srai x28, x7, 63
  0x3675b023, -- 2404 sd   x7, 864(a1)
  0x37c5b423, -- 2405 sd   x28, 872(a1)
  0x1d053383, -- 2406 ld   x7, 464(x10)   -- row 55
  0x43f3de13, -- 2407 srai x28, x7, 63
  0x3675b823, -- 2408 sd   x7, 880(a1)
  0x37c5bc23, -- 2409 sd   x28, 888(a1)
  0x39853383, -- 2410 ld   x7, 920(x10)   -- row 56
  0x43f3de13, -- 2411 srai x28, x7, 63
  0x3875b023, -- 2412 sd   x7, 896(a1)
  0x39c5b423, -- 2413 sd   x28, 904(a1)
  0x00000513, -- 2414 addi a0, x0, 0
  0x00000073, -- 2415 ecall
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

/-! ### One interleaved peel test

Each peeled body is preceded by `addi x30, x0, m` and `bltu a2, x30, <past this body>`, walked in
descending `m`. Both outcomes are proved once here, over an *abstract* start state. Doing it
inline instead — one `let` per instruction, chained — makes the carried-register and carried-memory
`rfl`s unfold every earlier `execInstrBr` at once, and that exceeds the heartbeat limit from the
fourth test on. With the state abstracted behind an existential each unfold is one step deep. -/

private theorem ktest_taken {n m idx tgt : Nat} {imm : BitVec 12} {off : BitVec 13}
    {s : State} {regions : MemoryRegions}
    (cA : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 imm)))
    (cB : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.BLTU .x12 .x30 off)))
    (hidx : idx + 1 < 2 ^ 40) (hm : (0 : Word) + signExtend12 imm = word m)
    (hlt : n < m) (hmb : m < 2 ^ 64) (hnb : n < 2 ^ 64)
    (hjump : word (4096 + 4 * (idx + 1)) + signExtend13 off = word (4096 + 4 * tgt))
    (pc : s.pc = word (4096 + 4 * idx)) (count : s.getReg .x12 = word n) :
    ∃ next, GuardedRuns regions image s next 2 2 ∧ next.pc = word (4096 + 4 * tgt) ∧
      next.getReg .x5 = s.getReg .x5 ∧ next.getReg .x6 = s.getReg .x6 ∧
      next.getReg .x10 = s.getReg .x10 ∧ next.getReg .x11 = s.getReg .x11 ∧
      next.getReg .x12 = s.getReg .x12 ∧ (∀ a : Word, next.getMem a = s.getMem a) := by
  let t := execInstrBr s (.ADDI .x30 .x0 imm)
  have tPc : t.pc = word (4096 + 4 * (idx + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have tRun : GuardedRuns regions image s t 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s idx (.base (.ADDI .x30 .x0 imm)) (by omega) pc cA) rfl rfl
  have tX30 : t.getReg .x30 = word m := by
    change s.getReg .x0 + signExtend12 imm = _
    rw [show s.getReg .x0 = (0 : Word) from rfl]; exact hm
  have tX12 : t.getReg .x12 = word n := by change s.getReg .x12 = _; exact count
  let u := execInstrBr t (.BLTU .x12 .x30 off)
  have cond : (BitVec.ult (t.getReg .x12) (t.getReg .x30)) = true := by
    rw [tX12, tX30, ult_word hnb hmb]; exact hlt
  have uPc : u.pc = word (4096 + 4 * tgt) := by
    dsimp only [u, execInstrBr]
    rw [if_pos cond]
    change t.pc + signExtend13 off = _
    rw [tPc]; exact hjump
  have uRun : GuardedRuns regions image t u 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t (idx + 1) (.base (.BLTU .x12 .x30 off)) (by omega) tPc cB) rfl rfl
  refine ⟨u, by simpa using tRun.thenDo uRun, uPc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · intro a; rw [branch_mem]; rfl

private theorem ktest_fall {n m idx : Nat} {imm : BitVec 12} {off : BitVec 13}
    {s : State} {regions : MemoryRegions}
    (cA : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 imm)))
    (cB : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.BLTU .x12 .x30 off)))
    (hidx : idx + 1 < 2 ^ 40) (hm : (0 : Word) + signExtend12 imm = word m)
    (hge : m ≤ n) (hmb : m < 2 ^ 64) (hnb : n < 2 ^ 64)
    (pc : s.pc = word (4096 + 4 * idx)) (count : s.getReg .x12 = word n) :
    ∃ next, GuardedRuns regions image s next 2 2 ∧ next.pc = word (4096 + 4 * (idx + 2)) ∧
      next.getReg .x5 = s.getReg .x5 ∧ next.getReg .x6 = s.getReg .x6 ∧
      next.getReg .x10 = s.getReg .x10 ∧ next.getReg .x11 = s.getReg .x11 ∧
      next.getReg .x12 = s.getReg .x12 ∧ (∀ a : Word, next.getMem a = s.getMem a) := by
  let t := execInstrBr s (.ADDI .x30 .x0 imm)
  have tPc : t.pc = word (4096 + 4 * (idx + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have tRun : GuardedRuns regions image s t 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s idx (.base (.ADDI .x30 .x0 imm)) (by omega) pc cA) rfl rfl
  have tX30 : t.getReg .x30 = word m := by
    change s.getReg .x0 + signExtend12 imm = _
    rw [show s.getReg .x0 = (0 : Word) from rfl]; exact hm
  have tX12 : t.getReg .x12 = word n := by change s.getReg .x12 = _; exact count
  let u := execInstrBr t (.BLTU .x12 .x30 off)
  have cond : ¬((BitVec.ult (t.getReg .x12) (t.getReg .x30)) = true) := by
    rw [tX12, tX30, ult_word hnb hmb]; omega
  have uPc : u.pc = word (4096 + 4 * (idx + 2)) := by
    dsimp only [u, execInstrBr]
    rw [if_neg cond]
    change t.pc + 4 = _
    rw [tPc, pc_step]; congr 1
  have uRun : GuardedRuns regions image t u 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t (idx + 1) (.base (.BLTU .x12 .x30 off)) (by omega) tPc cB) rfl rfl
  refine ⟨u, by simpa using tRun.thenDo uRun, uPc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · rw [branch_regs]; rfl
  · intro a; rw [branch_mem]; rfl

/-! ### The generic chain

The generic path repeats one five-instruction block, so a single induction over the block index
covers all but the last of its rows (from code offset five).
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
    (pc : s.pc = word 0x1478) (row : RowsOne n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ RowsOne n (index + 1) input next ∧
      next.pc = if index + 1 < n then word 0x1478 else word 0x148c := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BLTU .x11 .x15 (-16))

  have at1 : s1.pc = word 0x147c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = word 0x1480 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = word 0x1484 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = word 0x1488 := by change s3.pc + 4 = _; rw [at3]; rfl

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
      (fetch_of_code image s 286 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 287 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, lowAddr]; exact acc.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 288 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 289 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 290 (.base (.BLTU .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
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
        then word 0x1478 else word 0x148c := by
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
    (pc : start.pc = word 0x1478) (initial : RowsOne n 0 input start) (t : Nat) (ht : t ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      RowsOne n t input finish ∧
      finish.pc = if t < n then word 0x1478 else word 0x148c := by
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

private theorem g_ld (i : Nat) (hi : i < 55) :
    (image.code[5 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem g_srai (i : Nat) (hi : i < 55) :
    (image.code[5 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem g_low (i : Nat) (hi : i < 55) :
    (image.code[5 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + i))))) := by
  interval_cases i <;> rfl

private theorem g_high (i : Nat) (hi : i < 55) :
    (image.code[5 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + i) + 8)))) := by
  interval_cases i <;> rfl

private theorem g_add (i : Nat) (hi : i < 55) :
    (image.code[5 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 64` body: 21 three-row windows from code offset 296, then 1 tail row(s). -/

private theorem k64_ld (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[296 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 64 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_srai (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[296 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_low (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[296 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_high (i j : Nat) (hi : i < 21) (hj : j < 3) :
    (image.code[296 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_bump (i : Nat) (hi : i < 21) :
    (image.code[296 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 64)))) := by
  interval_cases i <;> rfl

/-! The `k = 63` body: 20 three-row windows from code offset 577, then 3 tail row(s). -/

private theorem k63_ld (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[577 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_srai (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[577 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_low (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[577 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_high (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[577 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_bump (i : Nat) (hi : i < 20) :
    (image.code[577 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 63)))) := by
  interval_cases i <;> rfl

/-! The `k = 62` body: 20 three-row windows from code offset 853, then 2 tail row(s). -/

private theorem k62_ld (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[853 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 62 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_srai (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[853 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_low (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[853 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_high (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[853 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_bump (i : Nat) (hi : i < 20) :
    (image.code[853 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 62)))) := by
  interval_cases i <;> rfl

/-! The `k = 61` body: 20 three-row windows from code offset 1125, then 1 tail row(s). -/

private theorem k61_ld (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1125 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 61 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_srai (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1125 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_low (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1125 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_high (i j : Nat) (hi : i < 20) (hj : j < 3) :
    (image.code[1125 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_bump (i : Nat) (hi : i < 20) :
    (image.code[1125 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 61)))) := by
  interval_cases i <;> rfl

/-! The `k = 60` body: 19 three-row windows from code offset 1393, then 3 tail row(s). -/

private theorem k60_ld (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1393 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 60 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_srai (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1393 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_low (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1393 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_high (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1393 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_bump (i : Nat) (hi : i < 19) :
    (image.code[1393 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 60)))) := by
  interval_cases i <;> rfl

/-! The `k = 59` body: 19 three-row windows from code offset 1656, then 2 tail row(s). -/

private theorem k59_ld (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1656 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 59 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_srai (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1656 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_low (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1656 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_high (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1656 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_bump (i : Nat) (hi : i < 19) :
    (image.code[1656 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 59)))) := by
  interval_cases i <;> rfl

/-! The `k = 58` body: 19 three-row windows from code offset 1915, then 1 tail row(s). -/

private theorem k58_ld (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1915 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 58 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_srai (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1915 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_low (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1915 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_high (i j : Nat) (hi : i < 19) (hj : j < 3) :
    (image.code[1915 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_bump (i : Nat) (hi : i < 19) :
    (image.code[1915 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 58)))) := by
  interval_cases i <;> rfl

/-! The `k = 57` body: 18 three-row windows from code offset 2168, then 3 tail row(s). -/

private theorem k57_ld (i j : Nat) (hi : i < 18) (hj : j < 3) :
    (image.code[2168 + 13 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 57 * j)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_srai (i j : Nat) (hi : i < 18) (hj : j < 3) :
    (image.code[2168 + 13 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_low (i j : Nat) (hi : i < 18) (hj : j < 3) :
    (image.code[2168 + 13 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (3 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_high (i j : Nat) (hi : i < 18) (hj : j < 3) :
    (image.code[2168 + 13 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (3 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_bump (i : Nat) (hi : i < 18) :
    (image.code[2168 + 13 * i + 12]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 (24 * 57)))) := by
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
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (dims : n ≤ 56)
    (enough : 286 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 286 := by
  have dims64 : n ≤ 64 := by omega
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 56)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1164)
  let start := execInstrBr t3 (.BEQ .x5 .x0 1128)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 56)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 56 := by
    change mid.getReg .x0 + signExtend12 56 = _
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
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1164)) (by decide) at3 rfl) rfl rfl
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
    (fetch_of_code image t3 4 (.base (.BEQ .x5 .x0 1128)) (by decide) at4 rfl) rfl rfl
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
    chain acc dims64 (by omega) (by omega) g_ld g_srai g_low g_high g_add at5 atZero 55
      (le_refl _)
  have chainRow : Rows n 55 (fun m => m < 55) input afterChain := by
    refine chainRow0.weaken ?_
    intro m hm
    exact Or.inr ⟨by omega, by omega⟩
  have chainPc' : afterChain.pc = word (4096 + 4 * 280) := by rw [chainPc]
  obtain ⟨hlow, hhigh⟩ := store_offsets chainRow.dst (show (55 : Nat) ≤ 63 by omega)
  obtain ⟨afterLast, lastRun, lastRow, lastPc⟩ :=
    row_body acc dims64 (show (55 : Nat) < 64 by omega)
      (show (image.code[280]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) from rfl)
      (show (image.code[280 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[280 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 55)))) from rfl)
      (show (image.code[280 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 55 + 8)))) from rfl)
      (by omega) chainPc' (walked_load chainRow.src) hlow hhigh chainRow
  have lastPc' : afterLast.pc = word (4096 + 4 * 284) := by rw [lastPc]
  let z := execInstrBr afterLast (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 285) := by change afterLast.pc + 4 = _; rw [lastPc']; rfl
  have setStatus : GuardedRuns regions image afterLast z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image afterLast 284 (.base (.ADDI .x10 .x0 0)) (by decide) lastPc' rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo chainRun |>.thenDo lastRun
    |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change afterLast.getReg .x5 = _; exact lastRow.halt
  have halted := steps.halt_success
    (fetch_of_code image z 285 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 286)
  dsimp only
  rw [show fuel = (2 + 1 + 1 + 1 + 5 * 55 + 4 + 1) + (fuel - 286 + 1) by omega, halted]
  refine ⟨rfl, fun i => lastRow.lows i ?_, fun i => lastRow.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h55 : i.val = 55
    · exact Or.inr h55
    · exact Or.inl (by omega)
  · have := i.isLt
    by_cases h55 : i.val = 55
    · exact Or.inr h55
    · exact Or.inl (by omega)

/-! ### Leaving the generic path

The peeled dimensions share the prologue and the peel test. -/

private theorem kentry {n : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word 0x1000) (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word 2)
    (h57 : 57 ≤ n) (h64 : n ≤ 64) :
    ∃ mid, GuardedRuns regions image s mid 4 4 ∧ mid.pc = word (4096 + 4 * 294) ∧
      mid.getReg .x5 = 1 ∧ mid.getReg .x6 = word (8 * n) ∧
      mid.getReg .x10 = s.getReg .x10 ∧ mid.getReg .x11 = s.getReg .x11 ∧
      mid.getReg .x12 = word n ∧ (∀ a : Word, mid.getMem a = s.getMem a) := by
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 56)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1164)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 56)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 56 := by
    change mid.getReg .x0 + signExtend12 56 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have hx12 : t2.getReg .x12 = word n := by
    change mid.getReg .x12 = _; exact midCount.trans count
  have isPeel : (BitVec.ult (t2.getReg .x30) (t2.getReg .x12)) = true := by
    rw [hx30, hx12, ult_word (by omega) (by omega)]
    omega
  have at4 : t3.pc = word (4096 + 4 * 294) := by
    dsimp only [t3, execInstrBr]
    rw [if_pos isPeel]
    change t2.pc + signExtend13 1164 = _
    rw [at3]; decide
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1164)) (by decide) at3 rfl) rfl rfl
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
    (enough : 285 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 285 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_fall (n := 64) (m := 64)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 296) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 64 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  have atZero : Rows 64 0 (fun _ => False) input e64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e64_x5]; exact midHalt
    · rw [e64_x6]; exact midStride
    · rw [e64_x10, midSrc, src]; apply congrArg word; omega
    · rw [e64_x11, midDst]; exact dst
    · intro i; rw [e64MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k64_ld k64_srai k64_low k64_high
      k64_bump e64Pc atZero 21 (le_refl _)
  have chainRow : Rows 64 63 (fun m => m < 63) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 569) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (63 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (63 : Nat) < 64 by omega)
      (show (image.code[569]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 64 * 0)))) from rfl)
      (show (image.code[569 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[569 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 63)))) from rfl)
      (show (image.code[569 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 63 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 569) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 64 * 0))
          = word (source 64 63) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 573) := by rw [tail0Pc]
  let z := execInstrBr tail0 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 574) := by
    change tail0.pc + 4 = _; rw [tail0Pc']; rfl
  have setStatus : GuardedRuns regions image tail0 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail0 573 (.base (.ADDI .x10 .x0 0)) (by decide) tail0Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail0.getReg .x5 = _; exact tail0Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 574 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 285)
  dsimp only
  rw [show fuel = (4 + 2 + 13 * 21 + 4 + 1) + (fuel - 285 + 1) by omega, halted]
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
    (enough : 282 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 282 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 63) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 63 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_fall (n := 63) (m := 63)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 577) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 63 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  have atZero : Rows 63 0 (fun _ => False) input e63 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e63M_x5]; exact midHalt
    · rw [e63M_x6]; exact midStride
    · rw [e63M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e63M_x11, midDst]; exact dst
    · intro i; rw [e63MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k63_ld k63_srai k63_low k63_high
      k63_bump e63Pc atZero 20 (le_refl _)
  have chainRow : Rows 63 60 (fun m => m < 60) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 837) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (60 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (60 : Nat) < 64 by omega)
      (show (image.code[837]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * 0)))) from rfl)
      (show (image.code[837 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[837 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 60)))) from rfl)
      (show (image.code[837 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 60 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 837) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 63 * 0))
          = word (source 63 60) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 841) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (61 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (61 : Nat) < 64 by omega)
      (show (image.code[841]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * 1)))) from rfl)
      (show (image.code[841 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[841 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 61)))) from rfl)
      (show (image.code[841 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 61 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 841) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 63 * 1))
          = word (source 63 61) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 845) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (62 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (62 : Nat) < 64 by omega)
      (show (image.code[845]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 63 * 2)))) from rfl)
      (show (image.code[845 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[845 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 62)))) from rfl)
      (show (image.code[845 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 62 + 8)))) from rfl)
      (by omega) (show tail1.pc = word (4096 + 4 * 845) from by rw [tail1Pc'])
      (show tail1.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 63 * 2))
          = word (source 63 62) from
        group_load (by omega) (show (2 : Nat) < 3 by omega) tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 849) := by rw [tail2Pc]
  let z := execInstrBr tail2 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 850) := by
    change tail2.pc + 4 = _; rw [tail2Pc']; rfl
  have setStatus : GuardedRuns regions image tail2 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail2 849 (.base (.ADDI .x10 .x0 0)) (by decide) tail2Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail2.getReg .x5 = _; exact tail2Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 850 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 282)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 13 * 20 + 4 + 4 + 4 + 1) + (fuel - 282 + 1) by omega, halted]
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
    (enough : 280 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 280 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 62) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 62 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 62) (m := 63) (tgt := 851)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 851) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 62 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  obtain ⟨e62, e62Run, e62Pc0, e62_x5, e62_x6, e62_x10, e62_x11, e62X12,
      e62Mem⟩ :=
    ktest_fall (n := 62) (m := 62)
      (show (image.code[851]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[851 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1084)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 853) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 62 := e62X12.trans e63Count
  have e62MemS (a : Word) : e62.getMem a = s.getMem a :=
    (e62Mem a).trans (e63MemS a)
  have e62M_x5 : e62.getReg .x5 = mid.getReg .x5 :=
    e62_x5.trans e63M_x5
  have e62M_x6 : e62.getReg .x6 = mid.getReg .x6 :=
    e62_x6.trans e63M_x6
  have e62M_x10 : e62.getReg .x10 = mid.getReg .x10 :=
    e62_x10.trans e63M_x10
  have e62M_x11 : e62.getReg .x11 = mid.getReg .x11 :=
    e62_x11.trans e63M_x11
  have atZero : Rows 62 0 (fun _ => False) input e62 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e62M_x5]; exact midHalt
    · rw [e62M_x6]; exact midStride
    · rw [e62M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e62M_x11, midDst]; exact dst
    · intro i; rw [e62MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k62_ld k62_srai k62_low k62_high
      k62_bump e62Pc atZero 20 (le_refl _)
  have chainRow : Rows 62 60 (fun m => m < 60) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1113) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (60 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (60 : Nat) < 64 by omega)
      (show (image.code[1113]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 62 * 0)))) from rfl)
      (show (image.code[1113 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1113 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 60)))) from rfl)
      (show (image.code[1113 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 60 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 1113) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 62 * 0))
          = word (source 62 60) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1117) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (61 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (61 : Nat) < 64 by omega)
      (show (image.code[1117]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 62 * 1)))) from rfl)
      (show (image.code[1117 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1117 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 61)))) from rfl)
      (show (image.code[1117 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 61 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 1117) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 62 * 1))
          = word (source 62 61) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1121) := by rw [tail1Pc]
  let z := execInstrBr tail1 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1122) := by
    change tail1.pc + 4 = _; rw [tail1Pc']; rfl
  have setStatus : GuardedRuns regions image tail1 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail1 1121 (.base (.ADDI .x10 .x0 0)) (by decide) tail1Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail1.getReg .x5 = _; exact tail1Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1122 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 280)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 2 + 13 * 20 + 4 + 4 + 1) + (fuel - 280 + 1) by omega, halted]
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
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 61) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 61 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 61) (m := 63) (tgt := 851)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 851) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 61 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  obtain ⟨e62, e62Run, e62Pc0, e62_x5, e62_x6, e62_x10, e62_x11, e62X12,
      e62Mem⟩ :=
    ktest_taken (n := 61) (m := 62) (tgt := 1123)
      (show (image.code[851]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[851 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1084)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1123) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 61 := e62X12.trans e63Count
  have e62MemS (a : Word) : e62.getMem a = s.getMem a :=
    (e62Mem a).trans (e63MemS a)
  have e62M_x5 : e62.getReg .x5 = mid.getReg .x5 :=
    e62_x5.trans e63M_x5
  have e62M_x6 : e62.getReg .x6 = mid.getReg .x6 :=
    e62_x6.trans e63M_x6
  have e62M_x10 : e62.getReg .x10 = mid.getReg .x10 :=
    e62_x10.trans e63M_x10
  have e62M_x11 : e62.getReg .x11 = mid.getReg .x11 :=
    e62_x11.trans e63M_x11
  obtain ⟨e61, e61Run, e61Pc0, e61_x5, e61_x6, e61_x10, e61_x11, e61X12,
      e61Mem⟩ :=
    ktest_fall (n := 61) (m := 61)
      (show (image.code[1123]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1123 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1068)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1125) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 61 := e61X12.trans e62Count
  have e61MemS (a : Word) : e61.getMem a = s.getMem a :=
    (e61Mem a).trans (e62MemS a)
  have e61M_x5 : e61.getReg .x5 = mid.getReg .x5 :=
    e61_x5.trans e62M_x5
  have e61M_x6 : e61.getReg .x6 = mid.getReg .x6 :=
    e61_x6.trans e62M_x6
  have e61M_x10 : e61.getReg .x10 = mid.getReg .x10 :=
    e61_x10.trans e62M_x10
  have e61M_x11 : e61.getReg .x11 = mid.getReg .x11 :=
    e61_x11.trans e62M_x11
  have atZero : Rows 61 0 (fun _ => False) input e61 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e61M_x5]; exact midHalt
    · rw [e61M_x6]; exact midStride
    · rw [e61M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e61M_x11, midDst]; exact dst
    · intro i; rw [e61MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k61_ld k61_srai k61_low k61_high
      k61_bump e61Pc atZero 20 (le_refl _)
  have chainRow : Rows 61 60 (fun m => m < 60) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1385) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (60 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (60 : Nat) < 64 by omega)
      (show (image.code[1385]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 61 * 0)))) from rfl)
      (show (image.code[1385 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1385 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 60)))) from rfl)
      (show (image.code[1385 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 60 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 1385) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 61 * 0))
          = word (source 61 60) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1389) := by rw [tail0Pc]
  let z := execInstrBr tail0 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1390) := by
    change tail0.pc + 4 = _; rw [tail0Pc']; rfl
  have setStatus : GuardedRuns regions image tail0 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail0 1389 (.base (.ADDI .x10 .x0 0)) (by decide) tail0Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail0.getReg .x5 = _; exact tail0Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1390 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 278)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 2 + 2 + 13 * 20 + 4 + 1) + (fuel - 278 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail0Row.lows i ?_, fun i => tail0Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h60 : i.val = 60
    · exact Or.inr h60
    · exact Or.inl (show i.val < 60 by omega)
  · have := i.isLt
    by_cases h60 : i.val = 60
    · exact Or.inr h60
    · exact Or.inl (show i.val < 60 by omega)

/-! ### The peeled `k = 60` body: 19 three-row windows then 3 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k60 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 60)
    (enough : 275 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 275 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 60) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 60 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 60) (m := 63) (tgt := 851)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 851) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 60 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  obtain ⟨e62, e62Run, e62Pc0, e62_x5, e62_x6, e62_x10, e62_x11, e62X12,
      e62Mem⟩ :=
    ktest_taken (n := 60) (m := 62) (tgt := 1123)
      (show (image.code[851]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[851 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1084)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1123) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 60 := e62X12.trans e63Count
  have e62MemS (a : Word) : e62.getMem a = s.getMem a :=
    (e62Mem a).trans (e63MemS a)
  have e62M_x5 : e62.getReg .x5 = mid.getReg .x5 :=
    e62_x5.trans e63M_x5
  have e62M_x6 : e62.getReg .x6 = mid.getReg .x6 :=
    e62_x6.trans e63M_x6
  have e62M_x10 : e62.getReg .x10 = mid.getReg .x10 :=
    e62_x10.trans e63M_x10
  have e62M_x11 : e62.getReg .x11 = mid.getReg .x11 :=
    e62_x11.trans e63M_x11
  obtain ⟨e61, e61Run, e61Pc0, e61_x5, e61_x6, e61_x10, e61_x11, e61X12,
      e61Mem⟩ :=
    ktest_taken (n := 60) (m := 61) (tgt := 1391)
      (show (image.code[1123]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1123 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1068)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1391) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 60 := e61X12.trans e62Count
  have e61MemS (a : Word) : e61.getMem a = s.getMem a :=
    (e61Mem a).trans (e62MemS a)
  have e61M_x5 : e61.getReg .x5 = mid.getReg .x5 :=
    e61_x5.trans e62M_x5
  have e61M_x6 : e61.getReg .x6 = mid.getReg .x6 :=
    e61_x6.trans e62M_x6
  have e61M_x10 : e61.getReg .x10 = mid.getReg .x10 :=
    e61_x10.trans e62M_x10
  have e61M_x11 : e61.getReg .x11 = mid.getReg .x11 :=
    e61_x11.trans e62M_x11
  obtain ⟨e60, e60Run, e60Pc0, e60_x5, e60_x6, e60_x10, e60_x11, e60X12,
      e60Mem⟩ :=
    ktest_fall (n := 60) (m := 60)
      (show (image.code[1391]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1391 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1393) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 60 := e60X12.trans e61Count
  have e60MemS (a : Word) : e60.getMem a = s.getMem a :=
    (e60Mem a).trans (e61MemS a)
  have e60M_x5 : e60.getReg .x5 = mid.getReg .x5 :=
    e60_x5.trans e61M_x5
  have e60M_x6 : e60.getReg .x6 = mid.getReg .x6 :=
    e60_x6.trans e61M_x6
  have e60M_x10 : e60.getReg .x10 = mid.getReg .x10 :=
    e60_x10.trans e61M_x10
  have e60M_x11 : e60.getReg .x11 = mid.getReg .x11 :=
    e60_x11.trans e61M_x11
  have atZero : Rows 60 0 (fun _ => False) input e60 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e60M_x5]; exact midHalt
    · rw [e60M_x6]; exact midStride
    · rw [e60M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e60M_x11, midDst]; exact dst
    · intro i; rw [e60MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k60_ld k60_srai k60_low k60_high
      k60_bump e60Pc atZero 19 (le_refl _)
  have chainRow : Rows 60 57 (fun m => m < 57) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1640) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (57 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (57 : Nat) < 64 by omega)
      (show (image.code[1640]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 60 * 0)))) from rfl)
      (show (image.code[1640 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1640 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 57)))) from rfl)
      (show (image.code[1640 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 57 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 1640) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 60 * 0))
          = word (source 60 57) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1644) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (58 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (58 : Nat) < 64 by omega)
      (show (image.code[1644]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 60 * 1)))) from rfl)
      (show (image.code[1644 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1644 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 58)))) from rfl)
      (show (image.code[1644 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 58 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 1644) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 60 * 1))
          = word (source 60 58) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1648) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (59 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (59 : Nat) < 64 by omega)
      (show (image.code[1648]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 60 * 2)))) from rfl)
      (show (image.code[1648 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1648 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 59)))) from rfl)
      (show (image.code[1648 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 59 + 8)))) from rfl)
      (by omega) (show tail1.pc = word (4096 + 4 * 1648) from by rw [tail1Pc'])
      (show tail1.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 60 * 2))
          = word (source 60 59) from
        group_load (by omega) (show (2 : Nat) < 3 by omega) tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 1652) := by rw [tail2Pc]
  let z := execInstrBr tail2 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1653) := by
    change tail2.pc + 4 = _; rw [tail2Pc']; rfl
  have setStatus : GuardedRuns regions image tail2 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail2 1652 (.base (.ADDI .x10 .x0 0)) (by decide) tail2Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail2.getReg .x5 = _; exact tail2Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1653 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 275)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 2 + 2 + 2 + 13 * 19 + 4 + 4 + 4 + 1) + (fuel - 275 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail2Row.lows i ?_, fun i => tail2Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h59 : i.val = 59
    · exact Or.inr h59
    · by_cases h58 : i.val = 58
      · exact Or.inl (Or.inr h58)
      · by_cases h57 : i.val = 57
        · exact Or.inl (Or.inl (Or.inr h57))
        · exact Or.inl (Or.inl (Or.inl (show i.val < 57 by omega)))
  · have := i.isLt
    by_cases h59 : i.val = 59
    · exact Or.inr h59
    · by_cases h58 : i.val = 58
      · exact Or.inl (Or.inr h58)
      · by_cases h57 : i.val = 57
        · exact Or.inl (Or.inl (Or.inr h57))
        · exact Or.inl (Or.inl (Or.inl (show i.val < 57 by omega)))

/-! ### The peeled `k = 59` body: 19 three-row windows then 2 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k59 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 59)
    (enough : 273 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 273 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 59) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 59 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 59) (m := 63) (tgt := 851)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 851) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 59 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  obtain ⟨e62, e62Run, e62Pc0, e62_x5, e62_x6, e62_x10, e62_x11, e62X12,
      e62Mem⟩ :=
    ktest_taken (n := 59) (m := 62) (tgt := 1123)
      (show (image.code[851]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[851 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1084)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1123) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 59 := e62X12.trans e63Count
  have e62MemS (a : Word) : e62.getMem a = s.getMem a :=
    (e62Mem a).trans (e63MemS a)
  have e62M_x5 : e62.getReg .x5 = mid.getReg .x5 :=
    e62_x5.trans e63M_x5
  have e62M_x6 : e62.getReg .x6 = mid.getReg .x6 :=
    e62_x6.trans e63M_x6
  have e62M_x10 : e62.getReg .x10 = mid.getReg .x10 :=
    e62_x10.trans e63M_x10
  have e62M_x11 : e62.getReg .x11 = mid.getReg .x11 :=
    e62_x11.trans e63M_x11
  obtain ⟨e61, e61Run, e61Pc0, e61_x5, e61_x6, e61_x10, e61_x11, e61X12,
      e61Mem⟩ :=
    ktest_taken (n := 59) (m := 61) (tgt := 1391)
      (show (image.code[1123]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1123 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1068)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1391) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 59 := e61X12.trans e62Count
  have e61MemS (a : Word) : e61.getMem a = s.getMem a :=
    (e61Mem a).trans (e62MemS a)
  have e61M_x5 : e61.getReg .x5 = mid.getReg .x5 :=
    e61_x5.trans e62M_x5
  have e61M_x6 : e61.getReg .x6 = mid.getReg .x6 :=
    e61_x6.trans e62M_x6
  have e61M_x10 : e61.getReg .x10 = mid.getReg .x10 :=
    e61_x10.trans e62M_x10
  have e61M_x11 : e61.getReg .x11 = mid.getReg .x11 :=
    e61_x11.trans e62M_x11
  obtain ⟨e60, e60Run, e60Pc0, e60_x5, e60_x6, e60_x10, e60_x11, e60X12,
      e60Mem⟩ :=
    ktest_taken (n := 59) (m := 60) (tgt := 1654)
      (show (image.code[1391]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1391 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1654) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 59 := e60X12.trans e61Count
  have e60MemS (a : Word) : e60.getMem a = s.getMem a :=
    (e60Mem a).trans (e61MemS a)
  have e60M_x5 : e60.getReg .x5 = mid.getReg .x5 :=
    e60_x5.trans e61M_x5
  have e60M_x6 : e60.getReg .x6 = mid.getReg .x6 :=
    e60_x6.trans e61M_x6
  have e60M_x10 : e60.getReg .x10 = mid.getReg .x10 :=
    e60_x10.trans e61M_x10
  have e60M_x11 : e60.getReg .x11 = mid.getReg .x11 :=
    e60_x11.trans e61M_x11
  obtain ⟨e59, e59Run, e59Pc0, e59_x5, e59_x6, e59_x10, e59_x11, e59X12,
      e59Mem⟩ :=
    ktest_fall (n := 59) (m := 59)
      (show (image.code[1654]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1654 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1656) := by rw [e59Pc0]
  have e59Count : e59.getReg .x12 = word 59 := e59X12.trans e60Count
  have e59MemS (a : Word) : e59.getMem a = s.getMem a :=
    (e59Mem a).trans (e60MemS a)
  have e59M_x5 : e59.getReg .x5 = mid.getReg .x5 :=
    e59_x5.trans e60M_x5
  have e59M_x6 : e59.getReg .x6 = mid.getReg .x6 :=
    e59_x6.trans e60M_x6
  have e59M_x10 : e59.getReg .x10 = mid.getReg .x10 :=
    e59_x10.trans e60M_x10
  have e59M_x11 : e59.getReg .x11 = mid.getReg .x11 :=
    e59_x11.trans e60M_x11
  have atZero : Rows 59 0 (fun _ => False) input e59 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e59M_x5]; exact midHalt
    · rw [e59M_x6]; exact midStride
    · rw [e59M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e59M_x11, midDst]; exact dst
    · intro i; rw [e59MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k59_ld k59_srai k59_low k59_high
      k59_bump e59Pc atZero 19 (le_refl _)
  have chainRow : Rows 59 57 (fun m => m < 57) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1903) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (57 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (57 : Nat) < 64 by omega)
      (show (image.code[1903]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 59 * 0)))) from rfl)
      (show (image.code[1903 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1903 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 57)))) from rfl)
      (show (image.code[1903 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 57 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 1903) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 59 * 0))
          = word (source 59 57) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1907) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (58 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (58 : Nat) < 64 by omega)
      (show (image.code[1907]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 59 * 1)))) from rfl)
      (show (image.code[1907 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[1907 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 58)))) from rfl)
      (show (image.code[1907 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 58 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 1907) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 59 * 1))
          = word (source 59 58) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1911) := by rw [tail1Pc]
  let z := execInstrBr tail1 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1912) := by
    change tail1.pc + 4 = _; rw [tail1Pc']; rfl
  have setStatus : GuardedRuns regions image tail1 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail1 1911 (.base (.ADDI .x10 .x0 0)) (by decide) tail1Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail1.getReg .x5 = _; exact tail1Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1912 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 273)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 2 + 2 + 2 + 2 + 13 * 19 + 4 + 4 + 1) + (fuel - 273 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail1Row.lows i ?_, fun i => tail1Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h58 : i.val = 58
    · exact Or.inr h58
    · by_cases h57 : i.val = 57
      · exact Or.inl (Or.inr h57)
      · exact Or.inl (Or.inl (show i.val < 57 by omega))
  · have := i.isLt
    by_cases h58 : i.val = 58
    · exact Or.inr h58
    · by_cases h57 : i.val = 57
      · exact Or.inl (Or.inr h57)
      · exact Or.inl (Or.inl (show i.val < 57 by omega))

/-! ### The peeled `k = 58` body: 19 three-row windows then 1 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k58 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 58)
    (enough : 271 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 271 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 58) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 58 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 58) (m := 63) (tgt := 851)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 851) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 58 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  obtain ⟨e62, e62Run, e62Pc0, e62_x5, e62_x6, e62_x10, e62_x11, e62X12,
      e62Mem⟩ :=
    ktest_taken (n := 58) (m := 62) (tgt := 1123)
      (show (image.code[851]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[851 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1084)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1123) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 58 := e62X12.trans e63Count
  have e62MemS (a : Word) : e62.getMem a = s.getMem a :=
    (e62Mem a).trans (e63MemS a)
  have e62M_x5 : e62.getReg .x5 = mid.getReg .x5 :=
    e62_x5.trans e63M_x5
  have e62M_x6 : e62.getReg .x6 = mid.getReg .x6 :=
    e62_x6.trans e63M_x6
  have e62M_x10 : e62.getReg .x10 = mid.getReg .x10 :=
    e62_x10.trans e63M_x10
  have e62M_x11 : e62.getReg .x11 = mid.getReg .x11 :=
    e62_x11.trans e63M_x11
  obtain ⟨e61, e61Run, e61Pc0, e61_x5, e61_x6, e61_x10, e61_x11, e61X12,
      e61Mem⟩ :=
    ktest_taken (n := 58) (m := 61) (tgt := 1391)
      (show (image.code[1123]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1123 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1068)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1391) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 58 := e61X12.trans e62Count
  have e61MemS (a : Word) : e61.getMem a = s.getMem a :=
    (e61Mem a).trans (e62MemS a)
  have e61M_x5 : e61.getReg .x5 = mid.getReg .x5 :=
    e61_x5.trans e62M_x5
  have e61M_x6 : e61.getReg .x6 = mid.getReg .x6 :=
    e61_x6.trans e62M_x6
  have e61M_x10 : e61.getReg .x10 = mid.getReg .x10 :=
    e61_x10.trans e62M_x10
  have e61M_x11 : e61.getReg .x11 = mid.getReg .x11 :=
    e61_x11.trans e62M_x11
  obtain ⟨e60, e60Run, e60Pc0, e60_x5, e60_x6, e60_x10, e60_x11, e60X12,
      e60Mem⟩ :=
    ktest_taken (n := 58) (m := 60) (tgt := 1654)
      (show (image.code[1391]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1391 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1654) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 58 := e60X12.trans e61Count
  have e60MemS (a : Word) : e60.getMem a = s.getMem a :=
    (e60Mem a).trans (e61MemS a)
  have e60M_x5 : e60.getReg .x5 = mid.getReg .x5 :=
    e60_x5.trans e61M_x5
  have e60M_x6 : e60.getReg .x6 = mid.getReg .x6 :=
    e60_x6.trans e61M_x6
  have e60M_x10 : e60.getReg .x10 = mid.getReg .x10 :=
    e60_x10.trans e61M_x10
  have e60M_x11 : e60.getReg .x11 = mid.getReg .x11 :=
    e60_x11.trans e61M_x11
  obtain ⟨e59, e59Run, e59Pc0, e59_x5, e59_x6, e59_x10, e59_x11, e59X12,
      e59Mem⟩ :=
    ktest_taken (n := 58) (m := 59) (tgt := 1913)
      (show (image.code[1654]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1654 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1913) := by rw [e59Pc0]
  have e59Count : e59.getReg .x12 = word 58 := e59X12.trans e60Count
  have e59MemS (a : Word) : e59.getMem a = s.getMem a :=
    (e59Mem a).trans (e60MemS a)
  have e59M_x5 : e59.getReg .x5 = mid.getReg .x5 :=
    e59_x5.trans e60M_x5
  have e59M_x6 : e59.getReg .x6 = mid.getReg .x6 :=
    e59_x6.trans e60M_x6
  have e59M_x10 : e59.getReg .x10 = mid.getReg .x10 :=
    e59_x10.trans e60M_x10
  have e59M_x11 : e59.getReg .x11 = mid.getReg .x11 :=
    e59_x11.trans e60M_x11
  obtain ⟨e58, e58Run, e58Pc0, e58_x5, e58_x6, e58_x10, e58_x11, e58X12,
      e58Mem⟩ :=
    ktest_fall (n := 58) (m := 58)
      (show (image.code[1913]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1913 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 1915) := by rw [e58Pc0]
  have e58Count : e58.getReg .x12 = word 58 := e58X12.trans e59Count
  have e58MemS (a : Word) : e58.getMem a = s.getMem a :=
    (e58Mem a).trans (e59MemS a)
  have e58M_x5 : e58.getReg .x5 = mid.getReg .x5 :=
    e58_x5.trans e59M_x5
  have e58M_x6 : e58.getReg .x6 = mid.getReg .x6 :=
    e58_x6.trans e59M_x6
  have e58M_x10 : e58.getReg .x10 = mid.getReg .x10 :=
    e58_x10.trans e59M_x10
  have e58M_x11 : e58.getReg .x11 = mid.getReg .x11 :=
    e58_x11.trans e59M_x11
  have atZero : Rows 58 0 (fun _ => False) input e58 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e58M_x5]; exact midHalt
    · rw [e58M_x6]; exact midStride
    · rw [e58M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e58M_x11, midDst]; exact dst
    · intro i; rw [e58MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k58_ld k58_srai k58_low k58_high
      k58_bump e58Pc atZero 19 (le_refl _)
  have chainRow : Rows 58 57 (fun m => m < 57) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2162) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (57 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (57 : Nat) < 64 by omega)
      (show (image.code[2162]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 58 * 0)))) from rfl)
      (show (image.code[2162 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[2162 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 57)))) from rfl)
      (show (image.code[2162 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 57 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 2162) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 58 * 0))
          = word (source 58 57) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2166) := by rw [tail0Pc]
  let z := execInstrBr tail0 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2167) := by
    change tail0.pc + 4 = _; rw [tail0Pc']; rfl
  have setStatus : GuardedRuns regions image tail0 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail0 2166 (.base (.ADDI .x10 .x0 0)) (by decide) tail0Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail0.getReg .x5 = _; exact tail0Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2167 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 271)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 13 * 19 + 4 + 1) + (fuel - 271 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail0Row.lows i ?_, fun i => tail0Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h57 : i.val = 57
    · exact Or.inr h57
    · exact Or.inl (show i.val < 57 by omega)
  · have := i.isLt
    by_cases h57 : i.val = 57
    · exact Or.inr h57
    · exact Or.inl (show i.val < 57 by omega)

/-! ### The peeled `k = 57` body: 18 three-row windows then 3 tail row(s) -/

set_option maxHeartbeats 1000000 in
private theorem execute_k57 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 57)
    (enough : 266 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 266 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 57) (m := 64) (tgt := 575)
      (show (image.code[294]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[294 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1120)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 575) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 57 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 57) (m := 63) (tgt := 851)
      (show (image.code[575]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[575 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1100)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 851) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 57 := e63X12.trans e64Count
  have e63MemS (a : Word) : e63.getMem a = s.getMem a :=
    (e63Mem a).trans (e64MemS a)
  have e63M_x5 : e63.getReg .x5 = mid.getReg .x5 :=
    e63_x5.trans e64_x5
  have e63M_x6 : e63.getReg .x6 = mid.getReg .x6 :=
    e63_x6.trans e64_x6
  have e63M_x10 : e63.getReg .x10 = mid.getReg .x10 :=
    e63_x10.trans e64_x10
  have e63M_x11 : e63.getReg .x11 = mid.getReg .x11 :=
    e63_x11.trans e64_x11
  obtain ⟨e62, e62Run, e62Pc0, e62_x5, e62_x6, e62_x10, e62_x11, e62X12,
      e62Mem⟩ :=
    ktest_taken (n := 57) (m := 62) (tgt := 1123)
      (show (image.code[851]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[851 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1084)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1123) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 57 := e62X12.trans e63Count
  have e62MemS (a : Word) : e62.getMem a = s.getMem a :=
    (e62Mem a).trans (e63MemS a)
  have e62M_x5 : e62.getReg .x5 = mid.getReg .x5 :=
    e62_x5.trans e63M_x5
  have e62M_x6 : e62.getReg .x6 = mid.getReg .x6 :=
    e62_x6.trans e63M_x6
  have e62M_x10 : e62.getReg .x10 = mid.getReg .x10 :=
    e62_x10.trans e63M_x10
  have e62M_x11 : e62.getReg .x11 = mid.getReg .x11 :=
    e62_x11.trans e63M_x11
  obtain ⟨e61, e61Run, e61Pc0, e61_x5, e61_x6, e61_x10, e61_x11, e61X12,
      e61Mem⟩ :=
    ktest_taken (n := 57) (m := 61) (tgt := 1391)
      (show (image.code[1123]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1123 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1068)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1391) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 57 := e61X12.trans e62Count
  have e61MemS (a : Word) : e61.getMem a = s.getMem a :=
    (e61Mem a).trans (e62MemS a)
  have e61M_x5 : e61.getReg .x5 = mid.getReg .x5 :=
    e61_x5.trans e62M_x5
  have e61M_x6 : e61.getReg .x6 = mid.getReg .x6 :=
    e61_x6.trans e62M_x6
  have e61M_x10 : e61.getReg .x10 = mid.getReg .x10 :=
    e61_x10.trans e62M_x10
  have e61M_x11 : e61.getReg .x11 = mid.getReg .x11 :=
    e61_x11.trans e62M_x11
  obtain ⟨e60, e60Run, e60Pc0, e60_x5, e60_x6, e60_x10, e60_x11, e60X12,
      e60Mem⟩ :=
    ktest_taken (n := 57) (m := 60) (tgt := 1654)
      (show (image.code[1391]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1391 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1654) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 57 := e60X12.trans e61Count
  have e60MemS (a : Word) : e60.getMem a = s.getMem a :=
    (e60Mem a).trans (e61MemS a)
  have e60M_x5 : e60.getReg .x5 = mid.getReg .x5 :=
    e60_x5.trans e61M_x5
  have e60M_x6 : e60.getReg .x6 = mid.getReg .x6 :=
    e60_x6.trans e61M_x6
  have e60M_x10 : e60.getReg .x10 = mid.getReg .x10 :=
    e60_x10.trans e61M_x10
  have e60M_x11 : e60.getReg .x11 = mid.getReg .x11 :=
    e60_x11.trans e61M_x11
  obtain ⟨e59, e59Run, e59Pc0, e59_x5, e59_x6, e59_x10, e59_x11, e59X12,
      e59Mem⟩ :=
    ktest_taken (n := 57) (m := 59) (tgt := 1913)
      (show (image.code[1654]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1654 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1913) := by rw [e59Pc0]
  have e59Count : e59.getReg .x12 = word 57 := e59X12.trans e60Count
  have e59MemS (a : Word) : e59.getMem a = s.getMem a :=
    (e59Mem a).trans (e60MemS a)
  have e59M_x5 : e59.getReg .x5 = mid.getReg .x5 :=
    e59_x5.trans e60M_x5
  have e59M_x6 : e59.getReg .x6 = mid.getReg .x6 :=
    e59_x6.trans e60M_x6
  have e59M_x10 : e59.getReg .x10 = mid.getReg .x10 :=
    e59_x10.trans e60M_x10
  have e59M_x11 : e59.getReg .x11 = mid.getReg .x11 :=
    e59_x11.trans e60M_x11
  obtain ⟨e58, e58Run, e58Pc0, e58_x5, e58_x6, e58_x10, e58_x11, e58X12,
      e58Mem⟩ :=
    ktest_taken (n := 57) (m := 58) (tgt := 2168)
      (show (image.code[1913]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1913 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 2168) := by rw [e58Pc0]
  have e58Count : e58.getReg .x12 = word 57 := e58X12.trans e59Count
  have e58MemS (a : Word) : e58.getMem a = s.getMem a :=
    (e58Mem a).trans (e59MemS a)
  have e58M_x5 : e58.getReg .x5 = mid.getReg .x5 :=
    e58_x5.trans e59M_x5
  have e58M_x6 : e58.getReg .x6 = mid.getReg .x6 :=
    e58_x6.trans e59M_x6
  have e58M_x10 : e58.getReg .x10 = mid.getReg .x10 :=
    e58_x10.trans e59M_x10
  have e58M_x11 : e58.getReg .x11 = mid.getReg .x11 :=
    e58_x11.trans e59M_x11
  have atZero : Rows 57 0 (fun _ => False) input e58 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e58M_x5]; exact midHalt
    · rw [e58M_x6]; exact midStride
    · rw [e58M_x10, midSrc, src]; apply congrArg word; omega
    · rw [e58M_x11, midDst]; exact dst
    · intro i; rw [e58MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    kchain acc (by omega) (by omega) (by omega) k57_ld k57_srai k57_low k57_high
      k57_bump e58Pc atZero 18 (le_refl _)
  have chainRow : Rows 57 54 (fun m => m < 54) input afterChain := chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2402) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (54 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (54 : Nat) < 64 by omega)
      (show (image.code[2402]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 57 * 0)))) from rfl)
      (show (image.code[2402 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[2402 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 54)))) from rfl)
      (show (image.code[2402 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 54 + 8)))) from rfl)
      (by omega) (show afterChain.pc = word (4096 + 4 * 2402) from by rw [chainPc'])
      (show afterChain.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 57 * 0))
          = word (source 57 54) from
        group_load (by omega) (show (0 : Nat) < 3 by omega) chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2406) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (55 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (55 : Nat) < 64 by omega)
      (show (image.code[2406]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 57 * 1)))) from rfl)
      (show (image.code[2406 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[2406 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 55)))) from rfl)
      (show (image.code[2406 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 55 + 8)))) from rfl)
      (by omega) (show tail0.pc = word (4096 + 4 * 2406) from by rw [tail0Pc'])
      (show tail0.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 57 * 1))
          = word (source 57 55) from
        group_load (by omega) (show (1 : Nat) < 3 by omega) tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 2410) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 : Nat) < 64 by omega)
      (show (image.code[2410]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * 57 * 2)))) from rfl)
      (show (image.code[2410 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[2410 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 56)))) from rfl)
      (show (image.code[2410 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 56 + 8)))) from rfl)
      (by omega) (show tail1.pc = word (4096 + 4 * 2410) from by rw [tail1Pc'])
      (show tail1.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 + 8 * 57 * 2))
          = word (source 57 56) from
        group_load (by omega) (show (2 : Nat) < 3 by omega) tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 2414) := by rw [tail2Pc]
  let z := execInstrBr tail2 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2415) := by
    change tail2.pc + 4 = _; rw [tail2Pc']; rfl
  have setStatus : GuardedRuns regions image tail2 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail2 2414 (.base (.ADDI .x10 .x0 0)) (by decide) tail2Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail2.getReg .x5 = _; exact tail2Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2415 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 266)
  dsimp only
  rw [show fuel = (4 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 13 * 18 + 4 + 4 + 4 + 1) + (fuel - 266 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail2Row.lows i ?_, fun i => tail2Row.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h56 : i.val = 56
    · exact Or.inr h56
    · by_cases h55 : i.val = 55
      · exact Or.inl (Or.inr h55)
      · by_cases h54 : i.val = 54
        · exact Or.inl (Or.inl (Or.inr h54))
        · exact Or.inl (Or.inl (Or.inl (show i.val < 54 by omega)))
  · have := i.isLt
    by_cases h56 : i.val = 56
    · exact Or.inr h56
    · by_cases h55 : i.val = 55
      · exact Or.inl (Or.inr h55)
      · by_cases h54 : i.val = 54
        · exact Or.inl (Or.inl (Or.inr h54))
        · exact Or.inl (Or.inl (Or.inl (show i.val < 54 by omega)))

/-! ### The one-limb path -/

set_option maxHeartbeats 1000000 in
private theorem execute_one {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : AccessOne n regions) (pos : 0 < n) (dims : n ≤ 56)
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
  let t2 := execInstrBr mid (.ADDI .x30 .x0 56)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1164)
  let start := execInstrBr t3 (.BEQ .x5 .x0 1128)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 56)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 56 := by
    change mid.getReg .x0 + signExtend12 56 = _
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
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1164)) (by decide) at3 rfl) rfl rfl
  have isOne : ((t3.getReg .x5 == t3.getReg .x0) = true) := by
    rw [show t3.getReg .x0 = (0 : Word) from rfl, branch_regs,
      show t2.getReg .x5 = mid.getReg .x5 from rfl, midHalt]
    decide
  have at5 : start.pc = word 0x1478 := by
    dsimp only [start, execInstrBr]
    rw [if_pos isOne]
    change t3.pc + signExtend13 1128 = _
    rw [at4]; decide
  have e4 : GuardedRuns regions image t3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t3 4 (.base (.BEQ .x5 .x0 1128)) (by decide) at4 rfl) rfl rfl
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
  have pcLoop' : loopEnd.pc = word (4096 + 4 * 291) := by rw [pcLoop]
  let s1 := execInstrBr loopEnd (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at6 : s1.pc = word (4096 + 4 * 292) := by change loopEnd.pc + 4 = _; rw [pcLoop']; rfl
  have at7 : s2.pc = word (4096 + 4 * 293) := by change s1.pc + 4 = _; rw [at6]; rfl
  have setHalt : GuardedRuns regions image loopEnd s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image loopEnd 291 (.base (.ADDI .x5 .x0 1)) (by decide) pcLoop' rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 292 (.base (.ADDI .x10 .x0 0)) (by decide) at6 rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo loop |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image s2 293 (.base .ECALL) (by decide) at7 rfl) rfl rfl (fuel - (5 * n + 8))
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

/-- The two-limb paths: the generic `G` for `k ≤ 56` and one peeled straight line for each
of `k = 57, …, 64`, dispatched on the dimension register alone. -/
theorem run_two {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 286 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n < 64 → 33792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 286 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  rcases Nat.lt_or_ge n 57 with small | large
  · obtain ⟨succeeded, lows, highs, cycles⟩ :=
      execute_g (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
        (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos (by omega)
        (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
        (Starter.initial_firstColumn image basis hn hp S)
    exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]⟩
  · have cases : n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 := by omega
    rcases cases with h | h | h | h | h | h | h | h
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k57 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k58 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k59 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k60 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k61 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k62 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k63 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k64 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩

/-- The one-limb copy loop. -/
theorem run_one {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (hpeel : n ≤ 56) (S : Nat) (enough : 5 * n + 8 ≤ W) (input : RiscvDimensionInput p basis)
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
