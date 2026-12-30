import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- The image is 2994 words, so the `rfl` code lookups walk a list that is far longer
-- than the default unfolding limit.
set_option maxRecDepth 100000

/-- `x6` carries the input pointer's step and `t0 = a4 - 1` is the HALT selector on the two-limb
paths and the one-limb dispatch flag, because the output slot width is one or two at every covered
precision. On the generic path the step is the row stride `8k`, a *runtime* value, which is what
makes that path cost five cycles a row: one `add a0, a0, x6` per row on top of the four-word body.

Where the dimension is pinned the stride is a compile-time constant and a row can be reached by an
immediate load offset. That offset field is **signed**, `[-2048, 2047]`: a 4096-byte window, eight
rows at stride `8 * 64`. So a peeled body biases the pointer once by `32k`, putting it on row four
of the first window, reads the eight rows of a window at `8 + 8k*(j - 4)` for `j = 0 … 7`, and
advances by `64k` between windows with `add a0, a0, x6`. That is four and one eighth cycles a row
against the four and a third of a three-row window, whose width was capped not by the window but by
the bump: `addi a0, a0, 32k` would need immediate `2048 > 2047` at `k = 64`.

The bias does not depend on which `k` is running, so it sits once at the head of the peeled region
as `slli x6, a2, 5` / `add a0, a0, x6` / `slli x6, a2, 6`. `x30` could not hold the `64k` bump:
every dispatch test writes it. `x6` can, because nothing in a peeled body needs the `8k` stride.

So the 11 largest dimensions are peeled off. `addi x30, x0, 53` and `bltu x30, a2`
send every `k ≥ 54` into the peeled region, where each body is preceded by its own two-word
test `addi x30, x0, k` / `bltu a2, x30, <past this body>`, in descending `k`. At the test for `k`
every larger test has already branched away, so `a2 ≤ k`; not branching means `k ≤ a2`; with the
peel test that pins `a2 = k`. Because every one of those branches jumps at most one body forward,
the whole dispatch stays inside the twelve-bit B-type reach even though the image is
2994 words long. The smallest peeled dimension needs no test of its own: the last taken
branch lands on its body.

Each peeled body copies exactly its own `k` rows. The generic path `G` then only has to cover
`k ≤ 53`: 53 rows, five cycles each, with the rows at or above `k` loading and storing
harmlessly into the tail of the output region and the reserved scratch bytes above it. The one-limb
loop advances by exactly one slot per iteration and overshoots nothing.

The dispatch reads the dimension register, never the reserved scratch count, so it does not depend
on the claimed space bound. Because the three regions are consecutive and the bound is tight, they
always end at `DIMENSION_INPUT_BASE + 33800`, which is above every address any path touches: the
furthest load sits at `DIMENSION_INPUT_BASE + 8 + 8 * n * i` with `i ≤ 63` and the furthest store
at `DIMENSION_INPUT_BASE + 8 + 8 * n * n + 16 * i` with the same bound. At `n = 64` the last store
ends on the last permitted byte. Nothing outside the permitted regions is touched, no real slot is
disturbed, and all 13 paths reach a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --    0 slli x6, a2, 3            -- x6 = 8k, the input row stride
  0xfff70293, --    1 addi t0, a4, -1           -- t0 = outputLimbs - 1
  0x03500f13, --    2 addi x30, x0, 53
  0x44cf6863, --    3 bltu x30, a2, +1104   -- k > 53: peeled
  0x42028663, --    4 beq  t0, x0, +1068    -- one-limb loop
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
  0x00000513, --  269 addi a0, x0, 0            -- exit status
  0x00000073, --  270 ecall
  0x00853383, --  271 ld   x7, 8(a0)            -- ONE loop
  0x0075b023, --  272 sd   x7, 0(a1)
  0x00650533, --  273 add  a0, a0, x6
  0x00858593, --  274 addi a1, a1, 8
  0xfef5e8e3, --  275 bltu a1, a5, -16
  0x00100293, --  276 addi t0, x0, 1            -- HALT selector
  0x00000513, --  277 addi a0, x0, 0
  0x00000073, --  278 ecall
  0x00561313, --  279 slli x6, a2, 5            -- x6 = 32k
  0x00650533, --  280 add  a0, a0, x6           -- a0 = IB + 32k, i.e. row 4 of group 0
  0x00661313, --  281 slli x6, a2, 6            -- x6 = 64k, the eight-row window bump
  0x04000f13, --  282 addi x30, x0, 64
  0x43e66463, --  283 bltu a2, x30, +1064   -- k < 64: next test
  0x80853383, --  284 ld   x7, -2040(x10)   -- row 0
  0x43f3de13, --  285 srai x28, x7, 63
  0x0075b023, --  286 sd   x7, 0(a1)
  0x01c5b423, --  287 sd   x28, 8(a1)
  0xa0853383, --  288 ld   x7, -1528(x10)   -- row 1
  0x43f3de13, --  289 srai x28, x7, 63
  0x0075b823, --  290 sd   x7, 16(a1)
  0x01c5bc23, --  291 sd   x28, 24(a1)
  0xc0853383, --  292 ld   x7, -1016(x10)   -- row 2
  0x43f3de13, --  293 srai x28, x7, 63
  0x0275b023, --  294 sd   x7, 32(a1)
  0x03c5b423, --  295 sd   x28, 40(a1)
  0xe0853383, --  296 ld   x7, -504(x10)   -- row 3
  0x43f3de13, --  297 srai x28, x7, 63
  0x0275b823, --  298 sd   x7, 48(a1)
  0x03c5bc23, --  299 sd   x28, 56(a1)
  0x00853383, --  300 ld   x7, 8(x10)   -- row 4
  0x43f3de13, --  301 srai x28, x7, 63
  0x0475b023, --  302 sd   x7, 64(a1)
  0x05c5b423, --  303 sd   x28, 72(a1)
  0x20853383, --  304 ld   x7, 520(x10)   -- row 5
  0x43f3de13, --  305 srai x28, x7, 63
  0x0475b823, --  306 sd   x7, 80(a1)
  0x05c5bc23, --  307 sd   x28, 88(a1)
  0x40853383, --  308 ld   x7, 1032(x10)   -- row 6
  0x43f3de13, --  309 srai x28, x7, 63
  0x0675b023, --  310 sd   x7, 96(a1)
  0x07c5b423, --  311 sd   x28, 104(a1)
  0x60853383, --  312 ld   x7, 1544(x10)   -- row 7
  0x43f3de13, --  313 srai x28, x7, 63
  0x0675b823, --  314 sd   x7, 112(a1)
  0x07c5bc23, --  315 sd   x28, 120(a1)
  0x00650533, --  316 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  317 ld   x7, -2040(x10)   -- row 8
  0x43f3de13, --  318 srai x28, x7, 63
  0x0875b023, --  319 sd   x7, 128(a1)
  0x09c5b423, --  320 sd   x28, 136(a1)
  0xa0853383, --  321 ld   x7, -1528(x10)   -- row 9
  0x43f3de13, --  322 srai x28, x7, 63
  0x0875b823, --  323 sd   x7, 144(a1)
  0x09c5bc23, --  324 sd   x28, 152(a1)
  0xc0853383, --  325 ld   x7, -1016(x10)   -- row 10
  0x43f3de13, --  326 srai x28, x7, 63
  0x0a75b023, --  327 sd   x7, 160(a1)
  0x0bc5b423, --  328 sd   x28, 168(a1)
  0xe0853383, --  329 ld   x7, -504(x10)   -- row 11
  0x43f3de13, --  330 srai x28, x7, 63
  0x0a75b823, --  331 sd   x7, 176(a1)
  0x0bc5bc23, --  332 sd   x28, 184(a1)
  0x00853383, --  333 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  334 srai x28, x7, 63
  0x0c75b023, --  335 sd   x7, 192(a1)
  0x0dc5b423, --  336 sd   x28, 200(a1)
  0x20853383, --  337 ld   x7, 520(x10)   -- row 13
  0x43f3de13, --  338 srai x28, x7, 63
  0x0c75b823, --  339 sd   x7, 208(a1)
  0x0dc5bc23, --  340 sd   x28, 216(a1)
  0x40853383, --  341 ld   x7, 1032(x10)   -- row 14
  0x43f3de13, --  342 srai x28, x7, 63
  0x0e75b023, --  343 sd   x7, 224(a1)
  0x0fc5b423, --  344 sd   x28, 232(a1)
  0x60853383, --  345 ld   x7, 1544(x10)   -- row 15
  0x43f3de13, --  346 srai x28, x7, 63
  0x0e75b823, --  347 sd   x7, 240(a1)
  0x0fc5bc23, --  348 sd   x28, 248(a1)
  0x00650533, --  349 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  350 ld   x7, -2040(x10)   -- row 16
  0x43f3de13, --  351 srai x28, x7, 63
  0x1075b023, --  352 sd   x7, 256(a1)
  0x11c5b423, --  353 sd   x28, 264(a1)
  0xa0853383, --  354 ld   x7, -1528(x10)   -- row 17
  0x43f3de13, --  355 srai x28, x7, 63
  0x1075b823, --  356 sd   x7, 272(a1)
  0x11c5bc23, --  357 sd   x28, 280(a1)
  0xc0853383, --  358 ld   x7, -1016(x10)   -- row 18
  0x43f3de13, --  359 srai x28, x7, 63
  0x1275b023, --  360 sd   x7, 288(a1)
  0x13c5b423, --  361 sd   x28, 296(a1)
  0xe0853383, --  362 ld   x7, -504(x10)   -- row 19
  0x43f3de13, --  363 srai x28, x7, 63
  0x1275b823, --  364 sd   x7, 304(a1)
  0x13c5bc23, --  365 sd   x28, 312(a1)
  0x00853383, --  366 ld   x7, 8(x10)   -- row 20
  0x43f3de13, --  367 srai x28, x7, 63
  0x1475b023, --  368 sd   x7, 320(a1)
  0x15c5b423, --  369 sd   x28, 328(a1)
  0x20853383, --  370 ld   x7, 520(x10)   -- row 21
  0x43f3de13, --  371 srai x28, x7, 63
  0x1475b823, --  372 sd   x7, 336(a1)
  0x15c5bc23, --  373 sd   x28, 344(a1)
  0x40853383, --  374 ld   x7, 1032(x10)   -- row 22
  0x43f3de13, --  375 srai x28, x7, 63
  0x1675b023, --  376 sd   x7, 352(a1)
  0x17c5b423, --  377 sd   x28, 360(a1)
  0x60853383, --  378 ld   x7, 1544(x10)   -- row 23
  0x43f3de13, --  379 srai x28, x7, 63
  0x1675b823, --  380 sd   x7, 368(a1)
  0x17c5bc23, --  381 sd   x28, 376(a1)
  0x00650533, --  382 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  383 ld   x7, -2040(x10)   -- row 24
  0x43f3de13, --  384 srai x28, x7, 63
  0x1875b023, --  385 sd   x7, 384(a1)
  0x19c5b423, --  386 sd   x28, 392(a1)
  0xa0853383, --  387 ld   x7, -1528(x10)   -- row 25
  0x43f3de13, --  388 srai x28, x7, 63
  0x1875b823, --  389 sd   x7, 400(a1)
  0x19c5bc23, --  390 sd   x28, 408(a1)
  0xc0853383, --  391 ld   x7, -1016(x10)   -- row 26
  0x43f3de13, --  392 srai x28, x7, 63
  0x1a75b023, --  393 sd   x7, 416(a1)
  0x1bc5b423, --  394 sd   x28, 424(a1)
  0xe0853383, --  395 ld   x7, -504(x10)   -- row 27
  0x43f3de13, --  396 srai x28, x7, 63
  0x1a75b823, --  397 sd   x7, 432(a1)
  0x1bc5bc23, --  398 sd   x28, 440(a1)
  0x00853383, --  399 ld   x7, 8(x10)   -- row 28
  0x43f3de13, --  400 srai x28, x7, 63
  0x1c75b023, --  401 sd   x7, 448(a1)
  0x1dc5b423, --  402 sd   x28, 456(a1)
  0x20853383, --  403 ld   x7, 520(x10)   -- row 29
  0x43f3de13, --  404 srai x28, x7, 63
  0x1c75b823, --  405 sd   x7, 464(a1)
  0x1dc5bc23, --  406 sd   x28, 472(a1)
  0x40853383, --  407 ld   x7, 1032(x10)   -- row 30
  0x43f3de13, --  408 srai x28, x7, 63
  0x1e75b023, --  409 sd   x7, 480(a1)
  0x1fc5b423, --  410 sd   x28, 488(a1)
  0x60853383, --  411 ld   x7, 1544(x10)   -- row 31
  0x43f3de13, --  412 srai x28, x7, 63
  0x1e75b823, --  413 sd   x7, 496(a1)
  0x1fc5bc23, --  414 sd   x28, 504(a1)
  0x00650533, --  415 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  416 ld   x7, -2040(x10)   -- row 32
  0x43f3de13, --  417 srai x28, x7, 63
  0x2075b023, --  418 sd   x7, 512(a1)
  0x21c5b423, --  419 sd   x28, 520(a1)
  0xa0853383, --  420 ld   x7, -1528(x10)   -- row 33
  0x43f3de13, --  421 srai x28, x7, 63
  0x2075b823, --  422 sd   x7, 528(a1)
  0x21c5bc23, --  423 sd   x28, 536(a1)
  0xc0853383, --  424 ld   x7, -1016(x10)   -- row 34
  0x43f3de13, --  425 srai x28, x7, 63
  0x2275b023, --  426 sd   x7, 544(a1)
  0x23c5b423, --  427 sd   x28, 552(a1)
  0xe0853383, --  428 ld   x7, -504(x10)   -- row 35
  0x43f3de13, --  429 srai x28, x7, 63
  0x2275b823, --  430 sd   x7, 560(a1)
  0x23c5bc23, --  431 sd   x28, 568(a1)
  0x00853383, --  432 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  433 srai x28, x7, 63
  0x2475b023, --  434 sd   x7, 576(a1)
  0x25c5b423, --  435 sd   x28, 584(a1)
  0x20853383, --  436 ld   x7, 520(x10)   -- row 37
  0x43f3de13, --  437 srai x28, x7, 63
  0x2475b823, --  438 sd   x7, 592(a1)
  0x25c5bc23, --  439 sd   x28, 600(a1)
  0x40853383, --  440 ld   x7, 1032(x10)   -- row 38
  0x43f3de13, --  441 srai x28, x7, 63
  0x2675b023, --  442 sd   x7, 608(a1)
  0x27c5b423, --  443 sd   x28, 616(a1)
  0x60853383, --  444 ld   x7, 1544(x10)   -- row 39
  0x43f3de13, --  445 srai x28, x7, 63
  0x2675b823, --  446 sd   x7, 624(a1)
  0x27c5bc23, --  447 sd   x28, 632(a1)
  0x00650533, --  448 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  449 ld   x7, -2040(x10)   -- row 40
  0x43f3de13, --  450 srai x28, x7, 63
  0x2875b023, --  451 sd   x7, 640(a1)
  0x29c5b423, --  452 sd   x28, 648(a1)
  0xa0853383, --  453 ld   x7, -1528(x10)   -- row 41
  0x43f3de13, --  454 srai x28, x7, 63
  0x2875b823, --  455 sd   x7, 656(a1)
  0x29c5bc23, --  456 sd   x28, 664(a1)
  0xc0853383, --  457 ld   x7, -1016(x10)   -- row 42
  0x43f3de13, --  458 srai x28, x7, 63
  0x2a75b023, --  459 sd   x7, 672(a1)
  0x2bc5b423, --  460 sd   x28, 680(a1)
  0xe0853383, --  461 ld   x7, -504(x10)   -- row 43
  0x43f3de13, --  462 srai x28, x7, 63
  0x2a75b823, --  463 sd   x7, 688(a1)
  0x2bc5bc23, --  464 sd   x28, 696(a1)
  0x00853383, --  465 ld   x7, 8(x10)   -- row 44
  0x43f3de13, --  466 srai x28, x7, 63
  0x2c75b023, --  467 sd   x7, 704(a1)
  0x2dc5b423, --  468 sd   x28, 712(a1)
  0x20853383, --  469 ld   x7, 520(x10)   -- row 45
  0x43f3de13, --  470 srai x28, x7, 63
  0x2c75b823, --  471 sd   x7, 720(a1)
  0x2dc5bc23, --  472 sd   x28, 728(a1)
  0x40853383, --  473 ld   x7, 1032(x10)   -- row 46
  0x43f3de13, --  474 srai x28, x7, 63
  0x2e75b023, --  475 sd   x7, 736(a1)
  0x2fc5b423, --  476 sd   x28, 744(a1)
  0x60853383, --  477 ld   x7, 1544(x10)   -- row 47
  0x43f3de13, --  478 srai x28, x7, 63
  0x2e75b823, --  479 sd   x7, 752(a1)
  0x2fc5bc23, --  480 sd   x28, 760(a1)
  0x00650533, --  481 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  482 ld   x7, -2040(x10)   -- row 48
  0x43f3de13, --  483 srai x28, x7, 63
  0x3075b023, --  484 sd   x7, 768(a1)
  0x31c5b423, --  485 sd   x28, 776(a1)
  0xa0853383, --  486 ld   x7, -1528(x10)   -- row 49
  0x43f3de13, --  487 srai x28, x7, 63
  0x3075b823, --  488 sd   x7, 784(a1)
  0x31c5bc23, --  489 sd   x28, 792(a1)
  0xc0853383, --  490 ld   x7, -1016(x10)   -- row 50
  0x43f3de13, --  491 srai x28, x7, 63
  0x3275b023, --  492 sd   x7, 800(a1)
  0x33c5b423, --  493 sd   x28, 808(a1)
  0xe0853383, --  494 ld   x7, -504(x10)   -- row 51
  0x43f3de13, --  495 srai x28, x7, 63
  0x3275b823, --  496 sd   x7, 816(a1)
  0x33c5bc23, --  497 sd   x28, 824(a1)
  0x00853383, --  498 ld   x7, 8(x10)   -- row 52
  0x43f3de13, --  499 srai x28, x7, 63
  0x3475b023, --  500 sd   x7, 832(a1)
  0x35c5b423, --  501 sd   x28, 840(a1)
  0x20853383, --  502 ld   x7, 520(x10)   -- row 53
  0x43f3de13, --  503 srai x28, x7, 63
  0x3475b823, --  504 sd   x7, 848(a1)
  0x35c5bc23, --  505 sd   x28, 856(a1)
  0x40853383, --  506 ld   x7, 1032(x10)   -- row 54
  0x43f3de13, --  507 srai x28, x7, 63
  0x3675b023, --  508 sd   x7, 864(a1)
  0x37c5b423, --  509 sd   x28, 872(a1)
  0x60853383, --  510 ld   x7, 1544(x10)   -- row 55
  0x43f3de13, --  511 srai x28, x7, 63
  0x3675b823, --  512 sd   x7, 880(a1)
  0x37c5bc23, --  513 sd   x28, 888(a1)
  0x00650533, --  514 add  a0, a0, x6           -- eight rows of stride 512
  0x80853383, --  515 ld   x7, -2040(x10)   -- row 56
  0x43f3de13, --  516 srai x28, x7, 63
  0x3875b023, --  517 sd   x7, 896(a1)
  0x39c5b423, --  518 sd   x28, 904(a1)
  0xa0853383, --  519 ld   x7, -1528(x10)   -- row 57
  0x43f3de13, --  520 srai x28, x7, 63
  0x3875b823, --  521 sd   x7, 912(a1)
  0x39c5bc23, --  522 sd   x28, 920(a1)
  0xc0853383, --  523 ld   x7, -1016(x10)   -- row 58
  0x43f3de13, --  524 srai x28, x7, 63
  0x3a75b023, --  525 sd   x7, 928(a1)
  0x3bc5b423, --  526 sd   x28, 936(a1)
  0xe0853383, --  527 ld   x7, -504(x10)   -- row 59
  0x43f3de13, --  528 srai x28, x7, 63
  0x3a75b823, --  529 sd   x7, 944(a1)
  0x3bc5bc23, --  530 sd   x28, 952(a1)
  0x00853383, --  531 ld   x7, 8(x10)   -- row 60
  0x43f3de13, --  532 srai x28, x7, 63
  0x3c75b023, --  533 sd   x7, 960(a1)
  0x3dc5b423, --  534 sd   x28, 968(a1)
  0x20853383, --  535 ld   x7, 520(x10)   -- row 61
  0x43f3de13, --  536 srai x28, x7, 63
  0x3c75b823, --  537 sd   x7, 976(a1)
  0x3dc5bc23, --  538 sd   x28, 984(a1)
  0x40853383, --  539 ld   x7, 1032(x10)   -- row 62
  0x43f3de13, --  540 srai x28, x7, 63
  0x3e75b023, --  541 sd   x7, 992(a1)
  0x3fc5b423, --  542 sd   x28, 1000(a1)
  0x60853383, --  543 ld   x7, 1544(x10)   -- row 63
  0x43f3de13, --  544 srai x28, x7, 63
  0x3e75b823, --  545 sd   x7, 1008(a1)
  0x3fc5bc23, --  546 sd   x28, 1016(a1)
  0x00000513, --  547 addi a0, x0, 0
  0x00000073, --  548 ecall
  0x03f00f13, --  549 addi x30, x0, 63
  0x41e66c63, --  550 bltu a2, x30, +1048   -- k < 63: next test
  0x82853383, --  551 ld   x7, -2008(x10)   -- row 0
  0x43f3de13, --  552 srai x28, x7, 63
  0x0075b023, --  553 sd   x7, 0(a1)
  0x01c5b423, --  554 sd   x28, 8(a1)
  0xa2053383, --  555 ld   x7, -1504(x10)   -- row 1
  0x43f3de13, --  556 srai x28, x7, 63
  0x0075b823, --  557 sd   x7, 16(a1)
  0x01c5bc23, --  558 sd   x28, 24(a1)
  0xc1853383, --  559 ld   x7, -1000(x10)   -- row 2
  0x43f3de13, --  560 srai x28, x7, 63
  0x0275b023, --  561 sd   x7, 32(a1)
  0x03c5b423, --  562 sd   x28, 40(a1)
  0xe1053383, --  563 ld   x7, -496(x10)   -- row 3
  0x43f3de13, --  564 srai x28, x7, 63
  0x0275b823, --  565 sd   x7, 48(a1)
  0x03c5bc23, --  566 sd   x28, 56(a1)
  0x00853383, --  567 ld   x7, 8(x10)   -- row 4
  0x43f3de13, --  568 srai x28, x7, 63
  0x0475b023, --  569 sd   x7, 64(a1)
  0x05c5b423, --  570 sd   x28, 72(a1)
  0x20053383, --  571 ld   x7, 512(x10)   -- row 5
  0x43f3de13, --  572 srai x28, x7, 63
  0x0475b823, --  573 sd   x7, 80(a1)
  0x05c5bc23, --  574 sd   x28, 88(a1)
  0x3f853383, --  575 ld   x7, 1016(x10)   -- row 6
  0x43f3de13, --  576 srai x28, x7, 63
  0x0675b023, --  577 sd   x7, 96(a1)
  0x07c5b423, --  578 sd   x28, 104(a1)
  0x5f053383, --  579 ld   x7, 1520(x10)   -- row 7
  0x43f3de13, --  580 srai x28, x7, 63
  0x0675b823, --  581 sd   x7, 112(a1)
  0x07c5bc23, --  582 sd   x28, 120(a1)
  0x00650533, --  583 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  584 ld   x7, -2008(x10)   -- row 8
  0x43f3de13, --  585 srai x28, x7, 63
  0x0875b023, --  586 sd   x7, 128(a1)
  0x09c5b423, --  587 sd   x28, 136(a1)
  0xa2053383, --  588 ld   x7, -1504(x10)   -- row 9
  0x43f3de13, --  589 srai x28, x7, 63
  0x0875b823, --  590 sd   x7, 144(a1)
  0x09c5bc23, --  591 sd   x28, 152(a1)
  0xc1853383, --  592 ld   x7, -1000(x10)   -- row 10
  0x43f3de13, --  593 srai x28, x7, 63
  0x0a75b023, --  594 sd   x7, 160(a1)
  0x0bc5b423, --  595 sd   x28, 168(a1)
  0xe1053383, --  596 ld   x7, -496(x10)   -- row 11
  0x43f3de13, --  597 srai x28, x7, 63
  0x0a75b823, --  598 sd   x7, 176(a1)
  0x0bc5bc23, --  599 sd   x28, 184(a1)
  0x00853383, --  600 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  601 srai x28, x7, 63
  0x0c75b023, --  602 sd   x7, 192(a1)
  0x0dc5b423, --  603 sd   x28, 200(a1)
  0x20053383, --  604 ld   x7, 512(x10)   -- row 13
  0x43f3de13, --  605 srai x28, x7, 63
  0x0c75b823, --  606 sd   x7, 208(a1)
  0x0dc5bc23, --  607 sd   x28, 216(a1)
  0x3f853383, --  608 ld   x7, 1016(x10)   -- row 14
  0x43f3de13, --  609 srai x28, x7, 63
  0x0e75b023, --  610 sd   x7, 224(a1)
  0x0fc5b423, --  611 sd   x28, 232(a1)
  0x5f053383, --  612 ld   x7, 1520(x10)   -- row 15
  0x43f3de13, --  613 srai x28, x7, 63
  0x0e75b823, --  614 sd   x7, 240(a1)
  0x0fc5bc23, --  615 sd   x28, 248(a1)
  0x00650533, --  616 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  617 ld   x7, -2008(x10)   -- row 16
  0x43f3de13, --  618 srai x28, x7, 63
  0x1075b023, --  619 sd   x7, 256(a1)
  0x11c5b423, --  620 sd   x28, 264(a1)
  0xa2053383, --  621 ld   x7, -1504(x10)   -- row 17
  0x43f3de13, --  622 srai x28, x7, 63
  0x1075b823, --  623 sd   x7, 272(a1)
  0x11c5bc23, --  624 sd   x28, 280(a1)
  0xc1853383, --  625 ld   x7, -1000(x10)   -- row 18
  0x43f3de13, --  626 srai x28, x7, 63
  0x1275b023, --  627 sd   x7, 288(a1)
  0x13c5b423, --  628 sd   x28, 296(a1)
  0xe1053383, --  629 ld   x7, -496(x10)   -- row 19
  0x43f3de13, --  630 srai x28, x7, 63
  0x1275b823, --  631 sd   x7, 304(a1)
  0x13c5bc23, --  632 sd   x28, 312(a1)
  0x00853383, --  633 ld   x7, 8(x10)   -- row 20
  0x43f3de13, --  634 srai x28, x7, 63
  0x1475b023, --  635 sd   x7, 320(a1)
  0x15c5b423, --  636 sd   x28, 328(a1)
  0x20053383, --  637 ld   x7, 512(x10)   -- row 21
  0x43f3de13, --  638 srai x28, x7, 63
  0x1475b823, --  639 sd   x7, 336(a1)
  0x15c5bc23, --  640 sd   x28, 344(a1)
  0x3f853383, --  641 ld   x7, 1016(x10)   -- row 22
  0x43f3de13, --  642 srai x28, x7, 63
  0x1675b023, --  643 sd   x7, 352(a1)
  0x17c5b423, --  644 sd   x28, 360(a1)
  0x5f053383, --  645 ld   x7, 1520(x10)   -- row 23
  0x43f3de13, --  646 srai x28, x7, 63
  0x1675b823, --  647 sd   x7, 368(a1)
  0x17c5bc23, --  648 sd   x28, 376(a1)
  0x00650533, --  649 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  650 ld   x7, -2008(x10)   -- row 24
  0x43f3de13, --  651 srai x28, x7, 63
  0x1875b023, --  652 sd   x7, 384(a1)
  0x19c5b423, --  653 sd   x28, 392(a1)
  0xa2053383, --  654 ld   x7, -1504(x10)   -- row 25
  0x43f3de13, --  655 srai x28, x7, 63
  0x1875b823, --  656 sd   x7, 400(a1)
  0x19c5bc23, --  657 sd   x28, 408(a1)
  0xc1853383, --  658 ld   x7, -1000(x10)   -- row 26
  0x43f3de13, --  659 srai x28, x7, 63
  0x1a75b023, --  660 sd   x7, 416(a1)
  0x1bc5b423, --  661 sd   x28, 424(a1)
  0xe1053383, --  662 ld   x7, -496(x10)   -- row 27
  0x43f3de13, --  663 srai x28, x7, 63
  0x1a75b823, --  664 sd   x7, 432(a1)
  0x1bc5bc23, --  665 sd   x28, 440(a1)
  0x00853383, --  666 ld   x7, 8(x10)   -- row 28
  0x43f3de13, --  667 srai x28, x7, 63
  0x1c75b023, --  668 sd   x7, 448(a1)
  0x1dc5b423, --  669 sd   x28, 456(a1)
  0x20053383, --  670 ld   x7, 512(x10)   -- row 29
  0x43f3de13, --  671 srai x28, x7, 63
  0x1c75b823, --  672 sd   x7, 464(a1)
  0x1dc5bc23, --  673 sd   x28, 472(a1)
  0x3f853383, --  674 ld   x7, 1016(x10)   -- row 30
  0x43f3de13, --  675 srai x28, x7, 63
  0x1e75b023, --  676 sd   x7, 480(a1)
  0x1fc5b423, --  677 sd   x28, 488(a1)
  0x5f053383, --  678 ld   x7, 1520(x10)   -- row 31
  0x43f3de13, --  679 srai x28, x7, 63
  0x1e75b823, --  680 sd   x7, 496(a1)
  0x1fc5bc23, --  681 sd   x28, 504(a1)
  0x00650533, --  682 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  683 ld   x7, -2008(x10)   -- row 32
  0x43f3de13, --  684 srai x28, x7, 63
  0x2075b023, --  685 sd   x7, 512(a1)
  0x21c5b423, --  686 sd   x28, 520(a1)
  0xa2053383, --  687 ld   x7, -1504(x10)   -- row 33
  0x43f3de13, --  688 srai x28, x7, 63
  0x2075b823, --  689 sd   x7, 528(a1)
  0x21c5bc23, --  690 sd   x28, 536(a1)
  0xc1853383, --  691 ld   x7, -1000(x10)   -- row 34
  0x43f3de13, --  692 srai x28, x7, 63
  0x2275b023, --  693 sd   x7, 544(a1)
  0x23c5b423, --  694 sd   x28, 552(a1)
  0xe1053383, --  695 ld   x7, -496(x10)   -- row 35
  0x43f3de13, --  696 srai x28, x7, 63
  0x2275b823, --  697 sd   x7, 560(a1)
  0x23c5bc23, --  698 sd   x28, 568(a1)
  0x00853383, --  699 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  700 srai x28, x7, 63
  0x2475b023, --  701 sd   x7, 576(a1)
  0x25c5b423, --  702 sd   x28, 584(a1)
  0x20053383, --  703 ld   x7, 512(x10)   -- row 37
  0x43f3de13, --  704 srai x28, x7, 63
  0x2475b823, --  705 sd   x7, 592(a1)
  0x25c5bc23, --  706 sd   x28, 600(a1)
  0x3f853383, --  707 ld   x7, 1016(x10)   -- row 38
  0x43f3de13, --  708 srai x28, x7, 63
  0x2675b023, --  709 sd   x7, 608(a1)
  0x27c5b423, --  710 sd   x28, 616(a1)
  0x5f053383, --  711 ld   x7, 1520(x10)   -- row 39
  0x43f3de13, --  712 srai x28, x7, 63
  0x2675b823, --  713 sd   x7, 624(a1)
  0x27c5bc23, --  714 sd   x28, 632(a1)
  0x00650533, --  715 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  716 ld   x7, -2008(x10)   -- row 40
  0x43f3de13, --  717 srai x28, x7, 63
  0x2875b023, --  718 sd   x7, 640(a1)
  0x29c5b423, --  719 sd   x28, 648(a1)
  0xa2053383, --  720 ld   x7, -1504(x10)   -- row 41
  0x43f3de13, --  721 srai x28, x7, 63
  0x2875b823, --  722 sd   x7, 656(a1)
  0x29c5bc23, --  723 sd   x28, 664(a1)
  0xc1853383, --  724 ld   x7, -1000(x10)   -- row 42
  0x43f3de13, --  725 srai x28, x7, 63
  0x2a75b023, --  726 sd   x7, 672(a1)
  0x2bc5b423, --  727 sd   x28, 680(a1)
  0xe1053383, --  728 ld   x7, -496(x10)   -- row 43
  0x43f3de13, --  729 srai x28, x7, 63
  0x2a75b823, --  730 sd   x7, 688(a1)
  0x2bc5bc23, --  731 sd   x28, 696(a1)
  0x00853383, --  732 ld   x7, 8(x10)   -- row 44
  0x43f3de13, --  733 srai x28, x7, 63
  0x2c75b023, --  734 sd   x7, 704(a1)
  0x2dc5b423, --  735 sd   x28, 712(a1)
  0x20053383, --  736 ld   x7, 512(x10)   -- row 45
  0x43f3de13, --  737 srai x28, x7, 63
  0x2c75b823, --  738 sd   x7, 720(a1)
  0x2dc5bc23, --  739 sd   x28, 728(a1)
  0x3f853383, --  740 ld   x7, 1016(x10)   -- row 46
  0x43f3de13, --  741 srai x28, x7, 63
  0x2e75b023, --  742 sd   x7, 736(a1)
  0x2fc5b423, --  743 sd   x28, 744(a1)
  0x5f053383, --  744 ld   x7, 1520(x10)   -- row 47
  0x43f3de13, --  745 srai x28, x7, 63
  0x2e75b823, --  746 sd   x7, 752(a1)
  0x2fc5bc23, --  747 sd   x28, 760(a1)
  0x00650533, --  748 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  749 ld   x7, -2008(x10)   -- row 48
  0x43f3de13, --  750 srai x28, x7, 63
  0x3075b023, --  751 sd   x7, 768(a1)
  0x31c5b423, --  752 sd   x28, 776(a1)
  0xa2053383, --  753 ld   x7, -1504(x10)   -- row 49
  0x43f3de13, --  754 srai x28, x7, 63
  0x3075b823, --  755 sd   x7, 784(a1)
  0x31c5bc23, --  756 sd   x28, 792(a1)
  0xc1853383, --  757 ld   x7, -1000(x10)   -- row 50
  0x43f3de13, --  758 srai x28, x7, 63
  0x3275b023, --  759 sd   x7, 800(a1)
  0x33c5b423, --  760 sd   x28, 808(a1)
  0xe1053383, --  761 ld   x7, -496(x10)   -- row 51
  0x43f3de13, --  762 srai x28, x7, 63
  0x3275b823, --  763 sd   x7, 816(a1)
  0x33c5bc23, --  764 sd   x28, 824(a1)
  0x00853383, --  765 ld   x7, 8(x10)   -- row 52
  0x43f3de13, --  766 srai x28, x7, 63
  0x3475b023, --  767 sd   x7, 832(a1)
  0x35c5b423, --  768 sd   x28, 840(a1)
  0x20053383, --  769 ld   x7, 512(x10)   -- row 53
  0x43f3de13, --  770 srai x28, x7, 63
  0x3475b823, --  771 sd   x7, 848(a1)
  0x35c5bc23, --  772 sd   x28, 856(a1)
  0x3f853383, --  773 ld   x7, 1016(x10)   -- row 54
  0x43f3de13, --  774 srai x28, x7, 63
  0x3675b023, --  775 sd   x7, 864(a1)
  0x37c5b423, --  776 sd   x28, 872(a1)
  0x5f053383, --  777 ld   x7, 1520(x10)   -- row 55
  0x43f3de13, --  778 srai x28, x7, 63
  0x3675b823, --  779 sd   x7, 880(a1)
  0x37c5bc23, --  780 sd   x28, 888(a1)
  0x00650533, --  781 add  a0, a0, x6           -- eight rows of stride 504
  0x82853383, --  782 ld   x7, -2008(x10)   -- row 56
  0x43f3de13, --  783 srai x28, x7, 63
  0x3875b023, --  784 sd   x7, 896(a1)
  0x39c5b423, --  785 sd   x28, 904(a1)
  0xa2053383, --  786 ld   x7, -1504(x10)   -- row 57
  0x43f3de13, --  787 srai x28, x7, 63
  0x3875b823, --  788 sd   x7, 912(a1)
  0x39c5bc23, --  789 sd   x28, 920(a1)
  0xc1853383, --  790 ld   x7, -1000(x10)   -- row 58
  0x43f3de13, --  791 srai x28, x7, 63
  0x3a75b023, --  792 sd   x7, 928(a1)
  0x3bc5b423, --  793 sd   x28, 936(a1)
  0xe1053383, --  794 ld   x7, -496(x10)   -- row 59
  0x43f3de13, --  795 srai x28, x7, 63
  0x3a75b823, --  796 sd   x7, 944(a1)
  0x3bc5bc23, --  797 sd   x28, 952(a1)
  0x00853383, --  798 ld   x7, 8(x10)   -- row 60
  0x43f3de13, --  799 srai x28, x7, 63
  0x3c75b023, --  800 sd   x7, 960(a1)
  0x3dc5b423, --  801 sd   x28, 968(a1)
  0x20053383, --  802 ld   x7, 512(x10)   -- row 61
  0x43f3de13, --  803 srai x28, x7, 63
  0x3c75b823, --  804 sd   x7, 976(a1)
  0x3dc5bc23, --  805 sd   x28, 984(a1)
  0x3f853383, --  806 ld   x7, 1016(x10)   -- row 62
  0x43f3de13, --  807 srai x28, x7, 63
  0x3e75b023, --  808 sd   x7, 992(a1)
  0x3fc5b423, --  809 sd   x28, 1000(a1)
  0x00000513, --  810 addi a0, x0, 0
  0x00000073, --  811 ecall
  0x03e00f13, --  812 addi x30, x0, 62
  0x41e66463, --  813 bltu a2, x30, +1032   -- k < 62: next test
  0x84853383, --  814 ld   x7, -1976(x10)   -- row 0
  0x43f3de13, --  815 srai x28, x7, 63
  0x0075b023, --  816 sd   x7, 0(a1)
  0x01c5b423, --  817 sd   x28, 8(a1)
  0xa3853383, --  818 ld   x7, -1480(x10)   -- row 1
  0x43f3de13, --  819 srai x28, x7, 63
  0x0075b823, --  820 sd   x7, 16(a1)
  0x01c5bc23, --  821 sd   x28, 24(a1)
  0xc2853383, --  822 ld   x7, -984(x10)   -- row 2
  0x43f3de13, --  823 srai x28, x7, 63
  0x0275b023, --  824 sd   x7, 32(a1)
  0x03c5b423, --  825 sd   x28, 40(a1)
  0xe1853383, --  826 ld   x7, -488(x10)   -- row 3
  0x43f3de13, --  827 srai x28, x7, 63
  0x0275b823, --  828 sd   x7, 48(a1)
  0x03c5bc23, --  829 sd   x28, 56(a1)
  0x00853383, --  830 ld   x7, 8(x10)   -- row 4
  0x43f3de13, --  831 srai x28, x7, 63
  0x0475b023, --  832 sd   x7, 64(a1)
  0x05c5b423, --  833 sd   x28, 72(a1)
  0x1f853383, --  834 ld   x7, 504(x10)   -- row 5
  0x43f3de13, --  835 srai x28, x7, 63
  0x0475b823, --  836 sd   x7, 80(a1)
  0x05c5bc23, --  837 sd   x28, 88(a1)
  0x3e853383, --  838 ld   x7, 1000(x10)   -- row 6
  0x43f3de13, --  839 srai x28, x7, 63
  0x0675b023, --  840 sd   x7, 96(a1)
  0x07c5b423, --  841 sd   x28, 104(a1)
  0x5d853383, --  842 ld   x7, 1496(x10)   -- row 7
  0x43f3de13, --  843 srai x28, x7, 63
  0x0675b823, --  844 sd   x7, 112(a1)
  0x07c5bc23, --  845 sd   x28, 120(a1)
  0x00650533, --  846 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, --  847 ld   x7, -1976(x10)   -- row 8
  0x43f3de13, --  848 srai x28, x7, 63
  0x0875b023, --  849 sd   x7, 128(a1)
  0x09c5b423, --  850 sd   x28, 136(a1)
  0xa3853383, --  851 ld   x7, -1480(x10)   -- row 9
  0x43f3de13, --  852 srai x28, x7, 63
  0x0875b823, --  853 sd   x7, 144(a1)
  0x09c5bc23, --  854 sd   x28, 152(a1)
  0xc2853383, --  855 ld   x7, -984(x10)   -- row 10
  0x43f3de13, --  856 srai x28, x7, 63
  0x0a75b023, --  857 sd   x7, 160(a1)
  0x0bc5b423, --  858 sd   x28, 168(a1)
  0xe1853383, --  859 ld   x7, -488(x10)   -- row 11
  0x43f3de13, --  860 srai x28, x7, 63
  0x0a75b823, --  861 sd   x7, 176(a1)
  0x0bc5bc23, --  862 sd   x28, 184(a1)
  0x00853383, --  863 ld   x7, 8(x10)   -- row 12
  0x43f3de13, --  864 srai x28, x7, 63
  0x0c75b023, --  865 sd   x7, 192(a1)
  0x0dc5b423, --  866 sd   x28, 200(a1)
  0x1f853383, --  867 ld   x7, 504(x10)   -- row 13
  0x43f3de13, --  868 srai x28, x7, 63
  0x0c75b823, --  869 sd   x7, 208(a1)
  0x0dc5bc23, --  870 sd   x28, 216(a1)
  0x3e853383, --  871 ld   x7, 1000(x10)   -- row 14
  0x43f3de13, --  872 srai x28, x7, 63
  0x0e75b023, --  873 sd   x7, 224(a1)
  0x0fc5b423, --  874 sd   x28, 232(a1)
  0x5d853383, --  875 ld   x7, 1496(x10)   -- row 15
  0x43f3de13, --  876 srai x28, x7, 63
  0x0e75b823, --  877 sd   x7, 240(a1)
  0x0fc5bc23, --  878 sd   x28, 248(a1)
  0x00650533, --  879 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, --  880 ld   x7, -1976(x10)   -- row 16
  0x43f3de13, --  881 srai x28, x7, 63
  0x1075b023, --  882 sd   x7, 256(a1)
  0x11c5b423, --  883 sd   x28, 264(a1)
  0xa3853383, --  884 ld   x7, -1480(x10)   -- row 17
  0x43f3de13, --  885 srai x28, x7, 63
  0x1075b823, --  886 sd   x7, 272(a1)
  0x11c5bc23, --  887 sd   x28, 280(a1)
  0xc2853383, --  888 ld   x7, -984(x10)   -- row 18
  0x43f3de13, --  889 srai x28, x7, 63
  0x1275b023, --  890 sd   x7, 288(a1)
  0x13c5b423, --  891 sd   x28, 296(a1)
  0xe1853383, --  892 ld   x7, -488(x10)   -- row 19
  0x43f3de13, --  893 srai x28, x7, 63
  0x1275b823, --  894 sd   x7, 304(a1)
  0x13c5bc23, --  895 sd   x28, 312(a1)
  0x00853383, --  896 ld   x7, 8(x10)   -- row 20
  0x43f3de13, --  897 srai x28, x7, 63
  0x1475b023, --  898 sd   x7, 320(a1)
  0x15c5b423, --  899 sd   x28, 328(a1)
  0x1f853383, --  900 ld   x7, 504(x10)   -- row 21
  0x43f3de13, --  901 srai x28, x7, 63
  0x1475b823, --  902 sd   x7, 336(a1)
  0x15c5bc23, --  903 sd   x28, 344(a1)
  0x3e853383, --  904 ld   x7, 1000(x10)   -- row 22
  0x43f3de13, --  905 srai x28, x7, 63
  0x1675b023, --  906 sd   x7, 352(a1)
  0x17c5b423, --  907 sd   x28, 360(a1)
  0x5d853383, --  908 ld   x7, 1496(x10)   -- row 23
  0x43f3de13, --  909 srai x28, x7, 63
  0x1675b823, --  910 sd   x7, 368(a1)
  0x17c5bc23, --  911 sd   x28, 376(a1)
  0x00650533, --  912 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, --  913 ld   x7, -1976(x10)   -- row 24
  0x43f3de13, --  914 srai x28, x7, 63
  0x1875b023, --  915 sd   x7, 384(a1)
  0x19c5b423, --  916 sd   x28, 392(a1)
  0xa3853383, --  917 ld   x7, -1480(x10)   -- row 25
  0x43f3de13, --  918 srai x28, x7, 63
  0x1875b823, --  919 sd   x7, 400(a1)
  0x19c5bc23, --  920 sd   x28, 408(a1)
  0xc2853383, --  921 ld   x7, -984(x10)   -- row 26
  0x43f3de13, --  922 srai x28, x7, 63
  0x1a75b023, --  923 sd   x7, 416(a1)
  0x1bc5b423, --  924 sd   x28, 424(a1)
  0xe1853383, --  925 ld   x7, -488(x10)   -- row 27
  0x43f3de13, --  926 srai x28, x7, 63
  0x1a75b823, --  927 sd   x7, 432(a1)
  0x1bc5bc23, --  928 sd   x28, 440(a1)
  0x00853383, --  929 ld   x7, 8(x10)   -- row 28
  0x43f3de13, --  930 srai x28, x7, 63
  0x1c75b023, --  931 sd   x7, 448(a1)
  0x1dc5b423, --  932 sd   x28, 456(a1)
  0x1f853383, --  933 ld   x7, 504(x10)   -- row 29
  0x43f3de13, --  934 srai x28, x7, 63
  0x1c75b823, --  935 sd   x7, 464(a1)
  0x1dc5bc23, --  936 sd   x28, 472(a1)
  0x3e853383, --  937 ld   x7, 1000(x10)   -- row 30
  0x43f3de13, --  938 srai x28, x7, 63
  0x1e75b023, --  939 sd   x7, 480(a1)
  0x1fc5b423, --  940 sd   x28, 488(a1)
  0x5d853383, --  941 ld   x7, 1496(x10)   -- row 31
  0x43f3de13, --  942 srai x28, x7, 63
  0x1e75b823, --  943 sd   x7, 496(a1)
  0x1fc5bc23, --  944 sd   x28, 504(a1)
  0x00650533, --  945 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, --  946 ld   x7, -1976(x10)   -- row 32
  0x43f3de13, --  947 srai x28, x7, 63
  0x2075b023, --  948 sd   x7, 512(a1)
  0x21c5b423, --  949 sd   x28, 520(a1)
  0xa3853383, --  950 ld   x7, -1480(x10)   -- row 33
  0x43f3de13, --  951 srai x28, x7, 63
  0x2075b823, --  952 sd   x7, 528(a1)
  0x21c5bc23, --  953 sd   x28, 536(a1)
  0xc2853383, --  954 ld   x7, -984(x10)   -- row 34
  0x43f3de13, --  955 srai x28, x7, 63
  0x2275b023, --  956 sd   x7, 544(a1)
  0x23c5b423, --  957 sd   x28, 552(a1)
  0xe1853383, --  958 ld   x7, -488(x10)   -- row 35
  0x43f3de13, --  959 srai x28, x7, 63
  0x2275b823, --  960 sd   x7, 560(a1)
  0x23c5bc23, --  961 sd   x28, 568(a1)
  0x00853383, --  962 ld   x7, 8(x10)   -- row 36
  0x43f3de13, --  963 srai x28, x7, 63
  0x2475b023, --  964 sd   x7, 576(a1)
  0x25c5b423, --  965 sd   x28, 584(a1)
  0x1f853383, --  966 ld   x7, 504(x10)   -- row 37
  0x43f3de13, --  967 srai x28, x7, 63
  0x2475b823, --  968 sd   x7, 592(a1)
  0x25c5bc23, --  969 sd   x28, 600(a1)
  0x3e853383, --  970 ld   x7, 1000(x10)   -- row 38
  0x43f3de13, --  971 srai x28, x7, 63
  0x2675b023, --  972 sd   x7, 608(a1)
  0x27c5b423, --  973 sd   x28, 616(a1)
  0x5d853383, --  974 ld   x7, 1496(x10)   -- row 39
  0x43f3de13, --  975 srai x28, x7, 63
  0x2675b823, --  976 sd   x7, 624(a1)
  0x27c5bc23, --  977 sd   x28, 632(a1)
  0x00650533, --  978 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, --  979 ld   x7, -1976(x10)   -- row 40
  0x43f3de13, --  980 srai x28, x7, 63
  0x2875b023, --  981 sd   x7, 640(a1)
  0x29c5b423, --  982 sd   x28, 648(a1)
  0xa3853383, --  983 ld   x7, -1480(x10)   -- row 41
  0x43f3de13, --  984 srai x28, x7, 63
  0x2875b823, --  985 sd   x7, 656(a1)
  0x29c5bc23, --  986 sd   x28, 664(a1)
  0xc2853383, --  987 ld   x7, -984(x10)   -- row 42
  0x43f3de13, --  988 srai x28, x7, 63
  0x2a75b023, --  989 sd   x7, 672(a1)
  0x2bc5b423, --  990 sd   x28, 680(a1)
  0xe1853383, --  991 ld   x7, -488(x10)   -- row 43
  0x43f3de13, --  992 srai x28, x7, 63
  0x2a75b823, --  993 sd   x7, 688(a1)
  0x2bc5bc23, --  994 sd   x28, 696(a1)
  0x00853383, --  995 ld   x7, 8(x10)   -- row 44
  0x43f3de13, --  996 srai x28, x7, 63
  0x2c75b023, --  997 sd   x7, 704(a1)
  0x2dc5b423, --  998 sd   x28, 712(a1)
  0x1f853383, --  999 ld   x7, 504(x10)   -- row 45
  0x43f3de13, -- 1000 srai x28, x7, 63
  0x2c75b823, -- 1001 sd   x7, 720(a1)
  0x2dc5bc23, -- 1002 sd   x28, 728(a1)
  0x3e853383, -- 1003 ld   x7, 1000(x10)   -- row 46
  0x43f3de13, -- 1004 srai x28, x7, 63
  0x2e75b023, -- 1005 sd   x7, 736(a1)
  0x2fc5b423, -- 1006 sd   x28, 744(a1)
  0x5d853383, -- 1007 ld   x7, 1496(x10)   -- row 47
  0x43f3de13, -- 1008 srai x28, x7, 63
  0x2e75b823, -- 1009 sd   x7, 752(a1)
  0x2fc5bc23, -- 1010 sd   x28, 760(a1)
  0x00650533, -- 1011 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, -- 1012 ld   x7, -1976(x10)   -- row 48
  0x43f3de13, -- 1013 srai x28, x7, 63
  0x3075b023, -- 1014 sd   x7, 768(a1)
  0x31c5b423, -- 1015 sd   x28, 776(a1)
  0xa3853383, -- 1016 ld   x7, -1480(x10)   -- row 49
  0x43f3de13, -- 1017 srai x28, x7, 63
  0x3075b823, -- 1018 sd   x7, 784(a1)
  0x31c5bc23, -- 1019 sd   x28, 792(a1)
  0xc2853383, -- 1020 ld   x7, -984(x10)   -- row 50
  0x43f3de13, -- 1021 srai x28, x7, 63
  0x3275b023, -- 1022 sd   x7, 800(a1)
  0x33c5b423, -- 1023 sd   x28, 808(a1)
  0xe1853383, -- 1024 ld   x7, -488(x10)   -- row 51
  0x43f3de13, -- 1025 srai x28, x7, 63
  0x3275b823, -- 1026 sd   x7, 816(a1)
  0x33c5bc23, -- 1027 sd   x28, 824(a1)
  0x00853383, -- 1028 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 1029 srai x28, x7, 63
  0x3475b023, -- 1030 sd   x7, 832(a1)
  0x35c5b423, -- 1031 sd   x28, 840(a1)
  0x1f853383, -- 1032 ld   x7, 504(x10)   -- row 53
  0x43f3de13, -- 1033 srai x28, x7, 63
  0x3475b823, -- 1034 sd   x7, 848(a1)
  0x35c5bc23, -- 1035 sd   x28, 856(a1)
  0x3e853383, -- 1036 ld   x7, 1000(x10)   -- row 54
  0x43f3de13, -- 1037 srai x28, x7, 63
  0x3675b023, -- 1038 sd   x7, 864(a1)
  0x37c5b423, -- 1039 sd   x28, 872(a1)
  0x5d853383, -- 1040 ld   x7, 1496(x10)   -- row 55
  0x43f3de13, -- 1041 srai x28, x7, 63
  0x3675b823, -- 1042 sd   x7, 880(a1)
  0x37c5bc23, -- 1043 sd   x28, 888(a1)
  0x00650533, -- 1044 add  a0, a0, x6           -- eight rows of stride 496
  0x84853383, -- 1045 ld   x7, -1976(x10)   -- row 56
  0x43f3de13, -- 1046 srai x28, x7, 63
  0x3875b023, -- 1047 sd   x7, 896(a1)
  0x39c5b423, -- 1048 sd   x28, 904(a1)
  0xa3853383, -- 1049 ld   x7, -1480(x10)   -- row 57
  0x43f3de13, -- 1050 srai x28, x7, 63
  0x3875b823, -- 1051 sd   x7, 912(a1)
  0x39c5bc23, -- 1052 sd   x28, 920(a1)
  0xc2853383, -- 1053 ld   x7, -984(x10)   -- row 58
  0x43f3de13, -- 1054 srai x28, x7, 63
  0x3a75b023, -- 1055 sd   x7, 928(a1)
  0x3bc5b423, -- 1056 sd   x28, 936(a1)
  0xe1853383, -- 1057 ld   x7, -488(x10)   -- row 59
  0x43f3de13, -- 1058 srai x28, x7, 63
  0x3a75b823, -- 1059 sd   x7, 944(a1)
  0x3bc5bc23, -- 1060 sd   x28, 952(a1)
  0x00853383, -- 1061 ld   x7, 8(x10)   -- row 60
  0x43f3de13, -- 1062 srai x28, x7, 63
  0x3c75b023, -- 1063 sd   x7, 960(a1)
  0x3dc5b423, -- 1064 sd   x28, 968(a1)
  0x1f853383, -- 1065 ld   x7, 504(x10)   -- row 61
  0x43f3de13, -- 1066 srai x28, x7, 63
  0x3c75b823, -- 1067 sd   x7, 976(a1)
  0x3dc5bc23, -- 1068 sd   x28, 984(a1)
  0x00000513, -- 1069 addi a0, x0, 0
  0x00000073, -- 1070 ecall
  0x03d00f13, -- 1071 addi x30, x0, 61
  0x3fe66c63, -- 1072 bltu a2, x30, +1016   -- k < 61: next test
  0x86853383, -- 1073 ld   x7, -1944(x10)   -- row 0
  0x43f3de13, -- 1074 srai x28, x7, 63
  0x0075b023, -- 1075 sd   x7, 0(a1)
  0x01c5b423, -- 1076 sd   x28, 8(a1)
  0xa5053383, -- 1077 ld   x7, -1456(x10)   -- row 1
  0x43f3de13, -- 1078 srai x28, x7, 63
  0x0075b823, -- 1079 sd   x7, 16(a1)
  0x01c5bc23, -- 1080 sd   x28, 24(a1)
  0xc3853383, -- 1081 ld   x7, -968(x10)   -- row 2
  0x43f3de13, -- 1082 srai x28, x7, 63
  0x0275b023, -- 1083 sd   x7, 32(a1)
  0x03c5b423, -- 1084 sd   x28, 40(a1)
  0xe2053383, -- 1085 ld   x7, -480(x10)   -- row 3
  0x43f3de13, -- 1086 srai x28, x7, 63
  0x0275b823, -- 1087 sd   x7, 48(a1)
  0x03c5bc23, -- 1088 sd   x28, 56(a1)
  0x00853383, -- 1089 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 1090 srai x28, x7, 63
  0x0475b023, -- 1091 sd   x7, 64(a1)
  0x05c5b423, -- 1092 sd   x28, 72(a1)
  0x1f053383, -- 1093 ld   x7, 496(x10)   -- row 5
  0x43f3de13, -- 1094 srai x28, x7, 63
  0x0475b823, -- 1095 sd   x7, 80(a1)
  0x05c5bc23, -- 1096 sd   x28, 88(a1)
  0x3d853383, -- 1097 ld   x7, 984(x10)   -- row 6
  0x43f3de13, -- 1098 srai x28, x7, 63
  0x0675b023, -- 1099 sd   x7, 96(a1)
  0x07c5b423, -- 1100 sd   x28, 104(a1)
  0x5c053383, -- 1101 ld   x7, 1472(x10)   -- row 7
  0x43f3de13, -- 1102 srai x28, x7, 63
  0x0675b823, -- 1103 sd   x7, 112(a1)
  0x07c5bc23, -- 1104 sd   x28, 120(a1)
  0x00650533, -- 1105 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1106 ld   x7, -1944(x10)   -- row 8
  0x43f3de13, -- 1107 srai x28, x7, 63
  0x0875b023, -- 1108 sd   x7, 128(a1)
  0x09c5b423, -- 1109 sd   x28, 136(a1)
  0xa5053383, -- 1110 ld   x7, -1456(x10)   -- row 9
  0x43f3de13, -- 1111 srai x28, x7, 63
  0x0875b823, -- 1112 sd   x7, 144(a1)
  0x09c5bc23, -- 1113 sd   x28, 152(a1)
  0xc3853383, -- 1114 ld   x7, -968(x10)   -- row 10
  0x43f3de13, -- 1115 srai x28, x7, 63
  0x0a75b023, -- 1116 sd   x7, 160(a1)
  0x0bc5b423, -- 1117 sd   x28, 168(a1)
  0xe2053383, -- 1118 ld   x7, -480(x10)   -- row 11
  0x43f3de13, -- 1119 srai x28, x7, 63
  0x0a75b823, -- 1120 sd   x7, 176(a1)
  0x0bc5bc23, -- 1121 sd   x28, 184(a1)
  0x00853383, -- 1122 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1123 srai x28, x7, 63
  0x0c75b023, -- 1124 sd   x7, 192(a1)
  0x0dc5b423, -- 1125 sd   x28, 200(a1)
  0x1f053383, -- 1126 ld   x7, 496(x10)   -- row 13
  0x43f3de13, -- 1127 srai x28, x7, 63
  0x0c75b823, -- 1128 sd   x7, 208(a1)
  0x0dc5bc23, -- 1129 sd   x28, 216(a1)
  0x3d853383, -- 1130 ld   x7, 984(x10)   -- row 14
  0x43f3de13, -- 1131 srai x28, x7, 63
  0x0e75b023, -- 1132 sd   x7, 224(a1)
  0x0fc5b423, -- 1133 sd   x28, 232(a1)
  0x5c053383, -- 1134 ld   x7, 1472(x10)   -- row 15
  0x43f3de13, -- 1135 srai x28, x7, 63
  0x0e75b823, -- 1136 sd   x7, 240(a1)
  0x0fc5bc23, -- 1137 sd   x28, 248(a1)
  0x00650533, -- 1138 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1139 ld   x7, -1944(x10)   -- row 16
  0x43f3de13, -- 1140 srai x28, x7, 63
  0x1075b023, -- 1141 sd   x7, 256(a1)
  0x11c5b423, -- 1142 sd   x28, 264(a1)
  0xa5053383, -- 1143 ld   x7, -1456(x10)   -- row 17
  0x43f3de13, -- 1144 srai x28, x7, 63
  0x1075b823, -- 1145 sd   x7, 272(a1)
  0x11c5bc23, -- 1146 sd   x28, 280(a1)
  0xc3853383, -- 1147 ld   x7, -968(x10)   -- row 18
  0x43f3de13, -- 1148 srai x28, x7, 63
  0x1275b023, -- 1149 sd   x7, 288(a1)
  0x13c5b423, -- 1150 sd   x28, 296(a1)
  0xe2053383, -- 1151 ld   x7, -480(x10)   -- row 19
  0x43f3de13, -- 1152 srai x28, x7, 63
  0x1275b823, -- 1153 sd   x7, 304(a1)
  0x13c5bc23, -- 1154 sd   x28, 312(a1)
  0x00853383, -- 1155 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 1156 srai x28, x7, 63
  0x1475b023, -- 1157 sd   x7, 320(a1)
  0x15c5b423, -- 1158 sd   x28, 328(a1)
  0x1f053383, -- 1159 ld   x7, 496(x10)   -- row 21
  0x43f3de13, -- 1160 srai x28, x7, 63
  0x1475b823, -- 1161 sd   x7, 336(a1)
  0x15c5bc23, -- 1162 sd   x28, 344(a1)
  0x3d853383, -- 1163 ld   x7, 984(x10)   -- row 22
  0x43f3de13, -- 1164 srai x28, x7, 63
  0x1675b023, -- 1165 sd   x7, 352(a1)
  0x17c5b423, -- 1166 sd   x28, 360(a1)
  0x5c053383, -- 1167 ld   x7, 1472(x10)   -- row 23
  0x43f3de13, -- 1168 srai x28, x7, 63
  0x1675b823, -- 1169 sd   x7, 368(a1)
  0x17c5bc23, -- 1170 sd   x28, 376(a1)
  0x00650533, -- 1171 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1172 ld   x7, -1944(x10)   -- row 24
  0x43f3de13, -- 1173 srai x28, x7, 63
  0x1875b023, -- 1174 sd   x7, 384(a1)
  0x19c5b423, -- 1175 sd   x28, 392(a1)
  0xa5053383, -- 1176 ld   x7, -1456(x10)   -- row 25
  0x43f3de13, -- 1177 srai x28, x7, 63
  0x1875b823, -- 1178 sd   x7, 400(a1)
  0x19c5bc23, -- 1179 sd   x28, 408(a1)
  0xc3853383, -- 1180 ld   x7, -968(x10)   -- row 26
  0x43f3de13, -- 1181 srai x28, x7, 63
  0x1a75b023, -- 1182 sd   x7, 416(a1)
  0x1bc5b423, -- 1183 sd   x28, 424(a1)
  0xe2053383, -- 1184 ld   x7, -480(x10)   -- row 27
  0x43f3de13, -- 1185 srai x28, x7, 63
  0x1a75b823, -- 1186 sd   x7, 432(a1)
  0x1bc5bc23, -- 1187 sd   x28, 440(a1)
  0x00853383, -- 1188 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 1189 srai x28, x7, 63
  0x1c75b023, -- 1190 sd   x7, 448(a1)
  0x1dc5b423, -- 1191 sd   x28, 456(a1)
  0x1f053383, -- 1192 ld   x7, 496(x10)   -- row 29
  0x43f3de13, -- 1193 srai x28, x7, 63
  0x1c75b823, -- 1194 sd   x7, 464(a1)
  0x1dc5bc23, -- 1195 sd   x28, 472(a1)
  0x3d853383, -- 1196 ld   x7, 984(x10)   -- row 30
  0x43f3de13, -- 1197 srai x28, x7, 63
  0x1e75b023, -- 1198 sd   x7, 480(a1)
  0x1fc5b423, -- 1199 sd   x28, 488(a1)
  0x5c053383, -- 1200 ld   x7, 1472(x10)   -- row 31
  0x43f3de13, -- 1201 srai x28, x7, 63
  0x1e75b823, -- 1202 sd   x7, 496(a1)
  0x1fc5bc23, -- 1203 sd   x28, 504(a1)
  0x00650533, -- 1204 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1205 ld   x7, -1944(x10)   -- row 32
  0x43f3de13, -- 1206 srai x28, x7, 63
  0x2075b023, -- 1207 sd   x7, 512(a1)
  0x21c5b423, -- 1208 sd   x28, 520(a1)
  0xa5053383, -- 1209 ld   x7, -1456(x10)   -- row 33
  0x43f3de13, -- 1210 srai x28, x7, 63
  0x2075b823, -- 1211 sd   x7, 528(a1)
  0x21c5bc23, -- 1212 sd   x28, 536(a1)
  0xc3853383, -- 1213 ld   x7, -968(x10)   -- row 34
  0x43f3de13, -- 1214 srai x28, x7, 63
  0x2275b023, -- 1215 sd   x7, 544(a1)
  0x23c5b423, -- 1216 sd   x28, 552(a1)
  0xe2053383, -- 1217 ld   x7, -480(x10)   -- row 35
  0x43f3de13, -- 1218 srai x28, x7, 63
  0x2275b823, -- 1219 sd   x7, 560(a1)
  0x23c5bc23, -- 1220 sd   x28, 568(a1)
  0x00853383, -- 1221 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1222 srai x28, x7, 63
  0x2475b023, -- 1223 sd   x7, 576(a1)
  0x25c5b423, -- 1224 sd   x28, 584(a1)
  0x1f053383, -- 1225 ld   x7, 496(x10)   -- row 37
  0x43f3de13, -- 1226 srai x28, x7, 63
  0x2475b823, -- 1227 sd   x7, 592(a1)
  0x25c5bc23, -- 1228 sd   x28, 600(a1)
  0x3d853383, -- 1229 ld   x7, 984(x10)   -- row 38
  0x43f3de13, -- 1230 srai x28, x7, 63
  0x2675b023, -- 1231 sd   x7, 608(a1)
  0x27c5b423, -- 1232 sd   x28, 616(a1)
  0x5c053383, -- 1233 ld   x7, 1472(x10)   -- row 39
  0x43f3de13, -- 1234 srai x28, x7, 63
  0x2675b823, -- 1235 sd   x7, 624(a1)
  0x27c5bc23, -- 1236 sd   x28, 632(a1)
  0x00650533, -- 1237 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1238 ld   x7, -1944(x10)   -- row 40
  0x43f3de13, -- 1239 srai x28, x7, 63
  0x2875b023, -- 1240 sd   x7, 640(a1)
  0x29c5b423, -- 1241 sd   x28, 648(a1)
  0xa5053383, -- 1242 ld   x7, -1456(x10)   -- row 41
  0x43f3de13, -- 1243 srai x28, x7, 63
  0x2875b823, -- 1244 sd   x7, 656(a1)
  0x29c5bc23, -- 1245 sd   x28, 664(a1)
  0xc3853383, -- 1246 ld   x7, -968(x10)   -- row 42
  0x43f3de13, -- 1247 srai x28, x7, 63
  0x2a75b023, -- 1248 sd   x7, 672(a1)
  0x2bc5b423, -- 1249 sd   x28, 680(a1)
  0xe2053383, -- 1250 ld   x7, -480(x10)   -- row 43
  0x43f3de13, -- 1251 srai x28, x7, 63
  0x2a75b823, -- 1252 sd   x7, 688(a1)
  0x2bc5bc23, -- 1253 sd   x28, 696(a1)
  0x00853383, -- 1254 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 1255 srai x28, x7, 63
  0x2c75b023, -- 1256 sd   x7, 704(a1)
  0x2dc5b423, -- 1257 sd   x28, 712(a1)
  0x1f053383, -- 1258 ld   x7, 496(x10)   -- row 45
  0x43f3de13, -- 1259 srai x28, x7, 63
  0x2c75b823, -- 1260 sd   x7, 720(a1)
  0x2dc5bc23, -- 1261 sd   x28, 728(a1)
  0x3d853383, -- 1262 ld   x7, 984(x10)   -- row 46
  0x43f3de13, -- 1263 srai x28, x7, 63
  0x2e75b023, -- 1264 sd   x7, 736(a1)
  0x2fc5b423, -- 1265 sd   x28, 744(a1)
  0x5c053383, -- 1266 ld   x7, 1472(x10)   -- row 47
  0x43f3de13, -- 1267 srai x28, x7, 63
  0x2e75b823, -- 1268 sd   x7, 752(a1)
  0x2fc5bc23, -- 1269 sd   x28, 760(a1)
  0x00650533, -- 1270 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1271 ld   x7, -1944(x10)   -- row 48
  0x43f3de13, -- 1272 srai x28, x7, 63
  0x3075b023, -- 1273 sd   x7, 768(a1)
  0x31c5b423, -- 1274 sd   x28, 776(a1)
  0xa5053383, -- 1275 ld   x7, -1456(x10)   -- row 49
  0x43f3de13, -- 1276 srai x28, x7, 63
  0x3075b823, -- 1277 sd   x7, 784(a1)
  0x31c5bc23, -- 1278 sd   x28, 792(a1)
  0xc3853383, -- 1279 ld   x7, -968(x10)   -- row 50
  0x43f3de13, -- 1280 srai x28, x7, 63
  0x3275b023, -- 1281 sd   x7, 800(a1)
  0x33c5b423, -- 1282 sd   x28, 808(a1)
  0xe2053383, -- 1283 ld   x7, -480(x10)   -- row 51
  0x43f3de13, -- 1284 srai x28, x7, 63
  0x3275b823, -- 1285 sd   x7, 816(a1)
  0x33c5bc23, -- 1286 sd   x28, 824(a1)
  0x00853383, -- 1287 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 1288 srai x28, x7, 63
  0x3475b023, -- 1289 sd   x7, 832(a1)
  0x35c5b423, -- 1290 sd   x28, 840(a1)
  0x1f053383, -- 1291 ld   x7, 496(x10)   -- row 53
  0x43f3de13, -- 1292 srai x28, x7, 63
  0x3475b823, -- 1293 sd   x7, 848(a1)
  0x35c5bc23, -- 1294 sd   x28, 856(a1)
  0x3d853383, -- 1295 ld   x7, 984(x10)   -- row 54
  0x43f3de13, -- 1296 srai x28, x7, 63
  0x3675b023, -- 1297 sd   x7, 864(a1)
  0x37c5b423, -- 1298 sd   x28, 872(a1)
  0x5c053383, -- 1299 ld   x7, 1472(x10)   -- row 55
  0x43f3de13, -- 1300 srai x28, x7, 63
  0x3675b823, -- 1301 sd   x7, 880(a1)
  0x37c5bc23, -- 1302 sd   x28, 888(a1)
  0x00650533, -- 1303 add  a0, a0, x6           -- eight rows of stride 488
  0x86853383, -- 1304 ld   x7, -1944(x10)   -- row 56
  0x43f3de13, -- 1305 srai x28, x7, 63
  0x3875b023, -- 1306 sd   x7, 896(a1)
  0x39c5b423, -- 1307 sd   x28, 904(a1)
  0xa5053383, -- 1308 ld   x7, -1456(x10)   -- row 57
  0x43f3de13, -- 1309 srai x28, x7, 63
  0x3875b823, -- 1310 sd   x7, 912(a1)
  0x39c5bc23, -- 1311 sd   x28, 920(a1)
  0xc3853383, -- 1312 ld   x7, -968(x10)   -- row 58
  0x43f3de13, -- 1313 srai x28, x7, 63
  0x3a75b023, -- 1314 sd   x7, 928(a1)
  0x3bc5b423, -- 1315 sd   x28, 936(a1)
  0xe2053383, -- 1316 ld   x7, -480(x10)   -- row 59
  0x43f3de13, -- 1317 srai x28, x7, 63
  0x3a75b823, -- 1318 sd   x7, 944(a1)
  0x3bc5bc23, -- 1319 sd   x28, 952(a1)
  0x00853383, -- 1320 ld   x7, 8(x10)   -- row 60
  0x43f3de13, -- 1321 srai x28, x7, 63
  0x3c75b023, -- 1322 sd   x7, 960(a1)
  0x3dc5b423, -- 1323 sd   x28, 968(a1)
  0x00000513, -- 1324 addi a0, x0, 0
  0x00000073, -- 1325 ecall
  0x03c00f13, -- 1326 addi x30, x0, 60
  0x3fe66463, -- 1327 bltu a2, x30, +1000   -- k < 60: next test
  0x88853383, -- 1328 ld   x7, -1912(x10)   -- row 0
  0x43f3de13, -- 1329 srai x28, x7, 63
  0x0075b023, -- 1330 sd   x7, 0(a1)
  0x01c5b423, -- 1331 sd   x28, 8(a1)
  0xa6853383, -- 1332 ld   x7, -1432(x10)   -- row 1
  0x43f3de13, -- 1333 srai x28, x7, 63
  0x0075b823, -- 1334 sd   x7, 16(a1)
  0x01c5bc23, -- 1335 sd   x28, 24(a1)
  0xc4853383, -- 1336 ld   x7, -952(x10)   -- row 2
  0x43f3de13, -- 1337 srai x28, x7, 63
  0x0275b023, -- 1338 sd   x7, 32(a1)
  0x03c5b423, -- 1339 sd   x28, 40(a1)
  0xe2853383, -- 1340 ld   x7, -472(x10)   -- row 3
  0x43f3de13, -- 1341 srai x28, x7, 63
  0x0275b823, -- 1342 sd   x7, 48(a1)
  0x03c5bc23, -- 1343 sd   x28, 56(a1)
  0x00853383, -- 1344 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 1345 srai x28, x7, 63
  0x0475b023, -- 1346 sd   x7, 64(a1)
  0x05c5b423, -- 1347 sd   x28, 72(a1)
  0x1e853383, -- 1348 ld   x7, 488(x10)   -- row 5
  0x43f3de13, -- 1349 srai x28, x7, 63
  0x0475b823, -- 1350 sd   x7, 80(a1)
  0x05c5bc23, -- 1351 sd   x28, 88(a1)
  0x3c853383, -- 1352 ld   x7, 968(x10)   -- row 6
  0x43f3de13, -- 1353 srai x28, x7, 63
  0x0675b023, -- 1354 sd   x7, 96(a1)
  0x07c5b423, -- 1355 sd   x28, 104(a1)
  0x5a853383, -- 1356 ld   x7, 1448(x10)   -- row 7
  0x43f3de13, -- 1357 srai x28, x7, 63
  0x0675b823, -- 1358 sd   x7, 112(a1)
  0x07c5bc23, -- 1359 sd   x28, 120(a1)
  0x00650533, -- 1360 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1361 ld   x7, -1912(x10)   -- row 8
  0x43f3de13, -- 1362 srai x28, x7, 63
  0x0875b023, -- 1363 sd   x7, 128(a1)
  0x09c5b423, -- 1364 sd   x28, 136(a1)
  0xa6853383, -- 1365 ld   x7, -1432(x10)   -- row 9
  0x43f3de13, -- 1366 srai x28, x7, 63
  0x0875b823, -- 1367 sd   x7, 144(a1)
  0x09c5bc23, -- 1368 sd   x28, 152(a1)
  0xc4853383, -- 1369 ld   x7, -952(x10)   -- row 10
  0x43f3de13, -- 1370 srai x28, x7, 63
  0x0a75b023, -- 1371 sd   x7, 160(a1)
  0x0bc5b423, -- 1372 sd   x28, 168(a1)
  0xe2853383, -- 1373 ld   x7, -472(x10)   -- row 11
  0x43f3de13, -- 1374 srai x28, x7, 63
  0x0a75b823, -- 1375 sd   x7, 176(a1)
  0x0bc5bc23, -- 1376 sd   x28, 184(a1)
  0x00853383, -- 1377 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1378 srai x28, x7, 63
  0x0c75b023, -- 1379 sd   x7, 192(a1)
  0x0dc5b423, -- 1380 sd   x28, 200(a1)
  0x1e853383, -- 1381 ld   x7, 488(x10)   -- row 13
  0x43f3de13, -- 1382 srai x28, x7, 63
  0x0c75b823, -- 1383 sd   x7, 208(a1)
  0x0dc5bc23, -- 1384 sd   x28, 216(a1)
  0x3c853383, -- 1385 ld   x7, 968(x10)   -- row 14
  0x43f3de13, -- 1386 srai x28, x7, 63
  0x0e75b023, -- 1387 sd   x7, 224(a1)
  0x0fc5b423, -- 1388 sd   x28, 232(a1)
  0x5a853383, -- 1389 ld   x7, 1448(x10)   -- row 15
  0x43f3de13, -- 1390 srai x28, x7, 63
  0x0e75b823, -- 1391 sd   x7, 240(a1)
  0x0fc5bc23, -- 1392 sd   x28, 248(a1)
  0x00650533, -- 1393 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1394 ld   x7, -1912(x10)   -- row 16
  0x43f3de13, -- 1395 srai x28, x7, 63
  0x1075b023, -- 1396 sd   x7, 256(a1)
  0x11c5b423, -- 1397 sd   x28, 264(a1)
  0xa6853383, -- 1398 ld   x7, -1432(x10)   -- row 17
  0x43f3de13, -- 1399 srai x28, x7, 63
  0x1075b823, -- 1400 sd   x7, 272(a1)
  0x11c5bc23, -- 1401 sd   x28, 280(a1)
  0xc4853383, -- 1402 ld   x7, -952(x10)   -- row 18
  0x43f3de13, -- 1403 srai x28, x7, 63
  0x1275b023, -- 1404 sd   x7, 288(a1)
  0x13c5b423, -- 1405 sd   x28, 296(a1)
  0xe2853383, -- 1406 ld   x7, -472(x10)   -- row 19
  0x43f3de13, -- 1407 srai x28, x7, 63
  0x1275b823, -- 1408 sd   x7, 304(a1)
  0x13c5bc23, -- 1409 sd   x28, 312(a1)
  0x00853383, -- 1410 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 1411 srai x28, x7, 63
  0x1475b023, -- 1412 sd   x7, 320(a1)
  0x15c5b423, -- 1413 sd   x28, 328(a1)
  0x1e853383, -- 1414 ld   x7, 488(x10)   -- row 21
  0x43f3de13, -- 1415 srai x28, x7, 63
  0x1475b823, -- 1416 sd   x7, 336(a1)
  0x15c5bc23, -- 1417 sd   x28, 344(a1)
  0x3c853383, -- 1418 ld   x7, 968(x10)   -- row 22
  0x43f3de13, -- 1419 srai x28, x7, 63
  0x1675b023, -- 1420 sd   x7, 352(a1)
  0x17c5b423, -- 1421 sd   x28, 360(a1)
  0x5a853383, -- 1422 ld   x7, 1448(x10)   -- row 23
  0x43f3de13, -- 1423 srai x28, x7, 63
  0x1675b823, -- 1424 sd   x7, 368(a1)
  0x17c5bc23, -- 1425 sd   x28, 376(a1)
  0x00650533, -- 1426 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1427 ld   x7, -1912(x10)   -- row 24
  0x43f3de13, -- 1428 srai x28, x7, 63
  0x1875b023, -- 1429 sd   x7, 384(a1)
  0x19c5b423, -- 1430 sd   x28, 392(a1)
  0xa6853383, -- 1431 ld   x7, -1432(x10)   -- row 25
  0x43f3de13, -- 1432 srai x28, x7, 63
  0x1875b823, -- 1433 sd   x7, 400(a1)
  0x19c5bc23, -- 1434 sd   x28, 408(a1)
  0xc4853383, -- 1435 ld   x7, -952(x10)   -- row 26
  0x43f3de13, -- 1436 srai x28, x7, 63
  0x1a75b023, -- 1437 sd   x7, 416(a1)
  0x1bc5b423, -- 1438 sd   x28, 424(a1)
  0xe2853383, -- 1439 ld   x7, -472(x10)   -- row 27
  0x43f3de13, -- 1440 srai x28, x7, 63
  0x1a75b823, -- 1441 sd   x7, 432(a1)
  0x1bc5bc23, -- 1442 sd   x28, 440(a1)
  0x00853383, -- 1443 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 1444 srai x28, x7, 63
  0x1c75b023, -- 1445 sd   x7, 448(a1)
  0x1dc5b423, -- 1446 sd   x28, 456(a1)
  0x1e853383, -- 1447 ld   x7, 488(x10)   -- row 29
  0x43f3de13, -- 1448 srai x28, x7, 63
  0x1c75b823, -- 1449 sd   x7, 464(a1)
  0x1dc5bc23, -- 1450 sd   x28, 472(a1)
  0x3c853383, -- 1451 ld   x7, 968(x10)   -- row 30
  0x43f3de13, -- 1452 srai x28, x7, 63
  0x1e75b023, -- 1453 sd   x7, 480(a1)
  0x1fc5b423, -- 1454 sd   x28, 488(a1)
  0x5a853383, -- 1455 ld   x7, 1448(x10)   -- row 31
  0x43f3de13, -- 1456 srai x28, x7, 63
  0x1e75b823, -- 1457 sd   x7, 496(a1)
  0x1fc5bc23, -- 1458 sd   x28, 504(a1)
  0x00650533, -- 1459 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1460 ld   x7, -1912(x10)   -- row 32
  0x43f3de13, -- 1461 srai x28, x7, 63
  0x2075b023, -- 1462 sd   x7, 512(a1)
  0x21c5b423, -- 1463 sd   x28, 520(a1)
  0xa6853383, -- 1464 ld   x7, -1432(x10)   -- row 33
  0x43f3de13, -- 1465 srai x28, x7, 63
  0x2075b823, -- 1466 sd   x7, 528(a1)
  0x21c5bc23, -- 1467 sd   x28, 536(a1)
  0xc4853383, -- 1468 ld   x7, -952(x10)   -- row 34
  0x43f3de13, -- 1469 srai x28, x7, 63
  0x2275b023, -- 1470 sd   x7, 544(a1)
  0x23c5b423, -- 1471 sd   x28, 552(a1)
  0xe2853383, -- 1472 ld   x7, -472(x10)   -- row 35
  0x43f3de13, -- 1473 srai x28, x7, 63
  0x2275b823, -- 1474 sd   x7, 560(a1)
  0x23c5bc23, -- 1475 sd   x28, 568(a1)
  0x00853383, -- 1476 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1477 srai x28, x7, 63
  0x2475b023, -- 1478 sd   x7, 576(a1)
  0x25c5b423, -- 1479 sd   x28, 584(a1)
  0x1e853383, -- 1480 ld   x7, 488(x10)   -- row 37
  0x43f3de13, -- 1481 srai x28, x7, 63
  0x2475b823, -- 1482 sd   x7, 592(a1)
  0x25c5bc23, -- 1483 sd   x28, 600(a1)
  0x3c853383, -- 1484 ld   x7, 968(x10)   -- row 38
  0x43f3de13, -- 1485 srai x28, x7, 63
  0x2675b023, -- 1486 sd   x7, 608(a1)
  0x27c5b423, -- 1487 sd   x28, 616(a1)
  0x5a853383, -- 1488 ld   x7, 1448(x10)   -- row 39
  0x43f3de13, -- 1489 srai x28, x7, 63
  0x2675b823, -- 1490 sd   x7, 624(a1)
  0x27c5bc23, -- 1491 sd   x28, 632(a1)
  0x00650533, -- 1492 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1493 ld   x7, -1912(x10)   -- row 40
  0x43f3de13, -- 1494 srai x28, x7, 63
  0x2875b023, -- 1495 sd   x7, 640(a1)
  0x29c5b423, -- 1496 sd   x28, 648(a1)
  0xa6853383, -- 1497 ld   x7, -1432(x10)   -- row 41
  0x43f3de13, -- 1498 srai x28, x7, 63
  0x2875b823, -- 1499 sd   x7, 656(a1)
  0x29c5bc23, -- 1500 sd   x28, 664(a1)
  0xc4853383, -- 1501 ld   x7, -952(x10)   -- row 42
  0x43f3de13, -- 1502 srai x28, x7, 63
  0x2a75b023, -- 1503 sd   x7, 672(a1)
  0x2bc5b423, -- 1504 sd   x28, 680(a1)
  0xe2853383, -- 1505 ld   x7, -472(x10)   -- row 43
  0x43f3de13, -- 1506 srai x28, x7, 63
  0x2a75b823, -- 1507 sd   x7, 688(a1)
  0x2bc5bc23, -- 1508 sd   x28, 696(a1)
  0x00853383, -- 1509 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 1510 srai x28, x7, 63
  0x2c75b023, -- 1511 sd   x7, 704(a1)
  0x2dc5b423, -- 1512 sd   x28, 712(a1)
  0x1e853383, -- 1513 ld   x7, 488(x10)   -- row 45
  0x43f3de13, -- 1514 srai x28, x7, 63
  0x2c75b823, -- 1515 sd   x7, 720(a1)
  0x2dc5bc23, -- 1516 sd   x28, 728(a1)
  0x3c853383, -- 1517 ld   x7, 968(x10)   -- row 46
  0x43f3de13, -- 1518 srai x28, x7, 63
  0x2e75b023, -- 1519 sd   x7, 736(a1)
  0x2fc5b423, -- 1520 sd   x28, 744(a1)
  0x5a853383, -- 1521 ld   x7, 1448(x10)   -- row 47
  0x43f3de13, -- 1522 srai x28, x7, 63
  0x2e75b823, -- 1523 sd   x7, 752(a1)
  0x2fc5bc23, -- 1524 sd   x28, 760(a1)
  0x00650533, -- 1525 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1526 ld   x7, -1912(x10)   -- row 48
  0x43f3de13, -- 1527 srai x28, x7, 63
  0x3075b023, -- 1528 sd   x7, 768(a1)
  0x31c5b423, -- 1529 sd   x28, 776(a1)
  0xa6853383, -- 1530 ld   x7, -1432(x10)   -- row 49
  0x43f3de13, -- 1531 srai x28, x7, 63
  0x3075b823, -- 1532 sd   x7, 784(a1)
  0x31c5bc23, -- 1533 sd   x28, 792(a1)
  0xc4853383, -- 1534 ld   x7, -952(x10)   -- row 50
  0x43f3de13, -- 1535 srai x28, x7, 63
  0x3275b023, -- 1536 sd   x7, 800(a1)
  0x33c5b423, -- 1537 sd   x28, 808(a1)
  0xe2853383, -- 1538 ld   x7, -472(x10)   -- row 51
  0x43f3de13, -- 1539 srai x28, x7, 63
  0x3275b823, -- 1540 sd   x7, 816(a1)
  0x33c5bc23, -- 1541 sd   x28, 824(a1)
  0x00853383, -- 1542 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 1543 srai x28, x7, 63
  0x3475b023, -- 1544 sd   x7, 832(a1)
  0x35c5b423, -- 1545 sd   x28, 840(a1)
  0x1e853383, -- 1546 ld   x7, 488(x10)   -- row 53
  0x43f3de13, -- 1547 srai x28, x7, 63
  0x3475b823, -- 1548 sd   x7, 848(a1)
  0x35c5bc23, -- 1549 sd   x28, 856(a1)
  0x3c853383, -- 1550 ld   x7, 968(x10)   -- row 54
  0x43f3de13, -- 1551 srai x28, x7, 63
  0x3675b023, -- 1552 sd   x7, 864(a1)
  0x37c5b423, -- 1553 sd   x28, 872(a1)
  0x5a853383, -- 1554 ld   x7, 1448(x10)   -- row 55
  0x43f3de13, -- 1555 srai x28, x7, 63
  0x3675b823, -- 1556 sd   x7, 880(a1)
  0x37c5bc23, -- 1557 sd   x28, 888(a1)
  0x00650533, -- 1558 add  a0, a0, x6           -- eight rows of stride 480
  0x88853383, -- 1559 ld   x7, -1912(x10)   -- row 56
  0x43f3de13, -- 1560 srai x28, x7, 63
  0x3875b023, -- 1561 sd   x7, 896(a1)
  0x39c5b423, -- 1562 sd   x28, 904(a1)
  0xa6853383, -- 1563 ld   x7, -1432(x10)   -- row 57
  0x43f3de13, -- 1564 srai x28, x7, 63
  0x3875b823, -- 1565 sd   x7, 912(a1)
  0x39c5bc23, -- 1566 sd   x28, 920(a1)
  0xc4853383, -- 1567 ld   x7, -952(x10)   -- row 58
  0x43f3de13, -- 1568 srai x28, x7, 63
  0x3a75b023, -- 1569 sd   x7, 928(a1)
  0x3bc5b423, -- 1570 sd   x28, 936(a1)
  0xe2853383, -- 1571 ld   x7, -472(x10)   -- row 59
  0x43f3de13, -- 1572 srai x28, x7, 63
  0x3a75b823, -- 1573 sd   x7, 944(a1)
  0x3bc5bc23, -- 1574 sd   x28, 952(a1)
  0x00000513, -- 1575 addi a0, x0, 0
  0x00000073, -- 1576 ecall
  0x03b00f13, -- 1577 addi x30, x0, 59
  0x3de66c63, -- 1578 bltu a2, x30, +984   -- k < 59: next test
  0x8a853383, -- 1579 ld   x7, -1880(x10)   -- row 0
  0x43f3de13, -- 1580 srai x28, x7, 63
  0x0075b023, -- 1581 sd   x7, 0(a1)
  0x01c5b423, -- 1582 sd   x28, 8(a1)
  0xa8053383, -- 1583 ld   x7, -1408(x10)   -- row 1
  0x43f3de13, -- 1584 srai x28, x7, 63
  0x0075b823, -- 1585 sd   x7, 16(a1)
  0x01c5bc23, -- 1586 sd   x28, 24(a1)
  0xc5853383, -- 1587 ld   x7, -936(x10)   -- row 2
  0x43f3de13, -- 1588 srai x28, x7, 63
  0x0275b023, -- 1589 sd   x7, 32(a1)
  0x03c5b423, -- 1590 sd   x28, 40(a1)
  0xe3053383, -- 1591 ld   x7, -464(x10)   -- row 3
  0x43f3de13, -- 1592 srai x28, x7, 63
  0x0275b823, -- 1593 sd   x7, 48(a1)
  0x03c5bc23, -- 1594 sd   x28, 56(a1)
  0x00853383, -- 1595 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 1596 srai x28, x7, 63
  0x0475b023, -- 1597 sd   x7, 64(a1)
  0x05c5b423, -- 1598 sd   x28, 72(a1)
  0x1e053383, -- 1599 ld   x7, 480(x10)   -- row 5
  0x43f3de13, -- 1600 srai x28, x7, 63
  0x0475b823, -- 1601 sd   x7, 80(a1)
  0x05c5bc23, -- 1602 sd   x28, 88(a1)
  0x3b853383, -- 1603 ld   x7, 952(x10)   -- row 6
  0x43f3de13, -- 1604 srai x28, x7, 63
  0x0675b023, -- 1605 sd   x7, 96(a1)
  0x07c5b423, -- 1606 sd   x28, 104(a1)
  0x59053383, -- 1607 ld   x7, 1424(x10)   -- row 7
  0x43f3de13, -- 1608 srai x28, x7, 63
  0x0675b823, -- 1609 sd   x7, 112(a1)
  0x07c5bc23, -- 1610 sd   x28, 120(a1)
  0x00650533, -- 1611 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1612 ld   x7, -1880(x10)   -- row 8
  0x43f3de13, -- 1613 srai x28, x7, 63
  0x0875b023, -- 1614 sd   x7, 128(a1)
  0x09c5b423, -- 1615 sd   x28, 136(a1)
  0xa8053383, -- 1616 ld   x7, -1408(x10)   -- row 9
  0x43f3de13, -- 1617 srai x28, x7, 63
  0x0875b823, -- 1618 sd   x7, 144(a1)
  0x09c5bc23, -- 1619 sd   x28, 152(a1)
  0xc5853383, -- 1620 ld   x7, -936(x10)   -- row 10
  0x43f3de13, -- 1621 srai x28, x7, 63
  0x0a75b023, -- 1622 sd   x7, 160(a1)
  0x0bc5b423, -- 1623 sd   x28, 168(a1)
  0xe3053383, -- 1624 ld   x7, -464(x10)   -- row 11
  0x43f3de13, -- 1625 srai x28, x7, 63
  0x0a75b823, -- 1626 sd   x7, 176(a1)
  0x0bc5bc23, -- 1627 sd   x28, 184(a1)
  0x00853383, -- 1628 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1629 srai x28, x7, 63
  0x0c75b023, -- 1630 sd   x7, 192(a1)
  0x0dc5b423, -- 1631 sd   x28, 200(a1)
  0x1e053383, -- 1632 ld   x7, 480(x10)   -- row 13
  0x43f3de13, -- 1633 srai x28, x7, 63
  0x0c75b823, -- 1634 sd   x7, 208(a1)
  0x0dc5bc23, -- 1635 sd   x28, 216(a1)
  0x3b853383, -- 1636 ld   x7, 952(x10)   -- row 14
  0x43f3de13, -- 1637 srai x28, x7, 63
  0x0e75b023, -- 1638 sd   x7, 224(a1)
  0x0fc5b423, -- 1639 sd   x28, 232(a1)
  0x59053383, -- 1640 ld   x7, 1424(x10)   -- row 15
  0x43f3de13, -- 1641 srai x28, x7, 63
  0x0e75b823, -- 1642 sd   x7, 240(a1)
  0x0fc5bc23, -- 1643 sd   x28, 248(a1)
  0x00650533, -- 1644 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1645 ld   x7, -1880(x10)   -- row 16
  0x43f3de13, -- 1646 srai x28, x7, 63
  0x1075b023, -- 1647 sd   x7, 256(a1)
  0x11c5b423, -- 1648 sd   x28, 264(a1)
  0xa8053383, -- 1649 ld   x7, -1408(x10)   -- row 17
  0x43f3de13, -- 1650 srai x28, x7, 63
  0x1075b823, -- 1651 sd   x7, 272(a1)
  0x11c5bc23, -- 1652 sd   x28, 280(a1)
  0xc5853383, -- 1653 ld   x7, -936(x10)   -- row 18
  0x43f3de13, -- 1654 srai x28, x7, 63
  0x1275b023, -- 1655 sd   x7, 288(a1)
  0x13c5b423, -- 1656 sd   x28, 296(a1)
  0xe3053383, -- 1657 ld   x7, -464(x10)   -- row 19
  0x43f3de13, -- 1658 srai x28, x7, 63
  0x1275b823, -- 1659 sd   x7, 304(a1)
  0x13c5bc23, -- 1660 sd   x28, 312(a1)
  0x00853383, -- 1661 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 1662 srai x28, x7, 63
  0x1475b023, -- 1663 sd   x7, 320(a1)
  0x15c5b423, -- 1664 sd   x28, 328(a1)
  0x1e053383, -- 1665 ld   x7, 480(x10)   -- row 21
  0x43f3de13, -- 1666 srai x28, x7, 63
  0x1475b823, -- 1667 sd   x7, 336(a1)
  0x15c5bc23, -- 1668 sd   x28, 344(a1)
  0x3b853383, -- 1669 ld   x7, 952(x10)   -- row 22
  0x43f3de13, -- 1670 srai x28, x7, 63
  0x1675b023, -- 1671 sd   x7, 352(a1)
  0x17c5b423, -- 1672 sd   x28, 360(a1)
  0x59053383, -- 1673 ld   x7, 1424(x10)   -- row 23
  0x43f3de13, -- 1674 srai x28, x7, 63
  0x1675b823, -- 1675 sd   x7, 368(a1)
  0x17c5bc23, -- 1676 sd   x28, 376(a1)
  0x00650533, -- 1677 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1678 ld   x7, -1880(x10)   -- row 24
  0x43f3de13, -- 1679 srai x28, x7, 63
  0x1875b023, -- 1680 sd   x7, 384(a1)
  0x19c5b423, -- 1681 sd   x28, 392(a1)
  0xa8053383, -- 1682 ld   x7, -1408(x10)   -- row 25
  0x43f3de13, -- 1683 srai x28, x7, 63
  0x1875b823, -- 1684 sd   x7, 400(a1)
  0x19c5bc23, -- 1685 sd   x28, 408(a1)
  0xc5853383, -- 1686 ld   x7, -936(x10)   -- row 26
  0x43f3de13, -- 1687 srai x28, x7, 63
  0x1a75b023, -- 1688 sd   x7, 416(a1)
  0x1bc5b423, -- 1689 sd   x28, 424(a1)
  0xe3053383, -- 1690 ld   x7, -464(x10)   -- row 27
  0x43f3de13, -- 1691 srai x28, x7, 63
  0x1a75b823, -- 1692 sd   x7, 432(a1)
  0x1bc5bc23, -- 1693 sd   x28, 440(a1)
  0x00853383, -- 1694 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 1695 srai x28, x7, 63
  0x1c75b023, -- 1696 sd   x7, 448(a1)
  0x1dc5b423, -- 1697 sd   x28, 456(a1)
  0x1e053383, -- 1698 ld   x7, 480(x10)   -- row 29
  0x43f3de13, -- 1699 srai x28, x7, 63
  0x1c75b823, -- 1700 sd   x7, 464(a1)
  0x1dc5bc23, -- 1701 sd   x28, 472(a1)
  0x3b853383, -- 1702 ld   x7, 952(x10)   -- row 30
  0x43f3de13, -- 1703 srai x28, x7, 63
  0x1e75b023, -- 1704 sd   x7, 480(a1)
  0x1fc5b423, -- 1705 sd   x28, 488(a1)
  0x59053383, -- 1706 ld   x7, 1424(x10)   -- row 31
  0x43f3de13, -- 1707 srai x28, x7, 63
  0x1e75b823, -- 1708 sd   x7, 496(a1)
  0x1fc5bc23, -- 1709 sd   x28, 504(a1)
  0x00650533, -- 1710 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1711 ld   x7, -1880(x10)   -- row 32
  0x43f3de13, -- 1712 srai x28, x7, 63
  0x2075b023, -- 1713 sd   x7, 512(a1)
  0x21c5b423, -- 1714 sd   x28, 520(a1)
  0xa8053383, -- 1715 ld   x7, -1408(x10)   -- row 33
  0x43f3de13, -- 1716 srai x28, x7, 63
  0x2075b823, -- 1717 sd   x7, 528(a1)
  0x21c5bc23, -- 1718 sd   x28, 536(a1)
  0xc5853383, -- 1719 ld   x7, -936(x10)   -- row 34
  0x43f3de13, -- 1720 srai x28, x7, 63
  0x2275b023, -- 1721 sd   x7, 544(a1)
  0x23c5b423, -- 1722 sd   x28, 552(a1)
  0xe3053383, -- 1723 ld   x7, -464(x10)   -- row 35
  0x43f3de13, -- 1724 srai x28, x7, 63
  0x2275b823, -- 1725 sd   x7, 560(a1)
  0x23c5bc23, -- 1726 sd   x28, 568(a1)
  0x00853383, -- 1727 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1728 srai x28, x7, 63
  0x2475b023, -- 1729 sd   x7, 576(a1)
  0x25c5b423, -- 1730 sd   x28, 584(a1)
  0x1e053383, -- 1731 ld   x7, 480(x10)   -- row 37
  0x43f3de13, -- 1732 srai x28, x7, 63
  0x2475b823, -- 1733 sd   x7, 592(a1)
  0x25c5bc23, -- 1734 sd   x28, 600(a1)
  0x3b853383, -- 1735 ld   x7, 952(x10)   -- row 38
  0x43f3de13, -- 1736 srai x28, x7, 63
  0x2675b023, -- 1737 sd   x7, 608(a1)
  0x27c5b423, -- 1738 sd   x28, 616(a1)
  0x59053383, -- 1739 ld   x7, 1424(x10)   -- row 39
  0x43f3de13, -- 1740 srai x28, x7, 63
  0x2675b823, -- 1741 sd   x7, 624(a1)
  0x27c5bc23, -- 1742 sd   x28, 632(a1)
  0x00650533, -- 1743 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1744 ld   x7, -1880(x10)   -- row 40
  0x43f3de13, -- 1745 srai x28, x7, 63
  0x2875b023, -- 1746 sd   x7, 640(a1)
  0x29c5b423, -- 1747 sd   x28, 648(a1)
  0xa8053383, -- 1748 ld   x7, -1408(x10)   -- row 41
  0x43f3de13, -- 1749 srai x28, x7, 63
  0x2875b823, -- 1750 sd   x7, 656(a1)
  0x29c5bc23, -- 1751 sd   x28, 664(a1)
  0xc5853383, -- 1752 ld   x7, -936(x10)   -- row 42
  0x43f3de13, -- 1753 srai x28, x7, 63
  0x2a75b023, -- 1754 sd   x7, 672(a1)
  0x2bc5b423, -- 1755 sd   x28, 680(a1)
  0xe3053383, -- 1756 ld   x7, -464(x10)   -- row 43
  0x43f3de13, -- 1757 srai x28, x7, 63
  0x2a75b823, -- 1758 sd   x7, 688(a1)
  0x2bc5bc23, -- 1759 sd   x28, 696(a1)
  0x00853383, -- 1760 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 1761 srai x28, x7, 63
  0x2c75b023, -- 1762 sd   x7, 704(a1)
  0x2dc5b423, -- 1763 sd   x28, 712(a1)
  0x1e053383, -- 1764 ld   x7, 480(x10)   -- row 45
  0x43f3de13, -- 1765 srai x28, x7, 63
  0x2c75b823, -- 1766 sd   x7, 720(a1)
  0x2dc5bc23, -- 1767 sd   x28, 728(a1)
  0x3b853383, -- 1768 ld   x7, 952(x10)   -- row 46
  0x43f3de13, -- 1769 srai x28, x7, 63
  0x2e75b023, -- 1770 sd   x7, 736(a1)
  0x2fc5b423, -- 1771 sd   x28, 744(a1)
  0x59053383, -- 1772 ld   x7, 1424(x10)   -- row 47
  0x43f3de13, -- 1773 srai x28, x7, 63
  0x2e75b823, -- 1774 sd   x7, 752(a1)
  0x2fc5bc23, -- 1775 sd   x28, 760(a1)
  0x00650533, -- 1776 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1777 ld   x7, -1880(x10)   -- row 48
  0x43f3de13, -- 1778 srai x28, x7, 63
  0x3075b023, -- 1779 sd   x7, 768(a1)
  0x31c5b423, -- 1780 sd   x28, 776(a1)
  0xa8053383, -- 1781 ld   x7, -1408(x10)   -- row 49
  0x43f3de13, -- 1782 srai x28, x7, 63
  0x3075b823, -- 1783 sd   x7, 784(a1)
  0x31c5bc23, -- 1784 sd   x28, 792(a1)
  0xc5853383, -- 1785 ld   x7, -936(x10)   -- row 50
  0x43f3de13, -- 1786 srai x28, x7, 63
  0x3275b023, -- 1787 sd   x7, 800(a1)
  0x33c5b423, -- 1788 sd   x28, 808(a1)
  0xe3053383, -- 1789 ld   x7, -464(x10)   -- row 51
  0x43f3de13, -- 1790 srai x28, x7, 63
  0x3275b823, -- 1791 sd   x7, 816(a1)
  0x33c5bc23, -- 1792 sd   x28, 824(a1)
  0x00853383, -- 1793 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 1794 srai x28, x7, 63
  0x3475b023, -- 1795 sd   x7, 832(a1)
  0x35c5b423, -- 1796 sd   x28, 840(a1)
  0x1e053383, -- 1797 ld   x7, 480(x10)   -- row 53
  0x43f3de13, -- 1798 srai x28, x7, 63
  0x3475b823, -- 1799 sd   x7, 848(a1)
  0x35c5bc23, -- 1800 sd   x28, 856(a1)
  0x3b853383, -- 1801 ld   x7, 952(x10)   -- row 54
  0x43f3de13, -- 1802 srai x28, x7, 63
  0x3675b023, -- 1803 sd   x7, 864(a1)
  0x37c5b423, -- 1804 sd   x28, 872(a1)
  0x59053383, -- 1805 ld   x7, 1424(x10)   -- row 55
  0x43f3de13, -- 1806 srai x28, x7, 63
  0x3675b823, -- 1807 sd   x7, 880(a1)
  0x37c5bc23, -- 1808 sd   x28, 888(a1)
  0x00650533, -- 1809 add  a0, a0, x6           -- eight rows of stride 472
  0x8a853383, -- 1810 ld   x7, -1880(x10)   -- row 56
  0x43f3de13, -- 1811 srai x28, x7, 63
  0x3875b023, -- 1812 sd   x7, 896(a1)
  0x39c5b423, -- 1813 sd   x28, 904(a1)
  0xa8053383, -- 1814 ld   x7, -1408(x10)   -- row 57
  0x43f3de13, -- 1815 srai x28, x7, 63
  0x3875b823, -- 1816 sd   x7, 912(a1)
  0x39c5bc23, -- 1817 sd   x28, 920(a1)
  0xc5853383, -- 1818 ld   x7, -936(x10)   -- row 58
  0x43f3de13, -- 1819 srai x28, x7, 63
  0x3a75b023, -- 1820 sd   x7, 928(a1)
  0x3bc5b423, -- 1821 sd   x28, 936(a1)
  0x00000513, -- 1822 addi a0, x0, 0
  0x00000073, -- 1823 ecall
  0x03a00f13, -- 1824 addi x30, x0, 58
  0x3de66463, -- 1825 bltu a2, x30, +968   -- k < 58: next test
  0x8c853383, -- 1826 ld   x7, -1848(x10)   -- row 0
  0x43f3de13, -- 1827 srai x28, x7, 63
  0x0075b023, -- 1828 sd   x7, 0(a1)
  0x01c5b423, -- 1829 sd   x28, 8(a1)
  0xa9853383, -- 1830 ld   x7, -1384(x10)   -- row 1
  0x43f3de13, -- 1831 srai x28, x7, 63
  0x0075b823, -- 1832 sd   x7, 16(a1)
  0x01c5bc23, -- 1833 sd   x28, 24(a1)
  0xc6853383, -- 1834 ld   x7, -920(x10)   -- row 2
  0x43f3de13, -- 1835 srai x28, x7, 63
  0x0275b023, -- 1836 sd   x7, 32(a1)
  0x03c5b423, -- 1837 sd   x28, 40(a1)
  0xe3853383, -- 1838 ld   x7, -456(x10)   -- row 3
  0x43f3de13, -- 1839 srai x28, x7, 63
  0x0275b823, -- 1840 sd   x7, 48(a1)
  0x03c5bc23, -- 1841 sd   x28, 56(a1)
  0x00853383, -- 1842 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 1843 srai x28, x7, 63
  0x0475b023, -- 1844 sd   x7, 64(a1)
  0x05c5b423, -- 1845 sd   x28, 72(a1)
  0x1d853383, -- 1846 ld   x7, 472(x10)   -- row 5
  0x43f3de13, -- 1847 srai x28, x7, 63
  0x0475b823, -- 1848 sd   x7, 80(a1)
  0x05c5bc23, -- 1849 sd   x28, 88(a1)
  0x3a853383, -- 1850 ld   x7, 936(x10)   -- row 6
  0x43f3de13, -- 1851 srai x28, x7, 63
  0x0675b023, -- 1852 sd   x7, 96(a1)
  0x07c5b423, -- 1853 sd   x28, 104(a1)
  0x57853383, -- 1854 ld   x7, 1400(x10)   -- row 7
  0x43f3de13, -- 1855 srai x28, x7, 63
  0x0675b823, -- 1856 sd   x7, 112(a1)
  0x07c5bc23, -- 1857 sd   x28, 120(a1)
  0x00650533, -- 1858 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 1859 ld   x7, -1848(x10)   -- row 8
  0x43f3de13, -- 1860 srai x28, x7, 63
  0x0875b023, -- 1861 sd   x7, 128(a1)
  0x09c5b423, -- 1862 sd   x28, 136(a1)
  0xa9853383, -- 1863 ld   x7, -1384(x10)   -- row 9
  0x43f3de13, -- 1864 srai x28, x7, 63
  0x0875b823, -- 1865 sd   x7, 144(a1)
  0x09c5bc23, -- 1866 sd   x28, 152(a1)
  0xc6853383, -- 1867 ld   x7, -920(x10)   -- row 10
  0x43f3de13, -- 1868 srai x28, x7, 63
  0x0a75b023, -- 1869 sd   x7, 160(a1)
  0x0bc5b423, -- 1870 sd   x28, 168(a1)
  0xe3853383, -- 1871 ld   x7, -456(x10)   -- row 11
  0x43f3de13, -- 1872 srai x28, x7, 63
  0x0a75b823, -- 1873 sd   x7, 176(a1)
  0x0bc5bc23, -- 1874 sd   x28, 184(a1)
  0x00853383, -- 1875 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 1876 srai x28, x7, 63
  0x0c75b023, -- 1877 sd   x7, 192(a1)
  0x0dc5b423, -- 1878 sd   x28, 200(a1)
  0x1d853383, -- 1879 ld   x7, 472(x10)   -- row 13
  0x43f3de13, -- 1880 srai x28, x7, 63
  0x0c75b823, -- 1881 sd   x7, 208(a1)
  0x0dc5bc23, -- 1882 sd   x28, 216(a1)
  0x3a853383, -- 1883 ld   x7, 936(x10)   -- row 14
  0x43f3de13, -- 1884 srai x28, x7, 63
  0x0e75b023, -- 1885 sd   x7, 224(a1)
  0x0fc5b423, -- 1886 sd   x28, 232(a1)
  0x57853383, -- 1887 ld   x7, 1400(x10)   -- row 15
  0x43f3de13, -- 1888 srai x28, x7, 63
  0x0e75b823, -- 1889 sd   x7, 240(a1)
  0x0fc5bc23, -- 1890 sd   x28, 248(a1)
  0x00650533, -- 1891 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 1892 ld   x7, -1848(x10)   -- row 16
  0x43f3de13, -- 1893 srai x28, x7, 63
  0x1075b023, -- 1894 sd   x7, 256(a1)
  0x11c5b423, -- 1895 sd   x28, 264(a1)
  0xa9853383, -- 1896 ld   x7, -1384(x10)   -- row 17
  0x43f3de13, -- 1897 srai x28, x7, 63
  0x1075b823, -- 1898 sd   x7, 272(a1)
  0x11c5bc23, -- 1899 sd   x28, 280(a1)
  0xc6853383, -- 1900 ld   x7, -920(x10)   -- row 18
  0x43f3de13, -- 1901 srai x28, x7, 63
  0x1275b023, -- 1902 sd   x7, 288(a1)
  0x13c5b423, -- 1903 sd   x28, 296(a1)
  0xe3853383, -- 1904 ld   x7, -456(x10)   -- row 19
  0x43f3de13, -- 1905 srai x28, x7, 63
  0x1275b823, -- 1906 sd   x7, 304(a1)
  0x13c5bc23, -- 1907 sd   x28, 312(a1)
  0x00853383, -- 1908 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 1909 srai x28, x7, 63
  0x1475b023, -- 1910 sd   x7, 320(a1)
  0x15c5b423, -- 1911 sd   x28, 328(a1)
  0x1d853383, -- 1912 ld   x7, 472(x10)   -- row 21
  0x43f3de13, -- 1913 srai x28, x7, 63
  0x1475b823, -- 1914 sd   x7, 336(a1)
  0x15c5bc23, -- 1915 sd   x28, 344(a1)
  0x3a853383, -- 1916 ld   x7, 936(x10)   -- row 22
  0x43f3de13, -- 1917 srai x28, x7, 63
  0x1675b023, -- 1918 sd   x7, 352(a1)
  0x17c5b423, -- 1919 sd   x28, 360(a1)
  0x57853383, -- 1920 ld   x7, 1400(x10)   -- row 23
  0x43f3de13, -- 1921 srai x28, x7, 63
  0x1675b823, -- 1922 sd   x7, 368(a1)
  0x17c5bc23, -- 1923 sd   x28, 376(a1)
  0x00650533, -- 1924 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 1925 ld   x7, -1848(x10)   -- row 24
  0x43f3de13, -- 1926 srai x28, x7, 63
  0x1875b023, -- 1927 sd   x7, 384(a1)
  0x19c5b423, -- 1928 sd   x28, 392(a1)
  0xa9853383, -- 1929 ld   x7, -1384(x10)   -- row 25
  0x43f3de13, -- 1930 srai x28, x7, 63
  0x1875b823, -- 1931 sd   x7, 400(a1)
  0x19c5bc23, -- 1932 sd   x28, 408(a1)
  0xc6853383, -- 1933 ld   x7, -920(x10)   -- row 26
  0x43f3de13, -- 1934 srai x28, x7, 63
  0x1a75b023, -- 1935 sd   x7, 416(a1)
  0x1bc5b423, -- 1936 sd   x28, 424(a1)
  0xe3853383, -- 1937 ld   x7, -456(x10)   -- row 27
  0x43f3de13, -- 1938 srai x28, x7, 63
  0x1a75b823, -- 1939 sd   x7, 432(a1)
  0x1bc5bc23, -- 1940 sd   x28, 440(a1)
  0x00853383, -- 1941 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 1942 srai x28, x7, 63
  0x1c75b023, -- 1943 sd   x7, 448(a1)
  0x1dc5b423, -- 1944 sd   x28, 456(a1)
  0x1d853383, -- 1945 ld   x7, 472(x10)   -- row 29
  0x43f3de13, -- 1946 srai x28, x7, 63
  0x1c75b823, -- 1947 sd   x7, 464(a1)
  0x1dc5bc23, -- 1948 sd   x28, 472(a1)
  0x3a853383, -- 1949 ld   x7, 936(x10)   -- row 30
  0x43f3de13, -- 1950 srai x28, x7, 63
  0x1e75b023, -- 1951 sd   x7, 480(a1)
  0x1fc5b423, -- 1952 sd   x28, 488(a1)
  0x57853383, -- 1953 ld   x7, 1400(x10)   -- row 31
  0x43f3de13, -- 1954 srai x28, x7, 63
  0x1e75b823, -- 1955 sd   x7, 496(a1)
  0x1fc5bc23, -- 1956 sd   x28, 504(a1)
  0x00650533, -- 1957 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 1958 ld   x7, -1848(x10)   -- row 32
  0x43f3de13, -- 1959 srai x28, x7, 63
  0x2075b023, -- 1960 sd   x7, 512(a1)
  0x21c5b423, -- 1961 sd   x28, 520(a1)
  0xa9853383, -- 1962 ld   x7, -1384(x10)   -- row 33
  0x43f3de13, -- 1963 srai x28, x7, 63
  0x2075b823, -- 1964 sd   x7, 528(a1)
  0x21c5bc23, -- 1965 sd   x28, 536(a1)
  0xc6853383, -- 1966 ld   x7, -920(x10)   -- row 34
  0x43f3de13, -- 1967 srai x28, x7, 63
  0x2275b023, -- 1968 sd   x7, 544(a1)
  0x23c5b423, -- 1969 sd   x28, 552(a1)
  0xe3853383, -- 1970 ld   x7, -456(x10)   -- row 35
  0x43f3de13, -- 1971 srai x28, x7, 63
  0x2275b823, -- 1972 sd   x7, 560(a1)
  0x23c5bc23, -- 1973 sd   x28, 568(a1)
  0x00853383, -- 1974 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 1975 srai x28, x7, 63
  0x2475b023, -- 1976 sd   x7, 576(a1)
  0x25c5b423, -- 1977 sd   x28, 584(a1)
  0x1d853383, -- 1978 ld   x7, 472(x10)   -- row 37
  0x43f3de13, -- 1979 srai x28, x7, 63
  0x2475b823, -- 1980 sd   x7, 592(a1)
  0x25c5bc23, -- 1981 sd   x28, 600(a1)
  0x3a853383, -- 1982 ld   x7, 936(x10)   -- row 38
  0x43f3de13, -- 1983 srai x28, x7, 63
  0x2675b023, -- 1984 sd   x7, 608(a1)
  0x27c5b423, -- 1985 sd   x28, 616(a1)
  0x57853383, -- 1986 ld   x7, 1400(x10)   -- row 39
  0x43f3de13, -- 1987 srai x28, x7, 63
  0x2675b823, -- 1988 sd   x7, 624(a1)
  0x27c5bc23, -- 1989 sd   x28, 632(a1)
  0x00650533, -- 1990 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 1991 ld   x7, -1848(x10)   -- row 40
  0x43f3de13, -- 1992 srai x28, x7, 63
  0x2875b023, -- 1993 sd   x7, 640(a1)
  0x29c5b423, -- 1994 sd   x28, 648(a1)
  0xa9853383, -- 1995 ld   x7, -1384(x10)   -- row 41
  0x43f3de13, -- 1996 srai x28, x7, 63
  0x2875b823, -- 1997 sd   x7, 656(a1)
  0x29c5bc23, -- 1998 sd   x28, 664(a1)
  0xc6853383, -- 1999 ld   x7, -920(x10)   -- row 42
  0x43f3de13, -- 2000 srai x28, x7, 63
  0x2a75b023, -- 2001 sd   x7, 672(a1)
  0x2bc5b423, -- 2002 sd   x28, 680(a1)
  0xe3853383, -- 2003 ld   x7, -456(x10)   -- row 43
  0x43f3de13, -- 2004 srai x28, x7, 63
  0x2a75b823, -- 2005 sd   x7, 688(a1)
  0x2bc5bc23, -- 2006 sd   x28, 696(a1)
  0x00853383, -- 2007 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 2008 srai x28, x7, 63
  0x2c75b023, -- 2009 sd   x7, 704(a1)
  0x2dc5b423, -- 2010 sd   x28, 712(a1)
  0x1d853383, -- 2011 ld   x7, 472(x10)   -- row 45
  0x43f3de13, -- 2012 srai x28, x7, 63
  0x2c75b823, -- 2013 sd   x7, 720(a1)
  0x2dc5bc23, -- 2014 sd   x28, 728(a1)
  0x3a853383, -- 2015 ld   x7, 936(x10)   -- row 46
  0x43f3de13, -- 2016 srai x28, x7, 63
  0x2e75b023, -- 2017 sd   x7, 736(a1)
  0x2fc5b423, -- 2018 sd   x28, 744(a1)
  0x57853383, -- 2019 ld   x7, 1400(x10)   -- row 47
  0x43f3de13, -- 2020 srai x28, x7, 63
  0x2e75b823, -- 2021 sd   x7, 752(a1)
  0x2fc5bc23, -- 2022 sd   x28, 760(a1)
  0x00650533, -- 2023 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 2024 ld   x7, -1848(x10)   -- row 48
  0x43f3de13, -- 2025 srai x28, x7, 63
  0x3075b023, -- 2026 sd   x7, 768(a1)
  0x31c5b423, -- 2027 sd   x28, 776(a1)
  0xa9853383, -- 2028 ld   x7, -1384(x10)   -- row 49
  0x43f3de13, -- 2029 srai x28, x7, 63
  0x3075b823, -- 2030 sd   x7, 784(a1)
  0x31c5bc23, -- 2031 sd   x28, 792(a1)
  0xc6853383, -- 2032 ld   x7, -920(x10)   -- row 50
  0x43f3de13, -- 2033 srai x28, x7, 63
  0x3275b023, -- 2034 sd   x7, 800(a1)
  0x33c5b423, -- 2035 sd   x28, 808(a1)
  0xe3853383, -- 2036 ld   x7, -456(x10)   -- row 51
  0x43f3de13, -- 2037 srai x28, x7, 63
  0x3275b823, -- 2038 sd   x7, 816(a1)
  0x33c5bc23, -- 2039 sd   x28, 824(a1)
  0x00853383, -- 2040 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 2041 srai x28, x7, 63
  0x3475b023, -- 2042 sd   x7, 832(a1)
  0x35c5b423, -- 2043 sd   x28, 840(a1)
  0x1d853383, -- 2044 ld   x7, 472(x10)   -- row 53
  0x43f3de13, -- 2045 srai x28, x7, 63
  0x3475b823, -- 2046 sd   x7, 848(a1)
  0x35c5bc23, -- 2047 sd   x28, 856(a1)
  0x3a853383, -- 2048 ld   x7, 936(x10)   -- row 54
  0x43f3de13, -- 2049 srai x28, x7, 63
  0x3675b023, -- 2050 sd   x7, 864(a1)
  0x37c5b423, -- 2051 sd   x28, 872(a1)
  0x57853383, -- 2052 ld   x7, 1400(x10)   -- row 55
  0x43f3de13, -- 2053 srai x28, x7, 63
  0x3675b823, -- 2054 sd   x7, 880(a1)
  0x37c5bc23, -- 2055 sd   x28, 888(a1)
  0x00650533, -- 2056 add  a0, a0, x6           -- eight rows of stride 464
  0x8c853383, -- 2057 ld   x7, -1848(x10)   -- row 56
  0x43f3de13, -- 2058 srai x28, x7, 63
  0x3875b023, -- 2059 sd   x7, 896(a1)
  0x39c5b423, -- 2060 sd   x28, 904(a1)
  0xa9853383, -- 2061 ld   x7, -1384(x10)   -- row 57
  0x43f3de13, -- 2062 srai x28, x7, 63
  0x3875b823, -- 2063 sd   x7, 912(a1)
  0x39c5bc23, -- 2064 sd   x28, 920(a1)
  0x00000513, -- 2065 addi a0, x0, 0
  0x00000073, -- 2066 ecall
  0x03900f13, -- 2067 addi x30, x0, 57
  0x3be66c63, -- 2068 bltu a2, x30, +952   -- k < 57: next test
  0x8e853383, -- 2069 ld   x7, -1816(x10)   -- row 0
  0x43f3de13, -- 2070 srai x28, x7, 63
  0x0075b023, -- 2071 sd   x7, 0(a1)
  0x01c5b423, -- 2072 sd   x28, 8(a1)
  0xab053383, -- 2073 ld   x7, -1360(x10)   -- row 1
  0x43f3de13, -- 2074 srai x28, x7, 63
  0x0075b823, -- 2075 sd   x7, 16(a1)
  0x01c5bc23, -- 2076 sd   x28, 24(a1)
  0xc7853383, -- 2077 ld   x7, -904(x10)   -- row 2
  0x43f3de13, -- 2078 srai x28, x7, 63
  0x0275b023, -- 2079 sd   x7, 32(a1)
  0x03c5b423, -- 2080 sd   x28, 40(a1)
  0xe4053383, -- 2081 ld   x7, -448(x10)   -- row 3
  0x43f3de13, -- 2082 srai x28, x7, 63
  0x0275b823, -- 2083 sd   x7, 48(a1)
  0x03c5bc23, -- 2084 sd   x28, 56(a1)
  0x00853383, -- 2085 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 2086 srai x28, x7, 63
  0x0475b023, -- 2087 sd   x7, 64(a1)
  0x05c5b423, -- 2088 sd   x28, 72(a1)
  0x1d053383, -- 2089 ld   x7, 464(x10)   -- row 5
  0x43f3de13, -- 2090 srai x28, x7, 63
  0x0475b823, -- 2091 sd   x7, 80(a1)
  0x05c5bc23, -- 2092 sd   x28, 88(a1)
  0x39853383, -- 2093 ld   x7, 920(x10)   -- row 6
  0x43f3de13, -- 2094 srai x28, x7, 63
  0x0675b023, -- 2095 sd   x7, 96(a1)
  0x07c5b423, -- 2096 sd   x28, 104(a1)
  0x56053383, -- 2097 ld   x7, 1376(x10)   -- row 7
  0x43f3de13, -- 2098 srai x28, x7, 63
  0x0675b823, -- 2099 sd   x7, 112(a1)
  0x07c5bc23, -- 2100 sd   x28, 120(a1)
  0x00650533, -- 2101 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2102 ld   x7, -1816(x10)   -- row 8
  0x43f3de13, -- 2103 srai x28, x7, 63
  0x0875b023, -- 2104 sd   x7, 128(a1)
  0x09c5b423, -- 2105 sd   x28, 136(a1)
  0xab053383, -- 2106 ld   x7, -1360(x10)   -- row 9
  0x43f3de13, -- 2107 srai x28, x7, 63
  0x0875b823, -- 2108 sd   x7, 144(a1)
  0x09c5bc23, -- 2109 sd   x28, 152(a1)
  0xc7853383, -- 2110 ld   x7, -904(x10)   -- row 10
  0x43f3de13, -- 2111 srai x28, x7, 63
  0x0a75b023, -- 2112 sd   x7, 160(a1)
  0x0bc5b423, -- 2113 sd   x28, 168(a1)
  0xe4053383, -- 2114 ld   x7, -448(x10)   -- row 11
  0x43f3de13, -- 2115 srai x28, x7, 63
  0x0a75b823, -- 2116 sd   x7, 176(a1)
  0x0bc5bc23, -- 2117 sd   x28, 184(a1)
  0x00853383, -- 2118 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 2119 srai x28, x7, 63
  0x0c75b023, -- 2120 sd   x7, 192(a1)
  0x0dc5b423, -- 2121 sd   x28, 200(a1)
  0x1d053383, -- 2122 ld   x7, 464(x10)   -- row 13
  0x43f3de13, -- 2123 srai x28, x7, 63
  0x0c75b823, -- 2124 sd   x7, 208(a1)
  0x0dc5bc23, -- 2125 sd   x28, 216(a1)
  0x39853383, -- 2126 ld   x7, 920(x10)   -- row 14
  0x43f3de13, -- 2127 srai x28, x7, 63
  0x0e75b023, -- 2128 sd   x7, 224(a1)
  0x0fc5b423, -- 2129 sd   x28, 232(a1)
  0x56053383, -- 2130 ld   x7, 1376(x10)   -- row 15
  0x43f3de13, -- 2131 srai x28, x7, 63
  0x0e75b823, -- 2132 sd   x7, 240(a1)
  0x0fc5bc23, -- 2133 sd   x28, 248(a1)
  0x00650533, -- 2134 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2135 ld   x7, -1816(x10)   -- row 16
  0x43f3de13, -- 2136 srai x28, x7, 63
  0x1075b023, -- 2137 sd   x7, 256(a1)
  0x11c5b423, -- 2138 sd   x28, 264(a1)
  0xab053383, -- 2139 ld   x7, -1360(x10)   -- row 17
  0x43f3de13, -- 2140 srai x28, x7, 63
  0x1075b823, -- 2141 sd   x7, 272(a1)
  0x11c5bc23, -- 2142 sd   x28, 280(a1)
  0xc7853383, -- 2143 ld   x7, -904(x10)   -- row 18
  0x43f3de13, -- 2144 srai x28, x7, 63
  0x1275b023, -- 2145 sd   x7, 288(a1)
  0x13c5b423, -- 2146 sd   x28, 296(a1)
  0xe4053383, -- 2147 ld   x7, -448(x10)   -- row 19
  0x43f3de13, -- 2148 srai x28, x7, 63
  0x1275b823, -- 2149 sd   x7, 304(a1)
  0x13c5bc23, -- 2150 sd   x28, 312(a1)
  0x00853383, -- 2151 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 2152 srai x28, x7, 63
  0x1475b023, -- 2153 sd   x7, 320(a1)
  0x15c5b423, -- 2154 sd   x28, 328(a1)
  0x1d053383, -- 2155 ld   x7, 464(x10)   -- row 21
  0x43f3de13, -- 2156 srai x28, x7, 63
  0x1475b823, -- 2157 sd   x7, 336(a1)
  0x15c5bc23, -- 2158 sd   x28, 344(a1)
  0x39853383, -- 2159 ld   x7, 920(x10)   -- row 22
  0x43f3de13, -- 2160 srai x28, x7, 63
  0x1675b023, -- 2161 sd   x7, 352(a1)
  0x17c5b423, -- 2162 sd   x28, 360(a1)
  0x56053383, -- 2163 ld   x7, 1376(x10)   -- row 23
  0x43f3de13, -- 2164 srai x28, x7, 63
  0x1675b823, -- 2165 sd   x7, 368(a1)
  0x17c5bc23, -- 2166 sd   x28, 376(a1)
  0x00650533, -- 2167 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2168 ld   x7, -1816(x10)   -- row 24
  0x43f3de13, -- 2169 srai x28, x7, 63
  0x1875b023, -- 2170 sd   x7, 384(a1)
  0x19c5b423, -- 2171 sd   x28, 392(a1)
  0xab053383, -- 2172 ld   x7, -1360(x10)   -- row 25
  0x43f3de13, -- 2173 srai x28, x7, 63
  0x1875b823, -- 2174 sd   x7, 400(a1)
  0x19c5bc23, -- 2175 sd   x28, 408(a1)
  0xc7853383, -- 2176 ld   x7, -904(x10)   -- row 26
  0x43f3de13, -- 2177 srai x28, x7, 63
  0x1a75b023, -- 2178 sd   x7, 416(a1)
  0x1bc5b423, -- 2179 sd   x28, 424(a1)
  0xe4053383, -- 2180 ld   x7, -448(x10)   -- row 27
  0x43f3de13, -- 2181 srai x28, x7, 63
  0x1a75b823, -- 2182 sd   x7, 432(a1)
  0x1bc5bc23, -- 2183 sd   x28, 440(a1)
  0x00853383, -- 2184 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 2185 srai x28, x7, 63
  0x1c75b023, -- 2186 sd   x7, 448(a1)
  0x1dc5b423, -- 2187 sd   x28, 456(a1)
  0x1d053383, -- 2188 ld   x7, 464(x10)   -- row 29
  0x43f3de13, -- 2189 srai x28, x7, 63
  0x1c75b823, -- 2190 sd   x7, 464(a1)
  0x1dc5bc23, -- 2191 sd   x28, 472(a1)
  0x39853383, -- 2192 ld   x7, 920(x10)   -- row 30
  0x43f3de13, -- 2193 srai x28, x7, 63
  0x1e75b023, -- 2194 sd   x7, 480(a1)
  0x1fc5b423, -- 2195 sd   x28, 488(a1)
  0x56053383, -- 2196 ld   x7, 1376(x10)   -- row 31
  0x43f3de13, -- 2197 srai x28, x7, 63
  0x1e75b823, -- 2198 sd   x7, 496(a1)
  0x1fc5bc23, -- 2199 sd   x28, 504(a1)
  0x00650533, -- 2200 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2201 ld   x7, -1816(x10)   -- row 32
  0x43f3de13, -- 2202 srai x28, x7, 63
  0x2075b023, -- 2203 sd   x7, 512(a1)
  0x21c5b423, -- 2204 sd   x28, 520(a1)
  0xab053383, -- 2205 ld   x7, -1360(x10)   -- row 33
  0x43f3de13, -- 2206 srai x28, x7, 63
  0x2075b823, -- 2207 sd   x7, 528(a1)
  0x21c5bc23, -- 2208 sd   x28, 536(a1)
  0xc7853383, -- 2209 ld   x7, -904(x10)   -- row 34
  0x43f3de13, -- 2210 srai x28, x7, 63
  0x2275b023, -- 2211 sd   x7, 544(a1)
  0x23c5b423, -- 2212 sd   x28, 552(a1)
  0xe4053383, -- 2213 ld   x7, -448(x10)   -- row 35
  0x43f3de13, -- 2214 srai x28, x7, 63
  0x2275b823, -- 2215 sd   x7, 560(a1)
  0x23c5bc23, -- 2216 sd   x28, 568(a1)
  0x00853383, -- 2217 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 2218 srai x28, x7, 63
  0x2475b023, -- 2219 sd   x7, 576(a1)
  0x25c5b423, -- 2220 sd   x28, 584(a1)
  0x1d053383, -- 2221 ld   x7, 464(x10)   -- row 37
  0x43f3de13, -- 2222 srai x28, x7, 63
  0x2475b823, -- 2223 sd   x7, 592(a1)
  0x25c5bc23, -- 2224 sd   x28, 600(a1)
  0x39853383, -- 2225 ld   x7, 920(x10)   -- row 38
  0x43f3de13, -- 2226 srai x28, x7, 63
  0x2675b023, -- 2227 sd   x7, 608(a1)
  0x27c5b423, -- 2228 sd   x28, 616(a1)
  0x56053383, -- 2229 ld   x7, 1376(x10)   -- row 39
  0x43f3de13, -- 2230 srai x28, x7, 63
  0x2675b823, -- 2231 sd   x7, 624(a1)
  0x27c5bc23, -- 2232 sd   x28, 632(a1)
  0x00650533, -- 2233 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2234 ld   x7, -1816(x10)   -- row 40
  0x43f3de13, -- 2235 srai x28, x7, 63
  0x2875b023, -- 2236 sd   x7, 640(a1)
  0x29c5b423, -- 2237 sd   x28, 648(a1)
  0xab053383, -- 2238 ld   x7, -1360(x10)   -- row 41
  0x43f3de13, -- 2239 srai x28, x7, 63
  0x2875b823, -- 2240 sd   x7, 656(a1)
  0x29c5bc23, -- 2241 sd   x28, 664(a1)
  0xc7853383, -- 2242 ld   x7, -904(x10)   -- row 42
  0x43f3de13, -- 2243 srai x28, x7, 63
  0x2a75b023, -- 2244 sd   x7, 672(a1)
  0x2bc5b423, -- 2245 sd   x28, 680(a1)
  0xe4053383, -- 2246 ld   x7, -448(x10)   -- row 43
  0x43f3de13, -- 2247 srai x28, x7, 63
  0x2a75b823, -- 2248 sd   x7, 688(a1)
  0x2bc5bc23, -- 2249 sd   x28, 696(a1)
  0x00853383, -- 2250 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 2251 srai x28, x7, 63
  0x2c75b023, -- 2252 sd   x7, 704(a1)
  0x2dc5b423, -- 2253 sd   x28, 712(a1)
  0x1d053383, -- 2254 ld   x7, 464(x10)   -- row 45
  0x43f3de13, -- 2255 srai x28, x7, 63
  0x2c75b823, -- 2256 sd   x7, 720(a1)
  0x2dc5bc23, -- 2257 sd   x28, 728(a1)
  0x39853383, -- 2258 ld   x7, 920(x10)   -- row 46
  0x43f3de13, -- 2259 srai x28, x7, 63
  0x2e75b023, -- 2260 sd   x7, 736(a1)
  0x2fc5b423, -- 2261 sd   x28, 744(a1)
  0x56053383, -- 2262 ld   x7, 1376(x10)   -- row 47
  0x43f3de13, -- 2263 srai x28, x7, 63
  0x2e75b823, -- 2264 sd   x7, 752(a1)
  0x2fc5bc23, -- 2265 sd   x28, 760(a1)
  0x00650533, -- 2266 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2267 ld   x7, -1816(x10)   -- row 48
  0x43f3de13, -- 2268 srai x28, x7, 63
  0x3075b023, -- 2269 sd   x7, 768(a1)
  0x31c5b423, -- 2270 sd   x28, 776(a1)
  0xab053383, -- 2271 ld   x7, -1360(x10)   -- row 49
  0x43f3de13, -- 2272 srai x28, x7, 63
  0x3075b823, -- 2273 sd   x7, 784(a1)
  0x31c5bc23, -- 2274 sd   x28, 792(a1)
  0xc7853383, -- 2275 ld   x7, -904(x10)   -- row 50
  0x43f3de13, -- 2276 srai x28, x7, 63
  0x3275b023, -- 2277 sd   x7, 800(a1)
  0x33c5b423, -- 2278 sd   x28, 808(a1)
  0xe4053383, -- 2279 ld   x7, -448(x10)   -- row 51
  0x43f3de13, -- 2280 srai x28, x7, 63
  0x3275b823, -- 2281 sd   x7, 816(a1)
  0x33c5bc23, -- 2282 sd   x28, 824(a1)
  0x00853383, -- 2283 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 2284 srai x28, x7, 63
  0x3475b023, -- 2285 sd   x7, 832(a1)
  0x35c5b423, -- 2286 sd   x28, 840(a1)
  0x1d053383, -- 2287 ld   x7, 464(x10)   -- row 53
  0x43f3de13, -- 2288 srai x28, x7, 63
  0x3475b823, -- 2289 sd   x7, 848(a1)
  0x35c5bc23, -- 2290 sd   x28, 856(a1)
  0x39853383, -- 2291 ld   x7, 920(x10)   -- row 54
  0x43f3de13, -- 2292 srai x28, x7, 63
  0x3675b023, -- 2293 sd   x7, 864(a1)
  0x37c5b423, -- 2294 sd   x28, 872(a1)
  0x56053383, -- 2295 ld   x7, 1376(x10)   -- row 55
  0x43f3de13, -- 2296 srai x28, x7, 63
  0x3675b823, -- 2297 sd   x7, 880(a1)
  0x37c5bc23, -- 2298 sd   x28, 888(a1)
  0x00650533, -- 2299 add  a0, a0, x6           -- eight rows of stride 456
  0x8e853383, -- 2300 ld   x7, -1816(x10)   -- row 56
  0x43f3de13, -- 2301 srai x28, x7, 63
  0x3875b023, -- 2302 sd   x7, 896(a1)
  0x39c5b423, -- 2303 sd   x28, 904(a1)
  0x00000513, -- 2304 addi a0, x0, 0
  0x00000073, -- 2305 ecall
  0x03800f13, -- 2306 addi x30, x0, 56
  0x3be66263, -- 2307 bltu a2, x30, +932   -- k < 56: next test
  0x90853383, -- 2308 ld   x7, -1784(x10)   -- row 0
  0x43f3de13, -- 2309 srai x28, x7, 63
  0x0075b023, -- 2310 sd   x7, 0(a1)
  0x01c5b423, -- 2311 sd   x28, 8(a1)
  0xac853383, -- 2312 ld   x7, -1336(x10)   -- row 1
  0x43f3de13, -- 2313 srai x28, x7, 63
  0x0075b823, -- 2314 sd   x7, 16(a1)
  0x01c5bc23, -- 2315 sd   x28, 24(a1)
  0xc8853383, -- 2316 ld   x7, -888(x10)   -- row 2
  0x43f3de13, -- 2317 srai x28, x7, 63
  0x0275b023, -- 2318 sd   x7, 32(a1)
  0x03c5b423, -- 2319 sd   x28, 40(a1)
  0xe4853383, -- 2320 ld   x7, -440(x10)   -- row 3
  0x43f3de13, -- 2321 srai x28, x7, 63
  0x0275b823, -- 2322 sd   x7, 48(a1)
  0x03c5bc23, -- 2323 sd   x28, 56(a1)
  0x00853383, -- 2324 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 2325 srai x28, x7, 63
  0x0475b023, -- 2326 sd   x7, 64(a1)
  0x05c5b423, -- 2327 sd   x28, 72(a1)
  0x1c853383, -- 2328 ld   x7, 456(x10)   -- row 5
  0x43f3de13, -- 2329 srai x28, x7, 63
  0x0475b823, -- 2330 sd   x7, 80(a1)
  0x05c5bc23, -- 2331 sd   x28, 88(a1)
  0x38853383, -- 2332 ld   x7, 904(x10)   -- row 6
  0x43f3de13, -- 2333 srai x28, x7, 63
  0x0675b023, -- 2334 sd   x7, 96(a1)
  0x07c5b423, -- 2335 sd   x28, 104(a1)
  0x54853383, -- 2336 ld   x7, 1352(x10)   -- row 7
  0x43f3de13, -- 2337 srai x28, x7, 63
  0x0675b823, -- 2338 sd   x7, 112(a1)
  0x07c5bc23, -- 2339 sd   x28, 120(a1)
  0x00650533, -- 2340 add  a0, a0, x6           -- eight rows of stride 448
  0x90853383, -- 2341 ld   x7, -1784(x10)   -- row 8
  0x43f3de13, -- 2342 srai x28, x7, 63
  0x0875b023, -- 2343 sd   x7, 128(a1)
  0x09c5b423, -- 2344 sd   x28, 136(a1)
  0xac853383, -- 2345 ld   x7, -1336(x10)   -- row 9
  0x43f3de13, -- 2346 srai x28, x7, 63
  0x0875b823, -- 2347 sd   x7, 144(a1)
  0x09c5bc23, -- 2348 sd   x28, 152(a1)
  0xc8853383, -- 2349 ld   x7, -888(x10)   -- row 10
  0x43f3de13, -- 2350 srai x28, x7, 63
  0x0a75b023, -- 2351 sd   x7, 160(a1)
  0x0bc5b423, -- 2352 sd   x28, 168(a1)
  0xe4853383, -- 2353 ld   x7, -440(x10)   -- row 11
  0x43f3de13, -- 2354 srai x28, x7, 63
  0x0a75b823, -- 2355 sd   x7, 176(a1)
  0x0bc5bc23, -- 2356 sd   x28, 184(a1)
  0x00853383, -- 2357 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 2358 srai x28, x7, 63
  0x0c75b023, -- 2359 sd   x7, 192(a1)
  0x0dc5b423, -- 2360 sd   x28, 200(a1)
  0x1c853383, -- 2361 ld   x7, 456(x10)   -- row 13
  0x43f3de13, -- 2362 srai x28, x7, 63
  0x0c75b823, -- 2363 sd   x7, 208(a1)
  0x0dc5bc23, -- 2364 sd   x28, 216(a1)
  0x38853383, -- 2365 ld   x7, 904(x10)   -- row 14
  0x43f3de13, -- 2366 srai x28, x7, 63
  0x0e75b023, -- 2367 sd   x7, 224(a1)
  0x0fc5b423, -- 2368 sd   x28, 232(a1)
  0x54853383, -- 2369 ld   x7, 1352(x10)   -- row 15
  0x43f3de13, -- 2370 srai x28, x7, 63
  0x0e75b823, -- 2371 sd   x7, 240(a1)
  0x0fc5bc23, -- 2372 sd   x28, 248(a1)
  0x00650533, -- 2373 add  a0, a0, x6           -- eight rows of stride 448
  0x90853383, -- 2374 ld   x7, -1784(x10)   -- row 16
  0x43f3de13, -- 2375 srai x28, x7, 63
  0x1075b023, -- 2376 sd   x7, 256(a1)
  0x11c5b423, -- 2377 sd   x28, 264(a1)
  0xac853383, -- 2378 ld   x7, -1336(x10)   -- row 17
  0x43f3de13, -- 2379 srai x28, x7, 63
  0x1075b823, -- 2380 sd   x7, 272(a1)
  0x11c5bc23, -- 2381 sd   x28, 280(a1)
  0xc8853383, -- 2382 ld   x7, -888(x10)   -- row 18
  0x43f3de13, -- 2383 srai x28, x7, 63
  0x1275b023, -- 2384 sd   x7, 288(a1)
  0x13c5b423, -- 2385 sd   x28, 296(a1)
  0xe4853383, -- 2386 ld   x7, -440(x10)   -- row 19
  0x43f3de13, -- 2387 srai x28, x7, 63
  0x1275b823, -- 2388 sd   x7, 304(a1)
  0x13c5bc23, -- 2389 sd   x28, 312(a1)
  0x00853383, -- 2390 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 2391 srai x28, x7, 63
  0x1475b023, -- 2392 sd   x7, 320(a1)
  0x15c5b423, -- 2393 sd   x28, 328(a1)
  0x1c853383, -- 2394 ld   x7, 456(x10)   -- row 21
  0x43f3de13, -- 2395 srai x28, x7, 63
  0x1475b823, -- 2396 sd   x7, 336(a1)
  0x15c5bc23, -- 2397 sd   x28, 344(a1)
  0x38853383, -- 2398 ld   x7, 904(x10)   -- row 22
  0x43f3de13, -- 2399 srai x28, x7, 63
  0x1675b023, -- 2400 sd   x7, 352(a1)
  0x17c5b423, -- 2401 sd   x28, 360(a1)
  0x54853383, -- 2402 ld   x7, 1352(x10)   -- row 23
  0x43f3de13, -- 2403 srai x28, x7, 63
  0x1675b823, -- 2404 sd   x7, 368(a1)
  0x17c5bc23, -- 2405 sd   x28, 376(a1)
  0x00650533, -- 2406 add  a0, a0, x6           -- eight rows of stride 448
  0x90853383, -- 2407 ld   x7, -1784(x10)   -- row 24
  0x43f3de13, -- 2408 srai x28, x7, 63
  0x1875b023, -- 2409 sd   x7, 384(a1)
  0x19c5b423, -- 2410 sd   x28, 392(a1)
  0xac853383, -- 2411 ld   x7, -1336(x10)   -- row 25
  0x43f3de13, -- 2412 srai x28, x7, 63
  0x1875b823, -- 2413 sd   x7, 400(a1)
  0x19c5bc23, -- 2414 sd   x28, 408(a1)
  0xc8853383, -- 2415 ld   x7, -888(x10)   -- row 26
  0x43f3de13, -- 2416 srai x28, x7, 63
  0x1a75b023, -- 2417 sd   x7, 416(a1)
  0x1bc5b423, -- 2418 sd   x28, 424(a1)
  0xe4853383, -- 2419 ld   x7, -440(x10)   -- row 27
  0x43f3de13, -- 2420 srai x28, x7, 63
  0x1a75b823, -- 2421 sd   x7, 432(a1)
  0x1bc5bc23, -- 2422 sd   x28, 440(a1)
  0x00853383, -- 2423 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 2424 srai x28, x7, 63
  0x1c75b023, -- 2425 sd   x7, 448(a1)
  0x1dc5b423, -- 2426 sd   x28, 456(a1)
  0x1c853383, -- 2427 ld   x7, 456(x10)   -- row 29
  0x43f3de13, -- 2428 srai x28, x7, 63
  0x1c75b823, -- 2429 sd   x7, 464(a1)
  0x1dc5bc23, -- 2430 sd   x28, 472(a1)
  0x38853383, -- 2431 ld   x7, 904(x10)   -- row 30
  0x43f3de13, -- 2432 srai x28, x7, 63
  0x1e75b023, -- 2433 sd   x7, 480(a1)
  0x1fc5b423, -- 2434 sd   x28, 488(a1)
  0x54853383, -- 2435 ld   x7, 1352(x10)   -- row 31
  0x43f3de13, -- 2436 srai x28, x7, 63
  0x1e75b823, -- 2437 sd   x7, 496(a1)
  0x1fc5bc23, -- 2438 sd   x28, 504(a1)
  0x00650533, -- 2439 add  a0, a0, x6           -- eight rows of stride 448
  0x90853383, -- 2440 ld   x7, -1784(x10)   -- row 32
  0x43f3de13, -- 2441 srai x28, x7, 63
  0x2075b023, -- 2442 sd   x7, 512(a1)
  0x21c5b423, -- 2443 sd   x28, 520(a1)
  0xac853383, -- 2444 ld   x7, -1336(x10)   -- row 33
  0x43f3de13, -- 2445 srai x28, x7, 63
  0x2075b823, -- 2446 sd   x7, 528(a1)
  0x21c5bc23, -- 2447 sd   x28, 536(a1)
  0xc8853383, -- 2448 ld   x7, -888(x10)   -- row 34
  0x43f3de13, -- 2449 srai x28, x7, 63
  0x2275b023, -- 2450 sd   x7, 544(a1)
  0x23c5b423, -- 2451 sd   x28, 552(a1)
  0xe4853383, -- 2452 ld   x7, -440(x10)   -- row 35
  0x43f3de13, -- 2453 srai x28, x7, 63
  0x2275b823, -- 2454 sd   x7, 560(a1)
  0x23c5bc23, -- 2455 sd   x28, 568(a1)
  0x00853383, -- 2456 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 2457 srai x28, x7, 63
  0x2475b023, -- 2458 sd   x7, 576(a1)
  0x25c5b423, -- 2459 sd   x28, 584(a1)
  0x1c853383, -- 2460 ld   x7, 456(x10)   -- row 37
  0x43f3de13, -- 2461 srai x28, x7, 63
  0x2475b823, -- 2462 sd   x7, 592(a1)
  0x25c5bc23, -- 2463 sd   x28, 600(a1)
  0x38853383, -- 2464 ld   x7, 904(x10)   -- row 38
  0x43f3de13, -- 2465 srai x28, x7, 63
  0x2675b023, -- 2466 sd   x7, 608(a1)
  0x27c5b423, -- 2467 sd   x28, 616(a1)
  0x54853383, -- 2468 ld   x7, 1352(x10)   -- row 39
  0x43f3de13, -- 2469 srai x28, x7, 63
  0x2675b823, -- 2470 sd   x7, 624(a1)
  0x27c5bc23, -- 2471 sd   x28, 632(a1)
  0x00650533, -- 2472 add  a0, a0, x6           -- eight rows of stride 448
  0x90853383, -- 2473 ld   x7, -1784(x10)   -- row 40
  0x43f3de13, -- 2474 srai x28, x7, 63
  0x2875b023, -- 2475 sd   x7, 640(a1)
  0x29c5b423, -- 2476 sd   x28, 648(a1)
  0xac853383, -- 2477 ld   x7, -1336(x10)   -- row 41
  0x43f3de13, -- 2478 srai x28, x7, 63
  0x2875b823, -- 2479 sd   x7, 656(a1)
  0x29c5bc23, -- 2480 sd   x28, 664(a1)
  0xc8853383, -- 2481 ld   x7, -888(x10)   -- row 42
  0x43f3de13, -- 2482 srai x28, x7, 63
  0x2a75b023, -- 2483 sd   x7, 672(a1)
  0x2bc5b423, -- 2484 sd   x28, 680(a1)
  0xe4853383, -- 2485 ld   x7, -440(x10)   -- row 43
  0x43f3de13, -- 2486 srai x28, x7, 63
  0x2a75b823, -- 2487 sd   x7, 688(a1)
  0x2bc5bc23, -- 2488 sd   x28, 696(a1)
  0x00853383, -- 2489 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 2490 srai x28, x7, 63
  0x2c75b023, -- 2491 sd   x7, 704(a1)
  0x2dc5b423, -- 2492 sd   x28, 712(a1)
  0x1c853383, -- 2493 ld   x7, 456(x10)   -- row 45
  0x43f3de13, -- 2494 srai x28, x7, 63
  0x2c75b823, -- 2495 sd   x7, 720(a1)
  0x2dc5bc23, -- 2496 sd   x28, 728(a1)
  0x38853383, -- 2497 ld   x7, 904(x10)   -- row 46
  0x43f3de13, -- 2498 srai x28, x7, 63
  0x2e75b023, -- 2499 sd   x7, 736(a1)
  0x2fc5b423, -- 2500 sd   x28, 744(a1)
  0x54853383, -- 2501 ld   x7, 1352(x10)   -- row 47
  0x43f3de13, -- 2502 srai x28, x7, 63
  0x2e75b823, -- 2503 sd   x7, 752(a1)
  0x2fc5bc23, -- 2504 sd   x28, 760(a1)
  0x00650533, -- 2505 add  a0, a0, x6           -- eight rows of stride 448
  0x90853383, -- 2506 ld   x7, -1784(x10)   -- row 48
  0x43f3de13, -- 2507 srai x28, x7, 63
  0x3075b023, -- 2508 sd   x7, 768(a1)
  0x31c5b423, -- 2509 sd   x28, 776(a1)
  0xac853383, -- 2510 ld   x7, -1336(x10)   -- row 49
  0x43f3de13, -- 2511 srai x28, x7, 63
  0x3075b823, -- 2512 sd   x7, 784(a1)
  0x31c5bc23, -- 2513 sd   x28, 792(a1)
  0xc8853383, -- 2514 ld   x7, -888(x10)   -- row 50
  0x43f3de13, -- 2515 srai x28, x7, 63
  0x3275b023, -- 2516 sd   x7, 800(a1)
  0x33c5b423, -- 2517 sd   x28, 808(a1)
  0xe4853383, -- 2518 ld   x7, -440(x10)   -- row 51
  0x43f3de13, -- 2519 srai x28, x7, 63
  0x3275b823, -- 2520 sd   x7, 816(a1)
  0x33c5bc23, -- 2521 sd   x28, 824(a1)
  0x00853383, -- 2522 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 2523 srai x28, x7, 63
  0x3475b023, -- 2524 sd   x7, 832(a1)
  0x35c5b423, -- 2525 sd   x28, 840(a1)
  0x1c853383, -- 2526 ld   x7, 456(x10)   -- row 53
  0x43f3de13, -- 2527 srai x28, x7, 63
  0x3475b823, -- 2528 sd   x7, 848(a1)
  0x35c5bc23, -- 2529 sd   x28, 856(a1)
  0x38853383, -- 2530 ld   x7, 904(x10)   -- row 54
  0x43f3de13, -- 2531 srai x28, x7, 63
  0x3675b023, -- 2532 sd   x7, 864(a1)
  0x37c5b423, -- 2533 sd   x28, 872(a1)
  0x54853383, -- 2534 ld   x7, 1352(x10)   -- row 55
  0x43f3de13, -- 2535 srai x28, x7, 63
  0x3675b823, -- 2536 sd   x7, 880(a1)
  0x37c5bc23, -- 2537 sd   x28, 888(a1)
  0x00000513, -- 2538 addi a0, x0, 0
  0x00000073, -- 2539 ecall
  0x03700f13, -- 2540 addi x30, x0, 55
  0x39e66a63, -- 2541 bltu a2, x30, +916   -- k < 55: next test
  0x92853383, -- 2542 ld   x7, -1752(x10)   -- row 0
  0x43f3de13, -- 2543 srai x28, x7, 63
  0x0075b023, -- 2544 sd   x7, 0(a1)
  0x01c5b423, -- 2545 sd   x28, 8(a1)
  0xae053383, -- 2546 ld   x7, -1312(x10)   -- row 1
  0x43f3de13, -- 2547 srai x28, x7, 63
  0x0075b823, -- 2548 sd   x7, 16(a1)
  0x01c5bc23, -- 2549 sd   x28, 24(a1)
  0xc9853383, -- 2550 ld   x7, -872(x10)   -- row 2
  0x43f3de13, -- 2551 srai x28, x7, 63
  0x0275b023, -- 2552 sd   x7, 32(a1)
  0x03c5b423, -- 2553 sd   x28, 40(a1)
  0xe5053383, -- 2554 ld   x7, -432(x10)   -- row 3
  0x43f3de13, -- 2555 srai x28, x7, 63
  0x0275b823, -- 2556 sd   x7, 48(a1)
  0x03c5bc23, -- 2557 sd   x28, 56(a1)
  0x00853383, -- 2558 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 2559 srai x28, x7, 63
  0x0475b023, -- 2560 sd   x7, 64(a1)
  0x05c5b423, -- 2561 sd   x28, 72(a1)
  0x1c053383, -- 2562 ld   x7, 448(x10)   -- row 5
  0x43f3de13, -- 2563 srai x28, x7, 63
  0x0475b823, -- 2564 sd   x7, 80(a1)
  0x05c5bc23, -- 2565 sd   x28, 88(a1)
  0x37853383, -- 2566 ld   x7, 888(x10)   -- row 6
  0x43f3de13, -- 2567 srai x28, x7, 63
  0x0675b023, -- 2568 sd   x7, 96(a1)
  0x07c5b423, -- 2569 sd   x28, 104(a1)
  0x53053383, -- 2570 ld   x7, 1328(x10)   -- row 7
  0x43f3de13, -- 2571 srai x28, x7, 63
  0x0675b823, -- 2572 sd   x7, 112(a1)
  0x07c5bc23, -- 2573 sd   x28, 120(a1)
  0x00650533, -- 2574 add  a0, a0, x6           -- eight rows of stride 440
  0x92853383, -- 2575 ld   x7, -1752(x10)   -- row 8
  0x43f3de13, -- 2576 srai x28, x7, 63
  0x0875b023, -- 2577 sd   x7, 128(a1)
  0x09c5b423, -- 2578 sd   x28, 136(a1)
  0xae053383, -- 2579 ld   x7, -1312(x10)   -- row 9
  0x43f3de13, -- 2580 srai x28, x7, 63
  0x0875b823, -- 2581 sd   x7, 144(a1)
  0x09c5bc23, -- 2582 sd   x28, 152(a1)
  0xc9853383, -- 2583 ld   x7, -872(x10)   -- row 10
  0x43f3de13, -- 2584 srai x28, x7, 63
  0x0a75b023, -- 2585 sd   x7, 160(a1)
  0x0bc5b423, -- 2586 sd   x28, 168(a1)
  0xe5053383, -- 2587 ld   x7, -432(x10)   -- row 11
  0x43f3de13, -- 2588 srai x28, x7, 63
  0x0a75b823, -- 2589 sd   x7, 176(a1)
  0x0bc5bc23, -- 2590 sd   x28, 184(a1)
  0x00853383, -- 2591 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 2592 srai x28, x7, 63
  0x0c75b023, -- 2593 sd   x7, 192(a1)
  0x0dc5b423, -- 2594 sd   x28, 200(a1)
  0x1c053383, -- 2595 ld   x7, 448(x10)   -- row 13
  0x43f3de13, -- 2596 srai x28, x7, 63
  0x0c75b823, -- 2597 sd   x7, 208(a1)
  0x0dc5bc23, -- 2598 sd   x28, 216(a1)
  0x37853383, -- 2599 ld   x7, 888(x10)   -- row 14
  0x43f3de13, -- 2600 srai x28, x7, 63
  0x0e75b023, -- 2601 sd   x7, 224(a1)
  0x0fc5b423, -- 2602 sd   x28, 232(a1)
  0x53053383, -- 2603 ld   x7, 1328(x10)   -- row 15
  0x43f3de13, -- 2604 srai x28, x7, 63
  0x0e75b823, -- 2605 sd   x7, 240(a1)
  0x0fc5bc23, -- 2606 sd   x28, 248(a1)
  0x00650533, -- 2607 add  a0, a0, x6           -- eight rows of stride 440
  0x92853383, -- 2608 ld   x7, -1752(x10)   -- row 16
  0x43f3de13, -- 2609 srai x28, x7, 63
  0x1075b023, -- 2610 sd   x7, 256(a1)
  0x11c5b423, -- 2611 sd   x28, 264(a1)
  0xae053383, -- 2612 ld   x7, -1312(x10)   -- row 17
  0x43f3de13, -- 2613 srai x28, x7, 63
  0x1075b823, -- 2614 sd   x7, 272(a1)
  0x11c5bc23, -- 2615 sd   x28, 280(a1)
  0xc9853383, -- 2616 ld   x7, -872(x10)   -- row 18
  0x43f3de13, -- 2617 srai x28, x7, 63
  0x1275b023, -- 2618 sd   x7, 288(a1)
  0x13c5b423, -- 2619 sd   x28, 296(a1)
  0xe5053383, -- 2620 ld   x7, -432(x10)   -- row 19
  0x43f3de13, -- 2621 srai x28, x7, 63
  0x1275b823, -- 2622 sd   x7, 304(a1)
  0x13c5bc23, -- 2623 sd   x28, 312(a1)
  0x00853383, -- 2624 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 2625 srai x28, x7, 63
  0x1475b023, -- 2626 sd   x7, 320(a1)
  0x15c5b423, -- 2627 sd   x28, 328(a1)
  0x1c053383, -- 2628 ld   x7, 448(x10)   -- row 21
  0x43f3de13, -- 2629 srai x28, x7, 63
  0x1475b823, -- 2630 sd   x7, 336(a1)
  0x15c5bc23, -- 2631 sd   x28, 344(a1)
  0x37853383, -- 2632 ld   x7, 888(x10)   -- row 22
  0x43f3de13, -- 2633 srai x28, x7, 63
  0x1675b023, -- 2634 sd   x7, 352(a1)
  0x17c5b423, -- 2635 sd   x28, 360(a1)
  0x53053383, -- 2636 ld   x7, 1328(x10)   -- row 23
  0x43f3de13, -- 2637 srai x28, x7, 63
  0x1675b823, -- 2638 sd   x7, 368(a1)
  0x17c5bc23, -- 2639 sd   x28, 376(a1)
  0x00650533, -- 2640 add  a0, a0, x6           -- eight rows of stride 440
  0x92853383, -- 2641 ld   x7, -1752(x10)   -- row 24
  0x43f3de13, -- 2642 srai x28, x7, 63
  0x1875b023, -- 2643 sd   x7, 384(a1)
  0x19c5b423, -- 2644 sd   x28, 392(a1)
  0xae053383, -- 2645 ld   x7, -1312(x10)   -- row 25
  0x43f3de13, -- 2646 srai x28, x7, 63
  0x1875b823, -- 2647 sd   x7, 400(a1)
  0x19c5bc23, -- 2648 sd   x28, 408(a1)
  0xc9853383, -- 2649 ld   x7, -872(x10)   -- row 26
  0x43f3de13, -- 2650 srai x28, x7, 63
  0x1a75b023, -- 2651 sd   x7, 416(a1)
  0x1bc5b423, -- 2652 sd   x28, 424(a1)
  0xe5053383, -- 2653 ld   x7, -432(x10)   -- row 27
  0x43f3de13, -- 2654 srai x28, x7, 63
  0x1a75b823, -- 2655 sd   x7, 432(a1)
  0x1bc5bc23, -- 2656 sd   x28, 440(a1)
  0x00853383, -- 2657 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 2658 srai x28, x7, 63
  0x1c75b023, -- 2659 sd   x7, 448(a1)
  0x1dc5b423, -- 2660 sd   x28, 456(a1)
  0x1c053383, -- 2661 ld   x7, 448(x10)   -- row 29
  0x43f3de13, -- 2662 srai x28, x7, 63
  0x1c75b823, -- 2663 sd   x7, 464(a1)
  0x1dc5bc23, -- 2664 sd   x28, 472(a1)
  0x37853383, -- 2665 ld   x7, 888(x10)   -- row 30
  0x43f3de13, -- 2666 srai x28, x7, 63
  0x1e75b023, -- 2667 sd   x7, 480(a1)
  0x1fc5b423, -- 2668 sd   x28, 488(a1)
  0x53053383, -- 2669 ld   x7, 1328(x10)   -- row 31
  0x43f3de13, -- 2670 srai x28, x7, 63
  0x1e75b823, -- 2671 sd   x7, 496(a1)
  0x1fc5bc23, -- 2672 sd   x28, 504(a1)
  0x00650533, -- 2673 add  a0, a0, x6           -- eight rows of stride 440
  0x92853383, -- 2674 ld   x7, -1752(x10)   -- row 32
  0x43f3de13, -- 2675 srai x28, x7, 63
  0x2075b023, -- 2676 sd   x7, 512(a1)
  0x21c5b423, -- 2677 sd   x28, 520(a1)
  0xae053383, -- 2678 ld   x7, -1312(x10)   -- row 33
  0x43f3de13, -- 2679 srai x28, x7, 63
  0x2075b823, -- 2680 sd   x7, 528(a1)
  0x21c5bc23, -- 2681 sd   x28, 536(a1)
  0xc9853383, -- 2682 ld   x7, -872(x10)   -- row 34
  0x43f3de13, -- 2683 srai x28, x7, 63
  0x2275b023, -- 2684 sd   x7, 544(a1)
  0x23c5b423, -- 2685 sd   x28, 552(a1)
  0xe5053383, -- 2686 ld   x7, -432(x10)   -- row 35
  0x43f3de13, -- 2687 srai x28, x7, 63
  0x2275b823, -- 2688 sd   x7, 560(a1)
  0x23c5bc23, -- 2689 sd   x28, 568(a1)
  0x00853383, -- 2690 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 2691 srai x28, x7, 63
  0x2475b023, -- 2692 sd   x7, 576(a1)
  0x25c5b423, -- 2693 sd   x28, 584(a1)
  0x1c053383, -- 2694 ld   x7, 448(x10)   -- row 37
  0x43f3de13, -- 2695 srai x28, x7, 63
  0x2475b823, -- 2696 sd   x7, 592(a1)
  0x25c5bc23, -- 2697 sd   x28, 600(a1)
  0x37853383, -- 2698 ld   x7, 888(x10)   -- row 38
  0x43f3de13, -- 2699 srai x28, x7, 63
  0x2675b023, -- 2700 sd   x7, 608(a1)
  0x27c5b423, -- 2701 sd   x28, 616(a1)
  0x53053383, -- 2702 ld   x7, 1328(x10)   -- row 39
  0x43f3de13, -- 2703 srai x28, x7, 63
  0x2675b823, -- 2704 sd   x7, 624(a1)
  0x27c5bc23, -- 2705 sd   x28, 632(a1)
  0x00650533, -- 2706 add  a0, a0, x6           -- eight rows of stride 440
  0x92853383, -- 2707 ld   x7, -1752(x10)   -- row 40
  0x43f3de13, -- 2708 srai x28, x7, 63
  0x2875b023, -- 2709 sd   x7, 640(a1)
  0x29c5b423, -- 2710 sd   x28, 648(a1)
  0xae053383, -- 2711 ld   x7, -1312(x10)   -- row 41
  0x43f3de13, -- 2712 srai x28, x7, 63
  0x2875b823, -- 2713 sd   x7, 656(a1)
  0x29c5bc23, -- 2714 sd   x28, 664(a1)
  0xc9853383, -- 2715 ld   x7, -872(x10)   -- row 42
  0x43f3de13, -- 2716 srai x28, x7, 63
  0x2a75b023, -- 2717 sd   x7, 672(a1)
  0x2bc5b423, -- 2718 sd   x28, 680(a1)
  0xe5053383, -- 2719 ld   x7, -432(x10)   -- row 43
  0x43f3de13, -- 2720 srai x28, x7, 63
  0x2a75b823, -- 2721 sd   x7, 688(a1)
  0x2bc5bc23, -- 2722 sd   x28, 696(a1)
  0x00853383, -- 2723 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 2724 srai x28, x7, 63
  0x2c75b023, -- 2725 sd   x7, 704(a1)
  0x2dc5b423, -- 2726 sd   x28, 712(a1)
  0x1c053383, -- 2727 ld   x7, 448(x10)   -- row 45
  0x43f3de13, -- 2728 srai x28, x7, 63
  0x2c75b823, -- 2729 sd   x7, 720(a1)
  0x2dc5bc23, -- 2730 sd   x28, 728(a1)
  0x37853383, -- 2731 ld   x7, 888(x10)   -- row 46
  0x43f3de13, -- 2732 srai x28, x7, 63
  0x2e75b023, -- 2733 sd   x7, 736(a1)
  0x2fc5b423, -- 2734 sd   x28, 744(a1)
  0x53053383, -- 2735 ld   x7, 1328(x10)   -- row 47
  0x43f3de13, -- 2736 srai x28, x7, 63
  0x2e75b823, -- 2737 sd   x7, 752(a1)
  0x2fc5bc23, -- 2738 sd   x28, 760(a1)
  0x00650533, -- 2739 add  a0, a0, x6           -- eight rows of stride 440
  0x92853383, -- 2740 ld   x7, -1752(x10)   -- row 48
  0x43f3de13, -- 2741 srai x28, x7, 63
  0x3075b023, -- 2742 sd   x7, 768(a1)
  0x31c5b423, -- 2743 sd   x28, 776(a1)
  0xae053383, -- 2744 ld   x7, -1312(x10)   -- row 49
  0x43f3de13, -- 2745 srai x28, x7, 63
  0x3075b823, -- 2746 sd   x7, 784(a1)
  0x31c5bc23, -- 2747 sd   x28, 792(a1)
  0xc9853383, -- 2748 ld   x7, -872(x10)   -- row 50
  0x43f3de13, -- 2749 srai x28, x7, 63
  0x3275b023, -- 2750 sd   x7, 800(a1)
  0x33c5b423, -- 2751 sd   x28, 808(a1)
  0xe5053383, -- 2752 ld   x7, -432(x10)   -- row 51
  0x43f3de13, -- 2753 srai x28, x7, 63
  0x3275b823, -- 2754 sd   x7, 816(a1)
  0x33c5bc23, -- 2755 sd   x28, 824(a1)
  0x00853383, -- 2756 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 2757 srai x28, x7, 63
  0x3475b023, -- 2758 sd   x7, 832(a1)
  0x35c5b423, -- 2759 sd   x28, 840(a1)
  0x1c053383, -- 2760 ld   x7, 448(x10)   -- row 53
  0x43f3de13, -- 2761 srai x28, x7, 63
  0x3475b823, -- 2762 sd   x7, 848(a1)
  0x35c5bc23, -- 2763 sd   x28, 856(a1)
  0x37853383, -- 2764 ld   x7, 888(x10)   -- row 54
  0x43f3de13, -- 2765 srai x28, x7, 63
  0x3675b023, -- 2766 sd   x7, 864(a1)
  0x37c5b423, -- 2767 sd   x28, 872(a1)
  0x00000513, -- 2768 addi a0, x0, 0
  0x00000073, -- 2769 ecall
  0x94853383, -- 2770 ld   x7, -1720(x10)   -- row 0
  0x43f3de13, -- 2771 srai x28, x7, 63
  0x0075b023, -- 2772 sd   x7, 0(a1)
  0x01c5b423, -- 2773 sd   x28, 8(a1)
  0xaf853383, -- 2774 ld   x7, -1288(x10)   -- row 1
  0x43f3de13, -- 2775 srai x28, x7, 63
  0x0075b823, -- 2776 sd   x7, 16(a1)
  0x01c5bc23, -- 2777 sd   x28, 24(a1)
  0xca853383, -- 2778 ld   x7, -856(x10)   -- row 2
  0x43f3de13, -- 2779 srai x28, x7, 63
  0x0275b023, -- 2780 sd   x7, 32(a1)
  0x03c5b423, -- 2781 sd   x28, 40(a1)
  0xe5853383, -- 2782 ld   x7, -424(x10)   -- row 3
  0x43f3de13, -- 2783 srai x28, x7, 63
  0x0275b823, -- 2784 sd   x7, 48(a1)
  0x03c5bc23, -- 2785 sd   x28, 56(a1)
  0x00853383, -- 2786 ld   x7, 8(x10)   -- row 4
  0x43f3de13, -- 2787 srai x28, x7, 63
  0x0475b023, -- 2788 sd   x7, 64(a1)
  0x05c5b423, -- 2789 sd   x28, 72(a1)
  0x1b853383, -- 2790 ld   x7, 440(x10)   -- row 5
  0x43f3de13, -- 2791 srai x28, x7, 63
  0x0475b823, -- 2792 sd   x7, 80(a1)
  0x05c5bc23, -- 2793 sd   x28, 88(a1)
  0x36853383, -- 2794 ld   x7, 872(x10)   -- row 6
  0x43f3de13, -- 2795 srai x28, x7, 63
  0x0675b023, -- 2796 sd   x7, 96(a1)
  0x07c5b423, -- 2797 sd   x28, 104(a1)
  0x51853383, -- 2798 ld   x7, 1304(x10)   -- row 7
  0x43f3de13, -- 2799 srai x28, x7, 63
  0x0675b823, -- 2800 sd   x7, 112(a1)
  0x07c5bc23, -- 2801 sd   x28, 120(a1)
  0x00650533, -- 2802 add  a0, a0, x6           -- eight rows of stride 432
  0x94853383, -- 2803 ld   x7, -1720(x10)   -- row 8
  0x43f3de13, -- 2804 srai x28, x7, 63
  0x0875b023, -- 2805 sd   x7, 128(a1)
  0x09c5b423, -- 2806 sd   x28, 136(a1)
  0xaf853383, -- 2807 ld   x7, -1288(x10)   -- row 9
  0x43f3de13, -- 2808 srai x28, x7, 63
  0x0875b823, -- 2809 sd   x7, 144(a1)
  0x09c5bc23, -- 2810 sd   x28, 152(a1)
  0xca853383, -- 2811 ld   x7, -856(x10)   -- row 10
  0x43f3de13, -- 2812 srai x28, x7, 63
  0x0a75b023, -- 2813 sd   x7, 160(a1)
  0x0bc5b423, -- 2814 sd   x28, 168(a1)
  0xe5853383, -- 2815 ld   x7, -424(x10)   -- row 11
  0x43f3de13, -- 2816 srai x28, x7, 63
  0x0a75b823, -- 2817 sd   x7, 176(a1)
  0x0bc5bc23, -- 2818 sd   x28, 184(a1)
  0x00853383, -- 2819 ld   x7, 8(x10)   -- row 12
  0x43f3de13, -- 2820 srai x28, x7, 63
  0x0c75b023, -- 2821 sd   x7, 192(a1)
  0x0dc5b423, -- 2822 sd   x28, 200(a1)
  0x1b853383, -- 2823 ld   x7, 440(x10)   -- row 13
  0x43f3de13, -- 2824 srai x28, x7, 63
  0x0c75b823, -- 2825 sd   x7, 208(a1)
  0x0dc5bc23, -- 2826 sd   x28, 216(a1)
  0x36853383, -- 2827 ld   x7, 872(x10)   -- row 14
  0x43f3de13, -- 2828 srai x28, x7, 63
  0x0e75b023, -- 2829 sd   x7, 224(a1)
  0x0fc5b423, -- 2830 sd   x28, 232(a1)
  0x51853383, -- 2831 ld   x7, 1304(x10)   -- row 15
  0x43f3de13, -- 2832 srai x28, x7, 63
  0x0e75b823, -- 2833 sd   x7, 240(a1)
  0x0fc5bc23, -- 2834 sd   x28, 248(a1)
  0x00650533, -- 2835 add  a0, a0, x6           -- eight rows of stride 432
  0x94853383, -- 2836 ld   x7, -1720(x10)   -- row 16
  0x43f3de13, -- 2837 srai x28, x7, 63
  0x1075b023, -- 2838 sd   x7, 256(a1)
  0x11c5b423, -- 2839 sd   x28, 264(a1)
  0xaf853383, -- 2840 ld   x7, -1288(x10)   -- row 17
  0x43f3de13, -- 2841 srai x28, x7, 63
  0x1075b823, -- 2842 sd   x7, 272(a1)
  0x11c5bc23, -- 2843 sd   x28, 280(a1)
  0xca853383, -- 2844 ld   x7, -856(x10)   -- row 18
  0x43f3de13, -- 2845 srai x28, x7, 63
  0x1275b023, -- 2846 sd   x7, 288(a1)
  0x13c5b423, -- 2847 sd   x28, 296(a1)
  0xe5853383, -- 2848 ld   x7, -424(x10)   -- row 19
  0x43f3de13, -- 2849 srai x28, x7, 63
  0x1275b823, -- 2850 sd   x7, 304(a1)
  0x13c5bc23, -- 2851 sd   x28, 312(a1)
  0x00853383, -- 2852 ld   x7, 8(x10)   -- row 20
  0x43f3de13, -- 2853 srai x28, x7, 63
  0x1475b023, -- 2854 sd   x7, 320(a1)
  0x15c5b423, -- 2855 sd   x28, 328(a1)
  0x1b853383, -- 2856 ld   x7, 440(x10)   -- row 21
  0x43f3de13, -- 2857 srai x28, x7, 63
  0x1475b823, -- 2858 sd   x7, 336(a1)
  0x15c5bc23, -- 2859 sd   x28, 344(a1)
  0x36853383, -- 2860 ld   x7, 872(x10)   -- row 22
  0x43f3de13, -- 2861 srai x28, x7, 63
  0x1675b023, -- 2862 sd   x7, 352(a1)
  0x17c5b423, -- 2863 sd   x28, 360(a1)
  0x51853383, -- 2864 ld   x7, 1304(x10)   -- row 23
  0x43f3de13, -- 2865 srai x28, x7, 63
  0x1675b823, -- 2866 sd   x7, 368(a1)
  0x17c5bc23, -- 2867 sd   x28, 376(a1)
  0x00650533, -- 2868 add  a0, a0, x6           -- eight rows of stride 432
  0x94853383, -- 2869 ld   x7, -1720(x10)   -- row 24
  0x43f3de13, -- 2870 srai x28, x7, 63
  0x1875b023, -- 2871 sd   x7, 384(a1)
  0x19c5b423, -- 2872 sd   x28, 392(a1)
  0xaf853383, -- 2873 ld   x7, -1288(x10)   -- row 25
  0x43f3de13, -- 2874 srai x28, x7, 63
  0x1875b823, -- 2875 sd   x7, 400(a1)
  0x19c5bc23, -- 2876 sd   x28, 408(a1)
  0xca853383, -- 2877 ld   x7, -856(x10)   -- row 26
  0x43f3de13, -- 2878 srai x28, x7, 63
  0x1a75b023, -- 2879 sd   x7, 416(a1)
  0x1bc5b423, -- 2880 sd   x28, 424(a1)
  0xe5853383, -- 2881 ld   x7, -424(x10)   -- row 27
  0x43f3de13, -- 2882 srai x28, x7, 63
  0x1a75b823, -- 2883 sd   x7, 432(a1)
  0x1bc5bc23, -- 2884 sd   x28, 440(a1)
  0x00853383, -- 2885 ld   x7, 8(x10)   -- row 28
  0x43f3de13, -- 2886 srai x28, x7, 63
  0x1c75b023, -- 2887 sd   x7, 448(a1)
  0x1dc5b423, -- 2888 sd   x28, 456(a1)
  0x1b853383, -- 2889 ld   x7, 440(x10)   -- row 29
  0x43f3de13, -- 2890 srai x28, x7, 63
  0x1c75b823, -- 2891 sd   x7, 464(a1)
  0x1dc5bc23, -- 2892 sd   x28, 472(a1)
  0x36853383, -- 2893 ld   x7, 872(x10)   -- row 30
  0x43f3de13, -- 2894 srai x28, x7, 63
  0x1e75b023, -- 2895 sd   x7, 480(a1)
  0x1fc5b423, -- 2896 sd   x28, 488(a1)
  0x51853383, -- 2897 ld   x7, 1304(x10)   -- row 31
  0x43f3de13, -- 2898 srai x28, x7, 63
  0x1e75b823, -- 2899 sd   x7, 496(a1)
  0x1fc5bc23, -- 2900 sd   x28, 504(a1)
  0x00650533, -- 2901 add  a0, a0, x6           -- eight rows of stride 432
  0x94853383, -- 2902 ld   x7, -1720(x10)   -- row 32
  0x43f3de13, -- 2903 srai x28, x7, 63
  0x2075b023, -- 2904 sd   x7, 512(a1)
  0x21c5b423, -- 2905 sd   x28, 520(a1)
  0xaf853383, -- 2906 ld   x7, -1288(x10)   -- row 33
  0x43f3de13, -- 2907 srai x28, x7, 63
  0x2075b823, -- 2908 sd   x7, 528(a1)
  0x21c5bc23, -- 2909 sd   x28, 536(a1)
  0xca853383, -- 2910 ld   x7, -856(x10)   -- row 34
  0x43f3de13, -- 2911 srai x28, x7, 63
  0x2275b023, -- 2912 sd   x7, 544(a1)
  0x23c5b423, -- 2913 sd   x28, 552(a1)
  0xe5853383, -- 2914 ld   x7, -424(x10)   -- row 35
  0x43f3de13, -- 2915 srai x28, x7, 63
  0x2275b823, -- 2916 sd   x7, 560(a1)
  0x23c5bc23, -- 2917 sd   x28, 568(a1)
  0x00853383, -- 2918 ld   x7, 8(x10)   -- row 36
  0x43f3de13, -- 2919 srai x28, x7, 63
  0x2475b023, -- 2920 sd   x7, 576(a1)
  0x25c5b423, -- 2921 sd   x28, 584(a1)
  0x1b853383, -- 2922 ld   x7, 440(x10)   -- row 37
  0x43f3de13, -- 2923 srai x28, x7, 63
  0x2475b823, -- 2924 sd   x7, 592(a1)
  0x25c5bc23, -- 2925 sd   x28, 600(a1)
  0x36853383, -- 2926 ld   x7, 872(x10)   -- row 38
  0x43f3de13, -- 2927 srai x28, x7, 63
  0x2675b023, -- 2928 sd   x7, 608(a1)
  0x27c5b423, -- 2929 sd   x28, 616(a1)
  0x51853383, -- 2930 ld   x7, 1304(x10)   -- row 39
  0x43f3de13, -- 2931 srai x28, x7, 63
  0x2675b823, -- 2932 sd   x7, 624(a1)
  0x27c5bc23, -- 2933 sd   x28, 632(a1)
  0x00650533, -- 2934 add  a0, a0, x6           -- eight rows of stride 432
  0x94853383, -- 2935 ld   x7, -1720(x10)   -- row 40
  0x43f3de13, -- 2936 srai x28, x7, 63
  0x2875b023, -- 2937 sd   x7, 640(a1)
  0x29c5b423, -- 2938 sd   x28, 648(a1)
  0xaf853383, -- 2939 ld   x7, -1288(x10)   -- row 41
  0x43f3de13, -- 2940 srai x28, x7, 63
  0x2875b823, -- 2941 sd   x7, 656(a1)
  0x29c5bc23, -- 2942 sd   x28, 664(a1)
  0xca853383, -- 2943 ld   x7, -856(x10)   -- row 42
  0x43f3de13, -- 2944 srai x28, x7, 63
  0x2a75b023, -- 2945 sd   x7, 672(a1)
  0x2bc5b423, -- 2946 sd   x28, 680(a1)
  0xe5853383, -- 2947 ld   x7, -424(x10)   -- row 43
  0x43f3de13, -- 2948 srai x28, x7, 63
  0x2a75b823, -- 2949 sd   x7, 688(a1)
  0x2bc5bc23, -- 2950 sd   x28, 696(a1)
  0x00853383, -- 2951 ld   x7, 8(x10)   -- row 44
  0x43f3de13, -- 2952 srai x28, x7, 63
  0x2c75b023, -- 2953 sd   x7, 704(a1)
  0x2dc5b423, -- 2954 sd   x28, 712(a1)
  0x1b853383, -- 2955 ld   x7, 440(x10)   -- row 45
  0x43f3de13, -- 2956 srai x28, x7, 63
  0x2c75b823, -- 2957 sd   x7, 720(a1)
  0x2dc5bc23, -- 2958 sd   x28, 728(a1)
  0x36853383, -- 2959 ld   x7, 872(x10)   -- row 46
  0x43f3de13, -- 2960 srai x28, x7, 63
  0x2e75b023, -- 2961 sd   x7, 736(a1)
  0x2fc5b423, -- 2962 sd   x28, 744(a1)
  0x51853383, -- 2963 ld   x7, 1304(x10)   -- row 47
  0x43f3de13, -- 2964 srai x28, x7, 63
  0x2e75b823, -- 2965 sd   x7, 752(a1)
  0x2fc5bc23, -- 2966 sd   x28, 760(a1)
  0x00650533, -- 2967 add  a0, a0, x6           -- eight rows of stride 432
  0x94853383, -- 2968 ld   x7, -1720(x10)   -- row 48
  0x43f3de13, -- 2969 srai x28, x7, 63
  0x3075b023, -- 2970 sd   x7, 768(a1)
  0x31c5b423, -- 2971 sd   x28, 776(a1)
  0xaf853383, -- 2972 ld   x7, -1288(x10)   -- row 49
  0x43f3de13, -- 2973 srai x28, x7, 63
  0x3075b823, -- 2974 sd   x7, 784(a1)
  0x31c5bc23, -- 2975 sd   x28, 792(a1)
  0xca853383, -- 2976 ld   x7, -856(x10)   -- row 50
  0x43f3de13, -- 2977 srai x28, x7, 63
  0x3275b023, -- 2978 sd   x7, 800(a1)
  0x33c5b423, -- 2979 sd   x28, 808(a1)
  0xe5853383, -- 2980 ld   x7, -424(x10)   -- row 51
  0x43f3de13, -- 2981 srai x28, x7, 63
  0x3275b823, -- 2982 sd   x7, 816(a1)
  0x33c5bc23, -- 2983 sd   x28, 824(a1)
  0x00853383, -- 2984 ld   x7, 8(x10)   -- row 52
  0x43f3de13, -- 2985 srai x28, x7, 63
  0x3475b023, -- 2986 sd   x7, 832(a1)
  0x35c5b423, -- 2987 sd   x28, 840(a1)
  0x1b853383, -- 2988 ld   x7, 440(x10)   -- row 53
  0x43f3de13, -- 2989 srai x28, x7, 63
  0x3475b823, -- 2990 sd   x7, 848(a1)
  0x35c5bc23, -- 2991 sd   x28, 856(a1)
  0x00000513, -- 2992 addi a0, x0, 0
  0x00000073, -- 2993 ecall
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

private structure Rows (n step walked : Nat) (done : Nat → Prop) (input : Fin n → Word)
    (s : State) : Prop where
  halt : s.getReg .x5 = 1
  stride : s.getReg .x6 = word step
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * walked))
  dst : s.getReg .x11 = word (destination n 2 0)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, done i.val → s.getMem (word (destination n 2 i.val)) = input i
  highs : ∀ i : Fin n, done i.val →
    s.getMem (word (destination n 2 i.val + 8)) = BitVec.sshiftRight (input i) 63

private theorem Rows.weaken {n step walked : Nat} {P Q : Nat → Prop} {input : Fin n → Word}
    {s : State} (row : Rows n step walked P input s) (h : ∀ m, Q m → P m) :
    Rows n step walked Q input s :=
  ⟨row.halt, row.stride, row.src, row.dst, row.inputs,
    fun i hq => row.lows i (h _ hq), fun i hq => row.highs i (h _ hq)⟩

set_option maxHeartbeats 2000000 in
/-- The four-instruction body of one row at code offset `j`: load, sign word, two stores. -/
private theorem row_body {n step walked idx j : Nat} {base : Reg} {loadImm low high : BitVec 12}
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
    (row : Rows n step walked done input s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧
      Rows n step walked (fun m => done m ∨ m = idx) input next ∧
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

/-- `add a0, a0, x6` advances the input pointer by `d` rows when `x6` holds `8 * n * d`:
one row on the generic chain, four for the peeled bias, eight for one window. -/
private theorem row_bump {n step walked d j : Nat} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions} (hstep : step = 8 * n * d)
    (c4 : (image.code[j]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n step walked done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ Rows n step (walked + d) done input next ∧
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
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; rw [hstep]; ring
  · change s.getReg .x11 = _; exact row.dst
  · intro i; rw [memSame]; exact row.inputs i
  · intro i hd; rw [memSame]; exact row.lows i hd
  · intro i hd; rw [memSame]; exact row.highs i hd

/-! ### The eight-row window

With the dimension pinned the row stride `8n` is a compile-time constant, so a row can be reached
by an immediate load offset. That offset field is **signed**, `[-2048, 2047]`, a 4096-byte window,
which at stride `8 * 64 = 512` spans eight rows. Cycle 14 could use only three of them because the
pointer bump `addi a0, a0, 32n` needs immediate `2048 > 2047` at `n = 64` (PLAYBOOK P56) — the cap
was on the BUMP, not on the window.

Biasing the pointer by `32n` once and advancing it by `64n` with a register add removes the cap.
The pointer then sits on row `8g + 4` of group `g` and the group's eight rows are read at offsets
`8 + 8n * (j - 4)` for `j = 0 … 7`: `-2040 … 1544` at `n = 64`, one row of slack at the bottom.

Offsets with `j < 4` are negative. The single Nat expression `4096 + (8 + 8 * (n * j)) - 32 * n`
is the twelve-bit encoding for both signs, which is why one code-lookup lemma covers the whole
window: its residue mod 4096 is the two's complement of `8 + 8n * (j - 4)`.
-/

private theorem shift_word5 (n : Nat) : word n <<< 5 = word (32 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 32 = word (32 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem shift_word6 (n : Nat) : word n <<< 6 = word (64 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 64 = word (64 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- Encoded byte counts that agree mod `2 ^ 64` are the same word. -/
private theorem word_mod_eq {a b : Nat} (h : a % 2 ^ 64 = b % 2 ^ 64) : word a = word b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h]

/-- Only the low twelve bits of the immediate are encoded. -/
private theorem imm12_wrap (d : Nat) : BitVec.ofNat 12 (4096 + d) = BitVec.ofNat 12 d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Twelve-bit immediates with the sign bit set extend to their two's-complement word. -/
private theorem signExtend12_neg {c : Nat} (hc : 0 < c) (hc' : c ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - c)) = word (2 ^ 64 - c) := by
  have hm : (BitVec.ofNat 12 (4096 - c)).toNat = 4096 - c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 (4096 - c)).msb = true := by
    rw [BitVec.msb_eq_decide, hm]
    simp only [decide_eq_true_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12, BitVec.toNat_signExtend, hmsb, if_pos rfl, BitVec.toNat_setWidth, hm,
    BitVec.toNat_ofNat]
  omega

/-- A negative twelve-bit offset walks the pointer back, with no wrap: every address this image
forms sits at least `0x200000` above zero. -/
private theorem back_offset {b c : Nat} (hc : 0 < c) (hc' : c ≤ 2048) (hcb : c ≤ b) :
    word b + signExtend12 (BitVec.ofNat 12 (4096 - c)) = word (b - c) := by
  rw [signExtend12_neg hc hc', ← BitVec.ofNat_add]
  apply word_mod_eq
  omega

/-- A nonnegative twelve-bit offset, written in the wrapped form the window uses. -/
private theorem fwd_offset {b d : Nat} (hd : d < 2048) :
    word b + signExtend12 (BitVec.ofNat 12 (4096 + d)) = word (b + d) := by
  rw [imm12_wrap, signExtend12_small hd, ← BitVec.ofNat_add]

/-- One row of an eight-row window. The pointer sits on row `u + 4`; row `u + j` is read at the
signed offset `8 + 8n * (j - 4)`, encoded as `4096 + (8 + 8 * (n * j)) - 32 * n`. -/
private theorem wide_load {n u j : Nat} {s : State} (dims : n ≤ 64) (hn : 8 ≤ n) (hj : j < 8)
    (h : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (u + 4)))) :
    s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (4096 + (8 + 8 * (n * j)) - 32 * n)) =
      word (source n (u + j)) := by
  have hb : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * u) + 32 * n) := by
    rw [h]; apply congrArg word; ring
  have hsrc : source n (u + j) = DIMENSION_INPUT_BASE + 8 + 8 * (n * u) + 8 * (n * j) := by
    unfold source; ring
  have hbig : 2048 ≤ DIMENSION_INPUT_BASE := by unfold DIMENSION_INPUT_BASE; omega
  rcases Nat.lt_or_ge j 4 with hlo | hhi
  · have hup : n * j ≤ n * 3 := Nat.mul_le_mul (le_refl n) (by omega)
    have h3 : n * 3 = 3 * n := by ring
    have hwrap : 4096 + (8 + 8 * (n * j)) - 32 * n = 4096 - (32 * n - 8 - 8 * (n * j)) := by
      omega
    rw [hb, hwrap, back_offset (by omega) (by omega) (by omega), hsrc]
    apply congrArg word
    omega
  · have hdn : n * 4 ≤ n * j := Nat.mul_le_mul (le_refl n) hhi
    have hup : n * j ≤ n * 7 := Nat.mul_le_mul (le_refl n) (by omega)
    have h4 : n * 4 = 4 * n := by ring
    have h7 : n * 7 = 7 * n := by ring
    have hwrap : 4096 + (8 + 8 * (n * j)) - 32 * n = 4096 + (8 + 8 * (n * j) - 32 * n) := by
      omega
    rw [hb, hwrap, fwd_offset (by omega), hsrc]
    apply congrArg word
    omega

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

/-! ### The shared pointer bias

Three words put the input pointer on row four of the first eight-row window and load the window
bump into `x6`: `slli x6, a2, 5` / `add a0, a0, x6` / `slli x6, a2, 6`. They do not depend on which
peeled `k` is running, so they sit once at the head of the peeled region, ahead of the dispatch.

As with the peel tests (P57(3)) this is proved over an *abstract* start state. Chaining the three
instructions inline behind the prologue and the peel test makes the carried-register `rfl`s unfold
all five `execInstrBr` applications at once, which exceeds the heartbeat limit. -/

private theorem bias {n idx : Nat} {s : State} {regions : MemoryRegions}
    (cA : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI .x6 .x12 5)))
    (cB : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (cC : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI .x6 .x12 6)))
    (hidx : idx + 2 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * idx))
    (count : s.getReg .x12 = word n) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE) :
    ∃ next, GuardedRuns regions image s next 3 3 ∧ next.pc = word (4096 + 4 * (idx + 3)) ∧
      next.getReg .x5 = s.getReg .x5 ∧ next.getReg .x6 = word (64 * n) ∧
      next.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 4)) ∧
      next.getReg .x11 = s.getReg .x11 ∧ next.getReg .x12 = s.getReg .x12 ∧
      (∀ a : Word, next.getMem a = s.getMem a) := by
  let b0 := execInstrBr s (.SLLI .x6 .x12 5)
  let b1 := execInstrBr b0 (.ADD .x10 .x10 .x6)
  let b2 := execInstrBr b1 (.SLLI .x6 .x12 6)
  have at1 : b0.pc = word (4096 + 4 * (idx + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : b1.pc = word (4096 + 4 * (idx + 2)) := by
    change b0.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : b2.pc = word (4096 + 4 * (idx + 3)) := by
    change b1.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have e0 : GuardedRuns regions image s b0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s idx (.base (.SLLI .x6 .x12 5)) (by omega) pc cA) rfl rfl
  have e1 : GuardedRuns regions image b0 b1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b0 (idx + 1) (.base (.ADD .x10 .x10 .x6)) (by omega) at1 cB) rfl rfl
  have e2 : GuardedRuns regions image b1 b2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b1 (idx + 2) (.base (.SLLI .x6 .x12 6)) (by omega) at2 cC) rfl rfl
  have b0X6 : b0.getReg .x6 = word (32 * n) := by
    change s.getReg .x12 <<< 5 = _
    rw [count, shift_word5]
  have b0X10 : b0.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change s.getReg .x10 = _; exact src
  have b1X10 : b1.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 4)) := by
    change b0.getReg .x10 + b0.getReg .x6 = _
    rw [b0X10, b0X6, ← BitVec.ofNat_add]
    apply congrArg word; ring
  have b1X12 : b1.getReg .x12 = s.getReg .x12 := by
    change b0.getReg .x12 = _
    change s.getReg .x12 = _
    rfl
  have b2X6 : b2.getReg .x6 = word (64 * n) := by
    change b1.getReg .x12 <<< 6 = _
    rw [b1X12, count, shift_word6]
  refine ⟨b2, by simpa using e0.thenDo (e1.thenDo e2), at3, ?_, b2X6, ?_, ?_, b1X12, ?_⟩
  · change b1.getReg .x5 = _
    change b0.getReg .x5 = _
    rfl
  · change b1.getReg .x10 = _; exact b1X10
  · change b1.getReg .x11 = _
    change b0.getReg .x11 = _
    rfl
  · intro a
    change b1.getMem a = _
    change b0.getMem a = _
    rfl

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
    (pc : start.pc = word (4096 + 4 * c0)) (initial : Rows n (8 * n) r0 done input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      Rows n (8 * n) (r0 + t) (fun m => done m ∨ (r0 ≤ m ∧ m < r0 + t)) input finish ∧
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
      row_bump (step := 8 * n) (d := 1) (by ring) (fad t (by omega)) (by omega) bodyPc bodyRow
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

/-! ### The peeled eight-row window

Every peeled body repeats one thirty-three-word block: eight four-word rows at the immediate
offsets `8 + 8n*(j - 4)`, `j = 0 … 7`, then one `add a0, a0, x6` with `x6 = 64n`. Inside block `t`
the input pointer sits on row `8t + 4`, which is what puts all eight offsets inside the signed
twelve-bit window. One induction over the block index serves all eleven bodies. -/

private theorem wchain {n c0 len : Nat} {input : Fin n → Word}
    {start : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64)
    (hn : 8 ≤ n) (hrow : 8 * len ≤ 64) (hcode : c0 + 33 * len < 2 ^ 40)
    (fld : ∀ i j, i < len → j < 8 → (image.code[c0 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (n * j)) - 32 * n)))))
    (fsr : ∀ i j, i < len → j < 8 →
      (image.code[c0 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i j, i < len → j < 8 →
      (image.code[c0 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))))
    (fhi : ∀ i j, i < len → j < 8 →
      (image.code[c0 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))))
    (fbp : ∀ i, i < len → (image.code[c0 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)))
    (pc : start.pc = word (4096 + 4 * c0))
    (initial : Rows n (64 * n) 4 (fun _ => False) input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (33 * t) (33 * t) ∧
      Rows n (64 * n) (8 * t + 4) (fun m => m < 8 * t) input finish ∧
      finish.pc = word (4096 + 4 * (c0 + 33 * t)) := by
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, initial.weaken ?_, ?_⟩
    · intro m hm; exact absurd hm (by omega)
    · rw [pc]; apply congrArg word; omega
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨hlow0, hhigh0⟩ := store_offsets row.dst (show 8 * t + 0 ≤ 63 by omega)
    obtain ⟨w0, w0Run, w0Row, w0Pc⟩ :=
      row_body acc dims (show 8 * t + 0 < 64 by omega) (fld t 0 (by omega) (by omega))
        (fsr t 0 (by omega) (by omega)) (flo t 0 (by omega) (by omega))
        (fhi t 0 (by omega) (by omega)) (by omega)
        (show middle.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 0)) from by
          rw [pcMid]; apply congrArg word; omega)
        (wide_load dims hn (show (0 : Nat) < 8 by omega) row.src) hlow0 hhigh0 row
    obtain ⟨hlow1, hhigh1⟩ := store_offsets w0Row.dst (show 8 * t + 1 ≤ 63 by omega)
    obtain ⟨w1, w1Run, w1Row, w1Pc⟩ :=
      row_body acc dims (show 8 * t + 1 < 64 by omega) (fld t 1 (by omega) (by omega))
        (fsr t 1 (by omega) (by omega)) (flo t 1 (by omega) (by omega))
        (fhi t 1 (by omega) (by omega)) (by omega)
        (show w0.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 1)) from by
          rw [w0Pc])
        (wide_load dims hn (show (1 : Nat) < 8 by omega) w0Row.src) hlow1 hhigh1 w0Row
    obtain ⟨hlow2, hhigh2⟩ := store_offsets w1Row.dst (show 8 * t + 2 ≤ 63 by omega)
    obtain ⟨w2, w2Run, w2Row, w2Pc⟩ :=
      row_body acc dims (show 8 * t + 2 < 64 by omega) (fld t 2 (by omega) (by omega))
        (fsr t 2 (by omega) (by omega)) (flo t 2 (by omega) (by omega))
        (fhi t 2 (by omega) (by omega)) (by omega)
        (show w1.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 2)) from by
          rw [w1Pc])
        (wide_load dims hn (show (2 : Nat) < 8 by omega) w1Row.src) hlow2 hhigh2 w1Row
    obtain ⟨hlow3, hhigh3⟩ := store_offsets w2Row.dst (show 8 * t + 3 ≤ 63 by omega)
    obtain ⟨w3, w3Run, w3Row, w3Pc⟩ :=
      row_body acc dims (show 8 * t + 3 < 64 by omega) (fld t 3 (by omega) (by omega))
        (fsr t 3 (by omega) (by omega)) (flo t 3 (by omega) (by omega))
        (fhi t 3 (by omega) (by omega)) (by omega)
        (show w2.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 3)) from by
          rw [w2Pc])
        (wide_load dims hn (show (3 : Nat) < 8 by omega) w2Row.src) hlow3 hhigh3 w2Row
    obtain ⟨hlow4, hhigh4⟩ := store_offsets w3Row.dst (show 8 * t + 4 ≤ 63 by omega)
    obtain ⟨w4, w4Run, w4Row, w4Pc⟩ :=
      row_body acc dims (show 8 * t + 4 < 64 by omega) (fld t 4 (by omega) (by omega))
        (fsr t 4 (by omega) (by omega)) (flo t 4 (by omega) (by omega))
        (fhi t 4 (by omega) (by omega)) (by omega)
        (show w3.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 4)) from by
          rw [w3Pc])
        (wide_load dims hn (show (4 : Nat) < 8 by omega) w3Row.src) hlow4 hhigh4 w3Row
    obtain ⟨hlow5, hhigh5⟩ := store_offsets w4Row.dst (show 8 * t + 5 ≤ 63 by omega)
    obtain ⟨w5, w5Run, w5Row, w5Pc⟩ :=
      row_body acc dims (show 8 * t + 5 < 64 by omega) (fld t 5 (by omega) (by omega))
        (fsr t 5 (by omega) (by omega)) (flo t 5 (by omega) (by omega))
        (fhi t 5 (by omega) (by omega)) (by omega)
        (show w4.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 5)) from by
          rw [w4Pc])
        (wide_load dims hn (show (5 : Nat) < 8 by omega) w4Row.src) hlow5 hhigh5 w4Row
    obtain ⟨hlow6, hhigh6⟩ := store_offsets w5Row.dst (show 8 * t + 6 ≤ 63 by omega)
    obtain ⟨w6, w6Run, w6Row, w6Pc⟩ :=
      row_body acc dims (show 8 * t + 6 < 64 by omega) (fld t 6 (by omega) (by omega))
        (fsr t 6 (by omega) (by omega)) (flo t 6 (by omega) (by omega))
        (fhi t 6 (by omega) (by omega)) (by omega)
        (show w5.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 6)) from by
          rw [w5Pc])
        (wide_load dims hn (show (6 : Nat) < 8 by omega) w5Row.src) hlow6 hhigh6 w5Row
    obtain ⟨hlow7, hhigh7⟩ := store_offsets w6Row.dst (show 8 * t + 7 ≤ 63 by omega)
    obtain ⟨w7, w7Run, w7Row, w7Pc⟩ :=
      row_body acc dims (show 8 * t + 7 < 64 by omega) (fld t 7 (by omega) (by omega))
        (fsr t 7 (by omega) (by omega)) (flo t 7 (by omega) (by omega))
        (fhi t 7 (by omega) (by omega)) (by omega)
        (show w6.pc = word (4096 + 4 * (c0 + 33 * t + 4 * 7)) from by
          rw [w6Pc])
        (wide_load dims hn (show (7 : Nat) < 8 by omega) w6Row.src) hlow7 hhigh7 w6Row
    obtain ⟨finish, bumpRun, bumpRow, bumpPc⟩ :=
      row_bump (step := 64 * n) (d := 8) (by ring) (fbp t (by omega)) (by omega)
        (show w7.pc = word (4096 + 4 * (c0 + 33 * t + 32)) from by
          rw [w7Pc])
        w7Row
    refine ⟨finish, ?_, ?_, ?_⟩
    · rw [show 33 * (t + 1) = 33 * t + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (1))))))))) from by omega]
      exact previous.thenDo (w0Run.thenDo (w1Run.thenDo (w2Run.thenDo (w3Run.thenDo (w4Run.thenDo (w5Run.thenDo (w6Run.thenDo (w7Run.thenDo (bumpRun)))))))))
    · rw [show 8 * (t + 1) + 4 = 8 * t + 4 + 8 from by omega,
        show 8 * (t + 1) = 8 * t + 8 from by omega]
      refine bumpRow.weaken ?_
      intro m hm
      omega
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
    (pc : s.pc = word 0x143c) (row : RowsOne n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ RowsOne n (index + 1) input next ∧
      next.pc = if index + 1 < n then word 0x143c else word 0x1450 := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BLTU .x11 .x15 (-16))

  have at1 : s1.pc = word 0x1440 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = word 0x1444 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = word 0x1448 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = word 0x144c := by change s3.pc + 4 = _; rw [at3]; rfl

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
      (fetch_of_code image s 271 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 272 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, lowAddr]; exact acc.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 273 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 274 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 275 (.base (.BLTU .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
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
        then word 0x143c else word 0x1450 := by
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
    (pc : start.pc = word 0x143c) (initial : RowsOne n 0 input start) (t : Nat) (ht : t ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      RowsOne n t input finish ∧
      finish.pc = if t < n then word 0x143c else word 0x1450 := by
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

private theorem g_ld (i : Nat) (hi : i < 52) :
    (image.code[5 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem g_srai (i : Nat) (hi : i < 52) :
    (image.code[5 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem g_low (i : Nat) (hi : i < 52) :
    (image.code[5 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + i))))) := by
  interval_cases i <;> rfl

private theorem g_high (i : Nat) (hi : i < 52) :
    (image.code[5 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + i) + 8)))) := by
  interval_cases i <;> rfl

private theorem g_add (i : Nat) (hi : i < 52) :
    (image.code[5 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 64` body: 7 eight-row windows from code offset 284, then 8 tail row(s). -/

private theorem k64_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[284 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (64 * j)) - 32 * 64)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[284 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[284 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k64_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[284 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 64` tail: 8 row(s) from code offset 515, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k64_tld (j : Nat) (hj : j < 8) :
    (image.code[515 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (64 * j)) - 32 * 64)))) := by
  interval_cases j <;> rfl

private theorem k64_tsrai (j : Nat) (hj : j < 8) :
    (image.code[515 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k64_tlow (j : Nat) (hj : j < 8) :
    (image.code[515 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k64_thigh (j : Nat) (hj : j < 8) :
    (image.code[515 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k64_bump (i : Nat) (hi : i < 7) :
    (image.code[284 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 63` body: 7 eight-row windows from code offset 551, then 7 tail row(s). -/

private theorem k63_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[551 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (63 * j)) - 32 * 63)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[551 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[551 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k63_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[551 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 63` tail: 7 row(s) from code offset 782, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k63_tld (j : Nat) (hj : j < 7) :
    (image.code[782 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (63 * j)) - 32 * 63)))) := by
  interval_cases j <;> rfl

private theorem k63_tsrai (j : Nat) (hj : j < 7) :
    (image.code[782 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k63_tlow (j : Nat) (hj : j < 7) :
    (image.code[782 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k63_thigh (j : Nat) (hj : j < 7) :
    (image.code[782 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k63_bump (i : Nat) (hi : i < 7) :
    (image.code[551 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 62` body: 7 eight-row windows from code offset 814, then 6 tail row(s). -/

private theorem k62_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[814 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (62 * j)) - 32 * 62)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[814 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[814 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k62_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[814 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 62` tail: 6 row(s) from code offset 1045, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k62_tld (j : Nat) (hj : j < 6) :
    (image.code[1045 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (62 * j)) - 32 * 62)))) := by
  interval_cases j <;> rfl

private theorem k62_tsrai (j : Nat) (hj : j < 6) :
    (image.code[1045 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k62_tlow (j : Nat) (hj : j < 6) :
    (image.code[1045 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k62_thigh (j : Nat) (hj : j < 6) :
    (image.code[1045 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k62_bump (i : Nat) (hi : i < 7) :
    (image.code[814 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 61` body: 7 eight-row windows from code offset 1073, then 5 tail row(s). -/

private theorem k61_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1073 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (61 * j)) - 32 * 61)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1073 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1073 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k61_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1073 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 61` tail: 5 row(s) from code offset 1304, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k61_tld (j : Nat) (hj : j < 5) :
    (image.code[1304 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (61 * j)) - 32 * 61)))) := by
  interval_cases j <;> rfl

private theorem k61_tsrai (j : Nat) (hj : j < 5) :
    (image.code[1304 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k61_tlow (j : Nat) (hj : j < 5) :
    (image.code[1304 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k61_thigh (j : Nat) (hj : j < 5) :
    (image.code[1304 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k61_bump (i : Nat) (hi : i < 7) :
    (image.code[1073 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 60` body: 7 eight-row windows from code offset 1328, then 4 tail row(s). -/

private theorem k60_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1328 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (60 * j)) - 32 * 60)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1328 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1328 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k60_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1328 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 60` tail: 4 row(s) from code offset 1559, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k60_tld (j : Nat) (hj : j < 4) :
    (image.code[1559 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (60 * j)) - 32 * 60)))) := by
  interval_cases j <;> rfl

private theorem k60_tsrai (j : Nat) (hj : j < 4) :
    (image.code[1559 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k60_tlow (j : Nat) (hj : j < 4) :
    (image.code[1559 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k60_thigh (j : Nat) (hj : j < 4) :
    (image.code[1559 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k60_bump (i : Nat) (hi : i < 7) :
    (image.code[1328 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 59` body: 7 eight-row windows from code offset 1579, then 3 tail row(s). -/

private theorem k59_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1579 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (59 * j)) - 32 * 59)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1579 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1579 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k59_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1579 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 59` tail: 3 row(s) from code offset 1810, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k59_tld (j : Nat) (hj : j < 3) :
    (image.code[1810 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (59 * j)) - 32 * 59)))) := by
  interval_cases j <;> rfl

private theorem k59_tsrai (j : Nat) (hj : j < 3) :
    (image.code[1810 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k59_tlow (j : Nat) (hj : j < 3) :
    (image.code[1810 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k59_thigh (j : Nat) (hj : j < 3) :
    (image.code[1810 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k59_bump (i : Nat) (hi : i < 7) :
    (image.code[1579 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 58` body: 7 eight-row windows from code offset 1826, then 2 tail row(s). -/

private theorem k58_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1826 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (58 * j)) - 32 * 58)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1826 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1826 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k58_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[1826 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 58` tail: 2 row(s) from code offset 2057, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k58_tld (j : Nat) (hj : j < 2) :
    (image.code[2057 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (58 * j)) - 32 * 58)))) := by
  interval_cases j <;> rfl

private theorem k58_tsrai (j : Nat) (hj : j < 2) :
    (image.code[2057 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k58_tlow (j : Nat) (hj : j < 2) :
    (image.code[2057 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k58_thigh (j : Nat) (hj : j < 2) :
    (image.code[2057 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k58_bump (i : Nat) (hi : i < 7) :
    (image.code[1826 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 57` body: 7 eight-row windows from code offset 2069, then 1 tail row(s). -/

private theorem k57_ld (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[2069 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (57 * j)) - 32 * 57)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_srai (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[2069 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_low (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[2069 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k57_high (i j : Nat) (hi : i < 7) (hj : j < 8) :
    (image.code[2069 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 57` tail: 1 row(s) from code offset 2300, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k57_tld (j : Nat) (hj : j < 1) :
    (image.code[2300 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (57 * j)) - 32 * 57)))) := by
  interval_cases j <;> rfl

private theorem k57_tsrai (j : Nat) (hj : j < 1) :
    (image.code[2300 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k57_tlow (j : Nat) (hj : j < 1) :
    (image.code[2300 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (56 + j))))) := by
  interval_cases j <;> rfl

private theorem k57_thigh (j : Nat) (hj : j < 1) :
    (image.code[2300 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (56 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k57_bump (i : Nat) (hi : i < 7) :
    (image.code[2069 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 56` body: 6 eight-row windows from code offset 2308, then 8 tail row(s). -/

private theorem k56_ld (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2308 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (56 * j)) - 32 * 56)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k56_srai (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2308 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k56_low (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2308 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k56_high (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2308 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 56` tail: 8 row(s) from code offset 2506, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k56_tld (j : Nat) (hj : j < 8) :
    (image.code[2506 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (56 * j)) - 32 * 56)))) := by
  interval_cases j <;> rfl

private theorem k56_tsrai (j : Nat) (hj : j < 8) :
    (image.code[2506 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k56_tlow (j : Nat) (hj : j < 8) :
    (image.code[2506 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (48 + j))))) := by
  interval_cases j <;> rfl

private theorem k56_thigh (j : Nat) (hj : j < 8) :
    (image.code[2506 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (48 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k56_bump (i : Nat) (hi : i < 6) :
    (image.code[2308 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 55` body: 6 eight-row windows from code offset 2542, then 7 tail row(s). -/

private theorem k55_ld (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2542 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (55 * j)) - 32 * 55)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k55_srai (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2542 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k55_low (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2542 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k55_high (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2542 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 55` tail: 7 row(s) from code offset 2740, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k55_tld (j : Nat) (hj : j < 7) :
    (image.code[2740 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (55 * j)) - 32 * 55)))) := by
  interval_cases j <;> rfl

private theorem k55_tsrai (j : Nat) (hj : j < 7) :
    (image.code[2740 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k55_tlow (j : Nat) (hj : j < 7) :
    (image.code[2740 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (48 + j))))) := by
  interval_cases j <;> rfl

private theorem k55_thigh (j : Nat) (hj : j < 7) :
    (image.code[2740 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (48 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k55_bump (i : Nat) (hi : i < 6) :
    (image.code[2542 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

/-! The `k = 54` body: 6 eight-row windows from code offset 2770, then 6 tail row(s). -/

private theorem k54_ld (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2770 + 33 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (54 * j)) - 32 * 54)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k54_srai (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2770 + 33 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k54_low (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2770 + 33 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (8 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem k54_high (i j : Nat) (hi : i < 6) (hj : j < 8) :
    (image.code[2770 + 33 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (8 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

/-! The `k = 54` tail: 6 row(s) from code offset 2968, no bump. Kept as their own lookup lemmas so the body proof does not spend its heartbeat budget walking the word list. -/

private theorem k54_tld (j : Nat) (hj : j < 6) :
    (image.code[2968 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (54 * j)) - 32 * 54)))) := by
  interval_cases j <;> rfl

private theorem k54_tsrai (j : Nat) (hj : j < 6) :
    (image.code[2968 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem k54_tlow (j : Nat) (hj : j < 6) :
    (image.code[2968 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (48 + j))))) := by
  interval_cases j <;> rfl

private theorem k54_thigh (j : Nat) (hj : j < 6) :
    (image.code[2968 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (48 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem k54_bump (i : Nat) (hi : i < 6) :
    (image.code[2770 + 33 * i + 32]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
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
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (dims : n ≤ 53)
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
  have dims64 : n ≤ 64 := by omega
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 53)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1104)
  let start := execInstrBr t3 (.BEQ .x5 .x0 1068)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 53)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 53 := by
    change mid.getReg .x0 + signExtend12 53 = _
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
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1104)) (by decide) at3 rfl) rfl rfl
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
    (fetch_of_code image t3 4 (.base (.BEQ .x5 .x0 1068)) (by decide) at4 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = t3.getReg r := beq_regs ..
  have t3Regs (r : Reg) : t3.getReg r = t2.getReg r := branch_regs ..
  have startMem (a : Word) : start.getMem a = s.getMem a := by
    rw [beq_mem, branch_mem, show t2.getMem a = mid.getMem a from rfl, midMem]
  have atZero : Rows n (8 * n) 0 (fun _ => False) input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [startRegs]; exact halt3
    · rw [startRegs, t3Regs, show t2.getReg .x6 = mid.getReg .x6 from rfl, midStride]
    · rw [startRegs, t3Regs, show t2.getReg .x10 = mid.getReg .x10 from rfl, midSrc, src]
      apply congrArg word; omega
    · rw [startRegs, t3Regs, show t2.getReg .x11 = mid.getReg .x11 from rfl, midDst]; exact dst
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    chain acc dims64 (by omega) (by omega) g_ld g_srai g_low g_high g_add at5 atZero 52
      (le_refl _)
  have chainRow : Rows n (8 * n) 52 (fun m => m < 52) input afterChain := by
    refine chainRow0.weaken ?_
    intro m hm
    exact Or.inr ⟨by omega, by omega⟩
  have chainPc' : afterChain.pc = word (4096 + 4 * 265) := by rw [chainPc]
  obtain ⟨hlow, hhigh⟩ := store_offsets chainRow.dst (show (52 : Nat) ≤ 63 by omega)
  obtain ⟨afterLast, lastRun, lastRow, lastPc⟩ :=
    row_body acc dims64 (show (52 : Nat) < 64 by omega)
      (show (image.code[265]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) from rfl)
      (show (image.code[265 + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)) from rfl)
      (show (image.code[265 + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * 52)))) from rfl)
      (show (image.code[265 + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * 52 + 8)))) from rfl)
      (by omega) chainPc' (walked_load chainRow.src) hlow hhigh chainRow
  have lastPc' : afterLast.pc = word (4096 + 4 * 269) := by rw [lastPc]
  let z := execInstrBr afterLast (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 270) := by change afterLast.pc + 4 = _; rw [lastPc']; rfl
  have setStatus : GuardedRuns regions image afterLast z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image afterLast 269 (.base (.ADDI .x10 .x0 0)) (by decide) lastPc' rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo chainRun |>.thenDo lastRun
    |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change afterLast.getReg .x5 = _; exact lastRow.halt
  have halted := steps.halt_success
    (fetch_of_code image z 270 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 271)
  dsimp only
  rw [show fuel = (2 + 1 + 1 + 1 + 5 * 52 + 4 + 1) + (fuel - 271 + 1) by omega, halted]
  refine ⟨rfl, fun i => lastRow.lows i ?_, fun i => lastRow.highs i ?_, by dsimp⟩
  · have := i.isLt
    by_cases h52 : i.val = 52
    · exact Or.inr h52
    · exact Or.inl (by omega)
  · have := i.isLt
    by_cases h52 : i.val = 52
    · exact Or.inr h52
    · exact Or.inl (by omega)

/-! ### Leaving the generic path

The peeled dimensions share the prologue, the peel test and the pointer bias. -/

private theorem kentry {n : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word 2)
    (hpeel : 54 ≤ n) (h64 : n ≤ 64) :
    ∃ mid, GuardedRuns regions image s mid 7 7 ∧
      mid.pc = word (4096 + 4 * 282) ∧
      mid.getReg .x5 = 1 ∧ mid.getReg .x6 = word (64 * n) ∧
      mid.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 4)) ∧
      mid.getReg .x11 = s.getReg .x11 ∧
      mid.getReg .x12 = word n ∧ (∀ a : Word, mid.getMem a = s.getMem a) := by
  obtain ⟨mid, entry, midPc, midHalt, midStride, midSrc, midDst, _, _, midCount, midMem⟩ :=
    prologue (regions := regions) pc count slot (Or.inr rfl)
  let t2 := execInstrBr mid (.ADDI .x30 .x0 53)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1104)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 53)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 53 := by
    change mid.getReg .x0 + signExtend12 53 = _
    rw [show mid.getReg .x0 = (0 : Word) from rfl]; decide
  have hx12 : t2.getReg .x12 = word n := by
    change mid.getReg .x12 = _; exact midCount.trans count
  have isPeel : (BitVec.ult (t2.getReg .x30) (t2.getReg .x12)) = true := by
    rw [hx30, hx12, ult_word (by omega) (by omega)]
    omega
  have at4 : t3.pc = word (4096 + 4 * 279) := by
    dsimp only [t3, execInstrBr]
    rw [if_pos isPeel]
    change t2.pc + signExtend13 1104 = _
    rw [at3]; decide
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1104)) (by decide) at3 rfl) rfl rfl
  have t3X5 : t3.getReg .x5 = 1 := by
    rw [branch_regs, show t2.getReg .x5 = mid.getReg .x5 from rfl, midHalt]; rfl
  have t3X10 : t3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [branch_regs, show t2.getReg .x10 = mid.getReg .x10 from rfl, midSrc]; exact src
  have t3X11 : t3.getReg .x11 = s.getReg .x11 := by
    rw [branch_regs, show t2.getReg .x11 = mid.getReg .x11 from rfl]; exact midDst
  have t3X12 : t3.getReg .x12 = word n := by rw [branch_regs]; exact hx12
  have t3Mem (a : Word) : t3.getMem a = s.getMem a := by
    rw [branch_mem, show t2.getMem a = mid.getMem a from rfl, midMem]
  obtain ⟨b2, biasRun, biasPc, biasX5, biasX6, biasX10, biasX11, biasX12, biasMem⟩ :=
    bias (n := n) (idx := 279)
      (show (image.code[279]?).bind decodeInstruction =
        some (.base (.SLLI .x6 .x12 5)) from rfl)
      (show (image.code[279 + 1]?).bind decodeInstruction =
        some (.base (.ADD .x10 .x10 .x6)) from rfl)
      (show (image.code[279 + 2]?).bind decodeInstruction =
        some (.base (.SLLI .x6 .x12 6)) from rfl)
      (by omega) at4 t3X12 t3X10
  refine ⟨b2, by simpa using entry.thenDo (e2.thenDo (e3.thenDo biasRun)), by rw [biasPc], ?_,
    biasX6, biasX10, ?_, ?_, ?_⟩
  · rw [biasX5]; exact t3X5
  · rw [biasX11]; exact t3X11
  · rw [biasX12]; exact t3X12
  · intro a; exact (biasMem a).trans (t3Mem a)

/-! ### The peeled `k = 64` body: 7 eight-row windows then 8 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k64 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 64)
    (enough : 274 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 274 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_fall (n := 64) (m := 64)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 284) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 64 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  have atZero : Rows 64 (64 * 64) 4 (fun _ => False) input e64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e64_x5]; exact midHalt
    · rw [e64_x6]; exact midX6
    · rw [e64_x10]; exact midX10
    · rw [e64_x11, midDst]; exact dst
    · intro i; rw [e64MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k64_ld k64_srai k64_low
      k64_high k64_bump e64Pc atZero 7 (le_refl _)
  have chainRow : Rows 64 (64 * 64) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 515) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k64_tld 0 (by omega)) (k64_tsrai 0 (by omega))
      (k64_tlow 0 (by omega)) (k64_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 515) from by rw [chainPc'])
      (wide_load (n := 64) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 519) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k64_tld 1 (by omega)) (k64_tsrai 1 (by omega))
      (k64_tlow 1 (by omega)) (k64_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 519) from by rw [tail0Pc'])
      (wide_load (n := 64) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 523) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 + 2 : Nat) < 64 by omega)
      (k64_tld 2 (by omega)) (k64_tsrai 2 (by omega))
      (k64_tlow 2 (by omega)) (k64_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 523) from by rw [tail1Pc'])
      (wide_load (n := 64) (u := 56) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 527) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (56 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (56 + 3 : Nat) < 64 by omega)
      (k64_tld 3 (by omega)) (k64_tsrai 3 (by omega))
      (k64_tlow 3 (by omega)) (k64_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 527) from by rw [tail2Pc'])
      (wide_load (n := 64) (u := 56) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 531) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (56 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (56 + 4 : Nat) < 64 by omega)
      (k64_tld 4 (by omega)) (k64_tsrai 4 (by omega))
      (k64_tlow 4 (by omega)) (k64_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 531) from by rw [tail3Pc'])
      (wide_load (n := 64) (u := 56) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 535) := by rw [tail4Pc]
  obtain ⟨hlow5, hhigh5⟩ := store_offsets tail4Row.dst (show (56 + 5 : Nat) ≤ 63 by omega)
  obtain ⟨tail5, tail5Run, tail5Row, tail5Pc⟩ :=
    row_body acc (by omega) (show (56 + 5 : Nat) < 64 by omega)
      (k64_tld 5 (by omega)) (k64_tsrai 5 (by omega))
      (k64_tlow 5 (by omega)) (k64_thigh 5 (by omega))
      (by omega) (show tail4.pc = word (4096 + 4 * 535) from by rw [tail4Pc'])
      (wide_load (n := 64) (u := 56) (j := 5) (by omega) (by omega) (by omega)
        tail4Row.src)
      hlow5 hhigh5 tail4Row
  have tail5Pc' : tail5.pc = word (4096 + 4 * 539) := by rw [tail5Pc]
  obtain ⟨hlow6, hhigh6⟩ := store_offsets tail5Row.dst (show (56 + 6 : Nat) ≤ 63 by omega)
  obtain ⟨tail6, tail6Run, tail6Row, tail6Pc⟩ :=
    row_body acc (by omega) (show (56 + 6 : Nat) < 64 by omega)
      (k64_tld 6 (by omega)) (k64_tsrai 6 (by omega))
      (k64_tlow 6 (by omega)) (k64_thigh 6 (by omega))
      (by omega) (show tail5.pc = word (4096 + 4 * 539) from by rw [tail5Pc'])
      (wide_load (n := 64) (u := 56) (j := 6) (by omega) (by omega) (by omega)
        tail5Row.src)
      hlow6 hhigh6 tail5Row
  have tail6Pc' : tail6.pc = word (4096 + 4 * 543) := by rw [tail6Pc]
  obtain ⟨hlow7, hhigh7⟩ := store_offsets tail6Row.dst (show (56 + 7 : Nat) ≤ 63 by omega)
  obtain ⟨tail7, tail7Run, tail7Row, tail7Pc⟩ :=
    row_body acc (by omega) (show (56 + 7 : Nat) < 64 by omega)
      (k64_tld 7 (by omega)) (k64_tsrai 7 (by omega))
      (k64_tlow 7 (by omega)) (k64_thigh 7 (by omega))
      (by omega) (show tail6.pc = word (4096 + 4 * 543) from by rw [tail6Pc'])
      (wide_load (n := 64) (u := 56) (j := 7) (by omega) (by omega) (by omega)
        tail6Row.src)
      hlow7 hhigh7 tail6Row
  have tail7Pc' : tail7.pc = word (4096 + 4 * 547) := by rw [tail7Pc]
  let z := execInstrBr tail7 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 548) := by
    change tail7.pc + 4 = _; rw [tail7Pc']; rfl
  have setStatus : GuardedRuns regions image tail7 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail7 547 (.base (.ADDI .x10 .x0 0)) (by decide) tail7Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo tail5Run |>.thenDo tail6Run |>.thenDo tail7Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail7.getReg .x5 = _; exact tail7Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 548 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 274)
  dsimp only
  rw [show fuel = (7 + 2 + 33 * 7 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 274 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail7Row.lows i ?_, fun i => tail7Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 63` body: 7 eight-row windows then 7 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k63 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 63)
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
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 63) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 63 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_fall (n := 63) (m := 63)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 551) := by rw [e63Pc0]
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
  have atZero : Rows 63 (64 * 63) 4 (fun _ => False) input e63 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e63M_x5]; exact midHalt
    · rw [e63M_x6]; exact midX6
    · rw [e63M_x10]; exact midX10
    · rw [e63M_x11, midDst]; exact dst
    · intro i; rw [e63MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k63_ld k63_srai k63_low
      k63_high k63_bump e63Pc atZero 7 (le_refl _)
  have chainRow : Rows 63 (64 * 63) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 782) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k63_tld 0 (by omega)) (k63_tsrai 0 (by omega))
      (k63_tlow 0 (by omega)) (k63_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 782) from by rw [chainPc'])
      (wide_load (n := 63) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 786) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k63_tld 1 (by omega)) (k63_tsrai 1 (by omega))
      (k63_tlow 1 (by omega)) (k63_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 786) from by rw [tail0Pc'])
      (wide_load (n := 63) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 790) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 + 2 : Nat) < 64 by omega)
      (k63_tld 2 (by omega)) (k63_tsrai 2 (by omega))
      (k63_tlow 2 (by omega)) (k63_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 790) from by rw [tail1Pc'])
      (wide_load (n := 63) (u := 56) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 794) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (56 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (56 + 3 : Nat) < 64 by omega)
      (k63_tld 3 (by omega)) (k63_tsrai 3 (by omega))
      (k63_tlow 3 (by omega)) (k63_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 794) from by rw [tail2Pc'])
      (wide_load (n := 63) (u := 56) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 798) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (56 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (56 + 4 : Nat) < 64 by omega)
      (k63_tld 4 (by omega)) (k63_tsrai 4 (by omega))
      (k63_tlow 4 (by omega)) (k63_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 798) from by rw [tail3Pc'])
      (wide_load (n := 63) (u := 56) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 802) := by rw [tail4Pc]
  obtain ⟨hlow5, hhigh5⟩ := store_offsets tail4Row.dst (show (56 + 5 : Nat) ≤ 63 by omega)
  obtain ⟨tail5, tail5Run, tail5Row, tail5Pc⟩ :=
    row_body acc (by omega) (show (56 + 5 : Nat) < 64 by omega)
      (k63_tld 5 (by omega)) (k63_tsrai 5 (by omega))
      (k63_tlow 5 (by omega)) (k63_thigh 5 (by omega))
      (by omega) (show tail4.pc = word (4096 + 4 * 802) from by rw [tail4Pc'])
      (wide_load (n := 63) (u := 56) (j := 5) (by omega) (by omega) (by omega)
        tail4Row.src)
      hlow5 hhigh5 tail4Row
  have tail5Pc' : tail5.pc = word (4096 + 4 * 806) := by rw [tail5Pc]
  obtain ⟨hlow6, hhigh6⟩ := store_offsets tail5Row.dst (show (56 + 6 : Nat) ≤ 63 by omega)
  obtain ⟨tail6, tail6Run, tail6Row, tail6Pc⟩ :=
    row_body acc (by omega) (show (56 + 6 : Nat) < 64 by omega)
      (k63_tld 6 (by omega)) (k63_tsrai 6 (by omega))
      (k63_tlow 6 (by omega)) (k63_thigh 6 (by omega))
      (by omega) (show tail5.pc = word (4096 + 4 * 806) from by rw [tail5Pc'])
      (wide_load (n := 63) (u := 56) (j := 6) (by omega) (by omega) (by omega)
        tail5Row.src)
      hlow6 hhigh6 tail5Row
  have tail6Pc' : tail6.pc = word (4096 + 4 * 810) := by rw [tail6Pc]
  let z := execInstrBr tail6 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 811) := by
    change tail6.pc + 4 = _; rw [tail6Pc']; rfl
  have setStatus : GuardedRuns regions image tail6 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail6 810 (.base (.ADDI .x10 .x0 0)) (by decide) tail6Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo tail5Run |>.thenDo tail6Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail6.getReg .x5 = _; exact tail6Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 811 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 272)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 33 * 7 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 272 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail6Row.lows i ?_, fun i => tail6Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 62` body: 7 eight-row windows then 6 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k62 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 62)
    (enough : 270 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 270 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 62) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 62 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 62) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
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
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 814) := by rw [e62Pc0]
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
  have atZero : Rows 62 (64 * 62) 4 (fun _ => False) input e62 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e62M_x5]; exact midHalt
    · rw [e62M_x6]; exact midX6
    · rw [e62M_x10]; exact midX10
    · rw [e62M_x11, midDst]; exact dst
    · intro i; rw [e62MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k62_ld k62_srai k62_low
      k62_high k62_bump e62Pc atZero 7 (le_refl _)
  have chainRow : Rows 62 (64 * 62) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1045) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k62_tld 0 (by omega)) (k62_tsrai 0 (by omega))
      (k62_tlow 0 (by omega)) (k62_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 1045) from by rw [chainPc'])
      (wide_load (n := 62) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1049) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k62_tld 1 (by omega)) (k62_tsrai 1 (by omega))
      (k62_tlow 1 (by omega)) (k62_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 1049) from by rw [tail0Pc'])
      (wide_load (n := 62) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1053) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 + 2 : Nat) < 64 by omega)
      (k62_tld 2 (by omega)) (k62_tsrai 2 (by omega))
      (k62_tlow 2 (by omega)) (k62_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 1053) from by rw [tail1Pc'])
      (wide_load (n := 62) (u := 56) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 1057) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (56 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (56 + 3 : Nat) < 64 by omega)
      (k62_tld 3 (by omega)) (k62_tsrai 3 (by omega))
      (k62_tlow 3 (by omega)) (k62_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 1057) from by rw [tail2Pc'])
      (wide_load (n := 62) (u := 56) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 1061) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (56 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (56 + 4 : Nat) < 64 by omega)
      (k62_tld 4 (by omega)) (k62_tsrai 4 (by omega))
      (k62_tlow 4 (by omega)) (k62_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 1061) from by rw [tail3Pc'])
      (wide_load (n := 62) (u := 56) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 1065) := by rw [tail4Pc]
  obtain ⟨hlow5, hhigh5⟩ := store_offsets tail4Row.dst (show (56 + 5 : Nat) ≤ 63 by omega)
  obtain ⟨tail5, tail5Run, tail5Row, tail5Pc⟩ :=
    row_body acc (by omega) (show (56 + 5 : Nat) < 64 by omega)
      (k62_tld 5 (by omega)) (k62_tsrai 5 (by omega))
      (k62_tlow 5 (by omega)) (k62_thigh 5 (by omega))
      (by omega) (show tail4.pc = word (4096 + 4 * 1065) from by rw [tail4Pc'])
      (wide_load (n := 62) (u := 56) (j := 5) (by omega) (by omega) (by omega)
        tail4Row.src)
      hlow5 hhigh5 tail4Row
  have tail5Pc' : tail5.pc = word (4096 + 4 * 1069) := by rw [tail5Pc]
  let z := execInstrBr tail5 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1070) := by
    change tail5.pc + 4 = _; rw [tail5Pc']; rfl
  have setStatus : GuardedRuns regions image tail5 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail5 1069 (.base (.ADDI .x10 .x0 0)) (by decide) tail5Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo tail5Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail5.getReg .x5 = _; exact tail5Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1070 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 270)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 33 * 7 + 4 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 270 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail5Row.lows i ?_, fun i => tail5Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 61` body: 7 eight-row windows then 5 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k61 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 61)
    (enough : 268 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 268 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 61) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 61 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 61) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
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
    ktest_taken (n := 61) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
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
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1073) := by rw [e61Pc0]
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
  have atZero : Rows 61 (64 * 61) 4 (fun _ => False) input e61 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e61M_x5]; exact midHalt
    · rw [e61M_x6]; exact midX6
    · rw [e61M_x10]; exact midX10
    · rw [e61M_x11, midDst]; exact dst
    · intro i; rw [e61MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k61_ld k61_srai k61_low
      k61_high k61_bump e61Pc atZero 7 (le_refl _)
  have chainRow : Rows 61 (64 * 61) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1304) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k61_tld 0 (by omega)) (k61_tsrai 0 (by omega))
      (k61_tlow 0 (by omega)) (k61_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 1304) from by rw [chainPc'])
      (wide_load (n := 61) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1308) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k61_tld 1 (by omega)) (k61_tsrai 1 (by omega))
      (k61_tlow 1 (by omega)) (k61_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 1308) from by rw [tail0Pc'])
      (wide_load (n := 61) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1312) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 + 2 : Nat) < 64 by omega)
      (k61_tld 2 (by omega)) (k61_tsrai 2 (by omega))
      (k61_tlow 2 (by omega)) (k61_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 1312) from by rw [tail1Pc'])
      (wide_load (n := 61) (u := 56) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 1316) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (56 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (56 + 3 : Nat) < 64 by omega)
      (k61_tld 3 (by omega)) (k61_tsrai 3 (by omega))
      (k61_tlow 3 (by omega)) (k61_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 1316) from by rw [tail2Pc'])
      (wide_load (n := 61) (u := 56) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 1320) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (56 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (56 + 4 : Nat) < 64 by omega)
      (k61_tld 4 (by omega)) (k61_tsrai 4 (by omega))
      (k61_tlow 4 (by omega)) (k61_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 1320) from by rw [tail3Pc'])
      (wide_load (n := 61) (u := 56) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 1324) := by rw [tail4Pc]
  let z := execInstrBr tail4 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1325) := by
    change tail4.pc + 4 = _; rw [tail4Pc']; rfl
  have setStatus : GuardedRuns regions image tail4 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail4 1324 (.base (.ADDI .x10 .x0 0)) (by decide) tail4Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail4.getReg .x5 = _; exact tail4Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1325 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 268)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 33 * 7 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 268 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail4Row.lows i ?_, fun i => tail4Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 60` body: 7 eight-row windows then 4 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k60 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 60)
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
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 60) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 60 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 60) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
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
    ktest_taken (n := 60) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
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
    ktest_taken (n := 60) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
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
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1328) := by rw [e60Pc0]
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
  have atZero : Rows 60 (64 * 60) 4 (fun _ => False) input e60 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e60M_x5]; exact midHalt
    · rw [e60M_x6]; exact midX6
    · rw [e60M_x10]; exact midX10
    · rw [e60M_x11, midDst]; exact dst
    · intro i; rw [e60MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k60_ld k60_srai k60_low
      k60_high k60_bump e60Pc atZero 7 (le_refl _)
  have chainRow : Rows 60 (64 * 60) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1559) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k60_tld 0 (by omega)) (k60_tsrai 0 (by omega))
      (k60_tlow 0 (by omega)) (k60_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 1559) from by rw [chainPc'])
      (wide_load (n := 60) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1563) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k60_tld 1 (by omega)) (k60_tsrai 1 (by omega))
      (k60_tlow 1 (by omega)) (k60_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 1563) from by rw [tail0Pc'])
      (wide_load (n := 60) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1567) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 + 2 : Nat) < 64 by omega)
      (k60_tld 2 (by omega)) (k60_tsrai 2 (by omega))
      (k60_tlow 2 (by omega)) (k60_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 1567) from by rw [tail1Pc'])
      (wide_load (n := 60) (u := 56) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 1571) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (56 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (56 + 3 : Nat) < 64 by omega)
      (k60_tld 3 (by omega)) (k60_tsrai 3 (by omega))
      (k60_tlow 3 (by omega)) (k60_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 1571) from by rw [tail2Pc'])
      (wide_load (n := 60) (u := 56) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 1575) := by rw [tail3Pc]
  let z := execInstrBr tail3 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1576) := by
    change tail3.pc + 4 = _; rw [tail3Pc']; rfl
  have setStatus : GuardedRuns regions image tail3 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail3 1575 (.base (.ADDI .x10 .x0 0)) (by decide) tail3Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail3.getReg .x5 = _; exact tail3Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1576 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 266)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 33 * 7 + 4 + 4 + 4 + 4 + 1) + (fuel - 266 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail3Row.lows i ?_, fun i => tail3Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 59` body: 7 eight-row windows then 3 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k59 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 59)
    (enough : 264 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 264 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 59) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 59 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 59) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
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
    ktest_taken (n := 59) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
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
    ktest_taken (n := 59) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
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
    ktest_taken (n := 59) (m := 60) (tgt := 1577)
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1577) := by rw [e60Pc0]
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
      (show (image.code[1577]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1577 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 984)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1579) := by rw [e59Pc0]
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
  have atZero : Rows 59 (64 * 59) 4 (fun _ => False) input e59 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e59M_x5]; exact midHalt
    · rw [e59M_x6]; exact midX6
    · rw [e59M_x10]; exact midX10
    · rw [e59M_x11, midDst]; exact dst
    · intro i; rw [e59MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k59_ld k59_srai k59_low
      k59_high k59_bump e59Pc atZero 7 (le_refl _)
  have chainRow : Rows 59 (64 * 59) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 1810) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k59_tld 0 (by omega)) (k59_tsrai 0 (by omega))
      (k59_tlow 0 (by omega)) (k59_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 1810) from by rw [chainPc'])
      (wide_load (n := 59) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 1814) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k59_tld 1 (by omega)) (k59_tsrai 1 (by omega))
      (k59_tlow 1 (by omega)) (k59_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 1814) from by rw [tail0Pc'])
      (wide_load (n := 59) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 1818) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (56 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (56 + 2 : Nat) < 64 by omega)
      (k59_tld 2 (by omega)) (k59_tsrai 2 (by omega))
      (k59_tlow 2 (by omega)) (k59_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 1818) from by rw [tail1Pc'])
      (wide_load (n := 59) (u := 56) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 1822) := by rw [tail2Pc]
  let z := execInstrBr tail2 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 1823) := by
    change tail2.pc + 4 = _; rw [tail2Pc']; rfl
  have setStatus : GuardedRuns regions image tail2 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail2 1822 (.base (.ADDI .x10 .x0 0)) (by decide) tail2Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail2.getReg .x5 = _; exact tail2Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 1823 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 264)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 2 + 33 * 7 + 4 + 4 + 4 + 1) + (fuel - 264 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail2Row.lows i ?_, fun i => tail2Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 58` body: 7 eight-row windows then 2 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k58 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 58)
    (enough : 262 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 262 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 58) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 58 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 58) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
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
    ktest_taken (n := 58) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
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
    ktest_taken (n := 58) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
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
    ktest_taken (n := 58) (m := 60) (tgt := 1577)
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1577) := by rw [e60Pc0]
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
    ktest_taken (n := 58) (m := 59) (tgt := 1824)
      (show (image.code[1577]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1577 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 984)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1824) := by rw [e59Pc0]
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
      (show (image.code[1824]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1824 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 968)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 1826) := by rw [e58Pc0]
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
  have atZero : Rows 58 (64 * 58) 4 (fun _ => False) input e58 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e58M_x5]; exact midHalt
    · rw [e58M_x6]; exact midX6
    · rw [e58M_x10]; exact midX10
    · rw [e58M_x11, midDst]; exact dst
    · intro i; rw [e58MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k58_ld k58_srai k58_low
      k58_high k58_bump e58Pc atZero 7 (le_refl _)
  have chainRow : Rows 58 (64 * 58) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2057) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k58_tld 0 (by omega)) (k58_tsrai 0 (by omega))
      (k58_tlow 0 (by omega)) (k58_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 2057) from by rw [chainPc'])
      (wide_load (n := 58) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2061) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (56 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (56 + 1 : Nat) < 64 by omega)
      (k58_tld 1 (by omega)) (k58_tsrai 1 (by omega))
      (k58_tlow 1 (by omega)) (k58_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 2061) from by rw [tail0Pc'])
      (wide_load (n := 58) (u := 56) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 2065) := by rw [tail1Pc]
  let z := execInstrBr tail1 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2066) := by
    change tail1.pc + 4 = _; rw [tail1Pc']; rfl
  have setStatus : GuardedRuns regions image tail1 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail1 2065 (.base (.ADDI .x10 .x0 0)) (by decide) tail1Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail1.getReg .x5 = _; exact tail1Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2066 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 262)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 33 * 7 + 4 + 4 + 1) + (fuel - 262 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail1Row.lows i ?_, fun i => tail1Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 57` body: 7 eight-row windows then 1 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k57 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 57)
    (enough : 260 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 260 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 57) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 57 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 57) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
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
    ktest_taken (n := 57) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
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
    ktest_taken (n := 57) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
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
    ktest_taken (n := 57) (m := 60) (tgt := 1577)
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1577) := by rw [e60Pc0]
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
    ktest_taken (n := 57) (m := 59) (tgt := 1824)
      (show (image.code[1577]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1577 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 984)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1824) := by rw [e59Pc0]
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
    ktest_taken (n := 57) (m := 58) (tgt := 2067)
      (show (image.code[1824]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1824 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 968)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 2067) := by rw [e58Pc0]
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
  obtain ⟨e57, e57Run, e57Pc0, e57_x5, e57_x6, e57_x10, e57_x11, e57X12,
      e57Mem⟩ :=
    ktest_fall (n := 57) (m := 57)
      (show (image.code[2067]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 57)) from rfl)
      (show (image.code[2067 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 952)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e58Pc e58Count
  have e57Pc : e57.pc = word (4096 + 4 * 2069) := by rw [e57Pc0]
  have e57Count : e57.getReg .x12 = word 57 := e57X12.trans e58Count
  have e57MemS (a : Word) : e57.getMem a = s.getMem a :=
    (e57Mem a).trans (e58MemS a)
  have e57M_x5 : e57.getReg .x5 = mid.getReg .x5 :=
    e57_x5.trans e58M_x5
  have e57M_x6 : e57.getReg .x6 = mid.getReg .x6 :=
    e57_x6.trans e58M_x6
  have e57M_x10 : e57.getReg .x10 = mid.getReg .x10 :=
    e57_x10.trans e58M_x10
  have e57M_x11 : e57.getReg .x11 = mid.getReg .x11 :=
    e57_x11.trans e58M_x11
  have atZero : Rows 57 (64 * 57) 4 (fun _ => False) input e57 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e57M_x5]; exact midHalt
    · rw [e57M_x6]; exact midX6
    · rw [e57M_x10]; exact midX10
    · rw [e57M_x11, midDst]; exact dst
    · intro i; rw [e57MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k57_ld k57_srai k57_low
      k57_high k57_bump e57Pc atZero 7 (le_refl _)
  have chainRow : Rows 57 (64 * 57) (56 + 4) (fun m => m < 56) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2300) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (56 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (56 + 0 : Nat) < 64 by omega)
      (k57_tld 0 (by omega)) (k57_tsrai 0 (by omega))
      (k57_tlow 0 (by omega)) (k57_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 2300) from by rw [chainPc'])
      (wide_load (n := 57) (u := 56) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2304) := by rw [tail0Pc]
  let z := execInstrBr tail0 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2305) := by
    change tail0.pc + 4 = _; rw [tail0Pc']; rfl
  have setStatus : GuardedRuns regions image tail0 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail0 2304 (.base (.ADDI .x10 .x0 0)) (by decide) tail0Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo e57Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail0.getReg .x5 = _; exact tail0Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2305 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 260)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 33 * 7 + 4 + 1) + (fuel - 260 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail0Row.lows i ?_, fun i => tail0Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 56` body: 6 eight-row windows then 8 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k56 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 56)
    (enough : 257 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 257 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 56) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 56 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 56) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 56 := e63X12.trans e64Count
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
    ktest_taken (n := 56) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 56 := e62X12.trans e63Count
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
    ktest_taken (n := 56) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 56 := e61X12.trans e62Count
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
    ktest_taken (n := 56) (m := 60) (tgt := 1577)
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1577) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 56 := e60X12.trans e61Count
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
    ktest_taken (n := 56) (m := 59) (tgt := 1824)
      (show (image.code[1577]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1577 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 984)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1824) := by rw [e59Pc0]
  have e59Count : e59.getReg .x12 = word 56 := e59X12.trans e60Count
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
    ktest_taken (n := 56) (m := 58) (tgt := 2067)
      (show (image.code[1824]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1824 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 968)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 2067) := by rw [e58Pc0]
  have e58Count : e58.getReg .x12 = word 56 := e58X12.trans e59Count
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
  obtain ⟨e57, e57Run, e57Pc0, e57_x5, e57_x6, e57_x10, e57_x11, e57X12,
      e57Mem⟩ :=
    ktest_taken (n := 56) (m := 57) (tgt := 2306)
      (show (image.code[2067]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 57)) from rfl)
      (show (image.code[2067 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 952)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e58Pc e58Count
  have e57Pc : e57.pc = word (4096 + 4 * 2306) := by rw [e57Pc0]
  have e57Count : e57.getReg .x12 = word 56 := e57X12.trans e58Count
  have e57MemS (a : Word) : e57.getMem a = s.getMem a :=
    (e57Mem a).trans (e58MemS a)
  have e57M_x5 : e57.getReg .x5 = mid.getReg .x5 :=
    e57_x5.trans e58M_x5
  have e57M_x6 : e57.getReg .x6 = mid.getReg .x6 :=
    e57_x6.trans e58M_x6
  have e57M_x10 : e57.getReg .x10 = mid.getReg .x10 :=
    e57_x10.trans e58M_x10
  have e57M_x11 : e57.getReg .x11 = mid.getReg .x11 :=
    e57_x11.trans e58M_x11
  obtain ⟨e56, e56Run, e56Pc0, e56_x5, e56_x6, e56_x10, e56_x11, e56X12,
      e56Mem⟩ :=
    ktest_fall (n := 56) (m := 56)
      (show (image.code[2306]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 56)) from rfl)
      (show (image.code[2306 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 932)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e57Pc e57Count
  have e56Pc : e56.pc = word (4096 + 4 * 2308) := by rw [e56Pc0]
  have e56Count : e56.getReg .x12 = word 56 := e56X12.trans e57Count
  have e56MemS (a : Word) : e56.getMem a = s.getMem a :=
    (e56Mem a).trans (e57MemS a)
  have e56M_x5 : e56.getReg .x5 = mid.getReg .x5 :=
    e56_x5.trans e57M_x5
  have e56M_x6 : e56.getReg .x6 = mid.getReg .x6 :=
    e56_x6.trans e57M_x6
  have e56M_x10 : e56.getReg .x10 = mid.getReg .x10 :=
    e56_x10.trans e57M_x10
  have e56M_x11 : e56.getReg .x11 = mid.getReg .x11 :=
    e56_x11.trans e57M_x11
  have atZero : Rows 56 (64 * 56) 4 (fun _ => False) input e56 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e56M_x5]; exact midHalt
    · rw [e56M_x6]; exact midX6
    · rw [e56M_x10]; exact midX10
    · rw [e56M_x11, midDst]; exact dst
    · intro i; rw [e56MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k56_ld k56_srai k56_low
      k56_high k56_bump e56Pc atZero 6 (le_refl _)
  have chainRow : Rows 56 (64 * 56) (48 + 4) (fun m => m < 48) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2506) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (48 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (48 + 0 : Nat) < 64 by omega)
      (k56_tld 0 (by omega)) (k56_tsrai 0 (by omega))
      (k56_tlow 0 (by omega)) (k56_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 2506) from by rw [chainPc'])
      (wide_load (n := 56) (u := 48) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2510) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (48 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (48 + 1 : Nat) < 64 by omega)
      (k56_tld 1 (by omega)) (k56_tsrai 1 (by omega))
      (k56_tlow 1 (by omega)) (k56_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 2510) from by rw [tail0Pc'])
      (wide_load (n := 56) (u := 48) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 2514) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (48 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (48 + 2 : Nat) < 64 by omega)
      (k56_tld 2 (by omega)) (k56_tsrai 2 (by omega))
      (k56_tlow 2 (by omega)) (k56_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 2514) from by rw [tail1Pc'])
      (wide_load (n := 56) (u := 48) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 2518) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (48 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (48 + 3 : Nat) < 64 by omega)
      (k56_tld 3 (by omega)) (k56_tsrai 3 (by omega))
      (k56_tlow 3 (by omega)) (k56_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 2518) from by rw [tail2Pc'])
      (wide_load (n := 56) (u := 48) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 2522) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (48 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (48 + 4 : Nat) < 64 by omega)
      (k56_tld 4 (by omega)) (k56_tsrai 4 (by omega))
      (k56_tlow 4 (by omega)) (k56_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 2522) from by rw [tail3Pc'])
      (wide_load (n := 56) (u := 48) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 2526) := by rw [tail4Pc]
  obtain ⟨hlow5, hhigh5⟩ := store_offsets tail4Row.dst (show (48 + 5 : Nat) ≤ 63 by omega)
  obtain ⟨tail5, tail5Run, tail5Row, tail5Pc⟩ :=
    row_body acc (by omega) (show (48 + 5 : Nat) < 64 by omega)
      (k56_tld 5 (by omega)) (k56_tsrai 5 (by omega))
      (k56_tlow 5 (by omega)) (k56_thigh 5 (by omega))
      (by omega) (show tail4.pc = word (4096 + 4 * 2526) from by rw [tail4Pc'])
      (wide_load (n := 56) (u := 48) (j := 5) (by omega) (by omega) (by omega)
        tail4Row.src)
      hlow5 hhigh5 tail4Row
  have tail5Pc' : tail5.pc = word (4096 + 4 * 2530) := by rw [tail5Pc]
  obtain ⟨hlow6, hhigh6⟩ := store_offsets tail5Row.dst (show (48 + 6 : Nat) ≤ 63 by omega)
  obtain ⟨tail6, tail6Run, tail6Row, tail6Pc⟩ :=
    row_body acc (by omega) (show (48 + 6 : Nat) < 64 by omega)
      (k56_tld 6 (by omega)) (k56_tsrai 6 (by omega))
      (k56_tlow 6 (by omega)) (k56_thigh 6 (by omega))
      (by omega) (show tail5.pc = word (4096 + 4 * 2530) from by rw [tail5Pc'])
      (wide_load (n := 56) (u := 48) (j := 6) (by omega) (by omega) (by omega)
        tail5Row.src)
      hlow6 hhigh6 tail5Row
  have tail6Pc' : tail6.pc = word (4096 + 4 * 2534) := by rw [tail6Pc]
  obtain ⟨hlow7, hhigh7⟩ := store_offsets tail6Row.dst (show (48 + 7 : Nat) ≤ 63 by omega)
  obtain ⟨tail7, tail7Run, tail7Row, tail7Pc⟩ :=
    row_body acc (by omega) (show (48 + 7 : Nat) < 64 by omega)
      (k56_tld 7 (by omega)) (k56_tsrai 7 (by omega))
      (k56_tlow 7 (by omega)) (k56_thigh 7 (by omega))
      (by omega) (show tail6.pc = word (4096 + 4 * 2534) from by rw [tail6Pc'])
      (wide_load (n := 56) (u := 48) (j := 7) (by omega) (by omega) (by omega)
        tail6Row.src)
      hlow7 hhigh7 tail6Row
  have tail7Pc' : tail7.pc = word (4096 + 4 * 2538) := by rw [tail7Pc]
  let z := execInstrBr tail7 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2539) := by
    change tail7.pc + 4 = _; rw [tail7Pc']; rfl
  have setStatus : GuardedRuns regions image tail7 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail7 2538 (.base (.ADDI .x10 .x0 0)) (by decide) tail7Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo e57Run |>.thenDo e56Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo tail5Run |>.thenDo tail6Run |>.thenDo tail7Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail7.getReg .x5 = _; exact tail7Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2539 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 257)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 33 * 6 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 257 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail7Row.lows i ?_, fun i => tail7Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 55` body: 6 eight-row windows then 7 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k55 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 55)
    (enough : 255 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 255 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 55) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 55 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 55) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 55 := e63X12.trans e64Count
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
    ktest_taken (n := 55) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 55 := e62X12.trans e63Count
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
    ktest_taken (n := 55) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 55 := e61X12.trans e62Count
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
    ktest_taken (n := 55) (m := 60) (tgt := 1577)
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1577) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 55 := e60X12.trans e61Count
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
    ktest_taken (n := 55) (m := 59) (tgt := 1824)
      (show (image.code[1577]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1577 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 984)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1824) := by rw [e59Pc0]
  have e59Count : e59.getReg .x12 = word 55 := e59X12.trans e60Count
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
    ktest_taken (n := 55) (m := 58) (tgt := 2067)
      (show (image.code[1824]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1824 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 968)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 2067) := by rw [e58Pc0]
  have e58Count : e58.getReg .x12 = word 55 := e58X12.trans e59Count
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
  obtain ⟨e57, e57Run, e57Pc0, e57_x5, e57_x6, e57_x10, e57_x11, e57X12,
      e57Mem⟩ :=
    ktest_taken (n := 55) (m := 57) (tgt := 2306)
      (show (image.code[2067]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 57)) from rfl)
      (show (image.code[2067 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 952)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e58Pc e58Count
  have e57Pc : e57.pc = word (4096 + 4 * 2306) := by rw [e57Pc0]
  have e57Count : e57.getReg .x12 = word 55 := e57X12.trans e58Count
  have e57MemS (a : Word) : e57.getMem a = s.getMem a :=
    (e57Mem a).trans (e58MemS a)
  have e57M_x5 : e57.getReg .x5 = mid.getReg .x5 :=
    e57_x5.trans e58M_x5
  have e57M_x6 : e57.getReg .x6 = mid.getReg .x6 :=
    e57_x6.trans e58M_x6
  have e57M_x10 : e57.getReg .x10 = mid.getReg .x10 :=
    e57_x10.trans e58M_x10
  have e57M_x11 : e57.getReg .x11 = mid.getReg .x11 :=
    e57_x11.trans e58M_x11
  obtain ⟨e56, e56Run, e56Pc0, e56_x5, e56_x6, e56_x10, e56_x11, e56X12,
      e56Mem⟩ :=
    ktest_taken (n := 55) (m := 56) (tgt := 2540)
      (show (image.code[2306]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 56)) from rfl)
      (show (image.code[2306 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 932)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e57Pc e57Count
  have e56Pc : e56.pc = word (4096 + 4 * 2540) := by rw [e56Pc0]
  have e56Count : e56.getReg .x12 = word 55 := e56X12.trans e57Count
  have e56MemS (a : Word) : e56.getMem a = s.getMem a :=
    (e56Mem a).trans (e57MemS a)
  have e56M_x5 : e56.getReg .x5 = mid.getReg .x5 :=
    e56_x5.trans e57M_x5
  have e56M_x6 : e56.getReg .x6 = mid.getReg .x6 :=
    e56_x6.trans e57M_x6
  have e56M_x10 : e56.getReg .x10 = mid.getReg .x10 :=
    e56_x10.trans e57M_x10
  have e56M_x11 : e56.getReg .x11 = mid.getReg .x11 :=
    e56_x11.trans e57M_x11
  obtain ⟨e55, e55Run, e55Pc0, e55_x5, e55_x6, e55_x10, e55_x11, e55X12,
      e55Mem⟩ :=
    ktest_fall (n := 55) (m := 55)
      (show (image.code[2540]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 55)) from rfl)
      (show (image.code[2540 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 916)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega)
      e56Pc e56Count
  have e55Pc : e55.pc = word (4096 + 4 * 2542) := by rw [e55Pc0]
  have e55Count : e55.getReg .x12 = word 55 := e55X12.trans e56Count
  have e55MemS (a : Word) : e55.getMem a = s.getMem a :=
    (e55Mem a).trans (e56MemS a)
  have e55M_x5 : e55.getReg .x5 = mid.getReg .x5 :=
    e55_x5.trans e56M_x5
  have e55M_x6 : e55.getReg .x6 = mid.getReg .x6 :=
    e55_x6.trans e56M_x6
  have e55M_x10 : e55.getReg .x10 = mid.getReg .x10 :=
    e55_x10.trans e56M_x10
  have e55M_x11 : e55.getReg .x11 = mid.getReg .x11 :=
    e55_x11.trans e56M_x11
  have atZero : Rows 55 (64 * 55) 4 (fun _ => False) input e55 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e55M_x5]; exact midHalt
    · rw [e55M_x6]; exact midX6
    · rw [e55M_x10]; exact midX10
    · rw [e55M_x11, midDst]; exact dst
    · intro i; rw [e55MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k55_ld k55_srai k55_low
      k55_high k55_bump e55Pc atZero 6 (le_refl _)
  have chainRow : Rows 55 (64 * 55) (48 + 4) (fun m => m < 48) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2740) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (48 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (48 + 0 : Nat) < 64 by omega)
      (k55_tld 0 (by omega)) (k55_tsrai 0 (by omega))
      (k55_tlow 0 (by omega)) (k55_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 2740) from by rw [chainPc'])
      (wide_load (n := 55) (u := 48) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2744) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (48 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (48 + 1 : Nat) < 64 by omega)
      (k55_tld 1 (by omega)) (k55_tsrai 1 (by omega))
      (k55_tlow 1 (by omega)) (k55_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 2744) from by rw [tail0Pc'])
      (wide_load (n := 55) (u := 48) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 2748) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (48 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (48 + 2 : Nat) < 64 by omega)
      (k55_tld 2 (by omega)) (k55_tsrai 2 (by omega))
      (k55_tlow 2 (by omega)) (k55_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 2748) from by rw [tail1Pc'])
      (wide_load (n := 55) (u := 48) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 2752) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (48 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (48 + 3 : Nat) < 64 by omega)
      (k55_tld 3 (by omega)) (k55_tsrai 3 (by omega))
      (k55_tlow 3 (by omega)) (k55_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 2752) from by rw [tail2Pc'])
      (wide_load (n := 55) (u := 48) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 2756) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (48 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (48 + 4 : Nat) < 64 by omega)
      (k55_tld 4 (by omega)) (k55_tsrai 4 (by omega))
      (k55_tlow 4 (by omega)) (k55_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 2756) from by rw [tail3Pc'])
      (wide_load (n := 55) (u := 48) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 2760) := by rw [tail4Pc]
  obtain ⟨hlow5, hhigh5⟩ := store_offsets tail4Row.dst (show (48 + 5 : Nat) ≤ 63 by omega)
  obtain ⟨tail5, tail5Run, tail5Row, tail5Pc⟩ :=
    row_body acc (by omega) (show (48 + 5 : Nat) < 64 by omega)
      (k55_tld 5 (by omega)) (k55_tsrai 5 (by omega))
      (k55_tlow 5 (by omega)) (k55_thigh 5 (by omega))
      (by omega) (show tail4.pc = word (4096 + 4 * 2760) from by rw [tail4Pc'])
      (wide_load (n := 55) (u := 48) (j := 5) (by omega) (by omega) (by omega)
        tail4Row.src)
      hlow5 hhigh5 tail4Row
  have tail5Pc' : tail5.pc = word (4096 + 4 * 2764) := by rw [tail5Pc]
  obtain ⟨hlow6, hhigh6⟩ := store_offsets tail5Row.dst (show (48 + 6 : Nat) ≤ 63 by omega)
  obtain ⟨tail6, tail6Run, tail6Row, tail6Pc⟩ :=
    row_body acc (by omega) (show (48 + 6 : Nat) < 64 by omega)
      (k55_tld 6 (by omega)) (k55_tsrai 6 (by omega))
      (k55_tlow 6 (by omega)) (k55_thigh 6 (by omega))
      (by omega) (show tail5.pc = word (4096 + 4 * 2764) from by rw [tail5Pc'])
      (wide_load (n := 55) (u := 48) (j := 6) (by omega) (by omega) (by omega)
        tail5Row.src)
      hlow6 hhigh6 tail5Row
  have tail6Pc' : tail6.pc = word (4096 + 4 * 2768) := by rw [tail6Pc]
  let z := execInstrBr tail6 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2769) := by
    change tail6.pc + 4 = _; rw [tail6Pc']; rfl
  have setStatus : GuardedRuns regions image tail6 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail6 2768 (.base (.ADDI .x10 .x0 0)) (by decide) tail6Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo e57Run |>.thenDo e56Run |>.thenDo e55Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo tail5Run |>.thenDo tail6Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail6.getReg .x5 = _; exact tail6Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2769 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 255)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 33 * 6 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 255 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail6Row.lows i ?_, fun i => tail6Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The peeled `k = 54` body: 6 eight-row windows then 6 tail row(s) -/

set_option maxHeartbeats 2000000 in
private theorem execute_k54 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 54)
    (enough : 251 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 251 := by
  subst hn
  obtain ⟨mid, entry, midPc, midHalt, midX6, midX10, midDst, midCount, midMem⟩ :=
    kentry (regions := regions) pc src count slot (by omega) (by omega)
  obtain ⟨e64, e64Run, e64Pc0, e64_x5, e64_x6, e64_x10, e64_x11, e64X12,
      e64Mem⟩ :=
    ktest_taken (n := 54) (m := 64) (tgt := 549)
      (show (image.code[282]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 64)) from rfl)
      (show (image.code[282 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1064)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      midPc midCount
  have e64Pc : e64.pc = word (4096 + 4 * 549) := by rw [e64Pc0]
  have e64Count : e64.getReg .x12 = word 54 := e64X12.trans midCount
  have e64MemS (a : Word) : e64.getMem a = s.getMem a :=
    (e64Mem a).trans (midMem a)
  obtain ⟨e63, e63Run, e63Pc0, e63_x5, e63_x6, e63_x10, e63_x11, e63X12,
      e63Mem⟩ :=
    ktest_taken (n := 54) (m := 63) (tgt := 812)
      (show (image.code[549]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 63)) from rfl)
      (show (image.code[549 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1048)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e64Pc e64Count
  have e63Pc : e63.pc = word (4096 + 4 * 812) := by rw [e63Pc0]
  have e63Count : e63.getReg .x12 = word 54 := e63X12.trans e64Count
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
    ktest_taken (n := 54) (m := 62) (tgt := 1071)
      (show (image.code[812]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 62)) from rfl)
      (show (image.code[812 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1032)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e63Pc e63Count
  have e62Pc : e62.pc = word (4096 + 4 * 1071) := by rw [e62Pc0]
  have e62Count : e62.getReg .x12 = word 54 := e62X12.trans e63Count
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
    ktest_taken (n := 54) (m := 61) (tgt := 1326)
      (show (image.code[1071]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 61)) from rfl)
      (show (image.code[1071 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1016)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e62Pc e62Count
  have e61Pc : e61.pc = word (4096 + 4 * 1326) := by rw [e61Pc0]
  have e61Count : e61.getReg .x12 = word 54 := e61X12.trans e62Count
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
    ktest_taken (n := 54) (m := 60) (tgt := 1577)
      (show (image.code[1326]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 60)) from rfl)
      (show (image.code[1326 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 1000)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e61Pc e61Count
  have e60Pc : e60.pc = word (4096 + 4 * 1577) := by rw [e60Pc0]
  have e60Count : e60.getReg .x12 = word 54 := e60X12.trans e61Count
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
    ktest_taken (n := 54) (m := 59) (tgt := 1824)
      (show (image.code[1577]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 59)) from rfl)
      (show (image.code[1577 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 984)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e60Pc e60Count
  have e59Pc : e59.pc = word (4096 + 4 * 1824) := by rw [e59Pc0]
  have e59Count : e59.getReg .x12 = word 54 := e59X12.trans e60Count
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
    ktest_taken (n := 54) (m := 58) (tgt := 2067)
      (show (image.code[1824]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 58)) from rfl)
      (show (image.code[1824 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 968)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e59Pc e59Count
  have e58Pc : e58.pc = word (4096 + 4 * 2067) := by rw [e58Pc0]
  have e58Count : e58.getReg .x12 = word 54 := e58X12.trans e59Count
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
  obtain ⟨e57, e57Run, e57Pc0, e57_x5, e57_x6, e57_x10, e57_x11, e57X12,
      e57Mem⟩ :=
    ktest_taken (n := 54) (m := 57) (tgt := 2306)
      (show (image.code[2067]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 57)) from rfl)
      (show (image.code[2067 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 952)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e58Pc e58Count
  have e57Pc : e57.pc = word (4096 + 4 * 2306) := by rw [e57Pc0]
  have e57Count : e57.getReg .x12 = word 54 := e57X12.trans e58Count
  have e57MemS (a : Word) : e57.getMem a = s.getMem a :=
    (e57Mem a).trans (e58MemS a)
  have e57M_x5 : e57.getReg .x5 = mid.getReg .x5 :=
    e57_x5.trans e58M_x5
  have e57M_x6 : e57.getReg .x6 = mid.getReg .x6 :=
    e57_x6.trans e58M_x6
  have e57M_x10 : e57.getReg .x10 = mid.getReg .x10 :=
    e57_x10.trans e58M_x10
  have e57M_x11 : e57.getReg .x11 = mid.getReg .x11 :=
    e57_x11.trans e58M_x11
  obtain ⟨e56, e56Run, e56Pc0, e56_x5, e56_x6, e56_x10, e56_x11, e56X12,
      e56Mem⟩ :=
    ktest_taken (n := 54) (m := 56) (tgt := 2540)
      (show (image.code[2306]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 56)) from rfl)
      (show (image.code[2306 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 932)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e57Pc e57Count
  have e56Pc : e56.pc = word (4096 + 4 * 2540) := by rw [e56Pc0]
  have e56Count : e56.getReg .x12 = word 54 := e56X12.trans e57Count
  have e56MemS (a : Word) : e56.getMem a = s.getMem a :=
    (e56Mem a).trans (e57MemS a)
  have e56M_x5 : e56.getReg .x5 = mid.getReg .x5 :=
    e56_x5.trans e57M_x5
  have e56M_x6 : e56.getReg .x6 = mid.getReg .x6 :=
    e56_x6.trans e57M_x6
  have e56M_x10 : e56.getReg .x10 = mid.getReg .x10 :=
    e56_x10.trans e57M_x10
  have e56M_x11 : e56.getReg .x11 = mid.getReg .x11 :=
    e56_x11.trans e57M_x11
  obtain ⟨e55, e55Run, e55Pc0, e55_x5, e55_x6, e55_x10, e55_x11, e55X12,
      e55Mem⟩ :=
    ktest_taken (n := 54) (m := 55) (tgt := 2770)
      (show (image.code[2540]?).bind decodeInstruction =
        some (.base (.ADDI .x30 .x0 55)) from rfl)
      (show (image.code[2540 + 1]?).bind decodeInstruction =
        some (.base (.BLTU .x12 .x30 916)) from rfl)
      (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
      e56Pc e56Count
  have e55Pc : e55.pc = word (4096 + 4 * 2770) := by rw [e55Pc0]
  have e55Count : e55.getReg .x12 = word 54 := e55X12.trans e56Count
  have e55MemS (a : Word) : e55.getMem a = s.getMem a :=
    (e55Mem a).trans (e56MemS a)
  have e55M_x5 : e55.getReg .x5 = mid.getReg .x5 :=
    e55_x5.trans e56M_x5
  have e55M_x6 : e55.getReg .x6 = mid.getReg .x6 :=
    e55_x6.trans e56M_x6
  have e55M_x10 : e55.getReg .x10 = mid.getReg .x10 :=
    e55_x10.trans e56M_x10
  have e55M_x11 : e55.getReg .x11 = mid.getReg .x11 :=
    e55_x11.trans e56M_x11
  have atZero : Rows 54 (64 * 54) 4 (fun _ => False) input e55 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [e55M_x5]; exact midHalt
    · rw [e55M_x6]; exact midX6
    · rw [e55M_x10]; exact midX10
    · rw [e55M_x11, midDst]; exact dst
    · intro i; rw [e55MemS]; exact inputs i
  obtain ⟨afterChain, chainRun, chainRow0, chainPc⟩ :=
    wchain acc (by omega) (by omega) (by omega) (by omega) k54_ld k54_srai k54_low
      k54_high k54_bump e55Pc atZero 6 (le_refl _)
  have chainRow : Rows 54 (64 * 54) (48 + 4) (fun m => m < 48) input afterChain :=
    chainRow0
  have chainPc' : afterChain.pc = word (4096 + 4 * 2968) := by rw [chainPc]
  obtain ⟨hlow0, hhigh0⟩ := store_offsets chainRow.dst (show (48 + 0 : Nat) ≤ 63 by omega)
  obtain ⟨tail0, tail0Run, tail0Row, tail0Pc⟩ :=
    row_body acc (by omega) (show (48 + 0 : Nat) < 64 by omega)
      (k54_tld 0 (by omega)) (k54_tsrai 0 (by omega))
      (k54_tlow 0 (by omega)) (k54_thigh 0 (by omega))
      (by omega) (show afterChain.pc = word (4096 + 4 * 2968) from by rw [chainPc'])
      (wide_load (n := 54) (u := 48) (j := 0) (by omega) (by omega) (by omega)
        chainRow.src)
      hlow0 hhigh0 chainRow
  have tail0Pc' : tail0.pc = word (4096 + 4 * 2972) := by rw [tail0Pc]
  obtain ⟨hlow1, hhigh1⟩ := store_offsets tail0Row.dst (show (48 + 1 : Nat) ≤ 63 by omega)
  obtain ⟨tail1, tail1Run, tail1Row, tail1Pc⟩ :=
    row_body acc (by omega) (show (48 + 1 : Nat) < 64 by omega)
      (k54_tld 1 (by omega)) (k54_tsrai 1 (by omega))
      (k54_tlow 1 (by omega)) (k54_thigh 1 (by omega))
      (by omega) (show tail0.pc = word (4096 + 4 * 2972) from by rw [tail0Pc'])
      (wide_load (n := 54) (u := 48) (j := 1) (by omega) (by omega) (by omega)
        tail0Row.src)
      hlow1 hhigh1 tail0Row
  have tail1Pc' : tail1.pc = word (4096 + 4 * 2976) := by rw [tail1Pc]
  obtain ⟨hlow2, hhigh2⟩ := store_offsets tail1Row.dst (show (48 + 2 : Nat) ≤ 63 by omega)
  obtain ⟨tail2, tail2Run, tail2Row, tail2Pc⟩ :=
    row_body acc (by omega) (show (48 + 2 : Nat) < 64 by omega)
      (k54_tld 2 (by omega)) (k54_tsrai 2 (by omega))
      (k54_tlow 2 (by omega)) (k54_thigh 2 (by omega))
      (by omega) (show tail1.pc = word (4096 + 4 * 2976) from by rw [tail1Pc'])
      (wide_load (n := 54) (u := 48) (j := 2) (by omega) (by omega) (by omega)
        tail1Row.src)
      hlow2 hhigh2 tail1Row
  have tail2Pc' : tail2.pc = word (4096 + 4 * 2980) := by rw [tail2Pc]
  obtain ⟨hlow3, hhigh3⟩ := store_offsets tail2Row.dst (show (48 + 3 : Nat) ≤ 63 by omega)
  obtain ⟨tail3, tail3Run, tail3Row, tail3Pc⟩ :=
    row_body acc (by omega) (show (48 + 3 : Nat) < 64 by omega)
      (k54_tld 3 (by omega)) (k54_tsrai 3 (by omega))
      (k54_tlow 3 (by omega)) (k54_thigh 3 (by omega))
      (by omega) (show tail2.pc = word (4096 + 4 * 2980) from by rw [tail2Pc'])
      (wide_load (n := 54) (u := 48) (j := 3) (by omega) (by omega) (by omega)
        tail2Row.src)
      hlow3 hhigh3 tail2Row
  have tail3Pc' : tail3.pc = word (4096 + 4 * 2984) := by rw [tail3Pc]
  obtain ⟨hlow4, hhigh4⟩ := store_offsets tail3Row.dst (show (48 + 4 : Nat) ≤ 63 by omega)
  obtain ⟨tail4, tail4Run, tail4Row, tail4Pc⟩ :=
    row_body acc (by omega) (show (48 + 4 : Nat) < 64 by omega)
      (k54_tld 4 (by omega)) (k54_tsrai 4 (by omega))
      (k54_tlow 4 (by omega)) (k54_thigh 4 (by omega))
      (by omega) (show tail3.pc = word (4096 + 4 * 2984) from by rw [tail3Pc'])
      (wide_load (n := 54) (u := 48) (j := 4) (by omega) (by omega) (by omega)
        tail3Row.src)
      hlow4 hhigh4 tail3Row
  have tail4Pc' : tail4.pc = word (4096 + 4 * 2988) := by rw [tail4Pc]
  obtain ⟨hlow5, hhigh5⟩ := store_offsets tail4Row.dst (show (48 + 5 : Nat) ≤ 63 by omega)
  obtain ⟨tail5, tail5Run, tail5Row, tail5Pc⟩ :=
    row_body acc (by omega) (show (48 + 5 : Nat) < 64 by omega)
      (k54_tld 5 (by omega)) (k54_tsrai 5 (by omega))
      (k54_tlow 5 (by omega)) (k54_thigh 5 (by omega))
      (by omega) (show tail4.pc = word (4096 + 4 * 2988) from by rw [tail4Pc'])
      (wide_load (n := 54) (u := 48) (j := 5) (by omega) (by omega) (by omega)
        tail4Row.src)
      hlow5 hhigh5 tail4Row
  have tail5Pc' : tail5.pc = word (4096 + 4 * 2992) := by rw [tail5Pc]
  let z := execInstrBr tail5 (.ADDI .x10 .x0 0)
  have atZ : z.pc = word (4096 + 4 * 2993) := by
    change tail5.pc + 4 = _; rw [tail5Pc']; rfl
  have setStatus : GuardedRuns regions image tail5 z 1 1 := GuardedRuns.ordinary
    (fetch_of_code image tail5 2992 (.base (.ADDI .x10 .x0 0)) (by decide) tail5Pc' rfl) rfl rfl
  have steps := entry |>.thenDo e64Run |>.thenDo e63Run |>.thenDo e62Run |>.thenDo e61Run |>.thenDo e60Run |>.thenDo e59Run |>.thenDo e58Run |>.thenDo e57Run |>.thenDo e56Run |>.thenDo e55Run |>.thenDo chainRun |>.thenDo tail0Run |>.thenDo tail1Run |>.thenDo tail2Run |>.thenDo tail3Run |>.thenDo tail4Run |>.thenDo tail5Run |>.thenDo setStatus
  have zHalt : z.getReg .x5 = 1 := by change tail5.getReg .x5 = _; exact tail5Row.halt
  have halted := steps.halt_success
    (fetch_of_code image z 2993 (.base .ECALL) (by decide) atZ rfl) zHalt rfl (fuel - 251)
  dsimp only
  rw [show fuel = (7 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 33 * 6 + 4 + 4 + 4 + 4 + 4 + 4 + 1) + (fuel - 251 + 1) by omega, halted]
  refine ⟨rfl, fun i => tail5Row.lows i ?_, fun i => tail5Row.highs i ?_, by dsimp⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

/-! ### The one-limb path -/

set_option maxHeartbeats 1000000 in
private theorem execute_one {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : AccessOne n regions) (pos : 0 < n) (dims : n ≤ 53)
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
  let t2 := execInstrBr mid (.ADDI .x30 .x0 53)
  let t3 := execInstrBr t2 (.BLTU .x30 .x12 1104)
  let start := execInstrBr t3 (.BEQ .x5 .x0 1068)
  have at3 : t2.pc = word (4096 + 4 * 3) := by change mid.pc + 4 = _; rw [midPc]; rfl
  have e2 : GuardedRuns regions image mid t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image mid 2 (.base (.ADDI .x30 .x0 53)) (by decide) midPc rfl) rfl rfl
  have hx30 : t2.getReg .x30 = word 53 := by
    change mid.getReg .x0 + signExtend12 53 = _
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
    (fetch_of_code image t2 3 (.base (.BLTU .x30 .x12 1104)) (by decide) at3 rfl) rfl rfl
  have isOne : ((t3.getReg .x5 == t3.getReg .x0) = true) := by
    rw [show t3.getReg .x0 = (0 : Word) from rfl, branch_regs,
      show t2.getReg .x5 = mid.getReg .x5 from rfl, midHalt]
    decide
  have at5 : start.pc = word 0x143c := by
    dsimp only [start, execInstrBr]
    rw [if_pos isOne]
    change t3.pc + signExtend13 1068 = _
    rw [at4]; decide
  have e4 : GuardedRuns regions image t3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t3 4 (.base (.BEQ .x5 .x0 1068)) (by decide) at4 rfl) rfl rfl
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
  have pcLoop' : loopEnd.pc = word (4096 + 4 * 276) := by rw [pcLoop]
  let s1 := execInstrBr loopEnd (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at6 : s1.pc = word (4096 + 4 * 277) := by change loopEnd.pc + 4 = _; rw [pcLoop']; rfl
  have at7 : s2.pc = word (4096 + 4 * 278) := by change s1.pc + 4 = _; rw [at6]; rfl
  have setHalt : GuardedRuns regions image loopEnd s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image loopEnd 276 (.base (.ADDI .x5 .x0 1)) (by decide) pcLoop' rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 277 (.base (.ADDI .x10 .x0 0)) (by decide) at6 rfl) rfl rfl
  have steps := entry.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo loop |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image s2 278 (.base .ECALL) (by decide) at7 rfl) rfl rfl (fuel - (5 * n + 8))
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

/-- The two-limb paths: the generic `G` for `k ≤ 53` and one peeled straight line for each
of `k = 54, …, 64`, dispatched on the dimension register alone. The bound is
`274`, set by the `k = 64` body; the generic path costs `271`. -/
theorem run_two {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 274 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n < 64 → 33792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 274 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  rcases Nat.lt_or_ge n 54 with small | large
  · obtain ⟨succeeded, lows, highs, cycles⟩ :=
      execute_g (n := n) (fuel := W) (riscvDimensionInitial p image basis S 2251799813152769 65536)
        (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos (by omega)
        (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
        (Starter.initial_firstColumn image basis hn hp S)
    exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs,
      by rw [cycles]; omega⟩
  · have cases : n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k54 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k55 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · obtain ⟨succeeded, lows, highs, cycles⟩ :=
        execute_k56 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 2251799813152769 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h
          (by omega) rfl rfl (congrArg word base) rfl (congrArg word hl)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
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
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]⟩

/-- The one-limb copy loop. -/
theorem run_one {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (hpeel : n ≤ 53) (S : Nat) (enough : 5 * n + 8 ≤ W) (input : RiscvDimensionInput p basis)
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
