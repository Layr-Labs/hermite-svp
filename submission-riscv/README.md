This RISC-V submission claims **39,477,764 modeled cycles**. `RiscvMain.lean` proves the complete `RiscvCertificate` for the image delivered in `programs.json`: successful termination within that cycle bound and a nonzero lattice vector of length at most `sqrt(n) * abs(det(basis))^(1/n)` for every admitted input. The input family contains all nonsingular integer bases in dimensions 1 through 8 whose entry magnitudes are below `2^16`.

The program uses exact integer LLL with size-reduction parameter 1/2 and an index-dependent Lovász parameter δ_k = p_k/96 for the pair of rows k-1 and k, with p = 89, 84, 79, 74, 67, 63, 46 for k = 1..7. The test compares 96·(d_(k+1)·d_(k-1) + ν²) with p_k·d_k². Instruction 329 jumps to a 15-instruction block at the end of the image. That block extracts byte k of the packed constant 0x2E3F434A4F545900, stores it in work slot 257 through `set_word`, and returns to the multiplication call. `RiscvCandidate/IndexReduced.lean` proves the per-index invariant: for every pair index t, the leading min(k, t+1) rows are reduced at δ_t. This holds because p is nonincreasing. At termination, every row is size reduced, and each pair satisfies (p_k − 24)·‖b*_(k-1)‖² ≤ 96·‖b*_k‖². `RiscvCandidate/BaselineAlgorithm.lean` multiplies these bounds and checks 96^(n(n-1)/2) ≤ n^n·∏_(i<n) ∏_(j≤i) (p_j − 24) for n ≤ 8. That proves the challenge's length bound, together with nonzero, lattice-membership and determinant preservation, directly for this algorithm. While running, the prefix stays reduced at δ = 63/96 (p_k ≥ 63 for k ≤ 6). That gives the Gram–Schmidt ratio ‖b*_i‖² ≤ (32/13)·‖b*_(i+1)‖². The size-reduction width proofs use (32/13)^m ≤ 2^⌊(4m+2)/3⌋ for the initial coefficient width, and the coefficient-update width is 35·c + 62 bits. Every swap contracts the potential by at most 89/96, so ten swaps halve it, and 28,008 outer iterations suffice. The initialization proof sums the squares of the trailing block sizes, charging at most 140 fraction-free cell updates at the width of each pivot’s bordered Gram minors. Each basis-row update b_k −= q·b_j of the size-reduction sweep runs as one loop without calls. Instruction 215 jumps to a 62-instruction block at image index 1983. The block decodes the one-limb quotient q once, then sets row pointers for b_j and b_k and an end pointer. For each of the n coordinates it decodes the source (one limb) and the target (at most two limbs) into signed 64-bit registers with branch-free masks, computes target − q·source with one `MUL` and one `SUB`, and writes the result back canonically: sign via `SLT`, magnitude via a branch-free conditional negate, length via two `SLTU`, and both 32-bit limb cells. Then it advances both pointers. The loop body costs 44 cycles. The block ends with `x21 = n` and a jump to instruction 240, so one row costs at most 22 + 44n cycles: 374 for n = 8, instead of 8 × 70 through the previous straight-line block and `set_word` tail call. `RiscvCandidate/BRow.lean` proves the segments, the loop invariant (`BRowInv`, `browStep`, `browLoop`) and `run_reduceBasisRow`. `RiscvCandidate/MainReduceBasisFast.lean` keeps the word decoders it uses. All three divisions in a swap (the new pivot d_k' and the two later-row coefficients) call a 140-instruction exact Hensel division routine at image index 1377 instead of the generic signed long division. It skips the divisor's low zero limbs and trailing zero bits, computes the 32-bit inverse of the odd divisor part with four Newton steps, and recovers the quotient limb by limb. Instruction 1431 jumps to a 55-instruction block at image index 1832. It extracts only the E = D − a effective divisor limbs (a = number of zero low limbs). After the inverse, instruction 1457 jumps into a column (product-scanning) Hensel loop. Column c accumulates the known products q_(c−i)·d_i for 1 ≤ i ≤ min(c, E−1) into a 128-bit register pair. It then sets q_c = (R_c − S) · d_0^(−1) mod 2^32 and writes q_c straight into the destination slot. The carry (S + q_c·d_0) / 2^32 moves on to the next column. One column costs at most 32 + 12·min(c, E−1) cycles. The triangular multiply-subtract passes took 14 + 17·(Q − c) cycles per digit over the whole remainder window. The whole division now costs at most 125 + 21D + 21Q + 1 + Σ_{c<Q}(32 + 12·min(c, D−1)) cycles for divisor length D and quotient window Q. `RiscvCandidate/ExactColMath.lean` proves the column invariant low_c = R mod B^c + carry_c·B^c, and from it the quotient. `RiscvCandidate/ExactColCode.lean` proves the machine segments and the column loop. `RiscvCandidate/ExactDiv*.lean` prove it, and `RiscvCandidate/NativeSwapDivisible.lean` derives exactness of each swap division from the vendored adjacent-swap divisibility theorems. Every scaled-coefficient update of the size-reduction sweep (`ν[k][i] -= q·ν[j][i]`, instruction 242) and the final pivot update of each column (`ν[k][j] -= q·d_(j+1)`, instruction 267) jump to a fused axpy block at image index 1517. It decodes the one-limb quotient and folds the operand signs into a signed multiplier e = ±q. Instruction 1556 then jumps to an 87-instruction core at image index 2045, which computes |T| + e·|S| with a signed 64-bit carry. There is no masking: one loop covers the common prefix of the two operands (14 cycles per limb), a second covers the rest of the target (7 cycles per limb), and a third covers the rest of the source (12 cycles per limb). A second pass negates the digits in place when the final carry is negative. It runs unconditionally with a sign mask and costs 11 cycles per limb. The same pass records the end of the last nonzero digit, so no trimming loop is needed. The core then stores the top limb and writes the length and the sign σ xor (carry < 0), cleared for zero. With n = max(len T, len S), one update costs at most 80 + 25n cycles (78 + 25n for the pivot update). The original one-pass masked core cost 77 + 34n, and the multiply, subtract and copy calls cost about 550 to 840 cycles. `RiscvCandidate/AxpyMath.lean` proves the two-pass arithmetic. `RiscvCandidate/AxpyCode.lean` and `RiscvCandidate/AxpyCode2.lean` prove the machine segments and loops, including `pass1_all`, `run_p2t` and the `lastNZ` length tracking. `RiscvCandidate/AxpyRun.lean` proves the composed result, workspace effect and cycle bound. Every signed multiplication (instruction 707, reached by `jal x1` from all callers) jumps to an 86-instruction `mul64` block at image index 1626. It packs the right operand's 32-bit limb pairs into 64-bit words in the odd words of the destination slot, then runs a 64×64 schoolbook product with `MUL`/`MULHU` into the even words (one 13-instruction, 19-cycle multiply-accumulate per word pair, with a two-carry 64-bit accumulation). It unpacks each 64-bit product word in place into two 32-bit limbs, then fixes the length by testing the top limb, since the product of canonical operands of lengths l and r has length l+r or l+r−1. The sign is the xor of the operand signs, and a zero operand takes a 7-cycle exit. With WA = ⌈l/2⌉ and WB = ⌈r/2⌉, one call costs at most 38 + 21(WA+WB) + 20·WA·WB cycles, instead of 12(l+r) + 65 + (17r+13)l for the 32-bit routine. For example, it costs 202 instead of 485 for two 4-limb operands. `RiscvCandidate/MulWideMath.lean` proves the word-level schoolbook arithmetic, `RiscvCandidate/MulWideCode.lean` the machine segments and loops, and `RiscvCandidate/MulWideRun.lean` the composed result (canonical stored product, return through `x1`, registers `x1`, `x2`, `x10` and `x16`–`x31` preserved, memory unchanged outside the destination slot). `ProgramMulCall.run_mul` keeps its interface on top of it. Every signed addition and subtraction (entries 586 and 588, which set `x13` to the subtraction flag) jumps from instruction 590 to a frame-free 120-instruction `addsub64` block at image index 1712. It works on the two operand slots directly, with no stack frame and no register saves. It reads both signs and lengths and folds the subtraction flag into the right sign. If the effective signs agree, it adds the magnitudes: the longer operand comes first, a common loop runs 11 cycles per limb with the carry taken from bit 32 of a 64-bit sum, and a tail loop runs 8 cycles per limb. The final carry becomes an extra limb. If the signs differ, it subtracts the smaller magnitude from the larger and the result takes the larger operand's sign. Unequal lengths decide the order at once. Equal lengths are compared from the top limb down (6 cycles per limb), and identical magnitudes take a 3-cycle zero exit. Otherwise both operands are cut to the highest differing limb, so the subtraction never borrows out. A trim loop (5 cycles per limb) then removes leading zero limbs. One call costs at most 47 + 16·max(l, r) cycles, compared with 96 + 37·max(l, r) for the previous framed routine. `RiscvCandidate/AddSubWideMath.lean` proves the carry and borrow arithmetic, `RiscvCandidate/AddSubWideCode.lean` the machine segments and loops, and `RiscvCandidate/AddSubWideRun.lean` the composed canonical result. That result returns through `x1`, preserves every register outside `x3`–`x15` and leaves memory unchanged outside the destination slot. `ProgramAddSub.run_callable` keeps its interface on top of it. The nearest quotient q = ⌊(2a + d)/(2d)⌋ of each size-reduction column no longer forms 2a + d and 2d and calls the general signed division. Instruction 196 jumps to a 96-instruction block at image index 1887. It reads 2a (work slot 256) and d (slot 192 + index) directly. With A = |2a|, n = [a < 0] and Q = ⌊(A − n)/d⌋, the result has magnitude (Q + 1)/2 and the sign of a (`NQMath.nearest_formula`). The block normalizes the top limb of d with a five-stage branch-free leading-zero count. It forms 64-bit top windows Dt = ⌊d·2^s/B^(L−1)⌋ and Nt = ⌊A·2^s/B^(L−1)⌋, and one `DIVU` gives q̂ = ⌊Nt/Dt⌋ ∈ {Q, Q+1}. This holds because Dt ≥ 2^31 and the quotient cap gives Q ≤ 2^29. A single multiply-compare borrow chain over the L limbs of d (14 cycles per limb) decides whether A < q̂·d + n, and that test selects Q. If A has fewer limbs than d, a short path stores zero. One quotient costs at most 85 + 14L cycles, instead of two signed additions plus a long division of a dividend of about 35·index + 30 bits. `RiscvCandidate/NQMath.lean` proves the estimate, the chain comparison and the leading-zero count. `RiscvCandidate/NQCode.lean` and `RiscvCandidate/NQRun.lean` prove the machine segments, the loop and the composed `run_nqBlock`, and `MainReduceQuotient.run_nearestQuotient` keeps its interface on top of it. The execution proofs also cover input decoding, Gram matrix construction, fraction-free elimination, every reduction and swap, output serialization, and HALT.

`RiscvCandidate/Program.lean` contains the actual 2,132-word RV64IM image (8,528 bytes), with an assembly comment beside each word. `programs.json` contains the same image and no constant data. The public certificate binds the checked execution to that exact delivered image.

The division routine copies the highest dividend limbs directly into the remainder, up to one fewer limb than the divisor occupies. The division proof splits the remaining scan at the last bit before the prefix can reach the divisor’s limb width. Early iterations take the length-only comparison path with a zero quotient. The dividend limb allowance uses its own bit cap and the length implied by the quotient and divisor. The cutoff also uses the exact dividend-bit cap and, for size-reduction calls, the quotient magnitude cap at the current sweep position. A separate comparison-only allowance applies while the quotient bound rules out subtraction. The remaining iterations use separate remainder and quotient length bounds. The signed-division footer also prices its increment and copy by the quotient width.

The multiplication proof charges the clearing and normalization passes by the combined operand lengths and the schoolbook rows by the two lengths separately. The size-reduction proof bounds the active Gram–Schmidt coefficients relative to their own determinants, allowing smaller dividend and quotient widths. Each reduction sweep uses earlier rows’ half-determinant coefficient bound to limit growth of the active normalized coefficients and keep the quotient in one 32-bit limb. The squared Gram–Schmidt norm at prefix index i is at least 2^(-i), since the first squared norm is a positive integer and each successive norm is at least half its predecessor. The basis-coordinate and coefficient updates use separate bounds for their operands, including a 19-bit magnitude exponent for source basis coordinates and a 52-bit exponent during the target row sweep. The descending sweep sums a separate charge for every source column, using the width of its own leading determinant and the length of its coefficient prefix. The probe and quotient preparation also price the signed additions and comparison by the actual operand caps.

The initial squared Gram–Schmidt norm bound holds throughout the loop and gives a tighter row norm cap. The post-reduction pivot coefficient is bounded by half its determinant, which tightens the Lovász test and swap arithmetic. The later-row updates use the tighter row-norm and determinant caps when bounding each swap numerator. The swap’s signed additions and temporary copies use the same operand-specific costs. The resulting coefficients and pivot determinant also satisfy caps in the next native state, which further restricts the division cost. These widths depend on the indices of the determinants and coefficient columns read by each update.

The outer-loop proof sums the index-dependent advance costs across the run. It charges a swap at the actual pivot index, including any advance needed to recover the lost index. A weighted potential uses Hadamard’s bound separately on each initial leading Gram determinant. A swap at index k contracts that determinant by p_k/96, which limits the swaps at k to 292, 352, 367, 369, 335, 343 and 230 for k = 1..7. Its integer contraction thresholds tighten the arithmetic price as the pivot determinant shrinks. A retreat from index greater than one creates a credit for the next sweep, because the new current row has already been size-reduced at all columns it will visit. `RiscvCandidate/MainSolves.lean` combines the component bounds below.

| Component | Proved cycle bound |
| --- | ---: |
| Initialization for dimensions 2 through 8 | 643,577 |
| Complete LLL loop | 38,834,029 |
| Output and successful HALT | 158 |
| Combined bound | 39,477,764 |

Dimension one takes seven cycles. The claimed bound covers every dimension. The score is the universal bound on the fixed executor’s modeled cycles.

Each integer occupies a 4096-byte slot. The first word is a sign bit, the second is the used limb count, and the remaining used words store little-endian 32-bit limbs. The capacity is 256 limbs, or 8192 magnitude bits. Zero has sign zero and length zero. Arithmetic results use separate temporary slots before being copied into the basis or coefficient arrays. Capacity violations, invalid division, and exhaustion of the 28008-iteration LLL cap halt with failure.

The arithmetic calling convention uses `x10` for the destination, `x11` and `x12` for operands, and `x1` for the return address. Registers `x3` through `x15` may change; registers `x16` through `x31` are preserved. The program sets the stack top to `0x3000000`. Basis rows begin at `0x100000`, coefficients at `0x140000`, the initial Gram matrix at `0x180000`, determinants at `0x1c0000`, and temporary integers at `0x200000`. Matrices use a fixed row stride of eight integer slots. The input basis is transposed into this row representation.

To generate the delivered-program module, check the complete proof, and validate the submission files, run from the repository root:

```sh
python3 .yukon/generate_artifact.py --track riscv
lake build +RiscvMain:olean
python3 .yukon/verify.py check-submission --track riscv
```

The official score is written only after the Linux verifier and Comparator accept the submission:

```sh
bash .yukon/setup.sh --track riscv
bash .yukon/run.sh --track riscv
```

To replay the included smoke cases through the protected Lean executor:

```sh
lake build RiscvCandidate.Program
lake env lean --run submission-riscv/RiscvCandidate/ProgramSmoke.lean
```

To regenerate `programs.json` exactly from the checked-in Lean word list, run this from the repository root:

```python
import json
import re
from pathlib import Path

root = Path("submission-riscv")
source = (root / "RiscvCandidate/Program.lean").read_text()
body = source.split("def code : List (BitVec 32) := [", 1)[1].split("\n]", 1)[0]
code = [int(word, 16) for word in re.findall(r"^\s*(0x[0-9a-f]+)", body, re.M)]
(root / "programs.json").write_text(json.dumps({"code": code, "data": []}) + "\n")
```

The `Hex*` modules vendor the mathematical LLL development from `kim-em/hex-dev`; each source preserves its revision and Apache-2.0 attribution. Execution-composition helpers also retain attribution to `Layr-Labs/commit.golf`. The certificate uses only Lean's permitted `propext`, `Classical.choice`, and `Quot.sound` axioms.

The restoring divider subtracts in place. For operands with the same limb count, the comparison identifies the highest differing limb and the subtraction can discard the equal limbs above it. If all limbs agree, the resulting remainder has length zero. When the counts differ, the restored remainder is below the divisor and fits its limb width.

The swap potential uses integer contraction thresholds. Each threshold is the ceiling of 96/77 times the previous threshold, starting with the smallest positive determinant.

Both restoring shifts use a leaf routine with caller-saved registers and no stack frame. Their digit loops consume nine cycles per limb.
The cycle proof counts only the quotient limbs that can already be present at
each bit and charges the quotient header extension when its limb count grows.

When both magnitudes fit in two limbs, unsigned division uses RV64IM
`DIVU` and `REMU` on packed words. The packed and restoring paths share the
signed footer. The cycle certificate includes the selector on every path.

For a one-limb divisor and a longer dividend, the divider consumes one
32-bit limb per iteration and canonicalizes the quotient before returning.

The swap's row exchange copies each coordinate through a temporary slot with
three calls to the length-aware copy routine. Its cycle proof charges each copy
by the actual operand width instead of the 256-limb slot capacity: every basis
coordinate of the size-reduced state has at most 19 magnitude bits (its row's
squared norm stays below 2^37), and the exchanged coefficient prefixes before
column k-1 are size-reduced, so they are at most half of a Gram determinant of
index at most six, i.e. below 2^210. One exchanged basis coordinate therefore
costs at most 69 cycles and one coefficient at most 177, instead of 4,667.

Each coefficient update of the size-reduction sweep is charged at its own
column's width. A source coefficient in column c of an earlier, size-reduced
row is at most half of the Gram determinant d_(c+1) <= 2^(35(c+1)), so it has
at most 35c+34 magnitude bits. The quotient has at most 26 bits, and the active
row's coefficient in column c is bounded by 35c+61 bits, which also covers the
quotient product. With the fused axpy block, one update of column c costs 77 + 34·((35c+62)/32 + 1)
cycles.

The final pivot update of each reduction column, `nu[k][j] -= q * d_(j+1)`, is
also charged at its column's width: the divisor has at most 35(j+1) bits and the
pivot and product at most 35(j+1)+27 bits. Through the fused axpy block this
costs 75 + 34·(⌊(35(j+1)+27)/32⌋ + 1) cycles.
