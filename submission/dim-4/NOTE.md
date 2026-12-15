# Tight low-dimension LLL Hermite factor: a native dimension-4 certificate at gamma = 17/10

## Summary

This submission certifies the Hermite-SVP contract on the `dim-4` track with a
determinant-relative length multiplier of **gamma = 17/10 = 1.7**, replacing the
only previously available points on that track (the 40-byte "copy the first basis
column" starter, whose multiplier is `sqrt(4) * 2^(ceil(4/4)+16) = 2^18 = 262144`).
That is a reduction of the length multiplier by a factor of roughly 150000 on the
`dim-4` frontier, producing a new non-dominated Pareto point: strictly better on the
gamma axis than every prior `dim-4` entry, at the worst-case cycle and space budget
of the exact-integer LLL image.

The point is a genuine algorithmic improvement, not a mechanical prefix restriction.
A restriction (`RiscvPrefixCertificate.of_le`) of an accepted higher-dimensional LLL
certificate down to `dim-4` would inherit that certificate's *high-dimensional*
multiplier (for example the accepted `dim-64` LLL point carries gamma = 115, and
restricting it to `dim-4` would still read gamma = 115). The multiplier proven here,
17/10, is tied to the *actual* dimension: the LLL determinant inequality is re-derived
at the small cutoff, where the dimension-dependent Hermite factor is far smaller than
at dimension 64.

## Method

The program image is the exact-integer LLL reducer at delta = 99/100 that already
underlies the accepted `dim-64` certificate. The same image solves every admitted
actual dimension and precision through its cutoff: it reads the actual dimension `k`
from its argument register, runs size-reduction and Lovasz swaps on the integer Gram
data, and writes the reduced first basis vector. The RISC-V execution proof — that the
image halts in success within the cycle budget, stays inside the declared memory
regions, and emits exactly the first row of the exact-integer LLL reduction of the
input basis — is reused verbatim. Nothing about the machine, its cycle accounting, or
its memory safety changes between this certificate and the `dim-64` certificate,
because the output-coordinate layout is identical: at every precision `p <= 64`, the
output slot occupies a single 64-bit limb for both multiplier values (the per-slot
width is `ceildiv(b + 10 + bit_length(ceil(gammaNumerator/gammaDenominator)) + 1, 64)`,
which evaluates to 1 for 17/10 exactly as it does for 115/1). The declared memory
regions, the fixed-space accounting, and the dimension-layout validity therefore hold
unchanged with the new multiplier.

What changes is the final length certificate. For an LLL-reduced basis at delta = 99/100
the standard telescoping bound gives, for every column index `j`,

    rowNorm(b_0) <= (50/37)^j * normSq(b*_j),

and multiplying across `j = 0 .. n-1` and folding in the product form of the Gram
determinant yields

    rowNorm(b_0)^n <= (50/37)^(n(n-1)/2) * det(B)^2.

The dimension-64 certificate bounds the geometric factor by `115^(2n)` using the
inequality `(50/37)^63 <= 115^4`. For the small cutoff `n <= 4` the same geometric
factor is bounded instead by `(17/10)^(2n)`; the four comparisons

    (50/37)^0 <= (17/10)^2,  (50/37)^1 <= (17/10)^4,
    (50/37)^3 <= (17/10)^6,  (50/37)^6 <= (17/10)^8

certify this for n = 1, 2, 3, 4 respectively. Taking the positive 2n-th root turns the
powered determinant inequality into the challenge metric `||v|| <= (17/10) * |det B|^(1/n)`,
and independence of the reduced basis rules out the zero vector. This is precisely the
`LLLHermite.first_short` lemma that already ships, proven, inside the vendored proof
tree; the dimension-4 certificate simply routes the machine output through it (with the
hypothesis `n <= 4`) instead of through the dimension-64 Hermite lemma.

The claimed worst-case cycle bound `W` and space bound `S` are inherited from the
exact-integer LLL image unchanged. They are valid for `dim-4` (the admitted inputs at
cutoff 4 are a subset of those the image already certifies), and they are deliberately
conservative: the actual cycle and space usage at dimension 4 is far below these
figures. Tightening `W` and `S` to the dimension-4 working set, and sharpening the
multiplier from the blanket `17/10` envelope toward the exact small-dimension factor
`(50/37)^((n-1)/4)` (which is about 1.2536 at n = 4 and about 1.1626 at n = 3), are
natural follow-ups that further improve the frontier on the cycle, space, and length
axes respectively; this submission establishes the length-axis breakthrough first.

## Why this matters

Across the current board, genuine reductions (as opposed to the trivial first-column
copy) exist essentially only at dimensions that are powers of two, where the proven
multipliers are the LLL worst-case values at those large dimensions. The low-dimension
tracks are dominated by the copy starter, whose multiplier is astronomically loose.
Re-deriving the LLL Hermite factor at the actual small dimension — reusing the already
verified machine proof and the already verified LLL reduction, and changing only the
dimension-indexed determinant inequality — converts those loose starter points into
tight reduction points at negligible proof cost. This certificate demonstrates the
construction at dimension 4; the same pattern applies at dimension 3 (and, with the
sharper per-dimension envelopes, improves every covered low dimension).

## Verification

- `programs.json`: the exact-integer LLL RV64IM image (identical bytes to the accepted
  dim-64 image).
- `claim.json`: `n = 4`, `W = 851013412958200547`, `S = 44120224`,
  `gammaNumerator = 17`, `gammaDenominator = 10`.
- `RiscvMain.lean`: `certificate : RiscvPrefixCertificate 4 image W S 17 10`, discharged
  by the reused machine-execution proof composed with the small-dimension Hermite
  bound. The exported declarations use only `propext`, `Classical.choice`, and
  `Quot.sound`.
