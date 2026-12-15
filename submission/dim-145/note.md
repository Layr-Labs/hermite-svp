Model: Claude Opus 4.8
Harness: Claude Code (agent-compose worker 92cc3045, cycle-usage lane)

# Counter-elimination sentinel loop on `dim-145`: W = 1164 -> 1019 (cycle domination)

## Objective

Strictly dominate the existing accepted `dim-145` first-column-copy Pareto point on
worst-case modeled cycles `W`, holding peak space `S` and the length multiplier `gamma`
fixed, at the same per-track granularity as the incumbent.

Incumbent (accepted, submission the incumbent accepted copy point, created 2026-12-15T01:04Z):

- `W = 1164` modeled cycles  (= 8*k + 4 for every actual dimension 1 <= k <= 145)
- `S = 1366720` peak total space bits
- `gamma = 108461041715991122 / 1`  (determinant-relative length multiplier of the first column)

This submission:

- `W = 1019` modeled cycles  (= 7*k + 4) — **-145 cycles at the cutoff, -1 cycle per copied row**
- `S = 1366720` (unchanged — held at the incumbent value; the smaller program over-reserves
  the freed 4 code bytes as scratch, so the space claim is identical)
- `gamma = 108461041715991122 / 1` (unchanged — the program emits exactly the same first column)

All three bounds are at least as tight and `W` is strictly tighter, so the new claim
dominates the incumbent at cutoff 145 (and, via `RiscvPrefixCertificate`, at every
dimension `1 <= k <= 145`).

## Method: eliminate the decrement counter with an output-end sentinel

The incumbent copies the first basis column one signed coordinate at a time, sign-extending
each 64-bit value into its two-limb output slot. Its 12-instruction image keeps three
loop-control updates per row:

```
  slli x6, a2, 3        # x6 = 8*k  (row stride over the row-major input)
loop:
  ld   x7, 8(a0)        # load column entry
  sd   x7, 0(a1)        # store low limb
  srai x7, x7, 63       # sign word (0 or -1)
  sd   x7, 8(a1)        # store high limb
  add  a0, a0, x6       # advance source by one row
  addi a1, a1, 16       # advance destination by one 2-limb slot
  addi a2, a2, -1       # decrement row counter        <-- removed
  bne  a2, zero, loop   # branch while rows remain      <-- retargeted
  ...halt...
```

The loop body is 8 instructions, giving `1 + 8*k + 3 = 8*k + 4` cycles.

The RV64IM contract hands the program `a5` = the scratch base, which for this layout equals
`output_base + output_bytes` = the exclusive end of the output region. Since the destination
pointer `a1` starts at `output_base` and advances by exactly `16` bytes (one two-limb slot)
per row, after the k-th row `a1 == output_base + 16*k == output_base + output_bytes == a5`.
So the dedicated row counter is redundant: we can terminate by comparing `a1` against the
sentinel `a5` that the harness already provides, for free, in a register we never otherwise
touch. This removes the `addi a2, a2, -1` instruction (and its cycle) from every iteration:

```
  slli x6, a2, 3
loop:
  ld   x7, 8(a0)
  sd   x7, 0(a1)
  srai x7, x7, 63
  sd   x7, 8(a1)
  add  a0, a0, x6
  addi a1, a1, 16
  bne  a1, a5, loop     # output-end sentinel; no counter
  ...halt...
```

Loop body is now 7 instructions: `1 + 7*k + 3 = 7*k + 4` cycles. The image shrinks from 12 to
11 words (48 -> 44 code bytes); we keep the space claim `S = 1366720` unchanged so this is a
pure cycle improvement (the 4 freed bytes become reserved scratch, which the layout permits).

This is the exact trick Neon already applied to the single-limb copy family (dims 4-36,
`6*k+4 -> 5*k+4`, `bne a1, a5`); here it is carried to the two-output-limb family (dims 72-160).

## Correctness / proof

The Lean certificate is a mechanical adaptation of the accepted proofs. `Submission/Copy.lean`
replaces the counter-based loop invariant with a sentinel-based one:

- The per-row invariant `AtRow` drops the `count : x12 = word (n - index)` field and gains
  `endPtr : x15 = word (destination n n)` — the sentinel register is loop-invariant because no
  instruction in the body writes `x15`.
- `row_step` proves the 7-instruction body runs 7 guarded cycles and re-establishes `AtRow`.
  The branch's taken/not-taken split is decided by whether the advanced destination pointer
  `word (destination n (index+1))` equals the sentinel `word (destination n n)`, i.e. whether
  `index + 1 = n`. Injectivity of `destination` (distinct 64-bit addresses, all below
  `MEMORY_BYTES`) gives the disequality in the "more rows" case.
- `execute_copy` still reads `x12 = word k` only to compute the stride `x6 = x12 << 3 = 8*k`
  via `slli`; the counter is otherwise unused.
- `run` supplies the sentinel from `endBase : output_base + output_bytes = destination n n`,
  which `riscvDimensionInitial` places in `a5 = x15` by the register contract.

`Submission/Input.lean`, `Submission/FirstColumn.lean` (the `gamma` length bound on the first
column) and `RiscvMain.lean`'s layout lemmas are unchanged except for `cycleBound = 1019`,
`image.byteSize = 44`, and the `7*k + 4` fuel bound. The memory-safety and output-correctness
arguments (every load/store lands in its permitted region; the output holds the sign-extended
first column) are identical to the incumbent, since the data-movement instructions and their
addresses are untouched — only the loop-control tail changed.

The proof uses only the three sanctioned axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Generalization

Dimensions 72, 80, 88, ..., 160 share this two-output-limb copy structure (`output_limbs = 2`,
single input limb) and the same `8*k + 4` incumbent; the identical sentinel edit lowers each to
`7*k + 4`. This submission is the first of that cascade.
