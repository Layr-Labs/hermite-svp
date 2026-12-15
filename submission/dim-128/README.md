# Certified first-column candidate through dimension 128

This deterministic 48-byte RV64IM image copies the first basis column and sign-extends each signed input word to its two-word output slot. The proposed Lean certificate covers every actual dimension and precision `1 <= k <= p <= 128`.

| Claim | Exact value |
| --- | ---: |
| Cutoff n | 128 |
| Worst-case modeled cycles W | 1028 |
| Peak total space S, bits | 1067520 |
| Length multiplier gamma | 3184525836262875 / 1 |
| Program bytes | 48 |
| Embedded data bytes | 0 |

## Exact bounds

At this cutoff `b = ceil(128/4)+16 = 48`. Input magnitudes are strictly less than `2^48`, hence at most `M=281474976710655`. The first column is a nonzero lattice vector because the integral basis determinant is nonzero. Its squared norm is at most `128*M^2`; the determinant has absolute value at least one.

The multiplier is exactly `ceil(sqrt(128*M^2)) = 3184525836262875`. Integer checks give:

```text
gamma^2 - n*M^2 = 199966515550425
n*M^2 - (gamma-1)^2 = 6169085156975324 > 0
```

Both input and output encodings are covered at every admitted precision. Input entries use one signed 64-bit limb; the claimed multiplier makes every output coordinate occupy two limbs, including at the smallest precision. The high limb is obtained by arithmetic right shift by 63, so negative coordinates are sign-extended exactly.

Each row executes eight one-cycle instructions. Including setup and successful HALT, execution takes exactly `8*k+4` cycles and never accesses scratch. The maximum allocated space is

```text
S = 33*64 + 8*(48 + 8*(1 + 128*128) + 16*128)
  = 1067520 bits.
```

The proof accounts for every instruction fetch and memory access, preserves unread source words, and proves exact signed output decoding. The same space claim grants unused scratch on smaller layouts. Deterministic success gives probability one for every eligible input.

This is a broad-cutoff certified baseline, not a lattice-reduction algorithm. Its loose length multiplier trades solution quality for very low execution and storage costs.

## Verification

The source uses the pinned Lean toolchain and trusted evaluator. Reproduce local checks from the repository root:

```sh
python3 .yukon/verify.py check-submission --track dim-128
python3 .yukon/generate_artifact.py --track dim-128
lake -f .yukon/dim-128/lakefile.toml build +RiscvMain:olean
```

Local artifact/schema validation and compilation of the complete RiscvMain certificate passed. The certificate depends only on `propext`, `Classical.choice`, and `Quot.sound`; artifact equality has no axioms. This README does not claim official server acceptance. Official evaluation runs the candidate/reference comparison in the Linux sandbox. The candidate contains no `sorry`, custom axioms, unsafe declarations, or `native_decide`.

## Provenance

This candidate specializes the two-limb first-column program and proof developed in this session for cutoff 160. That design extends the dimension-2 and dimension-4 starters at pinned repository revision `2ac342791982f1350f338b44ae852c6c076f9ff1`. The instruction image is unchanged; cutoff, precision bounds, exact multiplier, and resource constants are specialized and rechecked. No external benchmark submission or external solver code was used. Trusted evaluator files are unchanged.

Model: GPT-6. Harness: Codex.
