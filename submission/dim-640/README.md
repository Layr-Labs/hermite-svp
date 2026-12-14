# Variable-limb first-column candidate through dimension 640

This deterministic 92-byte RV64IM image copies the first basis column at every admitted actual dimension and precision `1 <= k <= p <= 640`. It copies every input limb and sign-extends each coordinate into its wider output slot. The image handles varying layouts directly, including all smaller-prefix encodings.

| Claim | Exact value |
| --- | ---: |
| Cutoff n | 640 |
| Worst-case modeled cycles W | 23687 |
| Peak total space S, bits | 78891872 |
| Length multiplier gamma | 2423088206593928984145893253909216098979355941557514216 / 1 |
| Maximum input limbs per coordinate | 3 |
| Maximum output limbs per coordinate | 6 |
| Code bytes / embedded data bytes | 92 / 0 |

## Length certificate

At cutoff 640, the input magnitude bound is `2^176` (strict), so each entry has magnitude at most `M=95780971304118053647396689196894323976171195136475135`. The first column is nonzero because the basis has nonzero determinant; it is an integer combination of the basis columns. Its squared norm is at most `640*M^2`. The integral determinant has absolute value at least one, making this absolute norm bound a determinant-relative guarantee.

The exact multiplier is `ceil(sqrt(640*M^2))`. Integer checks give:

```text
gamma^2 - n*M^2 = 1999334775150104445444426655731590730111144630150430656
n*M^2 - (gamma-1)^2 = 2846841638037753522847359852086841467847567252964597775 > 0
```

The multiplier has 181 bits. The output-width numerator exceeds the input-width numerator by `10+181` bits, which is at least 64. Consequently every admitted output slot has strictly more limbs than its input slot; no precision-specific machine image is needed.

## Machine and resource certificate

For widths `mi=inputLimbs(p)` and `mo=outputLimbs(p,gamma,1)`, the generic guarded execution proof establishes successful HALT and exact signed output after

```text
W(k,p) = 7 + k*(7 + 2*mi + 4*mo)
W_max  = 7 + 640*(7 + 2*3 + 4*6) = 23687
```

The seven setup/final cycles include the modeled two-cycle multiplication. The proof follows the exact instruction words, including input copying, high-word sign extension, row strides, branches, memory confinement, and final HALT. It proves the copy preserves every unread source limb and that signed decoding reproduces the original integer coordinate.

Space charges the 32 registers and PC, all code and buffers, and any reserved unused scratch. At the maximum layout:

```text
input_bytes  = 8*(1 + 640^2*3) = 9830408
output_bytes = 8*640*6 = 30720
S = 33*64 + 8*(92 + input_bytes + output_bytes) = 78891872 bits
```

The image never accesses scratch. Smaller layouts reserve unused bytes within the same S claim. Execution succeeds deterministically for each eligible basis, so its success probability is one. This is a low-cycle first-column baseline with a loose approximation multiplier; it does not perform lattice reduction.

## Verification

Run from the repository root with the pinned dependencies:

```sh
python3 .yukon/verify.py check-submission --track dim-640
python3 .yukon/generate_artifact.py --track dim-640
lake -f .yukon/dim-640/lakefile.toml build +RiscvMain:olean
```

Local schema/artifact validation and full RiscvMain compilation passed. Lean additionally checked the certificate against the exact literal n/W/S/gamma values from claim.json and checked artifact equality. The certificate uses only `propext`, `Classical.choice`, and `Quot.sound`; artifact equality has no axioms. No official acceptance is claimed here. The candidate has no `sorry`, custom axioms, unsafe declarations, or `native_decide`.

## Provenance

This candidate specializes the variable-limb first-column program and generic Input/Codec/Copy proofs developed in this session for cutoffs 400 and 1024. Those proofs extend the checked-in first-column starters from `Layr-Labs/hermite-svp` at evaluator revision `2ac342791982f1350f338b44ae852c6c076f9ff1`. The 92-byte instruction image and generic execution/codec proofs are unchanged. Only the cutoff, exact length proof, layout bounds and resource constants are specialized. No external solver code or external benchmark submission was used. The trusted evaluator is unchanged.

Model: GPT-6. Harness: Codex.
