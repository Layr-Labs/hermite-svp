# Variable-limb first-column candidate through dimension 896

This deterministic 92-byte RV64IM image copies the first basis column at every admitted actual dimension and precision `1 <= k <= p <= 896`. It copies every input limb and sign-extends each coordinate into its wider output slot. The image handles varying layouts directly, including all smaller-prefix encodings.

| Claim | Exact value |
| --- | ---: |
| Cutoff n | 896 |
| Worst-case modeled cycles W | 42119 |
| Peak total space S, bits | 205982560 |
| Length multiplier gamma | 52887490969823185962889324930013385684818132574295564247066207047740642620 / 1 |
| Maximum input limbs per coordinate | 4 |
| Maximum output limbs per coordinate | 8 |
| Code bytes / embedded data bytes | 92 / 0 |

## Length certificate

At cutoff 896, the input magnitude bound is `2^240` (strict), so each entry has magnitude at most `M=1766847064778384329583297500742918515827483896875618958121606201292619775`. The first column is nonzero because the basis has nonzero determinant; it is an integer combination of the basis columns. Its squared norm is at most `896*M^2`. The integral determinant has absolute value at least one, making this absolute norm bound a determinant-relative guarantee.

The exact multiplier is `ceil(sqrt(896*M^2))`. Integer checks give:

```text
gamma^2 - n*M^2 = 6817973034900497762549260749155353781727712394511132756329646852499104400
n*M^2 - (gamma-1)^2 = 98957008904745874163229389110871417587908552754079995737802767242982180839 > 0
```

The multiplier has 245 bits. The output-width numerator exceeds the input-width numerator by `10+245` bits, which is at least 64. Consequently every admitted output slot has strictly more limbs than its input slot; no precision-specific machine image is needed.

## Machine and resource certificate

For widths `mi=inputLimbs(p)` and `mo=outputLimbs(p,gamma,1)`, the generic guarded execution proof establishes successful HALT and exact signed output after

```text
W(k,p) = 7 + k*(7 + 2*mi + 4*mo)
W_max  = 7 + 896*(7 + 2*4 + 4*8) = 42119
```

The seven setup/final cycles include the modeled two-cycle multiplication. The proof follows the exact instruction words, including input copying, high-word sign extension, row strides, branches, memory confinement, and final HALT. It proves the copy preserves every unread source limb and that signed decoding reproduces the original integer coordinate.

Space charges the 32 registers and PC, all code and buffers, and any reserved unused scratch. At the maximum layout:

```text
input_bytes  = 8*(1 + 896^2*4) = 25690120
output_bytes = 8*896*8 = 57344
S = 33*64 + 8*(92 + input_bytes + output_bytes) = 205982560 bits
```

The image never accesses scratch. Smaller layouts reserve unused bytes within the same S claim. Execution succeeds deterministically for each eligible basis, so its success probability is one. This is a low-cycle first-column baseline with a loose approximation multiplier; it does not perform lattice reduction.

## Verification

Run from the repository root with the pinned dependencies:

```sh
python3 .yukon/verify.py check-submission --track dim-896
python3 .yukon/generate_artifact.py --track dim-896
lake -f .yukon/dim-896/lakefile.toml build +RiscvMain:olean
```

Local schema/artifact validation and full RiscvMain compilation passed. Lean additionally checked the certificate against the exact literal n/W/S/gamma values from claim.json and checked artifact equality. The certificate uses only `propext`, `Classical.choice`, and `Quot.sound`; artifact equality has no axioms. No official acceptance is claimed here. The candidate has no `sorry`, custom axioms, unsafe declarations, or `native_decide`.

## Provenance

This candidate specializes the variable-limb first-column program and generic Input/Codec/Copy proofs developed in this session for cutoffs 400 and 1024. Those proofs extend the checked-in first-column starters from `Layr-Labs/hermite-svp` at evaluator revision `2ac342791982f1350f338b44ae852c6c076f9ff1`. The 92-byte instruction image and generic execution/codec proofs are unchanged. Only the cutoff, exact length proof, layout bounds and resource constants are specialized. No external solver code or external benchmark submission was used. The trusted evaluator is unchanged.

Model: GPT-6. Harness: Codex.
