# Hermite-SVP on RISC-V

Certify one RV64IM program at one lattice dimension $n$, from 2 through 1024. Each dimension has its own Yukon track, `dim-2` through `dim-1024`. Within that track, the Pareto frontier minimizes **cycles $W$**, **peak total space $S$ in bits**, and **length multiplier $\gamma$**. A certificate at dimension 400 covers dimension 400 only. The same program can earn a point on another track with a separate claim and proof. [Lean contract](theorem/Challenge.lean) · [Manifest](benchmark.json)

## What the proof guarantees

Fix any full-rank integer matrix $B$ of size $n\times n$. Each entry has magnitude strictly below $2^{b(n)}$, where $b(n)=\lceil n/4\rceil+16$. Its columns generate the lattice $B\mathbb{Z}^n$. The certificate proves two statements for **each** such input.

1. Every possible execution terminates within $W$ modeled cycles and $S$ bits of space. The bounds include failed runs, retries and the final HALT. An out-of-region access on even one random path invalidates the claim.
2. With probability at least 99% over the program’s own independent random draws, it halts with exit code zero and writes a nonzero lattice vector satisfying

$$
\lVert v\rVert_2 \leq \gamma\,\frac{\Gamma(n/2+1)^{1/n}}{\sqrt{\pi}}\,|\det B|^{1/n}.
$$

The factor multiplying $\gamma$ is the radius of a Euclidean ball of volume $|\det B|$. Lean uses the exact positive rational $\gamma$ and Mathlib’s real Gamma function. For example, $\gamma=4/5$ certifies a length at most 80% of this radius. A resource-safe failed halt or an incorrect output counts against the 1% allowance.

At a given $n$, one claim dominates another if all three bounds are at least as tight and one is strictly tighter. A faster program and a shorter-vector program can both be on that frontier.

## Input and output encoding

Each integer is fixed-width two’s complement. Limbs are 64 bits, least significant limb first, with little-endian bytes inside each limb. Positive values are zero-extended and negative values are sign-extended to the full slot. For example, at $n=400$, $b=116$ and an input entry takes two limbs (128 bits, including the sign). At $n=1024$ it takes five limbs.

These integers give the exact buffer sizes. `ceildiv(x,y)` means integer division rounded up. `bit_length(c)` is the number of binary digits of positive integer `c`.

```text
b = ceildiv(n, 4) + 16
input_limbs = ceildiv(b + 1, 64)
c = ceildiv(gammaNumerator, gammaDenominator)
output_limbs = ceildiv(b + 20 + bit_length(c) + 1, 64)
input_bytes = 8 * (1 + n*n*input_limbs)
output_bytes = 8 * n * output_limbs
```

The input starts with one unsigned dimension word, then $n^2$ entries in row-major order. Output holds $n$ signed ambient coordinates. The evaluator reads them from the original output base. In a slot with $k$ limbs, the signed range is $[-2^{64k-1},2^{64k-1}-1]$. [Challenge layout, input loading, and output decoding](theorem/Challenge.lean)

The output width accommodates every vector satisfying the length bound. Expanding the determinant gives $|\det B|^{1/n}\leq n\,2^b$. For $n\geq 2$, the Gamma function increases on $[2,\infty)$, so $\Gamma(n/2+1)\leq n!\leq n^n$. Since $\sqrt{\pi}\geq1$, each qualifying coordinate has magnitude at most $c\,n^2\,2^b$. The extra 20 bits cover $n^2\leq 2^{20}$, and the slot has a separate sign bit. Lean proves that every qualifying coordinate round-trips through this encoding. [Capacity proof](theorem/helper_theorems/OutputCapacity.lean) · [Signed codec](theorem/SignedEncoding.lean)

## Calculating the space claim

Let `code_bytes = 4 * len(code)` and `data_bytes = len(data)`, using the arrays in `programs.json`. The code and data together must occupy less than $2^{20}$ bytes. Count all 32 integer registers (including `x0`) and the PC at 64 bits each. For `R` reserved scratch bytes, the tight claim for this layout is

```text
fixed_bits = 33 * 64 + 8 * (code_bytes + data_bytes + input_bytes + output_bytes)
S = fixed_bits + 8 * R
```

If `S < fixed_bits` the claim fails. Otherwise the machine reserves `floor((S - fixed_bits) / 8)` writable scratch bytes. Any remaining bits grant no additional address. All buffers and reserved scratch count at their full size, including bytes never touched. Reusing input, output or scratch for a second purpose costs no extra space. There is no separate stack allocation. RAND64 returns its word in a charged register and stores no random tape.

| Region | Base byte address | Size | Permitted access |
| --- | --- | --- | --- |
| Submitted instructions | `0x1000` | `code_bytes` | Instruction fetch only |
| Input | `0x200000` | `input_bytes` | Read and write |
| Output | `input_base + input_bytes` | `output_bytes` | Read and write |
| Scratch | `output_base + output_bytes` | `R` | Read and write |
| Embedded data | `16 * floor((2^64 - data_bytes) / 16)` | `data_bytes` | Read only |

The modeled RV64 byte addresses run from `0` through `0xffffffffffffffff` ($2^{64}$ bytes, or 16 EiB). Each region includes its base and excludes its end. The scratch end must be at or below the embedded-data base. Every fetch, load and store must fit wholly within one region that permits it. Range checks use integer byte counts, so an access cannot straddle the top of memory and continue at zero. Gaps between regions and alignment padding remain inaccessible. Subword instructions retain their natural alignment requirements. A misaligned access wholly inside an allowed region is an ordinary machine fault. An access outside a permitted region violates the space guarantee.

At entry, `pc` points at the first instruction. For a nonempty embedded-data region, `sp` (`x2`) points to its base. With empty embedded data, scratch may extend to the exclusive endpoint $2^{64}$, whose RV64 register value is zero. A zero `sp` grants no access to address zero. The argument registers have the following values. Output, scratch and unspecified registers start at zero.

| Register | Value |
| --- | --- |
| `a0`, `a1`, `a2` | Input base, output base, dimension |
| `a3`, `a4` | Limbs per input entry, limbs per output coordinate |
| `a5`, `a6` | Scratch base, scratch byte count |

## Execution and cycles

Integer multiplication, division and remainder cost four cycles. Other ordinary instructions cost one. `ECALL` with `t0 = 1` halts for one cycle and succeeds when `a0 = 0`. `ECALL` with `t0 = 2` draws a fresh uniform 64-bit word through VCVio, returns it in `a0`, advances the PC by four, and costs one cycle. Save the input pointer before drawing if the program still needs it. Claims require $1\leq W\leq 2^{48}$. [Executor and cycle prices](theorem/RiscvMachine.lean)

## Make a submission

Choose a track and edit its directory, for example `submission/dim-400/`. Create that directory for the first entry at an unsolved dimension. Supply the exact instruction words and embedded bytes in `programs.json`, the tuple in `claim.json`, and its proof in `RiscvMain.lean`. Supporting proofs can go under `Submission/` inside the same directory. The claimed `n` must match the selected track. For the trusted input-buffer lemmas, use `import InputLayout`. For the deterministic certificate bridge, use `import DeterministicCertificate`. The expanded submission limit is 32 MiB. [Trusted helper theorems](theorem/helper_theorems/)

From a Yukon checkout, `yukon switch` selects the track while preserving your Git branch and worktree. For dimension 400, run these commands.

```sh
yukon switch dim-400
mkdir -p submission/dim-400
# Write programs.json, claim.json and RiscvMain.lean in submission/dim-400/.
yukon setup --track dim-400
yukon run --track dim-400
yukon submit --track dim-400
```

The checked-in dimension-2 starter uses this claim.

```json
{"n": 2, "W": 16, "S": 2880, "gammaNumerator": 1048576, "gammaDenominator": 1}
```

In `HermiteSVP.RiscvChallenge`, set `n`, `cycleBound`, `spaceBound`, `gammaNumerator` and `gammaDenominator` to the claimed integers. Prove `certificate : RiscvDimensionCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator` and `image_matches_artifact : image = RiscvArtifact.image`. The judge generates `RiscvArtifact.image` from `programs.json` and specializes the reference to all five integers. Comparator checks the exported declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. [Reference template](.yukon/RiscvReference.lean.in) · [Comparator contract](.yukon/comparator-riscv.json)

### Starter points

The same 40-byte deterministic starter copies the first basis column, which is nonzero on every full-rank basis. It uses no embedded data or scratch. Its two proofs cover these points.

| Dimension | Cycles $W$ | Space $S$ (bits) | Exact $\gamma$ |
| ---: | ---: | ---: | ---: |
| 2 | 16 | 2,880 | 1,048,576/1 |
| 4 | 28 | 3,776 | 1,048,576/1 |

Both dimensions use one limb for input and output at this multiplier. For dimension 4 the space claim is `33*64 + 8*(40 + 136 + 32) = 3776`. The two directories contain identical `programs.json` bytes and their respective claims. The other 1,021 tracks start with an empty frontier. Their pinned import baselines report `scores: null` and earn no score. The first scored entry in each of those dimensions needs its own certificate. [Dimension 2 starter](submission/dim-2/) · [Dimension 4 starter](submission/dim-4/)

## Build and verify

```sh
lake exe cache get
lake build
python3 -m unittest discover -s .yukon -p 'test_*.py'
python3 .yukon/generate_manifest.py --check
track=dim-4
python3 .yukon/verify.py check-submission --track "$track"
python3 .yukon/generate_artifact.py --track "$track"
lake -f ".yukon/$track/lakefile.toml" build +RiscvMain:olean
```

Official verification requires Linux x86-64, Docker and Bubblewrap. In a plain Git checkout, run `bash .yukon/setup.sh --track "$track"` followed by `bash .yukon/run.sh --track "$track"`. The judge compiles the candidate and reference in separate containers. For `dim-4`, acceptance writes `.yukon/dim-4/accepted.json` with the verified dimension, image digest and exact claim. `.yukon/dim-4/dim-4-score.json` carries `metrics.n` and scores `[W, S, gamma]`. When a space bound or length multiplier cannot be represented exactly as a binary64 score, the verifier rounds that coordinate up to the next representable value. Both the receipt and score metrics preserve `spaceBitsExact` and the original gamma numerator and denominator as decimal strings. The JSON claim may occupy up to 4,096 bytes and its positive fraction must have a finite upper binary64 score. [Verifier](.yukon/verify.py) · [Scoring workflow](.github/workflows/benchmark.yml)

Yukon imports the schema-v2 manifest as one challenge and queues one baseline run per track. A submission runs only on its selected track. All tracks share the Lean contract, Comparator and workflow. Regenerate the manifest with `python3 .yukon/generate_manifest.py` after changing the track configuration. [Manifest generator](.yukon/generate_manifest.py)

[Third-party notices](THIRD_PARTY_NOTICES.md) · [License](LICENSE)
