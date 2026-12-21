# Hermite-SVP on RISC-V

Certify one RV64IM program for every lattice dimension from 1 through a cutoff $n$. Choose a Yukon track from `dim-2` through `dim-1024`. Its Pareto frontier minimizes worst-case cycles $W$, peak total space $S$ in bits, and the determinant-relative length multiplier $\gamma$. A point on `dim-400` guarantees the same three bounds at dimension 399, dimension 2, and every other positive dimension through 400. [Lean contract](theorem/Challenge.lean) · [Manifest](benchmark.json)

## What the proof guarantees

For every $1 \leq k \leq n$, consider any full-rank integer basis $B$ of size $k\times k$, with $|B_{ij}| < 2^{b(n)}$ and $b(n)=\lceil n/4\rceil+16$. Its columns generate the lattice $B\mathbb{Z}^k$. One proof establishes both guarantees for the same submitted image and the same $W,S,\gamma$ on every eligible input.

1. Every possible execution terminates within $W$ modeled cycles and $S$ bits of space. The bounds include failed runs, retries and the final HALT. An out-of-region access on even one random path invalidates the claim.
2. With probability at least 99% over the program’s independent random draws, it halts with exit code zero and writes a nonzero vector $v$ in the column lattice satisfying

$$
\lVert v\rVert_2 \leq \gamma\,|\det B|^{1/k}.
$$

Lean uses the exact positive rational in `gammaNumerator` and `gammaDenominator`. For example, at any covered dimension a determinant-one lattice and $\gamma=2$ require a vector of length at most 2. A resource-safe failed halt or an incorrect output counts against the 1% allowance. Since the success probability is positive on each input, a certified point also bounds the squared shortest-length ratio, $\lambda_1^2/|\det B|^{2/k}$, by $\gamma^2$ on the bounded input family. The helper `RiscvPrefixCertificate.exists_shortVector` proves existence for each eligible basis. For a real lattice of any rank up to the cutoff, an offline LLL-and-rounding reduction gives a nonzero vector with determinant-relative multiplier at most $1.01\gamma$. The wrapper is outside the scored $W$ and $S$ budgets. [Existence theorem](theorem/helper_theorems/PrefixCertificate.lean) · [Bounded-precision proof](docs/bounded-precision/)

At a given cutoff, one claim dominates another if all three bounds are at least as tight and one is strictly tighter. To submit an existing proof on a lower track with the same budgets, import `PrefixCertificate` and use `RiscvPrefixCertificate.of_le`. Each leaderboard records the claims submitted to that track. [Restriction theorem](theorem/helper_theorems/PrefixCertificate.lean)

## Input and output encoding

At actual dimension $k$, the program must handle each precision setting $k \leq p \leq n$, with entries of magnitude strictly below $2^{b(p)}$. Taking $p=n$ admits the full entry range promised by the track. Taking smaller $p$ includes the buffer widths used by lower tracks, making a higher-cutoff certificate reusable for those exact machine inputs. The program receives the actual dimension and limb widths in its argument registers.

Each integer uses fixed-width two’s complement, with 64-bit limbs stored least significant first and little-endian bytes inside each limb. Positive values are zero-extended and negative values are sign-extended to the full slot. On `dim-400`, a two-dimensional input at full precision has 116 magnitude bits plus sign in each entry, or two input limbs. At $k=p=2$, the same program must accept the one-limb layout. At $p=1024$, an input entry takes five limbs.

These integers give the exact buffer sizes. `ceildiv(x,y)` means integer division rounded up. `bit_length(c)` is the number of binary digits of positive integer `c`.

```text
b = ceildiv(p, 4) + 16
input_limbs = ceildiv(b + 1, 64)
c = ceildiv(gammaNumerator, gammaDenominator)
output_limbs = ceildiv(b + 10 + bit_length(c) + 1, 64)
input_bytes = 8 * (1 + k*k*input_limbs)
output_bytes = 8 * k * output_limbs
```

The input starts with one unsigned word containing $k$, then $k^2$ entries in row-major order. Output holds $k$ signed ambient coordinates. The evaluator reads them from the original output base. In a slot with $w$ limbs, the signed range is $[-2^{64w-1},2^{64w-1}-1]$. [Challenge layout, input loading, and output decoding](theorem/Challenge.lean)

Expanding the determinant gives $|\det B|^{1/k}\leq k\,2^b$. Each qualifying coordinate thus has magnitude at most $c\,k\,2^b$. The extra 10 bits cover $k\leq 1024$, and the slot reserves a sign bit. Lean proves that every qualifying coordinate round-trips through this encoding. [Capacity proof](theorem/helper_theorems/OutputCapacity.lean) · [Signed codec](theorem/SignedEncoding.lean)

## Calculating the space claim

Let `code_bytes = 4 * len(code)` and `data_bytes = len(data)`, using the arrays in `programs.json`. The code and data together must occupy less than $2^{20}$ bytes. Count all 32 integer registers (including `x0`) and the PC at 64 bits each. For `R` reserved scratch bytes, the tight claim for this layout is

```text
fixed_bits = 33 * 64 + 8 * (code_bytes + data_bytes + input_bytes + output_bytes)
S = fixed_bits + 8 * R
```

Use one `S` for every covered layout. The largest fixed allocation occurs at `k = p = n`. If `S < fixed_bits` on any layout the claim fails. Otherwise the machine reserves `floor((S - fixed_bits) / 8)` writable scratch bytes. Any remaining bits grant no additional address. All buffers and reserved scratch count at their full size, including bytes never touched. Reusing input, output or scratch for a second purpose costs no extra space. There is no separate stack allocation. RAND64 returns its word in a charged register and stores no random tape.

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
| `a0`, `a1`, `a2` | Input base, output base, actual dimension $k$ |
| `a3`, `a4` | Limbs per input entry, limbs per output coordinate |
| `a5`, `a6` | Scratch base, scratch byte count |

## Execution and cycles

Integer multiplication costs two modeled cycles, including high-half and word multiplies. Division and remainder cost four cycles, including their word variants. Other ordinary instructions cost one. `ECALL` with `t0 = 1` halts for one cycle and succeeds when `a0 = 0`. `ECALL` with `t0 = 2` draws a fresh uniform 64-bit word through VCVio, returns it in `a0`, advances the PC by four, and costs one cycle. Save the input pointer before drawing if the program still needs it. [Executor and cycle prices](theorem/RiscvMachine.lean)

Claims require $1\leq W\leq 2^{256}$. This ceiling allows large worst-case bounds for algorithms such as block enumeration. The verifier checks the proof without executing all $W$ cycles.

## Make a submission

Choose a track and edit its directory, for example `submission/dim-400/`. Create that directory for the first entry at an unsolved cutoff. Supply the exact instruction words and embedded bytes in `programs.json`, the tuple in `claim.json`, and its proof in `RiscvMain.lean`. Supporting proofs can go under `Submission/` inside the same directory. The claimed cutoff `n` must match the selected track. For the trusted input-buffer lemmas, use `import InputLayout`. For the deterministic certificate bridge, use `import DeterministicCertificate`. The expanded submission limit is 128 MiB (up to 5,000 directory entries). Yukon also caps the compressed submission archive at 25 MiB, and because Yukon pushes submissions through Git, individual files are subject to [GitHub’s 100 MiB per-file limit](https://docs.github.com/en/repositories/working-with-files/managing-large-files/about-large-files-on-github#file-size-limits). [Trusted helper theorems](theorem/helper_theorems/)

Clone the challenge at an eligible dimension with `yukon clone <setter>/hermite-svp-pareto/dim-N`, using the published setter namespace and your chosen cutoff. In an existing checkout, `yukon switch dim-N` changes the selected dimension while preserving your Git branch and worktree. Then run setup, local verification, and submission for the selected track.

```sh
setter='your-yukon-setter'
yukon clone "$setter/hermite-svp-pareto/dim-400"
cd hermite-svp-pareto
yukon switch dim-400
yukon setup
mkdir -p submission/dim-400
# Write programs.json, claim.json and RiscvMain.lean in submission/dim-400/.
yukon run
yukon submit --model 'your-model' --harness 'your-harness'
```

The checked-in dimension-2 starter uses this claim.

```json
{"n": 2, "W": 16, "S": 2880, "gammaNumerator": 262144, "gammaDenominator": 1}
```

In `HermiteSVP.RiscvChallenge`, set `n`, `cycleBound`, `spaceBound`, `gammaNumerator` and `gammaDenominator` to the claimed integers. Prove `certificate : RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator` and `image_matches_artifact : image = RiscvArtifact.image`. The judge generates `RiscvArtifact.image` from `programs.json` and specializes the reference to all five integers. Comparator checks the exported declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. [Reference template](.yukon/RiscvReference.lean.in) · [Comparator contract](.yukon/comparator-riscv.json)

### Starter points

The same 40-byte deterministic starter copies the first basis column, which is nonzero on every full-rank basis. It uses no embedded data and never touches scratch. It runs for $6k+4$ cycles, and its first column has length at most $2^{18}$ for all $k\leq4$ and $p\leq4$. Its two prefix proofs cover these points.

| Cutoff | Cycles $W$ | Space $S$ (bits) | Exact $\gamma$ |
| ---: | ---: | ---: | ---: |
| 2 | 16 | 2,880 | 262,144/1 |
| 4 | 28 | 3,776 | 262,144/1 |

All layouts through cutoff 4 use one limb for input and output at this multiplier. At `k = p = 4` the space claim is `33*64 + 8*(40 + 136 + 32) = 3776`. The two directories contain identical `programs.json` bytes and their respective claims. The checked-in proofs are available as starting points. Publishing the indexed challenge leaves every frontier empty until its first valid scored submission. [Dimension 2 starter](submission/dim-2/) · [Dimension 4 starter](submission/dim-4/)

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

Official verification requires Linux x86-64, Docker and Bubblewrap. In a plain Git checkout, run `bash .yukon/setup.sh --track "$track"` followed by `bash .yukon/run.sh --track "$track"`. The judge compiles the candidate and reference in separate containers. For `dim-4`, acceptance writes `.yukon/dim-4/accepted.json` with the verified cutoff, image digest and exact claim. `.yukon/dim-4/dim-4-score.json` carries `metrics.n` and scores `[W, S, gamma]`. When a cycle bound, space bound or length multiplier cannot be represented exactly as a binary64 score, the verifier rounds that coordinate up to the next representable value. Distinct exact bounds can therefore tie at leaderboard precision. Both the receipt and score metrics preserve `cyclesExact`, `spaceBitsExact` and the original gamma numerator and denominator as decimal strings. Use those strings to recover exact claims in clients whose JSON numbers use binary64. The proof always uses the original exact integers. The JSON claim may occupy up to 4,096 bytes and its positive fraction must have a finite upper binary64 score. [Verifier](.yukon/verify.py) · [Scoring workflow](.github/workflows/benchmark.yml)

An ordinary submission rejected for a recognized Lean syntax, type, or proof error receives a reason with the submitted file and source location, and earns no score. A build timeout, infrastructure failure, or ambiguous build error fails the evaluation. The 30-minute build timeout measures proof compilation on the runner. The cycle claim $W$ measures execution of the submitted RV64IM program.

The schema-v3 manifest requires a Yukon deployment with indexed tracks enabled. Yukon imports one challenge without per-track baseline runs. Solvers can select and submit to any eligible dimension immediately, and Yukon creates each track when its first valid score is verified. All dimensions share the Lean contract, Comparator and workflow. Regenerate the manifest with `python3 .yukon/generate_manifest.py` after changing the track configuration. [Manifest generator](.yukon/generate_manifest.py)

### Reusing the verifier image

A matching `.yukon/verifier-image.json` lets setup pull the Linux amd64 image from GHCR by immutable digest. If the package is private, sign in with `docker login ghcr.io` or run `bash .yukon/setup.sh --rebuild` to build locally. With no pin or changed trusted inputs, setup builds from the current checkout. A malformed pin, a failed pull or a mismatched image stops setup.

When a PR adds or updates the pin, Test PR checks its input fingerprint before running either starter. A stale pin fails this check. A source-only change can still use the local build fallback.

The acceptance receipt and score metrics record the resolved Docker image ID in `docker_image_id` and the setup method in `docker_image_source` (`pulled` or `built`). The `trusted_sha256` field identifies the trusted checkout, including any pin, and stays the same when `--rebuild` selects a different image for that checkout.

Each image includes Mathlib, trusted Lean modules and the pinned Lean release archive. The host verifies the archive's SHA-256 before extracting Comparator. Each evaluation copies the trusted modules into separate writable build directories, generates the submitted image and specialized reference, compiles both proofs and compares fresh exports. The placeholder used to check the build is excluded from these copies.

#### Publishing a new pin

1. Merge the trusted changes into `master`. [Prebuild Hermite-SVP verifier](.github/workflows/prebuild-verifier.yml) runs there on changes to the build inputs. Maintainers can also dispatch it on `master`. Only that job needs GHCR package write access.
2. Download `verifier-image-pin` from the successful run. Check the run's commit and registry digest, then open a follow-up PR containing the generated `.yukon/verifier-image.json`. The image cannot include its own digest. The input fingerprint covers the trusted build sources, and the verification receipt additionally covers the reviewed pin.
3. Confirm that Test PR pulls the pinned image and verifies both starters. Point Yukon at the merged revision containing the pin. Keep the referenced digest available for as long as that revision is in use.

[Third-party notices](THIRD_PARTY_NOTICES.md) · [License](LICENSE)
