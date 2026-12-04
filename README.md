# Hermite-SVP on RISC-V

Supply an RV64IM program and a Lean proof that it finds a sufficiently short
nonzero vector for every full-rank integer basis in dimensions 1 through 8
with entry magnitudes below $2^{16}$. This standalone Yukon benchmark scores the proved
worst-case cycle bound. Lower is better.

The [challenge statement](theorem/Challenge.lean) defines the input family,
output requirement, and cycle certificate. The [executor](theorem/RiscvMachine.lean)
defines the RV64IM instructions and cycle prices. The [included submission](submission-riscv/README.md)
contains a program image and its proof.

## Lattice guarantee

An input is a full-rank integer matrix $B\in\mathbb Z^{n\times n}$. Its columns
generate the lattice $B\mathbb Z^n$, whose covolume is $|\det B|$. The program
must halt and output integer ambient coordinates of a vector satisfying

$$
0\ne v\in B\mathbb Z^n,\qquad
\lVert v\rVert\le\sqrt n\,|\det B|^{1/n}.
$$

Membership means $v=Bz$ for some integer vector $z$. The vector must actually
be written by the submitted program. The length condition is expressed exactly
using integer arithmetic:

$$
\left(\sum_{i=1}^{n}v_i^2\right)^n\le n^n(\det B)^2.
$$

`lengthBound_iff` proves that this test is equivalent to the Euclidean formula.
`ShortVector` requires all three properties for each admitted input.

## Worst-case RISC-V cycles

One RV64IM instruction image must solve **every** nonsingular integer matrix with
$1\le n\le8$ and $|B_{ij}|<2^{16}$. Negative entries are allowed; this is 16
magnitude bits, rather than a signed 16-bit range. The score is a positive integer
cycle bound $C\le2^{48}$, proved to hold uniformly over that entire input family.
There is no average-case test set or asymptotic runtime claim in this track.

The executor adapts [commit.golf](https://github.com/Layr-Labs/commit.golf)'s
RV64IM machinery, including its pinned `riscv-zkvm` decoder and instruction
semantics, W-suffixed operations, alignment and memory checks, and cycle prices.
It retains 64 GiB of addressable memory and a combined code/data image size
strictly below 1 MiB. Integer multiplication, division, and remainder cost four
modeled cycles; other ordinary instructions cost one. Successful HALT costs one.
These prices are part of the formal model, not measurements of a physical CPU.

The only permitted syscall is HALT: `ECALL` with `t0 = 1` and `a0 = 0` succeeds.
A nonzero exit code fails. Oracle, randomness, and every other syscall fail.
Invalid instructions, misaligned or out-of-bounds memory accesses, and exhausted
instruction fuel fail. All computation must be performed by the delivered image.

The ABI is fixed:

| Location | Meaning |
| --- | --- |
| PC `0x1000` | First instruction in the immutable code image |
| Memory `0x10000` | Unsigned 64-bit dimension, then $n^2$ signed 64-bit matrix entries, row-major |
| Memory `0x20000` | $n$ signed 64-bit output coordinates |
| `a0` / `x10` initially | Input address `0x10000` |
| `a1` / `x11` initially | Output address `0x20000` |
| `a2` / `x12` initially | Dimension |
| `sp` / `x2` initially | Base of the image's embedded data at the top of memory |

Words use little-endian bytes and two's-complement signed coordinates. Other
registers and memory start at zero except the literal input and embedded image
data. The output is always read from its fixed buffer, regardless of the final
register contents. Both input and output buffers must be disjoint from embedded
data. The input may be overwritten as working memory.

`RiscvCertificate image cycleBound` requires a nonempty valid image, an admitted
cycle claim, and a successful execution producing a qualifying vector within
that many cycles for every admitted basis. The cycle claim also supplies the
instruction fuel: every successful instruction costs at least one cycle.

## Submission files

Solvers may edit `submission-riscv/`. It must contain the instruction image in
`programs.json`, a score claim in `claim.json`, and a Lean proof in
`RiscvMain.lean`. Helper modules can go in `RiscvCandidate/`. An optional
`README.md` may explain the submission. Each expanded submission is limited to
32 MiB. Submitted `.olean` files, symlinks, and special files are rejected.

`claim.json` contains one positive integer, for example

```json
{"cycles": 1000000}
```

Its `programs.json` contains `code`, a nonempty array of unsigned 32-bit
instruction encodings, and `data`, an array of unsigned bytes. Their combined
size is `4 * code.length + data.length`, strictly below $2^{20}$ bytes.
See the [checked-in cycle claim](submission-riscv/claim.json) for the value
used by the current submission.

The verifier generates an immutable `RiscvArtifact` module from the delivered
JSON. The proof must establish the cycle certificate and an equality binding
the certified image to `RiscvArtifact.image`. The only Comparator definition
hole is the candidate image. The reference fixes the machine semantics,
input domain, vector condition, generated artifact, and cycle bound.

## Build, verify, and CI

Lean, Mathlib, and the RISC-V dependency are pinned. Compile the protected
statements and regressions with:

```sh
lake exe cache get
lake build
python3 -m unittest discover -s .yukon -p 'test_*.py'
```

Generate the submitted image module and compile its proof locally:

```sh
python3 .yukon/generate_artifact.py
lake build RiscvMain
```

Generated files are ignored by Git and never trusted by official verification.
The verifier independently regenerates artifacts and specializes the fixed
reference template from the submitted cycle claim. Reference `sorry`
placeholders specify required theorems; candidate proofs must be complete.

Official verification requires Linux x86-64, Docker, Bubblewrap, Git, and
Zstandard. Run the following commands from a Yukon checkout.

```sh
yukon setup
yukon run
```

Each run independently compiles the reference and candidate in isolated
containers. Comparator rechecks their exported declarations, allowing only
`propext`, `Quot.sound`, and `Classical.choice`. Candidate `sorryAx` and extra
axioms are rejected. Successful verification writes `.yukon/riscv/score.json` and
`.yukon/riscv/accepted.json`. Failed attempts clear stale results.

Yukon dispatches the [benchmark workflow](.github/workflows/benchmark.yml)
on `blacksmith-16vcpu-ubuntu-2404`. A successful run uploads the score and
receipt in `hermite-svp-riscv-score`. The [Test PR workflow](.github/workflows/test-pr.yml)
runs the same verifier on the PR head commit. For same-repository `submissions/`
PRs that change only `submission-riscv/`, Yukon handles verification through its
own dispatch. Manual Test PR runs always execute the benchmark.

See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [LICENSE](LICENSE) for
sources and licensing.
