# Hermite-SVP: proved worst-case algorithms

Supply a concrete machine program and a Lean proof that it always finds a
sufficiently short nonzero lattice vector. This schema-v2 challenge has two
independent tracks:

| Track | Inputs | Score (lower is better) |
| --- | --- | --- |
| `turing` | Every positive dimension; arbitrary integer entry sizes | Proved asymptotic exponential runtime coefficient |
| `riscv` | Dimensions 1–8; integer entries from −65,535 through 65,535 | Proved absolute worst-case RV64IM cycle bound |

The complete mathematical statement and both input/output interfaces are in
[theorem/Challenge.lean](theorem/Challenge.lean). The executors are
[theorem/Machine.lean](theorem/Machine.lean) and
[theorem/RiscvMachine.lean](theorem/RiscvMachine.lean).
No algorithm submission, baseline score, or algorithm proof is included.

## Shared lattice guarantee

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
Both tracks use this same `ShortVector` predicate. There is no Gaussian-heuristic
or random-lattice assumption, and zero is explicitly excluded.

## Turing track: asymptotic runtime

One finite deterministic three-tape program must solve every full-rank integer
basis in every positive dimension. Correctness and termination include all
entry sizes and all dimensions below any asymptotic threshold.

For a claimed rational coefficient $c\ge0$, the runtime theorem is

$$
\exists k\in\mathbb N,\quad
\forall\varepsilon>0,\quad
\exists K>0,\ N\ge1,\quad
\forall n\ge N,\ b\ge1,\quad
T(B)\le K\,(nb)^k\,2^{(c+\varepsilon)n}
$$

for every nonsingular $n\times n$ integer matrix with $|B_{ij}|<2^b$.
The polynomial degree $k$ is fixed before $\varepsilon$. The constants $K,N$
cannot depend on $b$ or the basis. The score is $c$; it ignores polynomial factors
and multiplicative constants. Score zero permits subexponential time and does
not imply polynomial time. Practical speed is not determined by this score.

Each tape has unbounded integer addresses and symbols `blank`, `zero`, `one`.
One transition reads the three scanned cells, writes one symbol per tape, and
moves each head left, right, or nowhere. It costs one step. Programs contain
1–4,096 states, each with all 27 symbol-triple transitions. This finite code-size
cap does not limit tape memory or input dimension. Missing transitions fault;
exhausting a proposed step bound does not count as successful termination.

Control and all heads start at zero. Tape zero contains the dimension followed
by the matrix entries in row-major order. Signed integers use a sign bit and
binary magnitude with a unary *digit-count* prefix. Tape one must end with the
canonical encoding of exactly $n$ output coordinates at address zero and blanks
elsewhere. Tape two is scratch space, and the input tape may also be modified.
The program receives the dimension and basis, not the auxiliary bit bound $b$.

The certificate is `Certificate program exponent`: program validity, correctness
on every input, and the asymptotic runtime theorem.

## RISC-V track: worst-case cycles over a finite range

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

Each track has its own solver-editable directory. Editing one track never grants
permission to edit the other track or the protected statement.

| Track | Editable directory | Proof entrypoint | Optional helper modules |
| --- | --- | --- | --- |
| `turing` | `submission-turing/` | `TuringMain.lean` | `TuringCandidate/*.lean` |
| `riscv` | `submission-riscv/` | `RiscvMain.lean` | `RiscvCandidate/*.lean` |

Both require `programs.json`, `claim.json`, and their proof entrypoint. An optional
`README.md` may explain the submission. Each expanded submission is limited to
32 MiB. Submitted `.olean` files, symlinks, and special files are rejected.

For `turing`, `claim.json` is an exact rational, for example:

```json
{"numerator": 2, "denominator": 1}
```

Numerator and denominator must be integers at most $10^{18}$; numerator may be
zero and denominator must be positive. Floating-point score conversion rounds
upward when needed, with the exact fraction retained in metadata.

Its `programs.json` has a `states` array. Each state contains exactly 27 rules:

```json
{"next": null, "write": [0, 0, 0], "move": [1, 1, 1]}
```

`next` is a valid state index or `null` to halt. Symbol codes are blank=0, zero=1,
one=2; movement codes are left=0, stay=1, right=2. Rules are indexed within a
state by `9*s0 + 3*s1 + s2`.

For `riscv`, `claim.json` contains one positive integer:

```json
{"cycles": 1000000}
```

Its `programs.json` contains `code`, a nonempty array of unsigned 32-bit
instruction encodings, and `data`, an array of unsigned bytes. Their combined
size is `4 * code.length + data.length`, strictly below $2^{20}$ bytes.
These numeric examples describe formats; they are not established scores.

The verifier generates immutable `TuringArtifact` or `RiscvArtifact` modules
from the delivered JSON. Each proof must establish its certificate and an
explicit equality binding its certified program/image to that artifact. The
only Comparator definition hole is the candidate program/image. Machine
semantics, input domain, vector condition, generated artifact, and claimed
score stay fixed.

## Build, verify, and CI

Lean, Mathlib, and the RISC-V dependency are pinned. Compile the protected
statements and regressions with:

```sh
lake exe cache get
lake build
python3 -m unittest discover -s .yukon -p 'test_*.py'
```

After adding a submission, generate its artifact and compile its proof locally:

```sh
python3 .yukon/generate_artifact.py --track turing
lake build TuringMain
# or:
python3 .yukon/generate_artifact.py --track riscv
lake build RiscvMain
```

Generated files are ignored by Git and never trusted by official verification.
The verifier independently regenerates artifacts and specializes the fixed
reference template from the selected track's numeric claim. Reference `sorry`
placeholders specify required theorems; candidate proofs must be complete.

Official verification requires Linux x86-64, Docker, Bubblewrap, Git, and
Zstandard. Yukon selects the appropriate schema-v2 track:

```sh
yukon setup --track turing
yukon run --track turing
# or:
yukon setup --track riscv
yukon run --track riscv
```

Each run independently compiles the reference and candidate in isolated
containers. Comparator rechecks their exported declarations, allowing only
`propext`, `Quot.sound`, and `Classical.choice`. Candidate `sorryAx` and extra
axioms are rejected. Only successful verification writes the selected track's
`.yukon/<track>/score.json` and acceptance receipt. Failed attempts remove stale
scores for that track without touching the sibling track's results.

The production workflows `benchmark-turing.yml` and `benchmark-riscv.yml` route
to a shared workflow on `blacksmith-16vcpu-ubuntu-2404`. They check out the exact
dispatched commit and upload separate artifacts retaining each exact score path.
`test-pr.yml` runs both tracks for ordinary PRs and manual tests. Yukon-owned
submission-only PRs use Yukon's scoring dispatch to avoid duplicate scoring runs.

**A missing or incomplete submission fails verification.** There is no
contract-only success path in the scoring workflows. This challenge-only branch
can pass local statement and regression builds while its full PR benchmark jobs
fail until valid submissions are supplied.

See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [LICENSE](LICENSE) for
sources and licensing.
