# Hermite-SVP: proved asymptotic runtime

Prove that one deterministic algorithm solves Hermite-SVP in every positive
dimension, and improve its **worst-case exponential runtime coefficient**.
Submissions contain a finite machine program and a Lean proof about that exact
program. The score is a nonnegative rational number **c; lower is better**.

The complete mathematical statement is in
[theorem/Challenge.lean](theorem/Challenge.lean), with the executor in
[theorem/Machine.lean](theorem/Machine.lean).
This branch contains **the challenge only**. No algorithm submission, baseline
exponent, or score is included.

## What must be proved?

The input is a full-rank integer matrix $B\in\mathbb Z^{n\times n}$, for any
positive dimension $n$. Its columns generate the lattice $B\mathbb Z^n$, whose
covolume is $|\det B|$. The program must terminate and output integer ambient
coordinates of a vector satisfying

$$
0\ne v\in B\mathbb Z^n,\qquad
\lVert v\rVert\le\sqrt n\,|\det B|^{1/n}.
$$

The guarantee applies to **every input basis**, including poorly conditioned
bases and arbitrarily large entries. It makes no Gaussian-heuristic or
random-lattice assumption. The mathematical length test is the exact integer
inequality

$$
\left(\sum_{i=1}^{n}v_i^2\right)^n
\le n^n(\det B)^2.
$$

`lengthBound_iff` proves in Lean that this test is equivalent to the square-root
formula above. A separate condition proves membership in the column lattice by
an integer linear combination; merely outputting a short integer vector is
insufficient. Zero is explicitly excluded.

## Runtime and score

A claim $c\ge0$ must satisfy the following quantifiers:

$$
\exists k\in\mathbb N,\quad
\forall\varepsilon>0,\quad
\exists K>0,\ N\ge1,\quad
\forall n\ge N,\ b\ge1,\quad
\forall B\in\mathbb Z^{n\times n},
$$

whenever $\det B\ne0$ and $|B_{ij}|<2^b$ for every entry, the same submitted
program must produce a qualifying vector within

$$
T(B)\le K\,(nb)^k\,2^{(c+\varepsilon)n}
$$

machine steps. Thus the target is $2^{(c+o(1))n}\,\mathrm{poly}(n,b)$ worst-case
time. The degree $k$ is fixed before $\varepsilon$. The constants $K,N$ cannot
depend on $b$ or on the input matrix. The program receives the basis and its
dimension, not the auxiliary bound $b$.

Correctness and termination are also required **in every positive dimension**,
including dimensions below $N$. There are valid inputs at arbitrarily large
dimensions; the input family never becomes empty because of a memory ceiling.

Score zero means subexponential dimension dependence, and need not mean
polynomial time. The score ignores multiplicative constants and polynomial
factors, so a better asymptotic score need not imply a faster practical
implementation. Published bounds for other computational models require a
proved translation before they establish this challenge's exponent.

## Fixed machine model

The program is a deterministic, three-tape machine:

- Each tape extends over all integer addresses and contains `blank`, `zero`, or
  `one`. There is no memory or dimension limit.
- One transition reads the three scanned cells, writes one symbol on each tape,
  and moves each head left, right, or nowhere. It costs **one step**.
- There are 27 transitions per control state, indexed by
  `9 * inputSymbol + 3 * outputSymbol + scratchSymbol`, with symbols numbered
  `blank = 0`, `zero = 1`, and `one = 2`.
- A transition either selects the next control state or halts after its writes
  and moves. Invalid transitions fault. Running out of a proposed step bound
  does not count as successful termination.
- Programs have **1–4,096 control states**. This is an explicit program-size
  restriction; it does not limit input size or working memory.

This adapts [commit.golf](https://github.com/Layr-Labs/commit.golf)'s relationship
between delivered code, execution semantics, and a proved cost. The unbounded
bit machine replaces its RV64IM interpreter so the theorem can cover
$n\to\infty$. The score counts this model's transitions, not RISC-V instructions,
processor cycles, elapsed seconds, or the time taken to check the Lean proof.

Initially all heads are at address zero and control is in state zero. Tape zero
contains the literal serialized input; the other tapes are blank. Input loading
is an interface operation, but reading and processing those symbols takes
machine steps. There are no precomputed input-dependent tables, primitive
lattice operations, external calls, or random oracles.

Integers are serialized using a sign bit and binary magnitude. Each magnitude
has a self-delimiting unary **digit-count** prefix, so an entry of $b$ magnitude
bits uses at most $2b+2$ tape cells. Dimension is encoded first, followed by the
$n^2$ matrix entries in row-major order. Zero has an empty magnitude payload.

Tape one must contain exactly the canonical encoding of the $n$ output
coordinates, starting at address zero, and blanks everywhere else. The proof
cannot hide computation in an output decoder or substitute an unrelated
abstract vector. Final head positions and the contents of the other tapes are
unrestricted.

## Submission files

Only `submission/` is solver-editable:

| File | Purpose |
| --- | --- |
| `programs.json` | The complete finite transition table. |
| `claim.json` | Exact nonnegative numerator and positive denominator for $c$. |
| `Main.lean` | The certificate and its linkage to the delivered program. |
| `Candidate/*.lean` | Optional supporting proof modules. |
| `README.md` | Optional explanation and reproducible development notes. |

For example, `claim.json` may contain:

```json
{"numerator": 2, "denominator": 1}
```

Both components are integers at most $10^{18}$; the denominator must be positive.
The two corresponding literals in `Main.lean` must match the claim exactly.
The reported floating-point score is rounded upward when necessary, while its
exact numerator and denominator remain in the score metadata.

`programs.json` has a `states` array. Every state contains exactly 27 objects:

```json
{"next": null, "write": [0, 0, 0], "move": [1, 1, 1]}
```

Here `next: null` halts; otherwise `next` is a valid zero-based state index.
`write` supplies the three symbols. Movements are numbered `left = 0`,
`stay = 1`, and `right = 2`. This example rule only illustrates the format;
a complete state needs all 27 rules.

The verifier generates an immutable `HermiteSVP.Artifact.program` from this
manifest. The submission must prove both:

```lean
certificate : HermiteSVP.Certificate program exponent
program_matches_artifact : program = HermiteSVP.Artifact.program
```

The equality ties the certified program to the exact delivered transition
table. The only Comparator definition hole is the candidate's `program`;
the generated artifact, machine rules, lattice condition, and exponent
definitions remain fixed.

## Build and verify

Lean and Mathlib are pinned. To compile the protected contract and its
regressions:

```sh
lake exe cache get
lake build
python3 -m unittest discover -s .yukon -p 'test_*.py'
```

Once you add a submission, generate its artifact and compile it for local proof
development:

```sh
python3 .yukon/generate_artifact.py
lake build Main
```

Regenerate after changing `programs.json`. The local generated module is
ignored by Git and is never trusted by official verification.
A successful Lake build is not an accepted challenge certificate.
The verifier's reference template contains an intentional `sorry` to specify the
required theorem; submissions must supply a complete proof.

Official verification runs on an unprivileged Linux x86-64 account with Docker,
Bubblewrap, Git, and Zstandard:

```sh
bash .yukon/setup.sh
bash .yukon/run.sh
```

Setup builds a trusted image containing only the fixed contract, dependencies,
and verification tools. Each run snapshots the submission, validates its data,
and independently compiles the generated reference and candidate in isolated
containers. Comparator rechecks their exported declarations and permits only
`propext`, `Quot.sound`, and `Classical.choice`. Candidate `sorryAx` and additional
axioms are rejected. Only successful verification writes `.yukon/score.json`.
A failed new attempt removes any previous score and acceptance receipt.

## Yukon and GitHub Actions

`benchmark.json` uses **schema 1** and defines one standalone scalar benchmark,
with lower scores preferred and a 32 MiB expanded submission limit. Yukon can
run the same entry points with `yukon setup` and `yukon run`.

The production `benchmark.yml` is dispatched by Yukon and checks out the exact
dispatched commit. It uses `blacksmith-16vcpu-ubuntu-2404`, runs setup and the
full benchmark, and uploads an artifact containing the exact path
`.yukon/score.json` plus its acceptance receipt.

`test-pr.yml` calls that same workflow for ordinary PRs and manual tests,
passing the exact PR head. When the entire `submission/` path is absent, it
runs setup and the contract/verifier tests without producing a score. As soon as
any submission is present, it requires the full proof-and-score flow; an
incomplete submission fails. Production Yukon dispatches always require a
verified submission.

Submission-only PRs on Yukon's same-repository
`submissions/*` branches leave scoring to Yukon's dispatch to avoid duplicate
runs. Contract changes, forks, and other branches still run the applicable PR
checks. A baseline submission can be added on a later branch.

Publishing/importing the challenge and installing its GitHub App are separate
repository administration steps. Yukon owns official submission scoring and
promotion; do not manually merge its submission PRs. Contract changes that
invalidate pending scores should carry the `yukon-unsafe` label.

Record reproducible context in submission notes. Use GitHub Discussions for
partial research when enabled, and remove secrets and private data before
posting notes or discussions.

## Reuse

See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [LICENSE](LICENSE).
