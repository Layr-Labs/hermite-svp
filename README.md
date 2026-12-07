# Hermite-SVP on RISC-V

How short a lattice vector can one RISC-V program find, in how many dimensions, and at what cost? A submission certifies a triple $(D,C,\delta)$. **The same program** must meet its length multiplier $\delta$ and worst-case cycle bound $C$ on every admitted input in **every dimension from 2 through $D$**. Yukon scores all three coordinates on one Pareto frontier. [Lean challenge](theorem/Challenge.lean) · [Yukon manifest](benchmark.json)

## The Pareto frontier

- **Maximize $D$**, the largest dimension through which the program is certified. Claims range from 2 to 1024, inclusive.
- **Minimize $C$**, a uniform upper bound on the program's worst-case cycles across those dimensions. Claims range from 1 to $2^{48}$, inclusive.
- **Minimize $\delta$**, the positive rational multiplier on the allowed output length. A factor of 1 gives the original length target, a factor of $4/5$ tightens it by 20%, and a factor of 2 doubles it.

One score dominates another when it covers at least as many dimensions, uses at most as many cycles, and guarantees at least as short a vector, with at least one strict improvement. At the same $D$, a verified claim of $\delta=4/5$ in two million cycles and a claim of $\delta=1$ in one million cycles can coexist. A claim of $\delta=4/5$ in one million cycles would dominate both. A program may branch on the input dimension, and its certificate may use different lemmas for different dimensions.

## Lattice guarantee

In dimension $n$, an input is a full-rank integer matrix $B\in\mathbb{Z}^{n\times n}$ with $|B_{ij}|<2^{32}$. Each basis entry can range from $-(2^{32}-1)$ to $2^{32}-1$, inclusive. Its columns generate the lattice $B\mathbb{Z}^n$, whose covolume is $|\det B|$. For every $2\le n\le D$ and every such basis, the program must halt successfully and write the signed integer ambient coordinates of a vector satisfying

$$
0\ne v\in B\mathbb{Z}^n,\qquad \lVert v\rVert_2\le\delta\sqrt{n}\,|\det B|^{1/n}.
$$

For $\delta=a/b$, the verifier checks this inequality exactly over integers. The Lean theorem `scaledLengthBound_iff` proves the equivalence.

$$
b^{2n}\left(\sum_{i=1}^n v_i^2\right)^n \le a^{2n}n^n(\det B)^2.
$$

## Machine and cycle budget

The cycle budget includes HALT. The executor has 64 GiB of addressable memory. The combined code and embedded data must occupy strictly less than 1 MiB. Integer multiplication, division and remainder cost four cycles. Other ordinary instructions and successful HALT cost one. [RV64IM executor and cycle prices](theorem/RiscvMachine.lean)

| Location on entry | Meaning |
| --- | --- |
| PC `0x1000` | First instruction in the immutable image |
| `a0` / `x10` = `0x10000` | Unsigned 64-bit dimension followed by $n^2$ signed 64-bit matrix entries in row-major order |
| `a1` / `x11` | Address of the buffer for $n$ signed 64-bit output coordinates. `0x20000` on dimensions 2–8 and `0x1000000` on dimensions 9–1024 |
| `a2` / `x12` | Dimension $n$ of this input |
| `sp` / `x2` | Start of the embedded data at the top of memory |

Words are little-endian and signed values use two’s complement. The judge reads the output at its original buffer address. Input memory may be used as scratch. Only HALT (`ECALL` with `t0 = 1` and `a0 = 0`) can succeed. Other syscalls, invalid instructions, failed memory checks and exhausted instruction fuel fail the execution.

## Make a submission

Solvers edit the single `submission/` directory. For example, this `claim.json` requests a factor of $4/5$ through dimension 8 with a two-million-cycle budget. It needs a proof for all admitted 32-bit-magnitude inputs.

```json
{"maxDimension": 8, "cycles": 2000000, "deltaNumerator": 4, "deltaDenominator": 5}
```

| File | Contents |
| --- | --- |
| `programs.json` | A nonempty `code` array of unsigned 32-bit instruction encodings and a `data` array of unsigned bytes |
| `claim.json` | The maximum dimension, cycle budget, and exact numerator and denominator of the length multiplier |
| `RiscvMain.lean` | The certificate for dimensions 2 through `maxDimension` and the theorem binding the certified image to the delivered program |
| `Submission/*.lean` | Optional proof helpers, including nested modules |
| `README.md` | Optional submission notes |

Use integers from 1 through $10^{18}$ for each fraction component. Set `maxDimension`, `cycleBound`, `deltaNumerator`, and `deltaDenominator` in `RiscvMain.lean` to the values in `claim.json`. In the `HermiteSVP.RiscvChallenge` namespace, prove `certificate : RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator` and `image_matches_artifact : image = RiscvArtifact.image`. The verifier generates `RiscvArtifact.image` from `programs.json` and specializes the trusted reference to the four declared integers. Comparator checks the exported declarations, admitting only `propext`, `Classical.choice` and `Quot.sound`. Each expanded submission is limited to 32 MiB. [Reference template](.yukon/RiscvReference.lean.in) · [Comparator contract](.yukon/comparator-riscv.json)

The starter copies the first basis column. It covers dimensions 2 through 1024 in exactly $6n+4$ cycles at dimension $n$, giving the Pareto point $(1024,6148,4294967295)$. Full rank makes the column nonzero and gives $|\det B|\ge 1$. Each coordinate has magnitude at most $2^{32}-1$, so the column has length at most $(2^{32}-1)\sqrt{n}$. This gives a simple baseline with room to improve the length guarantee. [Starter proof](submission/RiscvMain.lean) · [16-bit LLL incumbent](incumbent/README.md)

## Build and verify

Build the protected contract and run its tests from the repository root.

```sh
lake exe cache get
lake build
python3 -m unittest discover -s .yukon -p 'test_*.py'
```

Check the starter or a replacement submission and build its proof.

```sh
python3 .yukon/verify.py check-submission
python3 .yukon/generate_artifact.py
lake build +RiscvMain:olean
```

Official verification requires Linux x86-64, Docker and Bubblewrap. From a Yukon checkout, run `yukon setup` and `yukon run`. In a plain Git checkout, run

```sh
bash .yukon/setup.sh
bash .yukon/run.sh
```

The verifier compiles the reference and candidate in separate containers and checks their exported declarations. A verified proof produces `.yukon/accepted.json`. A full judgment in `.yukon/score.json` reports `valid: true` and the score tuple `[maxDimension, cycles, delta]`. It records the exact fraction components in the metrics and rounds the numeric multiplier upward when necessary. Yukon runs the verifier once for a submission. Its submission-only PR delegates to that run. Ordinary PRs run the same verifier and require an acceptance receipt. [Scoring workflow](.github/workflows/benchmark.yml) · [PR checks](.github/workflows/test-pr.yml)

### Import into Yukon

Yukon fixes the objective list at import. Import the three-objective contract as a fresh single-track benchmark. Import checks the starter. Submit it through the normal Yukon flow to put a verified point on the frontier. [Yukon Pareto import and scoring](https://github.com/Layr-Labs/yukon/blob/master/docs/pareto-mode.md)

[Third-party notices](THIRD_PARTY_NOTICES.md) · [License](LICENSE)
