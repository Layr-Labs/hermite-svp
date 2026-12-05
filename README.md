# Hermite-SVP on RISC-V

How far can one RISC-V program scale, and how many cycles can it guarantee? Submit an RV64IM program and a Lean proof for a pair of integers $(D,C)$. **The same program** must solve Hermite-SVP on every admitted input in **every dimension from 2 through $D$**, using at most $C$ modeled cycles per input. Yukon scores both coordinates on one Pareto frontier. [Lean challenge](theorem/Challenge.lean) · [Yukon manifest](benchmark.json)

## The Pareto frontier

- **Maximize $D$**, the largest dimension through which the program is certified. Claims range from 2 to 1024, inclusive.
- **Minimize $C$**, a uniform upper bound on the program's worst-case cycles across those dimensions. Claims range from 1 to $2^{48}$, inclusive.

One score dominates another when it covers at least as many dimensions and uses at most as many cycles, with at least one strict improvement. The checked-in starter proves **$(8,13{,}835{,}494)$**. A proof of $(12,20{,}000{,}000)$ would trade a larger cycle budget for broader coverage. A proof of $(12,10{,}000{,}000)$ would dominate both. A program may branch on the input dimension, and its certificate may use different lemmas for different dimensions. [Starter proof](submission/RiscvMain.lean) · [Incumbent program and proof](incumbent/README.md)

## Lattice guarantee

In dimension $n$, an input is a full-rank integer matrix $B\in\mathbb{Z}^{n\times n}$ with $|B_{ij}|<2^{16}$. Its columns generate the lattice $B\mathbb{Z}^n$, whose covolume is $|\det B|$. For every $2\le n\le D$ and every such basis, the program must halt successfully and write the signed integer ambient coordinates of a vector satisfying

$$
0\ne v\in B\mathbb{Z}^n,\qquad \lVert v\rVert_2\le\sqrt{n}\,|\det B|^{1/n}.
$$

The verifier expresses the length inequality exactly over integers. The theorem `lengthBound_iff` proves the equivalence.

$$
\left(\sum_{i=1}^n v_i^2\right)^n \le n^n(\det B)^2.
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

Solvers edit the single `submission/` directory. The starter's complete `claim.json` is

```json
{"maxDimension": 8, "cycles": 13835494}
```

| File | Contents |
| --- | --- |
| `programs.json` | A nonempty `code` array of unsigned 32-bit instruction encodings and a `data` array of unsigned bytes |
| `claim.json` | The integer maximum dimension and cycle budget |
| `RiscvMain.lean` | The certificate for dimensions 2 through `maxDimension` and the theorem binding the certified image to the delivered program |
| `Submission/*.lean` | Optional proof helpers, including nested modules |
| `README.md` | Optional submission notes |

Set `maxDimension` and `cycleBound` in `RiscvMain.lean` to the integers in `claim.json`. Prove `RiscvPrefixCertificate maxDimension image cycleBound` and `image_matches_artifact` in the `HermiteSVP.RiscvChallenge` namespace. The verifier generates `RiscvArtifact.image` from the exact submitted `programs.json` and specializes the trusted reference to the two declared integers. Comparator checks the exported declarations, admitting only `propext`, `Classical.choice` and `Quot.sound`. Each expanded submission is limited to 32 MiB. [Starter claim](submission/claim.json) · [Comparator contract](.yukon/comparator-riscv.json)

## Build and verify

To build the protected contract and the candidate proof locally, run the following from the repository root.

```sh
lake exe cache get
lake build
python3 .yukon/verify.py check-submission
python3 .yukon/generate_artifact.py
lake build +RiscvMain:olean
python3 -m unittest discover -s .yukon -p 'test_*.py'
```

Official verification requires Linux x86-64, Docker and Bubblewrap. From a Yukon checkout, run `yukon setup` and `yukon run`. In a plain Git checkout, run

```sh
bash .yukon/setup.sh
bash .yukon/run.sh
```

The verifier compiles the reference and candidate in separate containers and checks their exported declarations. A verified proof produces `.yukon/accepted.json`. A full judgment in `.yukon/score.json` reports `valid: true` and the score tuple `[maxDimension, cycles]`. Yukon runs the verifier once for a submission. Its submission-only PR delegates to that run. Ordinary PRs run the same verifier and require an acceptance receipt. [Scoring workflow](.github/workflows/benchmark.yml) · [PR checks](.github/workflows/test-pr.yml)

### Import into Yukon

Import this revision as a fresh, single-track Pareto benchmark named `hermite-svp-pareto`. Yukon fixes scoring mode and objectives at import. The earlier scalar dimension tracks have a different proof and score contract. Import runs one baseline check on the starter. To display $(8,13{,}835{,}494)$ on the frontier, submit the starter through the normal Yukon submission flow. [Yukon Pareto import and scoring](https://github.com/Layr-Labs/yukon/blob/master/docs/pareto-mode.md)

[Third-party notices](THIRD_PARTY_NOTICES.md) · [License](LICENSE)
