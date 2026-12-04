# Hermite-SVP on RISC-V

Choose a lattice dimension from **2 through 1024**. Each dimension has its own Yukon track and leaderboard. Submit an RV64IM program that finds a short nonzero vector for every admitted basis of that dimension. The score is its **proved worst-case cycle bound**. Lower is better.

All 1,023 tracks instantiate one [Lean challenge statement](theorem/Challenge.lean). For example, `dim-64` checks `RiscvDimensionCertificate 64 image cycleBound`. A proof covering several dimensions can be reused on each applicable track. Programs and scores can differ across dimensions.

## Lattice guarantee

An input is a full-rank integer matrix $B\in\mathbb{Z}^{n\times n}$ with $|B_{ij}|<2^{16}$. Its columns generate the lattice $B\mathbb{Z}^n$, whose covolume is $|\det B|$. On **every** such basis at the selected dimension, the program must halt successfully and write the signed integer ambient coordinates of a vector satisfying

$$
0\ne v\in B\mathbb{Z}^n,\qquad \lVert v\rVert_2\le\sqrt{n}\,|\det B|^{1/n}.
$$

The verifier expresses the length inequality exactly over integers. The theorem `lengthBound_iff` proves the equivalence.

$$
\left(\sum_{i=1}^n v_i^2\right)^n \le n^n(\det B)^2.
$$

## Machine and cycle budget

A submission claims an integer bound $1\le C\le 2^{48}$. The same image must solve every admitted input of the selected dimension within $C$ modeled cycles, including HALT. The executor has 64 GiB of addressable memory. The combined code and embedded data must occupy strictly less than 1 MiB. Integer multiplication, division and remainder cost four cycles. Other ordinary instructions and successful HALT cost one. [RV64IM executor and cycle prices](theorem/RiscvMachine.lean)

| Location on entry | Meaning |
| --- | --- |
| PC `0x1000` | First instruction in the immutable image |
| `a0` / `x10` = `0x10000` | Unsigned 64-bit dimension followed by $n^2$ signed 64-bit matrix entries in row-major order |
| `a1` / `x11` | Address of the buffer for $n$ signed 64-bit output coordinates. `0x20000` on dimensions 2–8 and `0x1000000` on dimensions 9–1024 |
| `a2` / `x12` | Selected dimension |
| `sp` / `x2` | Start of the embedded data at the top of memory |

Words are little-endian and signed values use two’s complement. The judge reads the output at its original buffer address. Input memory may be used as scratch. Only HALT (`ECALL` with `t0 = 1` and `a0 = 0`) can succeed. Other syscalls, invalid instructions, failed memory checks and exhausted instruction fuel fail the execution.

## Submit for one dimension

Each track has one editable directory, `submissions/dim-N/`. For example, a `dim-64` submission consists of the following files under `submissions/dim-64/`.

| File | Contents |
| --- | --- |
| `programs.json` | A nonempty `code` array of unsigned 32-bit instruction encodings and a `data` array of unsigned bytes |
| `claim.json` | One positive integer bound, e.g. `{"cycles": 1000000}` |
| `RiscvMain.lean` | The cycle certificate and the theorem binding the certified image to the delivered program |
| `Submission/*.lean` | Optional proof helpers, including nested modules |
| `README.md` | Optional submission notes |

Each expanded submission is limited to 32 MiB. The verifier accepts regular source files only. It generates `RiscvArtifact.image` from `programs.json` and `RiscvArtifact.dimension` from the selected track. The public theorem header must spell the dimension as a numeral, e.g. `theorem certificate : RiscvDimensionCertificate 64 image cycleBound := by` for `dim-64`. Comparator matches that statement against the trusted reference. The proof body can use shared lemmas and `RiscvArtifact.dimension`. The reference also fixes the bound from `claim.json`. Comparator checks both required theorems, admitting only `propext`, `Classical.choice` and `Quot.sound`.

Dimensions 2–8 include a starter with a bound of **13,835,494 cycles**. These seven entries reuse the same program and one existing proof covering dimensions 1–8. The declarations in [the dimension-8 submission](submissions/dim-8/RiscvMain.lean) show how to specialize that proof to a track. [Incumbent algorithm and proof](incumbent/README.md)

Dimensions 9–1024 start **unsolved**. On import, Yukon’s scalar leaderboard needs a numeric baseline. An empty track starts at **281,474,976,710,657** ($2^{48}+1$), labeled `unsolved` in the score metrics. This marker carries no program or proof. The first accepted program replaces it with a certified score of at most $2^{48}$. If a track already contains an entry, the baseline workflow verifies that entry in full.

## Build and verify

Build the shared statement and run the regression tests from the repository root.

```sh
lake exe cache get
lake build
python3 -m unittest discover -s .yukon -p 'test_*.py'
```

To work on a track locally, select the same track when generating the program module and when building the proof. This example uses the checked-in dimension-8 entry.

```sh
track=dim-8
python3 .yukon/verify.py check-submission --track "$track"
python3 .yukon/generate_artifact.py --track "$track"
lake -f ".yukon/$track/lakefile.toml" build +RiscvMain:olean
```

Official verification requires Linux x86-64, Docker and Bubblewrap. From a Yukon checkout for the selected track, run `yukon setup` and `yukon run`. The equivalent commands for a plain Git checkout are

```sh
bash .yukon/setup.sh --track dim-8
bash .yukon/run.sh --track dim-8
```

The verifier compiles the reference and candidate in separate containers and checks their exported declarations. Acceptance writes `.yukon/dim-8/dim-8-score.json` and `.yukon/dim-8/accepted.json` for this example. Each dimension has its own output paths.

The [schema-v2 manifest](benchmark.json) is generated from the dimension roster. After changing the track configuration, run `python3 .yukon/generate_manifest.py`. `python3 .yukon/generate_manifest.py --check` detects drift. The shared [benchmark workflow](.github/workflows/benchmark.yml) evaluates one dimension per Yukon dispatch. The [Test PR workflow](.github/workflows/test-pr.yml) checks edited entries and exercises dimension 8 when the shared harness changes. Yukon handles score verification for its own single-track submission branches.

### Import into Yukon

Import this revision as a **new schema-v2 challenge**. Yukon’s in-place conversion from schema v1 requires a track with the original evaluation contract. The previous score covered dimensions 1–8 together, and each new track has a different statement and editable path. A fresh import runs one baseline workflow per dimension. Only baselines with an actual program run the proof verifier.

[Third-party notices](THIRD_PARTY_NOTICES.md) · [License](LICENSE)
