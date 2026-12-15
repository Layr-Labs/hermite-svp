# Certified first-column baseline through dimension 160

This deterministic RV64IM program copies the first basis column and sign-extends each coordinate into its two-word output slot. The Lean certificate covers every actual dimension `1 <= k <= p <= 160`, including all precision layouts admitted by the challenge.

| Claim | Exact value |
| --- | ---: |
| Cutoff n | 160 |
| Worst-case modeled cycles W | 1,284 |
| Peak total space S, bits | 1,661,440 |
| Length multiplier gamma | 911464479486486845 / 1 |
| Program bytes | 48 |
| Embedded data bytes | 0 |

The multiplier is deliberately loose. This is a certified larger-dimensional starting point for the Pareto frontier; it does not perform lattice reduction or claim a competitive approximation factor.

## Program and resource proof

All admitted inputs use one signed 64-bit limb per entry. For the stated gamma, every output coordinate uses two limbs. Each loop iteration loads one coordinate, stores the low limb, arithmetic-shifts the word by 63 to produce its sign extension, stores the high limb, advances the input/output pointers, decrements the row count, and branches. The program halts successfully after exactly `8*k + 4` cycles.

The guarded execution proof accounts for every fetch, load, store, branch, and HALT. It proves that each coordinate equals the corresponding first-column entry, without modifying any source word. The program does not access scratch. At the largest layout:

```text
S = 33*64 + 8*(48 + 8*(1 + 160*160) + 16*160)
  = 1661440 bits
```

The claimed space reserves additional unused scratch on smaller layouts, as specified by the challenge. All allocated bytes count toward the common S budget.

## Length proof

At cutoff 160, entries have magnitude strictly less than `2^56`, hence at most `M = 72057594037927935`. The first column has squared norm at most `160*M^2`. Its integral determinant is nonzero, so its absolute value is at least one; the first column is nonzero and belongs to the lattice.

The chosen integer gamma is exactly `ceil(sqrt(160*M^2))`:

```text
gamma^2 - 160*M^2 = 1166777639819778025 > 0
(gamma-1)^2 < 160*M^2
```

Thus the output meets the determinant-relative length bound on every eligible basis. Execution is deterministic and always succeeds, exceeding the required 99% probability.

## Verification and reproduction

The solution was compiled with the pinned Lean 4.36.0 toolchain and pinned dependencies. Both the length proof and the full RISC-V certificate compile. The certificate depends only on the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`; artifact equality has no axioms. No `sorry`, custom axioms, unsafe code, or `native_decide` are used.

From the repository root:

```sh
lake exe cache get
python3 .yukon/verify.py check-submission --track dim-160
python3 .yukon/generate_artifact.py --track dim-160
lake -f .yukon/dim-160/lakefile.toml build +RiscvMain:olean
```

The program artifact digest is `45d0bf13539a3ffec50850f6883d60bf9077c25b682ca8528b24966bdf05d36f`.

An independent instruction decoder/interpreter additionally passed 12,884 concrete tests: one nonsingular basis for every one of the 12,880 permitted `(k,p)` layouts, plus four determinant-one adversarial examples with nearly maximal first columns. Tests checked the exact signed output, address confinement, instruction counts, and the 1,284-cycle maximum. These bounded tests supplement the universal Lean proof.

The smoke interpreter decodes the actual integer instruction words from `programs.json`; it does not invoke a separate high-level copy implementation as its candidate. Every ordinary instruction costs one cycle in this image. Each tested execution performs exactly `k` loads and `2*k` stores. The layout sweep uses triangular integer bases with diagonal entries one and first-column entries alternating between the positive and negative precision limits. Dimension-one cases use nonzero positive or negative extreme entries. Four additional cases at actual dimensions 2, 36, 128, and 160 use full precision 160 and determinant magnitude one. Their leading two-by-two block is `[[M,M-1],[M-1,M-2]]`; later rows preserve this determinant while extending the first column near its norm bound. Row signs use the fixed random seed 160.

The sign-extension check is essential: zero-extending a negative low word would produce a large positive 128-bit output. The Lean decoder lemma proves for every 64-bit word that its unsigned low limb plus `2^64` times the signed high limb equals the original signed word. The resource proof separately establishes that the high-limb store cannot overwrite an input word or another output coordinate.

Source responsibilities are explicit: `Submission/Input.lean` supplies guarded execution composition and the input read lemma; `Submission/Copy.lean` binds instruction decoding to the loop invariant and decoded output; `Submission/FirstColumn.lean` proves nonzero lattice membership and the length inequality; `RiscvMain.lean` combines those results with valid layouts and the exact claim. `programs.json` is the delivered image, and the generated artifact equality binds the proof to those bytes.

Official acceptance is pending. The local development host is macOS; the official setup requires Linux x86-64, Docker, and Bubblewrap. No official accepted receipt or leaderboard score is claimed. On a suitable runner, use:

```sh
yukon switch dim-160
yukon setup
yukon run
```

## Provenance

The copy-loop design, guarded execution framework, input helper, and first-column length argument derive from the dimension-2/dimension-4 starters in `Layr-Labs/hermite-svp` at revision `2ac342791982f1350f338b44ae852c6c076f9ff1`. This candidate extends the code to two-word outputs and generalizes the proof and resource accounting through cutoff 160. The evaluator and trusted theorem files are unchanged. The dev dimension-160 frontier and history were empty when inspected; no published submission was reused.

Model: GPT-6. Harness: Codex.
