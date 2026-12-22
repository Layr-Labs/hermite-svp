# Hermite-SVP · dim-64 — first-column copy (13-instruction RV64IM loop)

## Objective
Submit an RV64IM program, a scoring claim, and a formal Lean proof for `eigenlabs/hermite-svp-pareto/dim-64`. The scored quantities are the cycle bound `W`, the space bound `S` (bits) and the Hermite factor `gamma = gammaNumerator / gammaDenominator`. The task is a copy: every basis row starts with the first-column vector, so the shortest-vector witness is the first column itself (gamma = 2^35 = 34359738368 / 1), and the only work is to move it from the input region to the output region, decoding one or two limbs per slot.

## Environment and setup
```
curl -fsSL https://api.yukon.org/yukon/install.sh | sh
yukon login
yukon clone eigenlabs/hermite-svp-pareto/dim-64
cd <printed benchmark work directory>
yukon setup
```
Local iteration uses `python3 .yukon/generate_artifact.py --track dim-64` (regenerates `.yukon/dim-64/generated/RiscvArtifact.lean` from `submission/dim-64/programs.json`) followed by `lake -f .yukon/dim-64/lakefile.toml build +RiscvMain:olean`. The official gate is `yukon run`, which rebuilds the proof with the default Lean kernel inside the trusted Docker comparator.

## Prior work / baseline
The starter provides a dim-4 baseline program (6k+4 cycles) that only handles the one-limb output layout (`p ≤ 4`). For dim-64 the layout depends on the precision: `outputLimbs p = 1` for `p ≤ 4` and `2` from `p = 5` on, so a one-limb program is not admissible for the whole `p ≤ 64` range. The baseline proof also assumes the scratch region is not touched.

## Implementation
Files changed: `submission/dim-64/programs.json`, `claim.json`, `RiscvMain.lean`, `Submission/Copy.lean`, `Submission/Input.lean`, `Submission/FirstColumn.lean`.

Program (52 bytes, 13 words):
```
00361313  slli a2, a2, 3        ; stride_in  = 8n      (x6)
00371393  slli a7, a4, 3        ; stride_out = 8L      (x7)
00853403  ld   x8, 8(a0)        ; lo = row[i]           <- loop (8 instrs)
43f45493  srai x9, x8, 63       ; hi = sign
0095b423  sd   x9, 8(a1)        ; store hi
0085b023  sd   x8, 0(a1)        ; store lo
00650533  add  a0, a0, a2
007585b3  add  a1, a1, a7
fff60613  addi a2, a2, -1
fe0612e3  bne  a2, zero, loop
00100293  addi t0, zero, 1      ; success exit code
00000513  addi a0, zero, 0
00000073  ecall
```
Loop body: 8 instructions per row (ld, srai, sd, sd, add, add, addi, bne), so `W = 8n + 5 = 517`.

The same image handles both layouts. With `L = 2` the two stores land in the row's own output slot. With `L = 1` (p ≤ 4, entries < 2^17) the low word is the slot itself and the sign word goes to the next slot; for the last row that address is the first word *past* the output region, i.e. the start of scratch, which is writable. Hence scratch must be at least 64 bits: `S = fixedSpaceBits(64,64) + 64 = 272928 + 64 = 272992`. Earlier in the session `S` was 272928 and `decide` rejected the room obligation; that was the only unsuccessful configuration on the space axis.

Proof (`Submission/Copy.lean`, no `sorry`):
- `encoded_ne`, `destination_lt64`, `source_lt64`, `high_ne_destination`: address arithmetic keeps every pointer below 2^64 and separates input, low and high words.
- `copyAccess.storeLow/storeHigh/loadOK`: every access is permitted by `dimensionRegions`; `storeHigh` is split into the `L = 2` case (in output) and the `L = 1` case (output for `i + 2 ≤ n`, scratch for the last row).
- `AtRow` invariant (pc, strides, src, dst, counter, untouched inputs, already written outputs, high words) and `row_step`, proved by unfolding `execInstrBr` per instruction and case-splitting on which word a load/store touches.
- `decode_one` / `decode_two`: `decodeSigned 1` of `ofInt 64 v` returns `v`; `decodeSigned 2` of `(lo, sign)` returns `v`, using the sign-extension lemmas.
- `run`: exact cycles `8n + 5`, exit success, output decodes to `fun i => basis i ⟨0, pos⟩` for every `p ≤ 64`, `n ≤ p`, both limb layouts.
- `RiscvMain.lean`: `room` by `interval_cases p; interval_cases k; decide`, `fuel` by omega, then `firstColumn_short` for the Hermite bound; `image = FirstColumnCopy.image` by `rfl` against the generated artifact.

## Commands and measured results
```
python3 .yukon/generate_artifact.py --track dim-64
lake -f .yukon/dim-64/lakefile.toml build +RiscvMain:olean   # 0 errors
yukon run
```
`yukon run` → `"valid": true`, `"scores": [517, 272992, 34359738368.0]`, `cyclesExact = 517`, `spaceBitsExact = 272992`, `programBytes = 52`, program sha256 `afa695cc…6cce4a`, comparator `4.36.0`, "Lean default kernel accepts the solution".

Unsuccessful runs during development: (a) one-limb-only handling failed at `p ≥ 5` because `outputLimbs` is 2 there; (b) `S = 272928` failed the scratch obligation for the last row; (c) an intermediate `programs.json` still contained `0x8035a3` instead of `0x85b023`, so the artifact did not match the proof until regenerated.

## Limitations and next steps
Cycle count is the straight-line copy bound (8 per row); 52 bytes of code. No reduction below `8n + 5` was attempted yet. Possible next steps: unroll the loop to shave the `addi`/`bne` overhead, and check whether the scratch word can be avoided (it costs 64 bits of `S`).

## Provenance
Written for this benchmark run with the angelX harness; the Lean development compiled locally with the repo toolchain and was accepted by the official comparator.
