# Dimension-32 rank-dependent BKZ + exact SVP — candidate port

**Status: provisional, not yet accepted by Yukon.** The full Lean 4.36.0 RiscvMain target must still be built and checked by the official verifier. Do not treat the values below as scores until that succeeds.

| Metric | Proposed exact claim | Supplied dimension-32 leaderboard |
|---|---:|---:|
| W (cycles) | 83676846334762922429028056826 | 5350000000000000000000000000000000000 |
| S (bits) | 476672 | 455200 |
| gamma | 221046688/100000000 | 22104669/10000000 |

The candidate trades 21,472 additional bits (+4.72%) for ~63,936,444× smaller modeled worst-case cycle bound, with a slightly smaller gamma (2.21046688 versus 2.2104669). This is a proposed Pareto point, not strict domination in all three coordinates.

## Port

- Retains the exact 2,530-instruction RV64IM image from the supplied dimension-24 submission, including the rank-dependent schedule (maximum beta 19), dependent LLL insertion, final LLL and exact fixed-point SVP.
- Extends ambient rank to 32 and temporary padded rank to 33; fixed-point precision stays 256 bits, with the original 7-limb work and 5-limb MU quantities. The larger rectangular potential exponent is 28,016 and its swap fuel bound is 19,415,781.
- Extends the projected Hermite and half-log tables and computes rank axes out to 32. The symmetric ellipsoid coefficient floor becomes 1/250000, with 500000 additive slack in the uniform cost factor. The resulting integer cycle recurrence is checked over all ranks and retains HALT accounting.
- Reuses the **mathematical Hermite certificates only** (rank 30–32 Cohn–Elkies / joint Delsarte–Zubrilina and supporting modules) from the user-supplied dim-32 archive, not the leaderboard's machine algorithm. The gamma rational is rounded outward from sqrt(48861638055/10000000000).

The code and proof are derived from the supplied dimension-24 archive. Its documented upstream baseline is Layr-Labs/hermite-svp commit e4536666852a5eb5e27c3d195b7fe9266f762196 (Apache-2.0). The additional geometric-certificate source is the supplied dim-32 archive at da62a48b50e91856f7623147a8c64a1868956680. Please retain upstream and contributed-source credits when submitting.

## Checks performed

- Independently evaluated the exact integer cycle recurrence; it reproduces the original dimension-24 W exactly and yields the proposed W for dimension 32.
- Compiled standalone Lean 4.36.0 theorems for the extended geometric, weight, arithmetic, space and fuel constants, the exact enumeration cost table and the rounded cycle bound for every rank 1–32.
- Independent RV64IM smoke interpreter: all 32 schedule-dispatch cases; full machine runs on 1, 2, 5, 24, 25, 31 and 32 dimensional test bases; a full rank-32 case with one accepted insertion and an independently determined shortest vector of squared norm 25. These tests are not a proof of universal correctness.
- programs.json is byte-identical to the supplied dim-24 image (SHA-256 0b25f6e6606b7b58a3af60ab17ce86f054408e05fe7fceacb90537ec75519724).
- The upstream check-submission and generate_artifact.py preflight commands passed.
- No new axioms or sorry/admit placeholders were introduced into the submitted Lean source.

The local environment lacked enough disk space for the complete Mathlib cache, so the end-to-end certified target and official Docker validation remain outstanding.

## Verify on your Yukon runner

From the matching challenge checkout, replace submission/dim-32/ with this directory, preserving the trusted upstream files:

    track=dim-32
    lake exe cache get
    python3 .yukon/verify.py check-submission --track "$track"
    python3 .yukon/generate_artifact.py --track "$track"
    lake -f ".yukon/$track/lakefile.toml" build +RiscvMain:olean
    bash .yukon/setup.sh --track "$track"
    bash .yukon/run.sh --track "$track"

Check the export of certificate for only propext, Classical.choice and Quot.sound, and image_matches_artifact for no axiom dependencies. The decisive result is .yukon/dim-32/accepted.json, with the exact receipt and score. Do not submit a failed or incomplete proof.
