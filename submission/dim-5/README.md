# Dimension-five exact HSVP — specialized LLL cycle bound

Derived from the evaluated submission at
https://github.com/Layr-Labs/hermite-svp/commit/f26ed3d47a89746182b30c40db75ca13c1faa91e.
The reference executable, exact SVP enumeration, and sharp Hermite theorem
are retained unchanged. The changes are to the certified worst-case cycle
analysis: the rank-five input bound gives Phi <= 2^384, at most 26496 LLL
swaps and 52996 loop visits, rather than Phi <= 2^1092 and 75348 swaps.
See Submission/GenLLL.lean and RiscvMain.lean.

Claim: W = 1420670877345, S = 100992 bits, gamma =
12311444133449163 / 10000000000000000 (sharp dimension-five bound).
