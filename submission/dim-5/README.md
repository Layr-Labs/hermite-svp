# Dimension-five exact HSVP — 3/4 LLL with incremental integral Gram–Schmidt

Derived from the user's previously accepted incremental size-reduction
submission [327882758145,102176,1.2311444133449163], and ultimately from
https://github.com/Layr-Labs/hermite-svp/commit/f26ed3d47a89746182b30c40db75ca13c1faa91e.

This version changes one RV64IM instruction at word 15, from
`addi x25,x0,99` to `addi x25,x0,75`, choosing exact 75/100 LLL.
The executable still consists of 1933 words. It retains the incremental
Bareiss minor update at size reduction, the full Bareiss computation at
LLL visits and after swaps, exact Fincke–Pohst enumeration, and the sharp
dimension-five Hermite proof.

The Lean proofs specialize the weaker LLL condition to rank at most five,
prove 926 as a conservative swap budget using the integral potential,
and establish strict enumeration interval widths 2,3,4,6,8. The latter uses
the existing machine radius sqrt(f*d-1), so no machine-code change to the
enumerator is required. All signed arithmetic, memory and machine
execution obligations are retained.

Claim: W = 12868122197 cycles, S = 102176 bits,
gamma = 12311444133449163 / 10000000000000000.
