# Dimension-five exact HSVP — incremental integral Gram–Schmidt

Derived from the user's preceding dimension-five cycle-bound specialization of
https://github.com/Layr-Labs/hermite-svp/commit/f26ed3d47a89746182b30c40db75ca13c1faa91e.

The exact 99/100 LLL, exact Fincke–Pohst enumeration, and sharp dimension-five
Hermite proof are retained. The nonzero size-reduction branch at word 1060
now calls the cached minor update routine at words 1896..1932. It updates
M[i,c] -= q*M[j,c] for c <= j using the already verified multiword arithmetic.
The full Bareiss computation at the beginning of each LLL visit and before
enumeration is retained; adjacent swaps are not updated incrementally in
this version.

Claim: W = 327882758145 cycles, S = 102176 bits,
gamma = 12311444133449163 / 10000000000000000.
