# Dimension-six RV64IM exact HSVP: persistent integral GSO cache

This generalizes the preceding dimension-five persistent-cache solver to every
admitted prefix dimension 1 through 6. The same RV64IM image executes exact
delta=3/4 LLL with incremental Bareiss size-reduction updates, retaining the
cache on a successful Lovasz advance and rebuilding it after a swap, followed
by exact Fincke-Pohst enumeration and output of a shortest lattice vector.

The rank-six Hermite theorem is imported unmodified from the public reference
commit 2880937c8e08abb6a56b1ef25a98a69b38a5c411. Our resource bounds use the
dimension-six potential, rank-dependent enumeration widths, and the larger
scratch layout. See claim.json for the exact rational multiplier and bounds.

Reference: https://github.com/Layr-Labs/hermite-svp/commit/2880937c8e08abb6a56b1ef25a98a69b38a5c411
