# Dimension-eight RV64IM exact HSVP: persistent integral GSO cache

This generalizes the accepted dimension-seven persistent-cache solver to every
admitted prefix dimension 1 through 8. The unchanged RV64IM image executes
exact delta=3/4 LLL with incremental Bareiss size-reduction updates, retaining
the cache on a successful Lovasz advance and rebuilding it after a swap,
followed by exact Fincke-Pohst enumeration and output of a shortest lattice
vector.

The rank-eight and lower-rank geometric bounds are imported unmodified from
public reference commit 6a2cee703b6c69722956767de072a458083227e8. The same squared
length bound is rounded upward more tightly in the rational claim. Our
resource bounds use the dimension-eight potential, index-sensitive projection
growth, strict enumeration coordinate-radius bounds, and the rank-eight
scratch layout. See claim.json for the exact rational multiplier and bounds.

Reference: https://github.com/Layr-Labs/hermite-svp/commit/6a2cee703b6c69722956767de072a458083227e8
