# Dimension-seven RV64IM exact HSVP: persistent integral GSO cache

This generalizes the accepted dimension-six persistent-cache solver to every
admitted prefix dimension 1 through 7. The unchanged RV64IM image executes
exact delta=3/4 LLL with incremental Bareiss size-reduction updates, retaining
the cache on a successful Lovasz advance and rebuilding it after a swap,
followed by exact Fincke-Pohst enumeration and output of a shortest lattice
vector.

The rank-seven geometric bound is imported unmodified from the public
reference commit bf90769d1f7977ca8f6b9fc5446be9e4737c1d9b. The same squared
length bound is rounded upward more tightly in the rational claim. Our
resource bounds use the dimension-seven potential, weighted intermediate
projection estimates, rank-dependent enumeration widths, and the larger
scratch layout. See claim.json for the exact rational multiplier and bounds.

Reference: https://github.com/Layr-Labs/hermite-svp/commit/bf90769d1f7977ca8f6b9fc5446be9e4737c1d9b
