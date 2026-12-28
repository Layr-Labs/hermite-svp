# Dimension 8: two-stage cached integral LLL and exact SVP

The RV64IM image executes exact δ=0.75 LLL, then δ=0.92 LLL using the same cached integral Gram–Schmidt routine, and exact Fincke–Pohst enumeration. The five-instruction dispatcher changes only the Lovász parameter register and preserves all original subroutine addresses. Stronger reduction gives formal enumeration widths [2,3,3,4,5,6,7,9]. All LLL stages are charged by separate conservative potential bounds. Scratch size is unchanged. The exact certified score is specified in claim.json.

The length certificate reuses the geometry of the previous dim-8 candidate and public commit 6a2cee703b6c69722956767de072a458083227e8; only unused rank 9–12 numeric certificates have been removed.
