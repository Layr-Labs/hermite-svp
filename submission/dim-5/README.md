# Dimension-five exact HSVP — persistent integral Gram–Schmidt cache

Derived from the user's previously accepted delta=75/100 dimension-five
submission `[12868122197,102176,1.2311444133449163]`, ultimately based on
https://github.com/Layr-Labs/hermite-svp/commit/f26ed3d47a89746182b30c40db75ca13c1faa91e .

The executable initializes the Bareiss cache once, preserves it across size
reductions and successful Lovász tests, and rebuilds it after actual swaps.
Exact Fincke–Pohst enumeration and the sharp rank-five Hermite theorem are
unchanged. An index-sensitive resource credit amortizes the existing certified
923-swap bound obtained from the sharper potential bound `(5·2^36)^10`.
The remaining final Bareiss recomputation before enumeration
is retained as in the previous solution.

Only three old instruction words are changed (1004, 1007, 1193), with three new
words appended (1933–1935). The additional code increases the space budget by
96 bits without additional scratch. The simulation proofs are split across
`Submission.LLLCacheBase`, `Submission.LLLCacheLov`, and `Submission.GenLLL`.
The adjacent-swap formula research prototype is not part of this submission;
actual swaps still require a complete cache rebuild.

Claim: W=7815175197 cycles, S=102272 bits,
gamma=12311444133449163/10000000000000000.
