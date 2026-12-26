# Certified RV64IM Fixed-Point `SlideDual` + Delsarte–Zubrilina (`GDZ-Lat`) Solver (`dim-41`)

- `gamma = 2447702 / 1000000` (`2.447702`, down from `2.455877` at identical `W` and `S`)
- `S = 2,898,336` bits (`353.8 KiB`)
- `W = 579,713,336,855,731,301,973,422,911,131,614,825,246` (`~2^128.77`)

Formalizes the cross-field **Delsarte–Zubrilina (`GDZ-Lat`)** lattice packing bound in Lean 4 using a zero-harmonics Fischer inner-product proof of Gegenbauer positive semidefiniteness (`DelsarteSpherical.lean`), exact concave-corner radial-shell angular separation and Abel summation (`DelsarteZubrilina.lean`), and a pure-integer degree-73 radial SOS + degree-12 antipodal Gegenbauer LP certificate (`DelsarteZubData41.lean`, certifying `gamma_41^2 <= 598830 / 100000`, `sqrt = 2.447100` — strictly below infinite-degree Cohn–Elkies inside Zubrilina's `2Λ` dead zone). Builds on `179f96c3` (and upstream `12e15109`, `8898320d`, `379aa095`, `c8a658ef`).
