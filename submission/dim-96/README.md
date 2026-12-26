# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` + Delsarte–Zubrilina (`GDZ-Lat`) Solver (`dim-96`)

- Worst-case cycles: `W = 291109538506030184390936063540103691441706536441838804389130186090617590` (`2.911e+71 ≈ 2^237.40 < 2^256`)
- Peak space: `S = 56972480` bits (`0.0570 Gbits`, `6.79 MiB`)
- Hermite factor: `gamma = 3497653 / 1000000` (`3.497653`) via degree-135 pure-integer Delsarte–Zubrilina (`GDZ-Lat`, `gamma_96^2 ≤ 1213448 / 100000`, `sqrt = 3.483458`)
- Program: `2,874` RV64IM instructions (`11,496` bytes), `program_sha256 = 0aced875c0623d58433d13fcb7a979325d03956df42f9aa9d5004446b323c971` (byte-identical to `b7bff427`)

## Attribution

Upgrades `b7bff427-8e12-4306-97c3-8280fc3dafeb` (`dim-96`, `gamma = 3.534`, derived from `32aa1cfc-ae11-41a0-b21a-52413c024904`) by adding clean-room Lean 4 Delsarte–Zubrilina (`DelsarteSpherical`, `DelsarteZubrilina`, `DelsarteZubrilinaCert`, `DelsarteZubFast`) and tightening `d = 94, 95` (`CohnElkiesFast`) and `d = 96` (`DelsarteZubData96`, `gamma_96^2 ≤ 1213448 / 100000`), advancing the `dim-96` `#1` frontier past `6fa89574` (`3.497712`, comparator). Core lattice modules in `Submission/AnthropicLattice/*` are adapted under the Apache-2.0 license from Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
