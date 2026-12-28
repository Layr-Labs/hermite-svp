# Certified RV64IM exact Hermite-SVP, dimension 32

The submission certifies every prefix dimension `1 ≤ k ≤ p ≤ 32` for the supplied RV64IM program. The deterministic solver, program bytes, cycle bound, and space bound are inherited from the supplied accepted baseline.

| Quantity | Certified value |
| --- | ---: |
| Length multiplier `gamma` | `22104760 / 10000000 = 2.2104760` |
| Squared Hermite constant `gamma_32` | `4886204075 / 1000000000` |
| Worst-case cycles `W` | `5350000000000000000000000000000000000` |
| Peak space `S` | `455200` bits |

The dimension-32 mathematical bound uses a newly synthesized degree-135 Laguerre auxiliary polynomial and Zubrilina's parity-coset count. The search used a 240-bin short partition and a 160-bin tail partition. Exact degree-elevated Bernstein coefficient bounds then permitted merging the partition to 20 intervals, preserving the strict improvement. The global polynomial signs use integer SOS witnesses. Independent Lean modules check the radial intervals, the global signs, and the certificate metadata using kernel reduction. The radial interval checks use an exact radix-packed identity. Lean proves a coefficient-norm bound for the Möbius transform and uniqueness of signed digits under that bound, then connects the packed calculation to the original certificate checker.

For dimensions 30 and 31 the original Cohn–Elkies certificates remain in use. For dimensions 1 through 29 the proof uses Blichfeldt's bound. The exact minimum-vector bridge in `RiscvMain.lean` turns the squared Hermite constant into the length multiplier.
