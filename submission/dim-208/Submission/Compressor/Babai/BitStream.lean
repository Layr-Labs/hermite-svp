import Submission.Compressor.Babai.BitWriter
import Submission.Compressor.Babai.BitReader

/-!
# Project 3: Babai Compression — Relocatable RV64IM Bit-Stream Module (`BitStream`)

Re-exports the verified relocatable bit-writer (`zeroBufCode`, `writeCoord2MCode`, `writeCoord2M_spec`)
and bit-reader (`readCoord2MCode`, `readCoord2M_spec`) for the winning `2M-Adapt` codec
(`Unary` `0^Q 1` + `Shifted-3` + LSB-first `m`-bit `encodeFixedLE`), with ZERO `DIVU`/`REMU`,
canonical zero-padding of unused bits in the `W = ceil(B/64)`-word `PackedVec`, and wrap-free
exact `B`-bit overflow guards.
-/
