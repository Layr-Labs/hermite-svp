# Multiword first-column certificate through dimension 400

The deterministic 92-byte RV64IM image copies the first column of the input
basis. Each coordinate is copied in its original fixed-width two's-complement
encoding, then its last word is shifted arithmetically by 63 bits and repeated
through the remaining output words. Full rank makes the copied column nonzero;
it is a lattice vector with coefficient vector `(1,0,...,0)`.

This cutoff uses the exact claim:

```json
{"n":400,"W":10807,"S":20585312,"gammaNumerator":1661534994731144841129758825350430700,"gammaDenominator":1}
```

For every actual dimension `1 <= k <= p <= 400`, the code reads the input
and output word counts from argument registers a3 and a4. The proof establishes
`0 < input_words < output_words`, with at most 2 input words and 4
output words at this cutoff. It supports the smaller-precision layouts too.
All reads and writes stay inside their complete allocated buffers.

The code has two inner loops per row: six instructions per copied input word,
and four instructions per sign-extension word. The remaining row setup,
sign-word setup, and row advance take seven cycles. The one setup multiplication
costs two cycles. Including entry and the final successful HALT, the exact cost is

`7 + k * (7 + 2*input_words + 4*output_words)`.

This is at most **10807 modeled cycles**. The image has no embedded data
and uses no scratch memory. The uniform space bound **20585312 bits** equals
the architectural registers and PC plus the 92 code bytes, full input buffer,
and full output buffer at `k = p = 400`. Smaller layouts satisfy the same bound.

Entries have magnitude at most `2^116-1`, so the squared norm of the first
column is at most `400*(2^116-1)^2`. Since `20^2 = 400`, its norm
is at most `20*(2^116-1)`. A nonzero integer determinant has absolute
value at least one, giving the claimed determinant-relative multiplier.

`Submission/Copy.lean` proves the exact guarded RV64 execution using generic
row, input-loop, and sign-extension-loop invariants. `Submission/Codec.lean`
proves that repeating the sign word preserves signed decoding; trusted
`InputLayout` then connects input limbs to their integers.
`Submission/FirstColumn.lean` supplies the length and lattice proof, and
`RiscvMain.lean` binds the image, resource bounds, and all covered layouts to the
benchmark certificate.

The guarded-instruction proof structure follows the repository's checked-in
starter. The sign-extension identity continues the earlier dimension-160 proof;
this candidate adds the generic padding induction and nested variable-width
execution proof. The full certificate compiles with the pinned Lean v4.36.0.
The program image digest is
`0aa4bea6cad77ba652febcc6d1e4d4958a074f975a0d46e44408c815996d35fc`.
