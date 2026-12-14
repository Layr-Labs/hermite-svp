# Hex LLL on the Hermite-SVP toolchain

This is an offline compatibility exercise for a separate follow-up to
[Hermite-SVP PR #151](https://github.com/Layr-Labs/hermite-svp/pull/151).
No Hex dependency is added to the challenge project, the benchmark
manifest, or the judge image.

## Pins

- [Hex LLL theory](https://github.com/leanprover/hex-lll-theory/tree/536b47408ad334646b9d3d0c0acf68be4f8c15d4)
  is the source of the native correctness lemmas. Its original Lake lock
  is saved as upstream-lake-manifest.json.
- Run it with Hermite-SVP's Lean v4.36.0
  and pinned Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Keep the Hex package revisions from the upstream Hex lock. Replace its
  other entries with the Hermite-SVP Lake lock. Use a fresh external
  worktree or checkout and a separate output directory.

The compatibility patches in this directory address the absent
Matrix.ofArray identifier in the literal recognizer, changes in how the
Desnanot–Jacobi proof elaborates matrix entry evaluation, and the renamed
strong-induction case binder in the Gram–Schmidt bridge. Apply each to the
corresponding Hex dependency checkout. None changes the reducer or its
specification. These are local portability patches, not upstream releases.

The intended follow-up imports only the native reducer correctness path
for the preprocessing theorem. This is not a machine-code implementation
or a bound on wrapper cycles or space.

## Reproduce

From the Hermite-SVP follow-up worktree with GitHub access, prepare a fresh
external checkout.
The Hermite-SVP checkout should already have its matching Lake packages
(for example, after building PrefixCertificate).

    bash docs/bounded-precision/hex-compat/prepare.sh "$PWD" /new/path/to/hex-lll-theory

From the Hermite-SVP follow-up worktree, run the standalone check.

    bash docs/bounded-precision/check-hex.sh /new/path/to/hex-lll-theory

The pinned upstream packages are used unchanged except for the listed
compatibility patches. The prepare script does not edit the scored
project or its Lake lock.
