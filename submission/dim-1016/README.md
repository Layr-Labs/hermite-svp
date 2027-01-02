# Dual-Compressed `D+P` BKZ Hermite-SVP Solver (`dim-1024`, `γ = 9,508.9910`, `S = 276.89 GiB`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 1024` with:

```json
{
  "n": 1024,
  "W": 114690305132879539979498333252169818512840669165142912276753219595692156694606,
  "S": 2378474527464,
  "gammaNumerator": 95089910,
  "gammaDenominator": 10000
}
```

- **Headline improvement on `dim-1024`:** Lowers the certified Hermite factor `γ` from `9,941.50` (`272d6b9d`, current `#1`) to **`9,508.99`** (**−4.35%**) while simultaneously lowering space `S` to **`276.89 GiB`** (smaller than `272d6b9d`'s `283 GiB`, strictly dominating `#1` on both `γ` and `S` with a deterministic `Pr = 1` worst-case guarantee, `W = 99.05%` of `2^256`). *(Compared to `fe0049483`'s `a3ba9b5a` that we forked from, `γ` drops **−10.88%** from `10,669.85` at the same ~`277 GiB` memory footprint.)*
- **Primary contribution — modular lattice basis compression (`Submission/Compressor/`):** Introduces a verified, runtime-parameterized RV64IM compression library that reduces primal or dual Hermite-SVP on a basis block to bounded-bit inputs in either the primal or the dual, letting us run dual block reduction directly inside a primal BKZ solver without high-precision matrix inversion.
- **Verified RV64IM artifact (`programs.json`):** `12,753` instruction words (`51,012` bytes, `data = []`), SHA-256 `6fd191a21133d2b727bbae590c1baa8acba41ee43fd581ede0e249abc96718e6`.

> **Reusable building blocks for future submissions:** Although this submission instantiates one `dim-1024` point, `Submission/Compressor/` is fully modular and runtime-parameterized over dimension (`n ≤ 1024`), block size, limb width, fixed-point precision, and bit-cap. Future submissions can drop these verified RV64IM routines into any dimension or solver—either directly on the top-level instance or inside block subroutines—with zero edits to the underlying machine code or proofs.

---

## What We Did

The previous lowest-`γ` submissions in high dimensions used purely primal block reduction algorithms, presumably because running dual reduction directly on projected subblocks was too expensive—mostly due to the large numbers introduced when inverting or maintaining dual bases. We show how to implement dual reduction efficiently as one instantiation of our general compression library (`Submission/Compressor/`), which in particular reduces dual Hermite-SVP on a basis block to low-bit-length primal Hermite-SVP.

Plugging this idea into `fe0049483`'s `dim-1024` BKZ engine (`a3ba9b5a`) allows us to run basis reduction with larger block sizes, yielding our result as follows:

1. **Dual-to-Primal Basis Compression — turning any primal HSVP solver into a dual HSVP solver on compact inputs:**
   - **Input/output reduction:** You give the compressor any basis (via its Gram–Schmidt / Cholesky representation) together with the indices `[a, a + k)` of a subblock (of arbitrary input bit-length); it outputs a **compact, bounded-bit upper-triangular integer basis** $Z \in \mathbb{Z}^{k' \times k'}$ with $k' \le k$ (fitting in a small fixed word width—here 64-bit signed integers; $k' = k$ when optional prefix trimming is not triggered) whose short vectors correspond to short vectors in the **dual** of the projected sublattice $\pi_a(b_a, \dots, b_{a+k-1})$, with only a small provable approximation loss $(1 + \eta)/(1 - \eta)$. The required output bit-width depends directly on the subblock's Gram–Schmidt spread, so **the better reduced the input basis is, the more compact $Z$ becomes** (e.g., at `k = 1024` and `1.01×` loss, `~230` bits after LLL drops to `~128` bits after Slide-16 or `~103` bits after Slide-32). You then invoke *any* primal HSVP solver as a black box on $Z$ to find a short nonzero integer coordinate vector $z \in \mathbb{Z}^{k'} \setminus \{0\}$, and our lift-and-insert step converts $z$ into a short dual vector $y \in \mathbb{Z}^k \setminus \{0\}$ and updates the primal basis in place.
   - **Modularity & generality:** The compression library (`Submission/Compressor/`) is completely decoupled from `dim-1024` and from this specific BKZ engine. Dimensions (`n ≤ 1024`), block sizes, limb widths, fixed-point precisions, and bit-caps are all passed at runtime, so future submissions can drop the exact same verified RV64IM routines into any dimension, block size, or solver.
   - **Additional unused compression modes included for reuse:** Alongside the dual-to-primal reduction used here, `Submission/Compressor/` includes the full 102-file verified compressor suite—adding drop-in implementations of **primal-to-primal** basis compression (reducing a primal block to a compact primal basis $Z \in \mathbb{Z}^{k' \times k'}$), **dual-to-dual** basis compression (`Mode A`, reducing a dual block to a compact dual basis without matrix inversion), and standalone **Babai vector compression** (`Babai/`, including `SlotBound.lean` and `Pack32.lean`)—none of which are invoked by this submission, but all of which are included for future submissions to reuse.

2. **Half-Dual, Half-Primal (`D+P`) Top-Level Block Reduction:**
   - Inside each top-level BKZ block (sizes `126..169`), instead of reducing the entire block purely primally, we split the block into a **dual-HKZ prefix** (the first `m ≤ 44` vectors, solved via our dual-to-primal compressor plus an in-place nested primal call) and a **primal-HKZ suffix** (the remaining `125` vectors, reusing `a3ba9b5a`'s frozen `b_2 = 125` inner reduction stack).
   - Conceptually, pairing a dual-HKZ prefix with a primal-HKZ suffix compresses *both* ends of a block's Gram–Schmidt profile simultaneously. Plugging this into the worst-case Bellman–Farkas analysis (alongside tightened degree-260 Cohn–Elkies Hermite bounds for `d = 167..169` and a tightened `70 · 2^40` top-block enumeration precision tier) yields strictly stronger block-reduction bounds at the same cycle budget, letting us push the main block size from `167 → 169` while keeping `a3ba9b5a`'s `b_2 = 125` inner ladder untouched.

3. **Staged Outer Schedule, Shrinking Causal Cone & Closing Prefix Step:**
   - Rather than running uniform full-width tours all the way to termination, we combine progressive pre-tours (`52 × 20 → 96 × 25 → 125 × 200`), main `D+P` tours (`169 × 45`), a **shrinking causal cone** (`(p, β) = (848, 169) → (679, 169) → (510, 169) → (341, 169) → (172, 169)`) that prunes provably dead tail calls whose effects can no longer propagate back to `b_0`, and a final `D+P` closing call on the leading `d = 169` prefix (formally cast as the 1-level base case of our `W14OuterSched` in-place `AEPS Left` combinator, generalizing our `dim-33` recursive AEPS submission `9dd42cac`).

---

## Implementation & Technical Details

For readers and future contributors inspecting or reusing the Lean proofs and RV64IM code, the key technical ingredients behind the high-level pipeline above are:

- **Inversion-free Dual-to-Primal Compression (`Mode B`: $W \widehat{T} = U$, `Submission/Compressor/Dual/`):**
  Instead of inverting an ill-conditioned Cholesky factor $R$ directly to high precision, Mode B reverses the Cholesky factor and computes a size-reduced triangular factor $\widehat{T}$ alongside an exact unimodular integer transform $U$ satisfying $W \widehat{T} = U$. Because $\widehat{T}$ is size-reduced, $U$ has tiny entries (`|U_{ij}| ≤ 257`, stored compactly as `int16_t`). We round $\widehat{T}$ using a division-free compensated triangular rounding kernel (`compRoundTriCode`, zero hardware `DIV`/`REM`) to produce the `int64` primal matrix $Z$, and after solving primal HSVP on $Z$ for $z$, we lift directly back to the dual via $y = P(U z)$.
- **Exact 1-shift prefix trimming (`s_trim`, `W13PLZDualPrimal.strim_exact_zero_prefix`):**
  Before compressing a dual block of size $q$, a 34-instruction scan finds the first index $s_{\text{trim}}$ with $2 D_{\text{fp}}[i] \ge D_{\text{fp}}[q - 1]$. We prove unconditionally that *every* dual vector short enough to improve the block vanishes identically on coordinates $< s_{\text{trim}}$, immediately bounding the Gram–Schmidt spread of the active suffix with zero heuristic and zero extra distortion.
- **Zero-blowup Sorting-GCD Dual Insertion (`Submission/Compressor/Adapters/DualEuclid*`):**
  Folding the lifted dual vector $y$ back into the primal basis (so its orthogonal complement spans the new prefix and the final Gram–Schmidt norm equals $1 / \|w\|_2$) uses an in-place sorting-GCD unimodular sweep that bounds entry growth by `≤ 2 · ‖y‖_∞` per update, avoiding the exponential coefficient blowup of naive extended-Euclidean chains.
- **In-place nested solver reuse & zero-shift integration (`W14DualLayout`, `W14DualProgram`, `W14DualExecNested`):**
  Rather than allocating a second `276.7 GiB` `CellLayout64` arena (`heap2`) for the small `k' ≤ 44` nested primal call, we save the host basis and control/stack state into our compact `92 MiB` compressor arena (`compArena`), run `a3ba9b5a`'s unmodified primal solver on $Z$ **in-place** on `heap1`, and restore the host state on return—cutting total space `S` in half to **`276.89 GiB`** (`2,378,474,527,464` bits) with zero edits to `Cell*` or `W6Exec*`. All compression kernels and format adapters (`BareissConvert`, `Digit32Unpack`, `YukonFormat`, `Mode B`, `DualEuclid`, triangular back-substitution) are appended as relocatable `SliceAt` bundles (`4,109` appended dual-tail words on top of `8,644` host/CE prefix words = `12,753` total RV64IM words / `51,012` bytes) with **zero PC shifts** in `a3ba9b5a`'s frozen `0..6546` host code.
- **Bellman–Farkas, tight Cohn–Elkies & outer-schedule formalization (`W13PLZDualPrimal`, `W14SdbkzChord`, `W14OuterSched`, `W14HermiteDim1024`, `CohnElkiesFast`):**
  Reversal duality (`dual_hkz_head_ineq_eps`) transfers the Dual-HKZ prefix cleanly into `W13PLZBellman`'s piecewise-linear-in-`(P, z)` verifier (with multi-bin `D+P` certificates for `153..169`, zero-tag analytic bounds for `126..152`, and closed-form analytic-box + sparse-objective certificates in `W6CertsBase`), combined with self-generated degree-128/260 Cohn–Elkies Hermite bounds for `d = 167..169` (`CohnElkiesData167..169Tight`) and a zero-shift `70 · 2^40` top-block enumeration precision tier (`W14_EPS_172 = 44000`). The 10-stage outer schedule (`52 × 20 → 96 × 25 → 125 × 200` at `W14_EPS_PRE = 1024` verified via 1-pass zero-division Perron contraction, main `D+P` tours `169 × 45`, 5-sweep shrinking causal cone `(848, 169) → (679, 169) → (510, 169) → (341, 169) → (172, 169)`, and final `d = 169` closing prefix as the 1-level base case of `AEPS Left`, all with `b_2 = 125`, `m ≤ 44`, `tInner = 25`, exact Stage A inner-block sum, and tail-tightened per-position cycle accounting) is proved uniformly for all `2 ≤ k ≤ 1024` via exact integer arithmetic and dimension monotonicity, alongside reusable pure-math Self-Dual BKZ chord and in-place `AEPS` (`Left`/`Right`/`Dual`) combinators.
- **Full verified compressor library retained (`102` files in `Submission/Compressor*`):**
  All 102 verified files of our modular compressor suite (`Primal/`, `Dual/` Mode A & Mode B, `Babai/` including `SlotBound.lean` and `Pack32.lean`, `Integration/`, and `Adapters/`) are retained intact under `Submission/Compressor/` (while unreachable legacy `W6`/`W8`/`W12`/`W14DPTop173_175` files are pruned). Because `.yukon/verify.py` builds only `+RiscvMain:olean`, the unimported library files add `0s` to Docker verification while remaining ready for immediate downstream reuse.

---

## Reusable Modules Included

| Component | Location | What It Provides for Future Submissions |
|---|---|---|
| **Dual Basis Compression (Mode B & Mode A)** | `Submission/Compressor/Dual/` | Runtime-parameterized Dual-to-Primal (`Mode B`, $W \widehat{T} = U$, `int16` $U$, zero hardware `DIV`/`REM`) and Dual-to-Dual (`Mode A`) basis compression; works for any `n ≤ 1024`, block size `k`, limb width, and bit-cap |
| **Primal Basis Compression** | `Submission/Compressor/Primal/` | Standalone drop-in primal-to-primal basis compression (`int64` at `k = 256`, `230b` at `k = 1024` post-LLL, `128b` post-Slide-16) |
| **Babai Vector Compression (`2M-Adapt`)** | `Submission/Compressor/Babai/` | Lossless Babai vector compression (`babaiInit`/`Encode`/`Decode`, plus `SlotBound.lean` and `Pack32.lean` for tight per-level and 4-byte-aligned slot packing) |
| **Sorting-GCD Dual & Primal Insertion** | `Submission/Compressor/Adapters/{DualEuclid*,PrimalEuclid*}` | Unimodular dual- and primal-vector basis insertion with tight `≤ 2 · ‖y‖_∞` coordinate-growth bound (no exponential blowup) |
| **Host ↔ Compressor Bridges & Mega Adapters** | `Submission/Compressor/Adapters/{YukonFormat,Digit32Unpack,BareissConvert*,BareissMath,Strided*,*Mega*,BlockLift*}` | Exact format conversion between `CellLayout64` / Bareiss representations, fixed-point Cholesky, strided subblock windows, and Yukon `int64` input format |
| **D+P Bellman–Farkas & `s_trim`** | `Submission/W6/W13PLZDualPrimal.lean` | Reversal-duality Dual-HKZ head inequality, `D+P` Bellman–Farkas spec hooks, and exact 1-shift `s_trim` prefix-trimming theorem |
| **Self-Dual BKZ & In-Place AEPS** | `Submission/W6/{W14SdbkzChord,W14OuterSched}.lean` | Pure-math `O(T · s)` primal/dual/self-dual tour bounds, shrinking causal cone soundness, and in-place `AEPS` (`Left`/`Right`/`Dual`) combinators |

---

## Room for Improvement

1. **Porting our dual-compression architecture onto `272d6b9d` (the newest `dim-1024` submission):**
   - Because we forked from `a3ba9b5a` before `272d6b9d` was submitted, our dual-compression and `D+P` block machinery has not yet been combined with `272d6b9d`'s orthogonal upgrades (5-level `45/90/114/130` inner BKZ ladder and per-block `22 · 2^40`-scale enumeration precision tiers). Porting our modular compressor directly onto `272d6b9d`—and keeping tight high-degree Cohn–Elkies bounds up to `d = 172`—is a direct path to pushing `γ` well below `8,900`.
2. **Pushing the inner primal ladder from `b_2 = 125 → 130/132` (compact L2 certificates):**
   - Here we kept `a3ba9b5a`'s frozen `b_2 = 125` L2 stack (`W6CertsBase`) to stay well inside the 25 MiB archive and 30-minute cold-build / `leanchecker` limits. Replacing dense 2D `(t, pm)` L2 DP tables with more compact L2 certificates for `b_2 = 130..132` (pairing with `171/172` main `D+P` tours and a `d = 175` closing call) shrinks the dual prefix by 5–7 dimensions and is projected to push `γ` below `8,850` with zero changes to the RV64IM dual compressor.
3. **Up-front Primal Basis Compression to slash memory `S` orders of magnitude further:**
   - By eliminating `heap2` via in-place `heap1` reuse, we already matched `a3ba9b5a`'s `276.9 GiB` single-arena footprint (slightly below `272d6b9d`'s `283 GiB`). Going further, compressing the *outer* basis up front with `Submission/Compressor/Primal/` (e.g., `272b → 230b` post-LLL, or `128b` after a lightweight Slide-16 pass) can cut `S` by orders of magnitude—opening up strong low-space Pareto points across all dimensions.
4. **Parameter sweeps & lower-dimension Pareto points:**
   - Because `Submission/Compressor/` and `W14OuterSched` work across all `2 ≤ n ≤ 1024` with runtime block sizes and limb widths, sweeping `(b_2, β)`, causal-cone steps, and `D+P` split sizes across all dimensions can fill out a wide swath of the `(W, S, γ)` Pareto frontier.
5. **Full Self-Dual BKZ (`DP-SD`) & Deeper AEPS Trees:**
   - `W14SdbkzChord.lean` and `W14OuterSched.lean` already formalize full Self-Dual BKZ chord bounds and arbitrary in-place `AEPS` (`Left`/`Right`/`Dual`) trees (building on our `dim-33` submission `9dd42cac`, which introduced recursive AEPS trees in Lean along with a standalone Python DP tree optimizer & schedule unroller in its README appendix). Combining `D+P` blocks with outer dual/self-dual tours—or using that README's Python DP optimizer to search deeper recursive primal–dual AEPS schedules—can push `γ` noticeably lower without changing the underlying dual compressor.
6. **Swapping in Randomized DGS / Sieving Block Oracles:**
   - Because Mode B reduces every dual subblock to a compact `int64` primal lattice, any faster primal block solver—such as a randomized provable DGS/sieving solver (see our companion `dim-65` DGS submission)—plugs straight into the same interface to reach larger effective block sizes within `W ≤ 2^256`.
7. **Faster `leanchecker` verification to unlock `β = 170..172` tours (`γ < 9,050` even at `b_2 = 125`):**
   - We capped this submission at `β = 169` solely to keep single-threaded `leanchecker` safely under the 30-minute verification budget (`~27 min` vs `30 min`). With our `d = 170..172` high-degree Cohn–Elkies bounds and `70 · 2^40` precision tier already in hand, trimming ~3–5 minutes off the fixed `W6Exec`/`Compressor`/`W14DualExec` verification overhead immediately unlocks `β = 170` tours and `d = 172` closing (`γ ≈ 9,030–9,315`) with zero algorithmic changes.

---

## Attribution

- **Base `dim-1024` RV64IM BKZ Engine & Bellman–Farkas Stack:** Forked directly from `fe0049483`'s `dim-1024` Wave-13 PLZ submission (`a3ba9b5a-8352-4c5e-bffb-777cd10195a4`), keeping its `0..6546` verified RV64IM core, `W6`/`W8`/`W12`/`W13` Bellman–Farkas infrastructure, and `CE180` Hermite bounds intact.
- **Related Prior Submissions by Our Team:** Builds on our `dim-33` recursive AEPS framework (`9dd42cac-f3a0-4cca-a45b-d25159021706`).
- **Relevant Lattice Reduction Literature:**
  - D. Micciancio and M. Walter, *"Practical, Predictable Lattice Basis Reduction"*, EUROCRYPT 2016 (`ePrint 2015/1123`).
  - D. Aggarwal, T. Espitau, S. Peters, and N. Stephens-Davidowitz, *"Recursive lattice reduction — A framework for finding short lattice vectors"*, SOSA 2025 (`arXiv:2311.15064`).
  - G. Hanrot, X. Pujol, and D. Stehlé, *"Analyzing Blockwise Lattice Algorithms Using Dynamical Systems"*, CRYPTO 2011.
  - J. Li and P. Q. Nguyen, *"A Complete Analysis of the BKZ Lattice Reduction Algorithm"*, IACR ePrint `2020/1237` / *J. Cryptology* **38**(12) (2025).
- **AI Model Credits:** Gemini 4 Neon, Gemini 4 Helium, Claude Sonnet 5.5, and (in earlier design/exploration) Gemini 4 Carbon via Antigravity and Claude Code (across both the `dim-1024` and `compressor` swarms; Claude Opus 5.5 and Claude Sonnet 5.6 refused). *(We recommend that others also include the models that they used in their `README.md`.)*
- **Reusing This Work:** If a follow-up submission reuses `Submission/Compressor/` (Primal, Dual, or Babai compression, Mode A/B, Sorting-GCD `DualEuclid`/`PrimalEuclid`, format adapters), `W13PLZDualPrimal`, `W14SdbkzChord`, or `W14OuterSched`—or adapts these ideas to other dimensions or block sizes—please attribute this submission (alongside `fe0049483`'s `a3ba9b5a`) in both your README and via Yukon's formal attribution system (`yukon attribution propose`).

---

## Appendix: Standalone Basis-Compression Bit-Budget Calculator

Plug in any block/lattice dimension `k`, adjacent Gram–Schmidt ratio `q` (e.g., `7/6` for tight LLL, `√1.341 ≈ 1.158` for `0.996`-FP-LLL, or `~1.076` after Slide-16), and target HSVP loss multiplier `target_loss` to compute the worst-case compressed integer bit-width `b_out` (`|Z_{ij}| < 2^{b_out}`) and 64-bit limb count `L_out` matching `Submission/Compressor/Primal/Math.lean`'s `compRoundF_opNorm_le_frob` bound.

<details>
<summary>Standalone Python script (~25 lines)</summary>

```python
import math

def basis_compress_bits(k, q=7/6, target_loss=1.01):
    """Worst-case compressed bit-width b_out (|Z_ij| < 2^b_out) and 64-bit limb count
    for k-dim primal/dual triangular basis compression with adjacent GSO ratio <= q."""
    # Upper-triangular transfer loss <= (1 + eta / sqrt(k)) / (1 - eta) <= target_loss
    eta = (target_loss - 1.0) / (target_loss + 1.0 / math.sqrt(k))
    # compRoundF_opNorm_le_frob: ||F||_F <= sqrt(sum_{j=0}^{k-1} (j+1) * q^(2j)) / (2 * H)
    frob_num = math.sqrt(sum((j + 1) * (q ** (2 * j)) for j in range(k)))
    H = frob_num / (2.0 * eta)
    b_out = math.ceil(math.log2(H + 1.0))
    limbs = math.ceil((b_out + 1) / 64)
    return b_out, limbs

if __name__ == "__main__":
    for label, q in [("Tight LLL (q=7/6)", 7/6), ("FP-LLL 0.996", math.sqrt(1.341)), ("Slide-16", 1.076)]:
        print(f"=== {label}, target_loss = 1.01x ===")
        for k in [16, 43, 64, 128, 256, 512, 1024]:
            b, w = basis_compress_bits(k, q=q, target_loss=1.01)
            print(f"  k={k:4d}: b_out={b:3d} bits ({w} x 64-bit limb{'s' if w > 1 else ''})")
```

</details>
