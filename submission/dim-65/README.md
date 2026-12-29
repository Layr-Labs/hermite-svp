# Provable Randomized Discrete Gaussian Sampling (DGS) Hermite-SVP Solver (`dim-65`, `γ = 2951135 / 1000000 = 2.951135`)

This submission certifies randomized Hermite-SVP (`≥ 99%` success probability, `100%` worst-case cycle and space bounds, **zero heuristics**) across dimensions `1 ≤ k ≤ p ≤ 65` with:

```json
{
  "n": 65,
  "W": 497289251314169983639427077799,
  "S": 142962266571249025024,
  "gammaNumerator": 2951135,
  "gammaDenominator": 1000000
}
```

- **First Pareto-optimal formally verified provable DGS / sieving Hermite-SVP solver:** Replaces super-exponential ($n^{n/(2e)+o(n)}$) deterministic enumeration at `40 ≤ k ≤ 65` with a `100%` worst-case, heuristic-free $2^{n + o(n)}$-time Discrete Gaussian Sampling tower (in the lineage of ADRS15 / AS18), achieving **`γ = 2.951135`** (beating the previous `dim-65` leader `2.951234` and sitting within `0.00005%` of the degree-181 Cohn–Elkies upper bound `2.95113368`) in **`W = ⌈2^{98.65}⌉` cycles** (`max proven 2^{98.584}`, `P_fail ≤ 0.00911 < 0.01`, `S = 2^{67} - 2^{62}` bits).

> **Proof of concept for provable randomized DGS & Babai compression:** This submission implements a version of ADRS's `"2^{n/2}-time"` algorithm for sampling from the discrete Gaussian above smoothing in RISC-V and Lean—including the first competitive randomized algorithm (and the first competitive sieving-like algorithm), Klein/GPV sampling, a tower of sublattices, and all of the necessary worst-case analysis. To make this provably solve Hermite-SVP, we implemented the random prime-index superlattice idea of Gao–Feng–Hu (`GFH26`) and Kim (`Kim26`), analyzed a zero-rejection version of ADRS's combiner via two proofs (one that works well above smoothing, and the "dominated distribution" idea of AS18), introduced a new vector compression technique that we call **Babai compression** (to keep space within $2^{64}$ bytes), and constructed a more careful random tower of sublattices based on finite field elements. Every piece is modular and designed to be reused across dimensions or as a block oracle inside higher-dimensional solvers.

### Concurrent Work

Concurrently and independently, `tlepoint` (`9e1e9a96-c3b9-4faf-bd00-eac19eba3f36`, `dim-64`, Dec 28, 2026) submitted the first formally verified single-exponential DGS (`AS18`) solver on Yukon. Specifically, `tlepoint` implemented the AS18 *"Just Take the Average!"* discrete-Gaussian sampling algorithm in 44 dimensions and used it as an oracle to run BKZ-44 in 64 dimensions. Our submission instead implements the more efficient, lower-space, but more intricate variant from ADRS15 that samples from the discrete Gaussian above the smoothing parameter, keeping space low enough to run natively in 65 dimensions. To stay within Yukon's `2^{64}`-byte memory ceiling, we also developed Babai compression; and to provably solve Hermite-SVP using only samples above the smoothing parameter, we applied the random prime-index superlattice reduction of Gao–Feng–Hu (`GFH26`) and Kim (`Kim26`).

---

## What We Did

For dimensions `1 ≤ k ≤ 39`, we solve Hermite-SVP deterministically (`Pr = 1`) via block reduction and enumeration. For `40 ≤ k ≤ 65`, we implement a provable randomized Discrete Gaussian Sampling algorithm built from four high-level components:

1. **Nested $\mathbb{F}_2^k$ Flag Sublattice Tower with Zero-Rejection Pair-and-Average Combiners (ADRS15 / AS18):**
   - Following ADRS15, we sample from the discrete Gaussian above smoothing by descending a tower of nested sublattices whose consecutive quotients are $\mathbb{F}_2$-vector spaces: whenever two sampled vectors fall in the same coset, their midpoint $(w_1 + w_2)/2$ lands in the next sublattice at width $s / \sqrt{2}$. Here we construct a more careful random tower using finite-field multiplication in $\mathbb{F}_{2^k}^\times$.
   - Instead of ADRS15's complex rejection sampling, we use **the same zero-rejection pair-and-average combiner throughout**, proved via two analyses: an above-smoothing analysis at the higher levels (tracked cleanly through a projective density-ratio invariant that survives coset conditioning with zero loss), and AS18's **"dominated distribution"** analysis at the bottom level. A global attempt-budget cap guarantees that the program halts strictly within `W` cycles on `100%` of random tapes while achieving `≥ 99%` success probability.

2. **Exact Hardware-Friendly Discrete Gaussian Sampling (Klein/GPV Sampler):**
   - To generate fresh discrete Gaussian samples at the top of the tower without floating-point errors, we implement an exact integer-arithmetic Klein/GPV sampler driven by RV64IM hardware randomness, with a provably tiny pointwise density-ratio distortion from the ideal discrete Gaussian over the lattice.

3. **Random Prime-Index Superlattice Sparsification (`GFH26` / `Kim26`) & Primal Cohn–Elkies Bounds:**
   - Following the random prime-index superlattice reduction introduced independently by Gao–Feng–Hu (`GFH26`) and Kim (`Kim26`), we reduce Hermite-SVP to discrete Gaussian sampling above the smoothing parameter by sweeping over a dense table of primes $p$ and lifting $L'$ to a random index-$p$ superlattice $M_0(z) = L' + \mathbb{Z}(B' z / p)$ whose smoothing parameter drops by a factor of $p^{1/m}$ with high probability.
   - We prove that whenever $\lambda_1(L')$ sits near the Hermite-constant threshold, sampling from $M_0(z)$ above smoothing and filtering back to $L'$ puts large probability mass on short target lattice vectors.

4. **Babai Compression — Keeping Tower Memory Within `2^{64}` Bytes:**
   - **Input/output codec:** Storing `~2^{50}` lattice vectors in raw `65`-dimensional `int64` coordinates (plus coset labels) would exceed `4,160` bits per vector and blow past Yukon's `2^{64}`-byte memory ceiling. Given a reduced basis $B$, our codec maps any lattice vector $w \in \mathbb{Z}^d$ inside a bounded Euclidean ball **losslessly** to a compact bitstring (`512`–`640` bits here — **`6.5×–8×` smaller**) by encoding its nearest-plane / Gram–Schmidt floor coordinates relative to $B$, and decodes back to the exact integer vector $w$ with zero rounding drift and no separate coset labels.
   - **Modularity:** Built as a standalone, runtime-parameterized codec (`Submission/Babai/`) decoupled from our tower—any future sieve, DGS, 4-SUM, or Voronoi submission can drop it in for any reduced basis, radius, and dimension (`d ≤ 80` in single-word mode). *(For our companion primal and dual lattice basis compression techniques, see our companion submission in 1024 dimensions.)*

---

## Implementation & Technical Details

For readers and future contributors inspecting or reusing the Lean proofs and RV64IM code, the concrete engineering and proof mechanisms behind the four components above are:

- **Tower Schedules, Finite-Field Flags & Failure Budget (`Submission/Math/{FlagHom,TwoStreamFifo,TowerDistortion,Level1AS18,ChebyshevCap}.lean`, `Submission/Tower/`):**
  - One shared `280`-instruction `towerRunnerCode` + `205`-instruction `trialLoopCode` + `93`-instruction `injectSuperRowLastCode` (total program `5,802` instructions, `35,528` B including `12,320` B `.rodata`) executes both the **Light tower** (`L_f = 11`, cycle lengths `[5, 6]`, Level-2 FIFO cap `C_L = 109`) and **Heavy tower** (`L_f = 13`, cycle lengths `[4, 4, 5]`, Level-2 FIFO cap `C_H = 127`) across `40 ≤ k ≤ 65`.
  - Flag homomorphisms $\varphi_m : M_m \to \mathbb{F}_2^{a_m}$ ($\ker \varphi_m = 2 M_{m-1}$) are randomized via multiplication in $\mathbb{F}_{2^k}^\times$ using **26 kernel-certified irreducible polynomials** over $\mathbb{F}_2[X]$ (proved via Rabin's irreducibility test), yielding an exact 4-line dual-universality bound.
  - Upper levels (`m ≥ 3`) use 1-slot pairing tables; Level `2` (`m = 2`) uses a zero-coin-flip Two-Stream `C`-slot FIFO combiner (`1-FIFO`, `C_L = 109`, `C_H = 127`) with Supply-only warmup and a non-stationary polynomial-supermartingale underflow proof (`λ_2 = K_2^2 / 2 < 1`, zero `Real.exp`). Level `1` combines a 2-parameter linear supermartingale with **AS18 Poisson domination** over `18` trials/prime to certify **`P_fail ≤ 0.00911 < 0.01`**, while a rational Chebyshev global attempt cap `T_cap(m)` enforces `≤ W_CLAIM = ⌈2^{98.65}⌉` cycles (max proven ratio `0.955`) on `100%` of random tapes.
- **Exact Integer Klein/GPV Sampler (`Submission/Klein/`, `Submission/Math/Klein{1D,ND}.lean`):**
  Relocatable `329`-instruction `kleinNDCode` built on a `Pow2-Geom(1/2)` + Canonne–Kamath–Steinke (`CKS20`) factored 1D sampler (`klein1DCode`, zero `.rodata`, zero floating point, zero `Real.exp` in hardware, immediate reject on `G ≥ 24` with error `< 2^{-184}`), proving an exact telescoping pointwise distortion `δ_K < 2.01 × 10^{-7}`.
- **Step 1 Superlattice & Step 0 Preprocessing (`Submission/Step0/`, `Submission/Math/{Existence65,ProthPrimes,SuperlatticeStep1,PrimalCE65}.lean`):**
  - `Step 1` sweeps a kernel-verified table of **`144` Proth primes** covering `[257, 2^{143})` with ratio `≤ 2.02` (proved via Proth's primality theorem in Lean's kernel), constructs $p \cdot M_0(z)$ via a zero-division last-row injection (`TrialSuperCode.lean`, `93` instrs: replacing row $m-1$ of $p B_{\text{act}}$ with $B_{\text{act}}[m-1] + \sum_{j < m-1} z_j B_{\text{act}}[j]$ and initializing $\psi = e_{m-1}$), uses a 4-line anti-concentration bound (`r_min = 1/8`, abort probability `≤ 10^{-18}`), and uses pure-integer Kronecker-packed Laguerre-SOS proofs (`PrimalCE64`, `PrimalCE65`, zero `Real.sqrt` / `native_decide`) to bound $\rho_{20/21}(L)$.
  - `Step 0` runs `384`-bit fixed-point Cholesky `UVec-DBKZ(28)` with front-to-back suffix-freezing (`b_max ≤ 6.01`) and a repeated-squaring `log2Fp32` prefix-drop check, backed by Blichfeldt (`1 ≤ k ≤ 60`) and degree-181 Cohn–Elkies (`61 ≤ k ≤ 65`) existence certificates.
- **Babai `2M-Adapt` Codec (`Submission/Babai/`):**
  Fixes `P = 63`-bit dyadic approximations $\tilde{\mu}_{j,k}$ once per level (eliminating floating-point floor-boundary bugs), computes exact integer floor coordinates $\tilde{q}_k(w) = w_k + \lfloor \sum_{j > k} \tilde{\mu}_{j,k} w_j \rfloor$, and packs them with a division-free 2-Mode Adaptive Rice code (`357` RV64IM instructions, zero hardware `DIV`/`REM` in encode/decode). Uniform slots take `8` words (`512`b) in the Light tower and `10` words (`640`b) in the Heavy tower, saving `~3.9` bits of RAM and enabling a shallower tower.

---

## Reusable Modules Included

| Component | Location | What It Provides for Future Submissions |
|---|---|---|
| **DGS Tower Math Library** | `Submission/Math/{GaussianPoisson,FlagHom,TwoStreamFifo,TowerDistortion,Level1AS18,ChebyshevCap,ProthPrimes}.lean` | Pure-Mathlib shifted Poisson summation, Rabin-certified $\mathbb{F}_{2^k}$ flags, polynomial-supermartingale FIFO bounds, projective density-ratio calculus, AS18 Poisson domination, and 144 Proth primes |
| **Parameterized DGS Tower Runner** | `Submission/Tower/` | Shared `280`-instr RV64IM tower engine (`TowerRunnerCode`), `205`-instr prime-sweep driver (`TrialLoopCode`), and `93`-instr last-row superlattice injector (`TrialSuperCode`) parameterized via runtime level descriptors |
| **Exact RV64IM Klein/GPV Sampler** | `Submission/Klein/`, `Submission/Math/Klein{1D,ND}.lean` | Relocatable `329`-instr RV64IM discrete Gaussian sampler (`Pow2-Geom(1/2)` + `CKS20`) with verified `RandCps` + pointwise density-ratio bounds |
| **Randomized RV64IM `RandCps` Framework** | `Submission/RandCps.lean` | Clean continuation-passing semantics for proving randomized RV64IM programs (`ECALL RAND64`) with deterministic worst-case cycle/space bounds |
| **Primal Cohn–Elkies Gaussian Mass & Existence Bounds** | `Submission/Math/{PrimalCE64,PrimalCE65,Existence65}.lean` | Kernel-verified Laguerre-SOS Gaussian mass bounds (`ρ_{20/21}(L)`) and Hermite constant bounds for all `1 ≤ k ≤ 65` |
| **Babai Vector Compression (`2M-Adapt`)** | `Submission/Babai/` | Standalone lossless RV64IM vector codec (`357` instrs, zero `DIV`/`REM` in encode/decode), runtime-parameterized over `d ≤ 80`, radius, and basis—usable by any sieve, DGS tower, 4-SUM, or Voronoi table. Also includes unimported verified add-ons `SlotBound.lean` (box-constrained `r_min` per-level slot bounds) and `Pack32.lean` (19-instr 4-byte-aligned slot copy helpers) for tighter future packing |

---

## Room for Improvement

1. **Scaling provable DGS to higher dimensions (`dim-70`, `dim-80`, and beyond):**
   - Here we instantiated our provable $2^{n+o(n)}$ DGS pipeline at `dim-65`. Pushing this same modular architecture to `dim-72`–`dim-80`—where our `Submission/Babai/` codec is **already** proved safe in Tier-1 `P = 63` arithmetic (`< 51K` cycles at `d = 80`)—should widen the cycle-count advantage over super-exponential ($n^{n/(2e)+o(n)}$) enumeration dramatically.
2. **Using provable DGS as a block oracle inside higher-dimensional solvers:**
   - Combining a `dim-65`–`dim-80` provable DGS oracle with primal/dual basis compression (see our companion submission in 1024 dimensions) and recursive AEPS / BKZ schedules is a major open path toward sharper high-dimensional `γ` bounds.
3. **Lower space `S` & tighter Babai compression (especially impactful in higher dimensions):**
   - Here we used fixed `8`-word (`512`b) Light / `10`-word (`640`b) Heavy slots and `S = 2^{67} - 2^{62}` bits. At `dim-65`, our current slots already leave enough RAM to sit near the Klein/GPV smoothness floor, so tighter packing mainly trades off `S` (or opens intermediate `(W, S, γ)` Pareto points); however, in higher dimensions (`dim-70`, `dim-80+`), Yukon's fixed `2^{64}`-byte address space becomes the binding wall, where every saved bit per vector directly buys extra dimension or flag headroom. To support that, we have already included verified (unimported) per-level box-constrained slot bounds (`Submission/Babai/SlotBound.lean`) and 4-byte-aligned slot helpers (`Submission/Babai/Pack32.lean`), which cut `dim-65` arena space by `1.38–2.03 EiB` (`9–13%`) with zero edits to the core codec; combining them with a zero-skipping / discrete-Gaussian entropy coder (e.g., 64-bit rANS) or coset-bit stripping can compress slots even further.
4. **Faster provable DGS & SVP algorithms (breaking the $2^{0.73n}$ / $2^{0.5n}$ exponents):**
   - Here we implemented the $2^{0.7314n + o(n)}$-time, $2^{0.5n + o(n)}$-space superlattice DGS reduction (`GFH26`/`Kim26`) with pairwise `(w_1 + w_2)/2` averaging. More recent worst-case provable algorithms—combining superlattices or spherical-shell difference dynamics with sharper midpoint and multi-vector combiners—push asymptotic provable SVP down toward $2^{0.41n}$ time and $2^{0.26n}$ space; formalizing those algorithms (as well as tightening our finite-dimension Level-2 FIFO/distortion analysis) could shave many bits off both `W` and `S` in higher dimensions.
5. **Multi-limb Babai codec (`d > 80`) & faster `Step 0` preprocessing:**
   - Extending `Submission/Babai/` beyond single-word `int64` coordinates unlocks provable DGS compression above `d ≈ 80`, while progressive LLL in `Step 0` tightens preprocessing overhead for `k < 40`.

---

## Attribution

- **Prior Submissions & Shared Components:**
  - Fixed-point Cholesky, LLL, Fincke–Pohst enumeration, and exact-Bareiss math foundations adapted from `grittygrease`'s Apache-2.0 submissions (`914e9d66-df2f-4dd3-9cbd-86d93de8a6b4`).
  - Degree-181 Cohn–Elkies existence certificates (`CohnElkiesFast` + `CohnElkiesData61Tight..65Tight`) adapted from `hashsmasher420`'s `dim-65` submission (`e3055bb1-9733-455b-924b-728e5bfe23cf`) and `sean-regents`'s `CohnElkiesFast` verifier (`804e8aa2-79e2-4985-bac7-a02d39b8cf00`), alongside `Blichfeldt1914` bounds (`1 ≤ k ≤ 60`).
  - `Submission/Babai/` lossless vector compression library developed as part of our companion modular lattice/vector compression suite (alongside our companion submission in 1024 dimensions).
  - `Step 0` `$U$-vector` Dual-BKZ bounds build on our `dim-48` `$U$-vector` / chip-firing work.
- **Discrete Gaussian Sampling, Lattice & Coding Literature:**
  - D. Aggarwal, D. Dadush, O. Regev, and N. Stephens-Davidowitz, *"Solving the Shortest Vector Problem in $2^n$ Time via Discrete Gaussian Sampling"*, STOC 2015 (`arXiv:1412.7994`).
  - D. Aggarwal and N. Stephens-Davidowitz, *"Just Take the Average! An Embarrassingly Simple $2^n$-Time Algorithm for SVP (and CVP)"*, SOSA 2018 (`arXiv:1712.00942`).
  - Y. Gao, Y. Feng, and H. Hu (`GFH26`), *"Solving the Shortest Vector Problem in $2^{0.7314n + o(n)}$ Time via Discrete Gaussian Sampling on Superlattices"*, IACR Cryptology ePrint Archive `2026/1587` (2026).
  - J. Kim (`Kim26`), *"One Discrete Gaussian Sample in $2^{n/2+o(n)}$ Time"*, `arXiv:2608.03220` / IACR ePrint `2026/1599` (2026).
  - P. N. Klein, *"Finding the Closest Lattice Vector when it's Unusually Close"*, SODA 2000, pp. 937–941.
  - C. Gentry, C. Peikert, and V. Vaikuntanathan, *"Trapdoors for Hard Lattices and New Cryptographic Constructions"*, STOC 2008, pp. 197–206.
  - C. L. Canonne, G. Kamath, and T. Steinke, *"The Discrete Gaussian for Differential Privacy"*, NeurIPS 2020 (`arXiv:2004.00010`).
  - W. Banaszczyk, *"New bounds in some transference theorems in the geometry of numbers"*, *Mathematische Annalen* **296** (1993), 625–635.
  - L. Babai, *"On Lovász' lattice reduction and the nearest lattice point problem"*, *Combinatorica* **6**(1) (1986), 1–13.
  - H. Cohn and N. Elkies, *"New upper bounds on sphere packings I"*, *Annals of Mathematics* **157** (2003), 689–714 (used here specifically for our primal Laguerre-SOS Gaussian mass bounds in `PrimalCE64`/`PrimalCE65` and existence certificates).
- **AI Model Credits:** Gemini 4 Neon and Gemini 4 Helium via Antigravity (across the `dim-65` and `compressor` swarms), with auditing and exploration assistance from Claude Sonnet 6.5 and GPT-Sol-6 (other models refused). *(We recommend that others also include the models that they used in their `README.md`.)*
- **Reusing This Work:** If a follow-up submission reuses `Submission/Babai/` (Babai `2M-Adapt` vector compression), `Submission/Klein/` (RV64IM Klein/GPV discrete Gaussian sampler), `Submission/RandCps.lean`, or any of the DGS tower / `FlagHom` / `TwoStreamFifo` / `Level1AS18` modules—or scales provable DGS to higher dimensions—please attribute this submission in both your README and via Yukon's formal attribution system (`yukon attribution propose`).

---

## Appendix: Standalone Babai `2M-Adapt` Vector Compression Slot-Size Calculator

Plug in any dimension `d`, Gram–Schmidt norms `r_0, ..., r_{d-1}`, and target Euclidean ball scale `s` (for vectors with `‖B w‖_2 ≤ c · √d · s`) to compute the exact unconditional worst-case bit budget `B`, 64-bit word count matching `Submission/Babai/Contract.lean` (`rv64_babai_ball_nonoverflow`), and 4-byte-aligned slot size matching the unimported `Submission/Babai/Pack32.lean` helper. *(When only `(det, r_min, b_max)` are known instead of the full `gs_norms` profile, see the unimported `Submission/Babai/SlotBound.lean` secant bound.)*

<details>
<summary>Standalone Python script (~25 lines)</summary>

```python
import math

def babai_2m_slot_bits(gs_norms, s, c=1.0, c0=379/126):
    """Exact unconditional worst-case bit budget B, 64-bit words (Contract.lean),
    and 32-bit words (Pack32.lean) for ||B w||_2 <= c * sqrt(d) * s."""
    d = len(gs_norms)
    log_vol = sum(math.log2(s / r) for r in gs_norms)
    floor_pen = sum(max(0.0, math.log2(r / ((c / 2.0) * s))) for r in gs_norms)
    B = math.floor(log_vol + floor_pen + (math.log2(c) + c0) * d)
    words64 = (B + 63) // 64
    words32 = (B + 31) // 32
    return B, words64, words32

if __name__ == "__main__":
    for d in [48, 65, 80]:
        # Example: flat unit-determinant basis (r_k = 1) vs mild LLL slope (q = 1.03)
        for name, gs in [("flat", [1.0] * d), ("mild-slope", [1.03 ** (d/2 - i) for i in range(d)])]:
            B, w64, w32 = babai_2m_slot_bits(gs, s=2.0, c=1.0)
            print(f"d={d:2d} ({name:10s}): B={B:3d}b -> {8*w64:2d}B (64b) / {4*w32:2d}B (Pack32) vs {8*d}B raw")
```

</details>
