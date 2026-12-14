# From arbitrary lattice bases to the Hermite-SVP entry cap

Let $1\le t\le n\le1024$. Suppose the solver for cutoff $n$ works on
every rank $1\le k\le n$ and every nonsingular integer basis with entries
of magnitude strictly less than $2^{\lceil n/4\rceil+16}$. Write
$g(B)=\operatorname{covol}(L(B))^{1/t}$ for a rank-$t$ basis. If the solver
returns a nonzero vector of norm at most $\gamma g(Z)$ on its input $Z$,
the reduction below gives a nonzero vector of norm at most
$1.01\gamma g(B)$ in the original lattice.

## Select a prefix of a reduced basis

Use LLL with Lovász parameter $99/100$ and size-reduction parameter
$1/2$. In orthonormal Gram–Schmidt coordinates the basis is upper
triangular, with $A_{ii}=r_i>0$ and $|A_{ij}|\le r_i/2$ for $i<j$.
The Lovász inequality gives
$r_{i+1}^{2}\ge(99/100-1/4)r_i^2\ge(6/7)^2r_i^2$. In particular
$r_i\le q r_{i+1}$, where $q=7/6$.

This reduction exists even for a real basis. To see existence without
assuming an input bit representation, minimize the product of all squared
prefix covolumes over unimodular bases of the same lattice. For each
prefix rank, the wedge of the prefix basis lies in a discrete exterior
power lattice, so nonzero squared wedge lengths have a positive minimum
and only finitely many values below any cap. Bounding the product by
its value for the original basis bounds each individual factor, because
the other factors have positive minima. Thus the minimum exists.
Size reduction preserves every prefix covolume. Swapping columns
$i,i+1$ on a failed Lovász test replaces just the squared rank-$i$
prefix covolume, multiplying it by
$(r_{i+1}^2+A_{i,i+1}^2)/r_i^2<99/100$. This would contradict minimality.

For rational input one can instead clear denominators and use exact LLL.
The QR entries and subsequent rounding can be computed using exact
algebraic arithmetic. The prefix comparison need not take roots: if
$G_i,G_j$ are the positive Gram determinants of two prefixes, then
$g_i\le g_j$ exactly when $G_i^j\le G_j^i$.
See the [original LLL paper](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf)
for the reduction and [the Lean proof](SvpBoundedPrecision.lean) for the
prefix comparison.

Choose $k$ minimizing
$g_j=(r_1\cdots r_j)^{1/j}$ over $1\le j\le t$. Let $A$ henceforth
be the leading $k\times k$ block. Then $g_k\le g_t$, and

$$
r_i/r_j\le q^{k-1}\qquad (1\le i,j\le k).
$$

For $i\le j$ this follows by chaining neighboring inequalities. For
$i>j$, $r_k\le g_k$ follows from $g_{k-1}\ge g_k$. Each of the first
$j$ diagonal entries is at most $q^{j-1}r_j$, so $g_k\le g_j\le
q^{j-1}r_j$. Combining $r_i\le q^{k-i}r_k$ with these facts bounds the
ratio by $q^{k-i+j-1}\le q^{k-1}$.

## Round with compensation

Put $c=\lceil n/4\rceil$, $H=2^{c+15}$, $M=\max_i r_i$, and
$s=H/M$. In every row $i$ and in increasing column order $j$, set

$$
u_{ij}=sA_{ij}+\sum_{\ell<j} e_{i\ell}A_{\ell j},\qquad
Z_{ij}=\operatorname{round}(u_{ij}),\qquad
e_{ij}=(Z_{ij}-u_{ij})/r_j.
$$

The triangular form ensures that no later error changes an earlier
column. Exactly $Z=(I+F)sA$, with $F_{ij}=e_{ij}/s$ and
$|e_{ij}|\le1/(2r_j)$. In particular the bound on each $F_{ij}$
uses the diagonal spread, not the operator norm of $A^{-1}$.
Because $|A_{\ell j}|\le r_\ell$, each correction
$e_{i\ell}A_{\ell j}$ has magnitude at most $1/2$. Thus
$|Z_{ij}|\le H+k/2<2H=2^{c+16}$, as required.

The Euclidean operator norm satisfies

$$
\|F\|_2\le \frac{kq^{k-1}}{2H}\le \frac{1}{1024}.
$$

Indeed $k\le4c$, $q^4\le2(15/16)$, and $c(15/16)^c\le16$,
where the last inequality follows by induction from
$(15/16)^c(1+c/16)\le1$. Hence $kq^{k-1}\le 64\cdot2^c$.

## Lift the output

For $\eta=1/1024$, $I+F$ is nonsingular and has singular values
between $1-\eta$ and $1+\eta$. For the returned vector $Zz$ with
$z\in\mathbb Z^k\setminus\{0\}$ this gives

$$
\|Az\|_2\le\frac{\|Zz\|_2}{s(1-\eta)}
\le\frac{1+\eta}{1-\eta}\,\gamma g_k
\le 1.01\,\gamma g_t.
$$

Use the same integer coefficients on the reduced prefix vectors in
the original coordinates. The orthonormal coordinate map restores the
original vector and preserves the norm. The prefix columns are
independent, so this vector is nonzero. For an integer $Z$, solving
$Zz=v$ recovers the coefficients exactly if the solver returns the
vector $v$ rather than its coefficients.

The reduction makes one call to the bounded-input solver. The
preprocessing and lifting are deterministic, so an input-wise 99%
success guarantee still gives 99% success. This is not an end-to-end
cycle or memory bound for the wrapper. The certificate measures the
RV64 call only. The argument over real bases is an existence statement.
It does not give an implementation on arbitrary real-valued input.

[SvpTriangularRounding.lean](SvpTriangularRounding.lean) checks the prefix
spread, entry cap, perturbation transfer, and lattice membership for the
actual prefix certificate, given the LLL factorization described above.
Its conclusion is existence of a short vector, not an operational
statement about the randomized wrapper.

## Check the Lean proof

From the repository root, use the pinned Lean toolchain and project
dependencies. If needed, warm the Mathlib cache first with
`lake exe cache get`.

```sh
bash docs/bounded-precision/check.sh
```

The script builds the prefix-certificate helper, then checks both
modules in a temporary directory. The Lean axiom guards check that the
exact prefix comparison and the final transfer depend only on
`propext`, `Classical.choice`, and `Quot.sound`. These modules are
outside the scored judge and do not change an eligible input, machine
budget, or score.

## Optional Hex preprocessing check

The optional preprocessing bridge uses Hex's native LLL at delta
99/100 and eta 1/2. It clears rational denominators, transports the
integer row-lattice result to a unimodular column change of basis, and
converts the reducedness inequalities into the real triangular
conditions above. Undoing the common scale gives the rational-input
version of the transfer theorem.

The standalone check above includes the rational and QR lemmas without
Hex. To check the native LLL bridge as well, supply an external
Hex LLL theory checkout built with the same Lean and Mathlib pins as
Hermite-SVP.

    bash docs/bounded-precision/check-hex.sh /path/to/hex-lll-theory

The released Hex theory pin uses Lean v4.35.0-rc3, so the external
checkout needs a compatibility port before this command can run
under v4.36.0. The pinned external setup and the three patches are in the
[Hex compatibility notes](hex-compat/README.md). None of these imports enters
the challenge or judge.
