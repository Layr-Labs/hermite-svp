import Submission.GaussImage

/-!
# `Gauss` — the `k = 2` truncated Lagrange-Gauss loop execution proof

`run2` discharges a reduction loop that is cut off after `K = 8` rotations by the trip
counter in `x31`. The loop invariant at index `i` is

```
I i s := Parked s ∨ ParkedT s ∨ (0 ≤ K - i ∧ s.pc = pcAt 16 ∧ ∃ ux uy vx vy al be ga de,
    regs: x6=ux x7=uy x28=vx x29=vy x30=nu x24=2^18 x5=1 x11=outBase x31=K-i x0=0
    memory still the initial memory,
    nu = ux^2+uy^2, 0 < nu, 0 < nv, nu ≤ 2M^2, nv ≤ 2M^2,
    (u,v) = (b1,b2)·U with det U = ±1,
    11^i * (4*nv - 4*nu + 3*|2*(u·v)|) ≤ 1133854064706 * 2^i,
    (i = 0 ∨ (nu < nv ∧ 2|u·v| ≤ nv)))
```

`Parked s` is the *reduced* exit (the `BLT` at slot 35 falls through): the output pair is
Gauss-reduced and the world-record gamma applies. `ParkedT s` is the *truncated* exit (the
`BLT` at slot 34 fires because the counter went negative).

The forced exit splits in the *proof* only — not one instruction changes.  The body has
already computed `w = v - q·u` and `nw = |w|²` when slot 34 fires, so either

* `nw ≥ nu`, and the stored pair `(u, w)` is *already* Lagrange-Gauss reduced
  (`2|u·w| = |2d| ≤ nu` always holds), so `Parked` — the full world-record gamma — applies
  at the forced exit too; or
* `nw < nu`, and then `gauss_cont` forces `|q| ≥ 2`, hence `|2t| ≥ 3·nu`, so the potential
  at `i = K` obeys `Φ = 4·nv − 4·nu + 3·|2t| ≥ 4·nv + 5·nu ≥ 9·nu + 4` (integrality
  `nv ≥ nu + 1`) and the measure clause pins

```
11^K * (9*nu + 4) ≤ 11^K * Φ ≤ 1133854064706 * 2^K,
```

  i.e. `0 < |u|² ≤ B_K = 150456` — the `ParkedT` disjunct.

Both park the machine on the `ECALL` at slot 39 with the output words already stored.

At `i = K + 1 = 9` the counter clause `0 ≤ K - i` is contradictory, so one of the two
parked disjuncts survives.

Cycle budget: prelude `0..10` = 13 plus `ROT 11..15` = 5, so `loop_init` costs 18;
`perIteration = 34`; `W = 18 + 9 * 34 + 1 = 325`.
-/

namespace HermiteSVP.Gauss

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

set_option maxRecDepth 100000

/-! ## Pure-integer core of one Lagrange-Gauss step

Nothing below mentions the machine: these are the arithmetic facts the symbolic
execution consumes.  `nu = |u|²`, `nv = |v|²`, `t = u·v`, `q` the rounded quotient
produced by the biased `DIVU`, `d = t - q·nu` and `w = v - q·u`. -/

/-- The biased floor division computes a *centred* remainder: `2d = r - nu` with
`0 ≤ r < 2nu`, hence `-nu ≤ 2d < nu`. -/
private theorem gauss_q (nu t qraw d : Int) (hnu : 0 < nu)
    (hqraw : qraw = (2 * t + nu + 2 ^ 19 * nu) / (2 * nu))
    (hd : d = t - (qraw - 2 ^ 18) * nu) :
    -nu ≤ 2 * d ∧ 2 * d < nu := by
  have hm0 : (0 : Int) < 2 * nu := by linarith
  have hdm := Int.mul_ediv_add_emod (2 * t + nu + 2 ^ 19 * nu) (2 * nu)
  have h0 := Int.emod_nonneg (2 * t + nu + 2 ^ 19 * nu) hm0.ne'
  have h1 := Int.emod_lt_of_pos (2 * t + nu + 2 ^ 19 * nu) hm0
  have key : 2 * d = (2 * t + nu + 2 ^ 19 * nu) % (2 * nu) - nu := by
    rw [hd, hqraw]; linear_combination -hdm
  constructor <;> linarith

/-- Cauchy-Schwarz in the exact form `t² ≤ nu·nv`. -/
private theorem gauss_cs (ux uy vx vy : Int) :
    (ux * vx + uy * vy) ^ 2 ≤ (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by
  nlinarith [sq_nonneg (ux * vy - uy * vx)]

/-- The `DIVU` numerator is nonnegative. -/
private theorem gauss_num_nonneg (nu nv t : Int) (hnu : 0 < nu) (hnv : nv ≤ 34359214082)
    (hcs : t ^ 2 ≤ nu * nv) : 0 ≤ 2 * t + nu + 2 ^ 19 * nu := by
  have hnu1 : (1 : Int) ≤ nu := hnu
  by_contra hcon
  push_neg at hcon
  have hA : (0 : Int) < -(2 * t) - 524289 * nu := by linarith
  have hB : (0 : Int) < -(2 * t) + 524289 * nu := by linarith
  have hsq : 274878431521 * nu ^ 2 < 4 * t ^ 2 := by nlinarith [mul_pos hA hB]
  have h1 : nu * nv ≤ nu * 34359214082 := mul_le_mul_of_nonneg_left hnv hnu.le
  have h2 : nu ≤ nu ^ 2 := by nlinarith
  have h3 : (1 : Int) ≤ nu ^ 2 := by nlinarith
  linarith

/-- … and below `2^64`. -/
private theorem gauss_num_lt (ux uy vx vy : Int)
    (hnu : ux ^ 2 + uy ^ 2 ≤ 34359214082) (hnv : vx ^ 2 + vy ^ 2 ≤ 34359214082) :
    2 * (ux * vx + uy * vy) + (ux ^ 2 + uy ^ 2) + 2 ^ 19 * (ux ^ 2 + uy ^ 2) < 2 ^ 64 := by
  have hamgm : 2 * (ux * vx + uy * vy) ≤ (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) := by
    nlinarith [sq_nonneg (ux - vx), sq_nonneg (uy - vy)]
  linarith

/-- `u · w = d`. -/
private theorem gauss_dot (ux uy vx vy q d wx wy : Int)
    (hd : d = ux * vx + uy * vy - q * (ux ^ 2 + uy ^ 2))
    (hwx : wx = vx - q * ux) (hwy : wy = vy - q * uy) :
    ux * wx + uy * wy = d := by subst hwx; subst hwy; rw [hd]; ring

/-- `nu · nw = D² + d²`. -/
private theorem gauss_norm (ux uy vx vy q d wx wy : Int)
    (hd : d = ux * vx + uy * vy - q * (ux ^ 2 + uy ^ 2))
    (hwx : wx = vx - q * ux) (hwy : wy = vy - q * uy) :
    (ux ^ 2 + uy ^ 2) * (wx ^ 2 + wy ^ 2) = (ux * vy - uy * vx) ^ 2 + d ^ 2 := by
  subst hwx; subst hwy; rw [hd]; ring

/-- `det (w, u) = -det (u, v)`. -/
private theorem gauss_det (ux uy vx vy q wx wy : Int)
    (hwx : wx = vx - q * ux) (hwy : wy = vy - q * uy) :
    wx * uy - wy * ux = -(ux * vy - uy * vx) := by subst hwx; subst hwy; ring

/-- `|2d| ≤ nu`. -/
private theorem gauss_d_sq (nu d : Int) (hdlo : -nu ≤ 2 * d) (hdhi : 2 * d < nu) :
    (2 * d) ^ 2 ≤ nu ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ nu - 2 * d) (by linarith : (0 : Int) ≤ nu + 2 * d)]

/-- The new squared norm stays inside the signed range: `4·nw ≤ 4·nv + nu`. -/
private theorem gauss_nw_le (ux uy vx vy q d wx wy : Int)
    (hpos : 0 < ux ^ 2 + uy ^ 2)
    (hd : d = ux * vx + uy * vy - q * (ux ^ 2 + uy ^ 2))
    (hwx : wx = vx - q * ux) (hwy : wy = vy - q * uy)
    (hdlo : -(ux ^ 2 + uy ^ 2) ≤ 2 * d) (hdhi : 2 * d < ux ^ 2 + uy ^ 2) :
    4 * (wx ^ 2 + wy ^ 2) ≤ 4 * (vx ^ 2 + vy ^ 2) + (ux ^ 2 + uy ^ 2) := by
  have hnorm := gauss_norm ux uy vx vy q d wx wy hd hwx hwy
  have hd2 := gauss_d_sq (ux ^ 2 + uy ^ 2) d hdlo hdhi
  have key : (ux ^ 2 + uy ^ 2) * (4 * (wx ^ 2 + wy ^ 2))
      = 4 * ((ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2)) - 4 * (ux * vx + uy * vy) ^ 2 + (2 * d) ^ 2 := by
    rw [show (ux ^ 2 + uy ^ 2) * (4 * (wx ^ 2 + wy ^ 2))
      = 4 * ((ux ^ 2 + uy ^ 2) * (wx ^ 2 + wy ^ 2)) by ring, hnorm]
    ring
  refine le_of_mul_le_mul_left ?_ hpos
  rw [key]
  nlinarith [sq_nonneg (ux * vx + uy * vy), hd2]

/-- The new squared norm is positive, because the determinant is. -/
private theorem gauss_nw_pos (ux uy vx vy q d wx wy : Int)
    (hpos : 0 < ux ^ 2 + uy ^ 2)
    (hd : d = ux * vx + uy * vy - q * (ux ^ 2 + uy ^ 2))
    (hwx : wx = vx - q * ux) (hwy : wy = vy - q * uy)
    (hD : 1 ≤ (ux * vy - uy * vx) ^ 2) :
    0 < wx ^ 2 + wy ^ 2 := by
  have hnorm := gauss_norm ux uy vx vy q d wx wy hd hwx hwy
  by_contra hcon
  push_neg at hcon
  nlinarith [sq_nonneg d,
    mul_nonneg hpos.le (by linarith : (0 : Int) ≤ -(wx ^ 2 + wy ^ 2))]

/-- A strictly shorter `w` forces `|q| ≥ 2`, hence `3·nu ≤ nv`. -/
private theorem gauss_cont (ux uy vx vy q d wx wy : Int)
    (hpos : 0 < ux ^ 2 + uy ^ 2)
    (hd : d = ux * vx + uy * vy - q * (ux ^ 2 + uy ^ 2))
    (hwx : wx = vx - q * ux) (hwy : wy = vy - q * uy)
    (hdlo : -(ux ^ 2 + uy ^ 2) ≤ 2 * d) (hdhi : 2 * d < ux ^ 2 + uy ^ 2)
    (hle : ux ^ 2 + uy ^ 2 ≤ vx ^ 2 + vy ^ 2)
    (hlo : -(vx ^ 2 + vy ^ 2) ≤ 2 * (ux * vx + uy * vy))
    (hhi : 2 * (ux * vx + uy * vy) ≤ vx ^ 2 + vy ^ 2)
    (hlt : wx ^ 2 + wy ^ 2 < ux ^ 2 + uy ^ 2) :
    (2 ≤ q ∨ q ≤ -2) ∧ 3 * (ux ^ 2 + uy ^ 2) ≤ vx ^ 2 + vy ^ 2 := by
  subst hwx; subst hwy
  have hq2 : 2 ≤ q ∨ q ≤ -2 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hb1 : -1 ≤ q := by omega
    have hb2 : q ≤ 1 := by omega
    interval_cases q <;> nlinarith
  have ht : 2 * (ux * vx + uy * vy) = 2 * d + 2 * q * (ux ^ 2 + uy ^ 2) := by rw [hd]; ring
  refine ⟨hq2, ?_⟩
  rcases hq2 with h | h
  · have hb : 4 * (ux ^ 2 + uy ^ 2) ≤ 2 * q * (ux ^ 2 + uy ^ 2) := by
      nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ q - 2) hpos.le]
    linarith
  · have hb : 2 * q * (ux ^ 2 + uy ^ 2) ≤ -(4 * (ux ^ 2 + uy ^ 2)) := by
      nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ -2 - q) hpos.le]
    linarith

/-- **Two-step Lagrange-Gauss measure, positive-`q` branch.**  Written on the bare
integers with `t = d + q·nu` and `nv = nw + 2qd + q²nu` already substituted; both signed
forms of the successor's `3·|2d|` are returned at once, so the caller only has to pick the
one matching `sign d`.

The two sub-cases:
* `q = 2`: reducedness `2t ≤ nv` is `0 ≤ nw + 2d`, which settles the `−6d` form linearly;
  the `+6d` form reduces to `22d ≤ 52nw + 4nu`, and multiplying by `nu > 0` turns it into
  `52·(nu·nw − d²) + ((52d − 11nu)² + 87nu²)/52 ≥ 0` — the Gram bound `d² ≤ nu·nw` is
  exactly what carries it.
* `q ≥ 3`: the `+6d` form is linear in `(nu, nw, d)` once `q·nu ≥ 3nu` is exposed; the
  `−6d` form again multiplies by `nu` and becomes
  `52·(nu·nw − d²) + 13(nu+2d)² + (37+8k)(nu+2d)nu + (6+52k+8k²)nu² ≥ 0` with `k = q−3`. -/
private theorem meas_core (nu nv nw t d q : Int)
    (hnu : 0 < nu) (hnw : 0 < nw) (hq : 2 ≤ q)
    (ht : t = d + q * nu)
    (hdlo : -nu ≤ 2 * d) (hdhi : 2 * d ≤ nu)
    (hhi : 2 * t ≤ nv)
    (hgram : d ^ 2 ≤ nu * nw)
    (hnv : nv = nw + 2 * q * d + q ^ 2 * nu) :
    11 * (4 * nu - 4 * nw + 6 * d) ≤ 2 * (4 * nv - 4 * nu + 3 * (2 * t)) ∧
    11 * (4 * nu - 4 * nw - 6 * d) ≤ 2 * (4 * nv - 4 * nu + 3 * (2 * t)) := by
  subst ht; subst hnv
  rcases eq_or_lt_of_le hq with he | h3
  · -- `q = 2`
    have hq2 : q = 2 := he.symm
    subst hq2
    refine ⟨?_, by linarith⟩
    have key : 22 * d ≤ 52 * nw + 4 * nu :=
      le_of_mul_le_mul_left (by nlinarith [hgram, sq_nonneg (52 * d - 11 * nu), sq_nonneg nu]) hnu
    linarith
  · -- `q ≥ 3`
    have hk : (0 : Int) ≤ q - 3 := by linarith
    have he2 : (0 : Int) ≤ nu + 2 * d := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hk he2, mul_nonneg hk hnu.le,
        mul_nonneg (mul_nonneg hk hk) hnu.le, hnw, hdhi]
    · refine le_of_mul_le_mul_left ?_ hnu
      nlinarith [hgram, sq_nonneg (nu + 2 * d), mul_nonneg he2 hnu.le,
        mul_nonneg hk (mul_nonneg he2 hnu.le), mul_nonneg hk (mul_nonneg hnu.le hnu.le),
        mul_nonneg (mul_nonneg hk hk) (mul_nonneg hnu.le hnu.le)]

/-- **The two-step measure.**  The potential

```
Φ = 4·|v|² − 4·|u|² + 3·|2·(u·v)|
```

contracts by `11/2` at every continuing trip: `11·Φ' ≤ 2·Φ` where `Φ'` is `Φ` at the
successor state `(u, v) ↦ (w, u)`, whose dot product is `u·w = d`.

Carrying `|2·(u·v)|` is what beats the `(nu, nv)`-linear ceiling `2 + √3 = 3.732`: a trip
with `|q| = 2` only satisfies `nv ≥ 4nu − nw`, but its *successor* inherits
`|2·u·w| = |2d| ≥ 3·nw` whenever it, too, continues, and the `|2t|` term prices that in
one trip early.  The exact optimum of this three-term family is `5.663`; `11/2` is the
clean rational just below it.

Sign handling: `q ≥ 2` forces `2t ≥ 3nu > 0` and `q ≤ -2` forces `2t ≤ -3nu < 0`, so
`|2t|` resolves from `q` alone; the negative branch is the positive one applied to
`(-t, -d, -q)`, which swaps the two conclusions of `meas_core`. -/
private theorem gauss_meas2 (nu nv nw t d q : Int)
    (hnu : 0 < nu) (hnw : 0 < nw) (hq : 2 ≤ q ∨ q ≤ -2)
    (ht : t = d + q * nu)
    (hdlo : -nu ≤ 2 * d) (hdhi : 2 * d ≤ nu)
    (hlo : -nv ≤ 2 * t) (hhi : 2 * t ≤ nv)
    (hgram : d ^ 2 ≤ nu * nw)
    (hnv : nv = nw + 2 * q * d + q ^ 2 * nu) :
    11 * (4 * nu - 4 * nw + 3 * |2 * d|) ≤ 2 * (4 * nv - 4 * nu + 3 * |2 * t|) := by
  rcases hq with hq | hq
  · have htpos : 0 < 2 * t := by
      rw [ht]; nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ q - 2) hnu.le]
    rw [abs_of_pos htpos]
    obtain ⟨hA, hB⟩ := meas_core nu nv nw t d q hnu hnw hq ht hdlo hdhi hhi hgram hnv
    rcases lt_or_ge d 0 with hd | hd
    · rw [abs_of_neg (by linarith : 2 * d < 0)]; linarith
    · rw [abs_of_nonneg (by linarith : (0 : Int) ≤ 2 * d)]; linarith
  · have htneg : 2 * t < 0 := by
      rw [ht]; nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ -2 - q) hnu.le]
    rw [abs_of_neg htneg]
    obtain ⟨hA, hB⟩ := meas_core nu nv nw (-t) (-d) (-q) hnu hnw (by linarith)
      (by rw [ht]; ring) (by linarith) (by linarith) (by linarith)
      (by rw [show ((-d) : Int) ^ 2 = d ^ 2 from by ring]; exact hgram)
      (by rw [hnv]; ring)
    rcases lt_or_ge d 0 with hd | hd
    · rw [abs_of_neg (by linarith : 2 * d < 0)]; linarith
    · rw [abs_of_nonneg (by linarith : (0 : Int) ≤ 2 * d)]; linarith

/-- **The truncation bound.**  At the forced exit at trip index `K` with a *still
shrinking* successor (`nw < nu`), `gauss_cont` gives `|q| ≥ 2`, and `t = d + q·nu` with
`|2d| ≤ nu` then forces `|2t| ≥ 3·nu`.  Together with integrality (`nv ≥ nu + 1`) the
potential obeys `Φ = 4·nv − 4·nu + 3·|2t| ≥ 4·nv + 5·nu ≥ 9·nu + 4`, so the measure
clause `11^K·Φ ≤ C·2^K` pins `|u|² ≤ B_K = 150456`. -/
private theorem gauss_trunc (nu nv t d q : Int) (hnu : 0 < nu)
    (hq : 2 ≤ q ∨ q ≤ -2) (ht : t = d + q * nu)
    (hdlo : -nu ≤ 2 * d) (hdhi : 2 * d ≤ nu) (hlt : nu < nv)
    (hmeas : 214358881 * (4 * nv - 4 * nu + 3 * |2 * t|) ≤ 1133854064706 * 256) :
    nu ≤ 150456 := by
  have habs : 3 * nu ≤ |2 * t| := by
    rcases hq with hq | hq
    · have hp : 0 < 2 * t := by
        rw [ht]; nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ q - 2) hnu.le]
      rw [abs_of_pos hp, ht]
      nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ q - 2) hnu.le]
    · have hp : 2 * t < 0 := by
        rw [ht]; nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ -2 - q) hnu.le]
      rw [abs_of_neg hp, ht]
      nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ -2 - q) hnu.le]
  by_contra hcon
  push_neg at hcon
  have h1 : (150456 : Int) + 1 ≤ nu := hcon
  have h2 : (nu : Int) + 1 ≤ nv := hlt
  linarith

/-- A nonzero integer squares to at least one. -/
private theorem one_le_sq {x : Int} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  rcases lt_or_gt_of_ne hx with h | h <;> nlinarith

/-- A coordinate of a vector of bounded norm fits in the signed 64-bit range. -/
private theorem coord_range {x y : Int} (h : x ^ 2 + y ^ 2 ≤ 34359214082) :
    -(2 : Int) ^ 63 ≤ x ∧ x < (2 : Int) ^ 63 := by
  constructor
  · nlinarith [sq_nonneg y, sq_nonneg (x + 185364)]
  · nlinarith [sq_nonneg y, sq_nonneg (x - 185364)]

/-! ## Machine-level scaffolding for the `k = 2` loop -/

set_option maxHeartbeats 4000000

/-- The scored memory regions at `k = 2`. -/
private abbrev rg2 (p : Nat) : MemoryRegions :=
  dimensionRegions p 2 image 3840 3878865813611 10000000000

/-- The scored initial state at `k = 2`. -/
private abbrev st2 (p : Nat) (basis : Basis 2) : State :=
  riscvDimensionInitial p image basis 3840 3878865813611 10000000000

/-- The *reduced* exit: the machine has parked on the halt `ECALL` at slot 39 with the
reduced vector stored and the full ghost witness the gamma bound consumes. The companion
vector is `w = v - q·u`, not `v`. -/
private def Parked (basis : Basis 2) (s : State) : Prop :=
  s.pc = pcAt 39 ∧ s.getReg .x5 = (1 : Word) ∧ s.getReg .x10 = (0 : Word) ∧
    ∃ ux uy vx vy al be ga de : Int,
      s.getMem (BitVec.ofNat 64 2097192) = iw ux ∧
      s.getMem (BitVec.ofNat 64 2097200) = iw uy ∧
      ux = al * basis 0 0 + be * basis 0 1 ∧
      uy = al * basis 1 0 + be * basis 1 1 ∧
      vx = ga * basis 0 0 + de * basis 0 1 ∧
      vy = ga * basis 1 0 + de * basis 1 1 ∧
      (al * de - be * ga = 1 ∨ al * de - be * ga = -1) ∧
      0 < ux ^ 2 + uy ^ 2 ∧
      ux ^ 2 + uy ^ 2 ≤ 34359214082 ∧
      ux ^ 2 + uy ^ 2 ≤ vx ^ 2 + vy ^ 2 ∧
      -(ux ^ 2 + uy ^ 2) ≤ 2 * (ux * vx + uy * vy) ∧
      2 * (ux * vx + uy * vy) ≤ ux ^ 2 + uy ^ 2

/-- The *truncated* exit: the trip counter went negative at slot 34, so the stored pair is
only guaranteed to satisfy `0 < |u|² ≤ B_K`. That alone beats the submitted gamma. -/
private def ParkedT (basis : Basis 2) (s : State) : Prop :=
  s.pc = pcAt 39 ∧ s.getReg .x5 = (1 : Word) ∧ s.getReg .x10 = (0 : Word) ∧
    ∃ ux uy al be : Int,
      s.getMem (BitVec.ofNat 64 2097192) = iw ux ∧
      s.getMem (BitVec.ofNat 64 2097200) = iw uy ∧
      ux = al * basis 0 0 + be * basis 0 1 ∧
      uy = al * basis 1 0 + be * basis 1 1 ∧
      0 < ux ^ 2 + uy ^ 2 ∧
      ux ^ 2 + uy ^ 2 ≤ 34359214082 ∧
      ux ^ 2 + uy ^ 2 ≤ 150456

/-- The machine is at the top of the reduction loop with a pair `(u, v)` obtained from the
two input columns by a unimodular substitution, with `K - i` trips still allowed. -/
private def AtLoop (basis : Basis 2) (i : Nat) (s : State) : Prop :=
  ∃ (f : Reg → Int) (ux uy vx vy al be ga de : Int),
    0 ≤ (8 : Int) - (i : Int) ∧
    s.pc = pcAt 16 ∧ (∀ r, s.getReg r = iw (f r)) ∧
    f .x0 = 0 ∧
    f .x5 = 1 ∧ f .x6 = ux ∧ f .x7 = uy ∧ f .x28 = vx ∧ f .x29 = vy ∧
    f .x30 = ux ^ 2 + uy ^ 2 ∧
    f .x24 = 262144 ∧ f .x11 = 2097192 ∧
    f .x31 = (8 : Int) - (i : Int) ∧
    ux = al * basis 0 0 + be * basis 0 1 ∧
    uy = al * basis 1 0 + be * basis 1 1 ∧
    vx = ga * basis 0 0 + de * basis 0 1 ∧
    vy = ga * basis 1 0 + de * basis 1 1 ∧
    (al * de - be * ga = 1 ∨ al * de - be * ga = -1) ∧
    0 < ux ^ 2 + uy ^ 2 ∧ 0 < vx ^ 2 + vy ^ 2 ∧
    ux ^ 2 + uy ^ 2 ≤ 34359214082 ∧ vx ^ 2 + vy ^ 2 ≤ 34359214082 ∧
    1 ≤ (ux * vy - uy * vx) ^ 2 ∧
    11 ^ i * (4 * (vx ^ 2 + vy ^ 2) - 4 * (ux ^ 2 + uy ^ 2)
      + 3 * |2 * (ux * vx + uy * vy)|) ≤ 1133854064706 * 2 ^ i ∧
    (i = 0 ∨ (ux ^ 2 + uy ^ 2 < vx ^ 2 + vy ^ 2 ∧
      -(vx ^ 2 + vy ^ 2) ≤ 2 * (ux * vx + uy * vy) ∧
      2 * (ux * vx + uy * vy) ≤ vx ^ 2 + vy ^ 2))

/-- The loop invariant carried by `RunsWithin.iterate`. -/
private def Inv (basis : Basis 2) (i : Nat) (s : State) : Prop :=
  Parked basis s ∨ ParkedT basis s ∨ AtLoop basis i s

/-! ### Region permissions at `k = 2` -/

private theorem permIn {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) {addr : Nat}
    (lo : 2097152 ≤ addr) (hi : addr + 8 ≤ 2097192) :
    (rg2 p).permits image addr 8 false = true := by
  have hil : inputLimbs p = 1 := limbs_one hp1 hp
  refine Hoare.permits_input image (by simpa [DIMENSION_INPUT_BASE] using lo) ?_ false
  simp only [inputBytes, DIMENSION_INPUT_BASE, hil]
  omega

private theorem permOut {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) {addr : Nat}
    (lo : 2097192 ≤ addr) (hi : addr + 8 ≤ 2097208) :
    (rg2 p).permits image addr 8 true = true := by
  have hil : inputLimbs p = 1 := limbs_one hp1 hp
  have hol : outputLimbs p 3878865813611 10000000000 = 1 := outlimbs_one hp1 hp
  refine Hoare.permits_output image ?_ ?_ true
  · simp only [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, hil]; omega
  · simp only [riscvDimensionOutputBase, inputBytes, outputBytes, DIMENSION_INPUT_BASE, hil, hol]
    omega

/-! ### The two output coordinates at `k = 2` -/

private theorem output_k2_fst {p : Nat} (hp2 : 2 ≤ p) (hp : p ≤ 2) (st : State) :
    riscvDimensionOutput p 2 3878865813611 10000000000 st 0
      = (st.getMem (BitVec.ofNat 64 2097192)).toInt := by
  interval_cases p <;> rfl

private theorem output_k2_snd {p : Nat} (hp2 : 2 ≤ p) (hp : p ≤ 2) (st : State) :
    riscvDimensionOutput p 2 3878865813611 10000000000 st 1
      = (st.getMem (BitVec.ofNat 64 2097200)).toInt := by
  interval_cases p <;> rfl

/-- A vector with a nonzero coordinate has positive squared norm. -/
private theorem norm_pos {x y : Int} (h : ¬(x = 0 ∧ y = 0)) : 0 < x ^ 2 + y ^ 2 := by
  rcases not_and_or.mp h with h | h
  · nlinarith [one_le_sq h, sq_nonneg y]
  · nlinarith [one_le_sq h, sq_nonneg x]

/-! ### The prelude: eleven instructions from reset, then the first `ROT` -/

private theorem loop_init {p : Nat} (hp2 : 2 ≤ p) (hp : p ≤ 2) (basis : Basis 2)
    (input : RiscvDimensionInput p basis) :
    ∃ s, RunsWithin (rg2 p) image (st2 p basis) s 18 ∧ Inv basis 0 s := by
  have hp1 : 1 ≤ p := by omega
  have hil : inputLimbs p = 1 := limbs_one hp1 hp
  have hsq : ∀ i j : Fin 2, (basis i j) ^ 2 ≤ 17179607041 := by
    intro i j
    have h := entry_abs hp1 hp input i j
    have h1 : -(131072 : Int) < basis i j ∧ basis i j < 131072 := by omega
    nlinarith [h1.1, h1.2]
  have hdet : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 := Matrix.det_fin_two basis
  have hdet0 : basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 ≠ 0 := by
    rw [← hdet]; exact input.1
  have hcol0 : 0 < (basis 0 0) ^ 2 + (basis 1 0) ^ 2 :=
    norm_pos (fun hc => hdet0 (by rw [hc.1, hc.2]; ring))
  have hcol1 : 0 < (basis 0 1) ^ 2 + (basis 1 1) ^ 2 :=
    norm_pos (fun hc => hdet0 (by rw [hc.1, hc.2]; ring))
  -- register reads of the initial state
  have hx0 : ((st2 p basis).getReg .x0).toInt = 0 := rfl
  have hx11 : ((st2 p basis).getReg .x11).toInt = 2097192 := by
    have e : (st2 p basis).getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p 2) := rfl
    rw [e]
    simp only [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, hil]
    decide
  have hx12 : (st2 p basis).getReg .x12 = BitVec.ofNat 64 2 := rfl
  have hx13 : (st2 p basis).getReg .x13 = BitVec.ofNat 64 (inputLimbs p) := rfl
  -- eleven prelude instructions, then the first rotation
  have g0 := Running.enterSelf (st2 p basis) (rg2 p) image (index := 0) rfl
  have g1 := g0.ld (rd := .x6) (rs1 := .x10) (off := 8) (addr := 2097160) (v := basis 0 0)
    rfl (permIn hp1 hp (by omega) (by omega)) (by decide) (by decide)
    (init_entry hp (by omega) basis 0 0 _ _ _ _ hil (by decide))
  have g2 := g1.addi (rd := .x5) (rs1 := .x0) (imm := 1) (c := 1)
  have g3 := g2.beqFall (rs1 := .x12) (rs2 := .x13)
    (by simp [upd, hx12, hx13, hil])
  have g4 := g3.ld (rd := .x7) (rs1 := .x10) (off := 24) (addr := 2097176) (v := basis 1 0)
    (by rw [g3.regs]; simp [upd, hx0]; rfl) (permIn hp1 hp (by omega) (by omega)) (by decide) (by decide)
    (init_entry hp (by omega) basis 1 0 _ _ _ _ hil (by decide))
  have g5 := g4.ld (rd := .x18) (rs1 := .x10) (off := 16) (addr := 2097168) (v := basis 0 1)
    (by rw [g4.regs]; simp [upd, hx0]; rfl) (permIn hp1 hp (by omega) (by omega)) (by decide) (by decide)
    (init_entry hp (by omega) basis 0 1 _ _ _ _ hil (by decide))
  have g6 := g5.ld (rd := .x19) (rs1 := .x10) (off := 32) (addr := 2097184) (v := basis 1 1)
    (by rw [g5.regs]; simp [upd, hx0]; rfl) (permIn hp1 hp (by omega) (by omega)) (by decide) (by decide)
    (init_entry hp (by omega) basis 1 1 _ _ _ _ hil (by decide))
  have g7 := g6.mul (rd := .x20) (rs1 := .x18) (rs2 := .x18)
  have g8 := g7.mul (rd := .x22) (rs1 := .x19) (rs2 := .x19)
  have g9 := g8.add (rd := .x20) (rs1 := .x20) (rs2 := .x22)
  have g10 := g9.lui (rd := .x24) (imm := 0x40) (c := 262144)
  have g11 := g10.addi (rd := .x31) (rs1 := .x0) (imm := 8) (c := 8)
  have g12 := g11.addi (rd := .x28) (rs1 := .x6) (imm := 0) (c := 0)
  have g13 := g12.addi (rd := .x29) (rs1 := .x7) (imm := 0) (c := 0)
  have g14 := g13.addi (rd := .x6) (rs1 := .x18) (imm := 0) (c := 0)
  have g15 := g14.addi (rd := .x7) (rs1 := .x19) (imm := 0) (c := 0)
  have g16 := g15.addi (rd := .x30) (rs1 := .x20) (imm := 0) (c := 0)
  refine ⟨_, g16.bounded (by norm_num), Or.inr (Or.inr
    ⟨_, basis 0 1, basis 1 1, basis 0 0, basis 1 0, 0, 1, 1, 0,
      by norm_num, g16.reaches.at_pc, g16.regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by ring, by ring, by ring, by ring, Or.inr (by norm_num),
      ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩)⟩
  · simp [upd, hx0]
  · simp [upd, hx0]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · simp only [upd, reduceCtorEq, reduceIte]; ring
  · simp [upd]
  · simp [upd, hx11]
  · simp [upd, hx0]
  · exact hcol1
  · exact hcol0
  · linarith [hsq 0 1, hsq 1 1]
  · linarith [hsq 0 0, hsq 1 0]
  · have e : (basis 0 1 * basis 1 0 - basis 1 1 * basis 0 0) ^ 2
        = (basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0) ^ 2 := by ring
    rw [e]
    exact one_le_sq hdet0
  · simp only [pow_zero, one_mul, mul_one]
    have hab : |2 * (basis 0 1 * basis 0 0 + basis 1 1 * basis 1 0)|
        ≤ (basis 0 1 ^ 2 + basis 1 1 ^ 2) + (basis 0 0 ^ 2 + basis 1 0 ^ 2) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (basis 0 0 + basis 0 1), sq_nonneg (basis 1 0 + basis 1 1)]
      · nlinarith [sq_nonneg (basis 0 0 - basis 0 1), sq_nonneg (basis 1 0 - basis 1 1)]
    linarith [hsq 0 0, hsq 1 0, sq_nonneg (basis 0 1), sq_nonneg (basis 1 1)]

/-! ## `k = 2` — the truncated Lagrange-Gauss loop -/

/-- One trip through the reduction loop, or a no-op once the machine has parked. -/
private theorem loop_body {p : Nat} (hp2 : 2 ≤ p) (hp : p ≤ 2) (basis : Basis 2)
    (i : Nat) (s : State) (hs : Inv basis i s) :
    ∃ t, RunsWithin (rg2 p) image s t 34 ∧ Inv basis (i + 1) t := by
  have hp1 : 1 ≤ p := by omega
  rcases hs with hpark | hparkT | hloop
  · exact ⟨s, (RunsWithin.refl _ _ s).mono (by omega), Or.inl hpark⟩
  · exact ⟨s, (RunsWithin.refl _ _ s).mono (by omega), Or.inr (Or.inl hparkT)⟩
  obtain ⟨f, ux, uy, vx, vy, al, be, ga, de, hcnt, hpc, hregs, hx0v, hx5, hx6, hx7, hx28, hx29,
    hx30, hx24, hx11, hx31, hux, huy, hvx, hvy, huni, hnu, hnv, hnuB, hnvB, hD,
    hmeas, hprev⟩ := hloop
  have sh1 : (1 : BitVec 6).toNat = 1 := by decide
  have sh19 : (19 : BitVec 6).toNat = 19 := by decide
  have hsel : iw (1 : Int) = (1 : Word) := by decide
  have hstat : iw (0 : Int) = (0 : Word) := by decide
  have hinn : (0 : Int) ≤ (i : Int) := by omega
  -- the quotient, the centred remainder and the new companion vector
  obtain ⟨qr, hqr⟩ : ∃ z : Int, z =
      ((ux * vx + uy * vy) * 2 + (ux ^ 2 + uy ^ 2) + (ux ^ 2 + uy ^ 2) * 2 ^ 19)
        / ((ux ^ 2 + uy ^ 2) * 2) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ z : Int, z = qr - 262144 := ⟨_, rfl⟩
  obtain ⟨wx, hwx⟩ : ∃ z : Int, z = vx - q * ux := ⟨_, rfl⟩
  obtain ⟨wy, hwy⟩ : ∃ z : Int, z = vy - q * uy := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ z : Int, z = ux * vx + uy * vy - q * (ux ^ 2 + uy ^ 2) := ⟨_, rfl⟩
  -- the pure-integer facts the symbolic execution consumes
  have hcs : (ux * vx + uy * vy) ^ 2 ≤ (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := gauss_cs ux uy vx vy
  have hnum0 : 0 ≤ 2 * (ux * vx + uy * vy) + (ux ^ 2 + uy ^ 2) + 2 ^ 19 * (ux ^ 2 + uy ^ 2) :=
    gauss_num_nonneg (ux ^ 2 + uy ^ 2) (vx ^ 2 + vy ^ 2) (ux * vx + uy * vy) hnu hnvB hcs
  have hnum1 : 2 * (ux * vx + uy * vy) + (ux ^ 2 + uy ^ 2) + 2 ^ 19 * (ux ^ 2 + uy ^ 2) < 2 ^ 64 :=
    gauss_num_lt ux uy vx vy hnuB hnvB
  have h218 : (q + 262144) - (2 : Int) ^ 18 = q := by norm_num
  have hqraw : q + 262144 = (2 * (ux * vx + uy * vy) + (ux ^ 2 + uy ^ 2)
      + 2 ^ 19 * (ux ^ 2 + uy ^ 2)) / (2 * (ux ^ 2 + uy ^ 2)) := by
    rw [hqdef, hqr,
      show (ux * vx + uy * vy) * 2 + (ux ^ 2 + uy ^ 2) + (ux ^ 2 + uy ^ 2) * 2 ^ 19
        = 2 * (ux * vx + uy * vy) + (ux ^ 2 + uy ^ 2) + 2 ^ 19 * (ux ^ 2 + uy ^ 2) from by ring,
      show (ux ^ 2 + uy ^ 2) * 2 = 2 * (ux ^ 2 + uy ^ 2) from by ring]
    ring
  obtain ⟨hdlo, hdhi⟩ := gauss_q (ux ^ 2 + uy ^ 2) (ux * vx + uy * vy) (q + 262144) d hnu hqraw
    (by rw [hd, h218])
  have hdot : ux * wx + uy * wy = d := gauss_dot ux uy vx vy q d wx wy hd hwx hwy
  have hdotw : wx * ux + wy * uy = d := by rw [← hdot]; ring
  have hnwpos : 0 < wx ^ 2 + wy ^ 2 := gauss_nw_pos ux uy vx vy q d wx wy hnu hd hwx hwy hD
  have hnwle : 4 * (wx ^ 2 + wy ^ 2) ≤ 4 * (vx ^ 2 + vy ^ 2) + (ux ^ 2 + uy ^ 2) :=
    gauss_nw_le ux uy vx vy q d wx wy hnu hd hwx hwy hdlo hdhi
  have hgram : d ^ 2 ≤ (ux ^ 2 + uy ^ 2) * (wx ^ 2 + wy ^ 2) := by
    have hn := gauss_norm ux uy vx vy q d wx wy hd hwx hwy
    linarith [sq_nonneg (ux * vy - uy * vx)]
  have hdetw : wx * uy - wy * ux = -(ux * vy - uy * vx) := gauss_det ux uy vx vy q wx wy hwx hwy
  have hDw : 1 ≤ (wx * uy - wy * ux) ^ 2 := by rw [hdetw, neg_pow]; simpa using hD
  -- the two ghost substitutions, shared by all three exits
  have hwxg : wx = (ga - q * al) * basis 0 0 + (de - q * be) * basis 0 1 := by
    rw [hwx, hvx, hux]; ring
  have hwyg : wy = (ga - q * al) * basis 1 0 + (de - q * be) * basis 1 1 := by
    rw [hwy, hvy, huy]; ring
  -- slots 16..32: the body's arithmetic
  have h16 : Running (rg2 p) image s 16 0 0 s f s.getMem := Running.enter hpc hregs
  have e16 := h16.mul (rd := .x21) (rs1 := .x6) (rs2 := .x28)
  have e17 := e16.mul (rd := .x22) (rs1 := .x7) (rs2 := .x29)
  have e18 := e17.add (rd := .x21) (rs1 := .x21) (rs2 := .x22)
  have e19 := e18.slli (rd := .x21) (rs1 := .x21) (sh := 1)
  have e20 := e19.add (rd := .x21) (rs1 := .x21) (rs2 := .x30)
  have e21 := e20.slli (rd := .x22) (rs1 := .x30) (sh := 19)
  have e22 := e21.add (rd := .x21) (rs1 := .x21) (rs2 := .x22)
  have e23 := e22.slli (rd := .x22) (rs1 := .x30) (sh := 1)
  have e24 := e23.divu (rd := .x21) (rs1 := .x21) (rs2 := .x22)
    (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx28, hx29, hx30]
        linarith)
    (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx28, hx29, hx30]
        linarith)
    (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx30]
        linarith)
    (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx30]
        linarith)
  have e25 := e24.sub (rd := .x23) (rs1 := .x21) (rs2 := .x24)
  have e26 := e25.mul (rd := .x22) (rs1 := .x23) (rs2 := .x6)
  have e27 := e26.sub (rd := .x18) (rs1 := .x28) (rs2 := .x22)
  have e28 := e27.mul (rd := .x22) (rs1 := .x23) (rs2 := .x7)
  have e29 := e28.sub (rd := .x19) (rs1 := .x29) (rs2 := .x22)
  have e30 := e29.mul (rd := .x20) (rs1 := .x18) (rs2 := .x18)
  have e31 := e30.mul (rd := .x22) (rs1 := .x19) (rs2 := .x19)
  have e32 := e31.add (rd := .x20) (rs1 := .x20) (rs2 := .x22)
  -- slot 33: decrement the trip counter
  have e33 := e32.addi (rd := .x31) (rs1 := .x31) (imm := 4095) (c := -1)
  -- the range side conditions of the two `BLT`s
  have blo1 : -(2 : Int) ^ 63 ≤ wx * wx + wy * wy := by
    nlinarith [mul_self_nonneg wx, mul_self_nonneg wy]
  have bhi1 : wx * wx + wy * wy < (2 : Int) ^ 63 := by
    rw [show ((2 : Int) ^ 63) = 9223372036854775808 from by norm_num]; linarith
  have blo2 : -(2 : Int) ^ 63 ≤ ux ^ 2 + uy ^ 2 := by
    rw [show ((2 : Int) ^ 63) = 9223372036854775808 from by norm_num]; linarith
  have bhi2 : ux ^ 2 + uy ^ 2 < (2 : Int) ^ 63 := by
    rw [show ((2 : Int) ^ 63) = 9223372036854775808 from by norm_num]; linarith
  rcases lt_or_ge ((8 : Int) - (i : Int) + -1) 0 with hcx | hcx
  · -- slot 34 fires: the trip budget is exhausted, store `u` and halt
    have b34 := e33.bltTake (rs1 := .x31) (rs2 := .x0) (off := 8) (target := 36)
      (by simp only [upd, reduceCtorEq, reduceIte, hx31] <;> linarith)
      (by simp only [upd, reduceCtorEq, reduceIte, hx31] <;> linarith)
      (by simp only [upd, reduceCtorEq, reduceIte, hx0v] <;> norm_num)
      (by simp only [upd, reduceCtorEq, reduceIte, hx0v] <;> norm_num)
      (by simp only [upd, reduceCtorEq, reduceIte, hx31, hx0v] <;> linarith)
    have d36 := b34.sd (rs1 := .x11) (rs2 := .x7) (off := 8) (addr := 2097200)
      (by rw [b34.regs]
          simp only [upd, reduceCtorEq, reduceIte, hx11]
          decide)
      (permOut hp1 hp (by omega) (by omega)) (by decide) (by decide)
    have d37 := d36.sd (rs1 := .x11) (rs2 := .x6) (off := 0) (addr := 2097192)
      (by rw [d36.regs]
          simp only [upd, reduceCtorEq, reduceIte, hx11]
          decide)
      (permOut hp1 hp (by omega) (by omega)) (by decide) (by decide)
    have d38 := d37.addi (rd := .x10) (rs1 := .x0) (imm := 0) (c := 0)
    -- at this point `i = K` exactly, so the measure clause sits at the literal index
    have hiK : i = 8 := by omega
    subst hiK
    obtain ⟨hple, hplo, hphi⟩ : ux ^ 2 + uy ^ 2 < vx ^ 2 + vy ^ 2 ∧
        -(vx ^ 2 + vy ^ 2) ≤ 2 * (ux * vx + uy * vy) ∧
        2 * (ux * vx + uy * vy) ≤ vx ^ 2 + vy ^ 2 := by
      rcases hprev with h0 | h
      · exact absurd h0 (by decide)
      · exact h
    rcases lt_or_ge (wx ^ 2 + wy ^ 2) (ux ^ 2 + uy ^ 2) with hbr | hbr
    · -- `nw < nu`: `gauss_cont` forces `|q| ≥ 2`, hence `|2t| ≥ 3·nu`, and the measure
      -- clause at `i = K` pins `|u|² ≤ B_K`.  This is the `ParkedT` exit.
      obtain ⟨hq2, -⟩ := gauss_cont ux uy vx vy q d wx wy hnu hd hwx hwy hdlo hdhi
        hple.le hplo hphi hbr
      have hBK : ux ^ 2 + uy ^ 2 ≤ 150456 := by
        refine gauss_trunc (ux ^ 2 + uy ^ 2) (vx ^ 2 + vy ^ 2) (ux * vx + uy * vy) d q
          hnu hq2 (by rw [hd]; ring) hdlo (by linarith) hple ?_
        rw [show (214358881 : Int) = 11 ^ 8 from by norm_num,
          show (256 : Int) = 2 ^ 8 from by norm_num]
        exact hmeas
      refine ⟨_, d38.bounded (by norm_num), Or.inr (Or.inl
        ⟨d38.reaches.at_pc, ?_, ?_, ux, uy, al, be, ?_, ?_, hux, huy, hnu, hnuB, hBK⟩)⟩
      · rw [d38.regs]
        simp only [upd, reduceCtorEq, reduceIte, hx5, hsel]
      · rw [d38.regs]
        simp only [upd, reduceCtorEq, reduceIte, hx0v, add_zero, hstat]
      · rw [d38.mems]
        simp only [upd, reduceCtorEq, reduceIte, hx6] <;> rfl
      · rw [d38.mems]
        simp only [upd, reduceCtorEq, reduceIte, hx7] <;> rfl
    · -- `nu ≤ nw`: the pair `(u, w)` the body just produced is *already* Lagrange-Gauss
      -- reduced — `2|u·w| = |2d| ≤ nu` holds unconditionally — so the forced exit lands
      -- in `Parked` and carries the full world-record gamma, exactly like slot 35's
      -- fall-through.  Not one instruction of the image changes.
      refine ⟨_, d38.bounded (by norm_num), Or.inl
        ⟨d38.reaches.at_pc, ?_, ?_, ux, uy, wx, wy, al, be, ga - q * al, de - q * be,
          ?_, ?_, hux, huy, hwxg, hwyg, ?_, hnu, hnuB, hbr, ?_, ?_⟩⟩
      · rw [d38.regs]
        simp only [upd, reduceCtorEq, reduceIte, hx5, hsel]
      · rw [d38.regs]
        simp only [upd, reduceCtorEq, reduceIte, hx0v, add_zero, hstat]
      · rw [d38.mems]
        simp only [upd, reduceCtorEq, reduceIte, hx6] <;> rfl
      · rw [d38.mems]
        simp only [upd, reduceCtorEq, reduceIte, hx7] <;> rfl
      · rw [show al * (de - q * be) - be * (ga - q * al) = al * de - be * ga from by ring]
        exact huni
      · rw [hdot]; exact hdlo
      · rw [hdot]; linarith
  · -- slot 34 falls through: at least one more trip is allowed
    have b34 := e33.bltFall (rs1 := .x31) (rs2 := .x0)
      (by simp only [upd, reduceCtorEq, reduceIte, hx31] <;> linarith)
      (by simp only [upd, reduceCtorEq, reduceIte, hx31] <;> linarith)
      (by simp only [upd, reduceCtorEq, reduceIte, hx0v] <;> norm_num)
      (by simp only [upd, reduceCtorEq, reduceIte, hx0v] <;> norm_num)
      (by simp only [upd, reduceCtorEq, reduceIte, hx31, hx0v] <;> linarith)
    rcases lt_or_ge (wx ^ 2 + wy ^ 2) (ux ^ 2 + uy ^ 2) with hbr | hbr
    · -- slot 35 is taken: swap in the shorter pair and go round again
      have b35 := b34.bltTake (rs1 := .x20) (rs2 := .x30) (off := 8096) (target := 11)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx24, hx28,
              hx29, hx30]
            rw [← hqr, ← hqdef, ← hwx, ← hwy]; exact blo1)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx24, hx28,
              hx29, hx30]
            rw [← hqr, ← hqdef, ← hwx, ← hwy]; exact bhi1)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx30]; exact blo2)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx30]; exact bhi2)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx24, hx28,
              hx29, hx30]
            rw [← hqr, ← hqdef, ← hwx, ← hwy]; nlinarith [hbr])
      have r11 := b35.addi (rd := .x28) (rs1 := .x6) (imm := 0) (c := 0)
      have r12 := r11.addi (rd := .x29) (rs1 := .x7) (imm := 0) (c := 0)
      have r13 := r12.addi (rd := .x6) (rs1 := .x18) (imm := 0) (c := 0)
      have r14 := r13.addi (rd := .x7) (rs1 := .x19) (imm := 0) (c := 0)
      have r15 := r14.addi (rd := .x30) (rs1 := .x20) (imm := 0) (c := 0)
      refine ⟨_, r15.bounded (by norm_num), Or.inr (Or.inr
        ⟨_, wx, wy, ux, uy, ga - q * al, de - q * be, al, be,
          by push_cast; omega, r15.reaches.at_pc, r15.regs,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hwxg, hwyg, hux, huy, ?_, hnwpos, hnu, ?_, hnuB, hDw, ?_, ?_⟩)⟩
      · simp only [upd, reduceCtorEq, reduceIte, hx0v]
      · simp only [upd, reduceCtorEq, reduceIte, hx5]
      · simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx5, hx6, hx7, hx11, hx24,
          hx28, hx29, hx30, hwx, hwy, hqdef, hqr] <;> ring
      · simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx5, hx6, hx7, hx11, hx24,
          hx28, hx29, hx30, hwx, hwy, hqdef, hqr] <;> ring
      · simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx5, hx6, hx7, hx11, hx24,
          hx28, hx29, hx30, hwx, hwy, hqdef, hqr] <;> ring
      · simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx5, hx6, hx7, hx11, hx24,
          hx28, hx29, hx30, hwx, hwy, hqdef, hqr] <;> ring
      · simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx5, hx6, hx7, hx11, hx24,
          hx28, hx29, hx30, hwx, hwy, hqdef, hqr] <;> ring
      · simp only [upd, reduceCtorEq, reduceIte, hx24]
      · simp only [upd, reduceCtorEq, reduceIte, hx11]
      · simp only [upd, reduceCtorEq, reduceIte, hx31]; push_cast; ring
      · rw [show (ga - q * al) * be - (de - q * be) * al = -(al * de - be * ga) from by ring]
        rcases huni with h | h
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h]; norm_num)
      · linarith
      · have h6 : 3 * |2 * d| ≤ 2 * (ux ^ 2 + uy ^ 2) + 4 * (wx ^ 2 + wy ^ 2) := by
          rcases lt_or_ge d 0 with hdd | hdd
          · rw [abs_of_neg (by linarith : 2 * d < 0)]
            refine le_of_mul_le_mul_left ?_ hnu
            nlinarith [hgram, mul_nonneg (by linarith : (0 : Int) ≤ (ux ^ 2 + uy ^ 2) + d)
              (by linarith : (0 : Int) ≤ (ux ^ 2 + uy ^ 2) + 2 * d)]
          · rw [abs_of_nonneg (by linarith : (0 : Int) ≤ 2 * d)]
            refine le_of_mul_le_mul_left ?_ hnu
            nlinarith [hgram, mul_nonneg (by linarith : (0 : Int) ≤ (ux ^ 2 + uy ^ 2) - d)
              (by linarith : (0 : Int) ≤ (ux ^ 2 + uy ^ 2) - 2 * d)]
        rcases hprev with hi0 | ⟨hple, hplo, hphi⟩
        · subst hi0
          rw [show (11 : Int) ^ (0 + 1) = 11 from by norm_num,
            show (2 : Int) ^ (0 + 1) = 2 from by norm_num, hdotw]
          linarith
        · obtain ⟨hq2, -⟩ := gauss_cont ux uy vx vy q d wx wy hnu hd hwx hwy hdlo hdhi
            hple.le hplo hphi hbr
          have hnvq : vx ^ 2 + vy ^ 2
              = (wx ^ 2 + wy ^ 2) + 2 * q * d + q ^ 2 * (ux ^ 2 + uy ^ 2) := by
            rw [hwx, hwy, hd]; ring
          have htq : ux * vx + uy * vy = d + q * (ux ^ 2 + uy ^ 2) := by rw [hd]; ring
          have hms := gauss_meas2 (ux ^ 2 + uy ^ 2) (vx ^ 2 + vy ^ 2) (wx ^ 2 + wy ^ 2)
            (ux * vx + uy * vy) d q hnu hnwpos hq2 htq hdlo (by linarith) hplo hphi hgram hnvq
          rw [hdotw]
          calc (11 : Int) ^ (i + 1)
                * (4 * (ux ^ 2 + uy ^ 2) - 4 * (wx ^ 2 + wy ^ 2) + 3 * |2 * d|)
              = 11 ^ i * (11 * (4 * (ux ^ 2 + uy ^ 2) - 4 * (wx ^ 2 + wy ^ 2)
                  + 3 * |2 * d|)) := by ring
            _ ≤ 11 ^ i * (2 * (4 * (vx ^ 2 + vy ^ 2) - 4 * (ux ^ 2 + uy ^ 2)
                  + 3 * |2 * (ux * vx + uy * vy)|)) :=
                mul_le_mul_of_nonneg_left hms (by positivity)
            _ = 2 * (11 ^ i * (4 * (vx ^ 2 + vy ^ 2) - 4 * (ux ^ 2 + uy ^ 2)
                  + 3 * |2 * (ux * vx + uy * vy)|)) := by ring
            _ ≤ 2 * (1133854064706 * 2 ^ i) := by linarith
            _ = 1133854064706 * 2 ^ (i + 1) := by ring
      · exact Or.inr ⟨hbr, by rw [hdotw]; exact hdlo, by rw [hdotw]; linarith⟩
    · -- slot 35 falls through: the pair is reduced, store it and halt
      have b35 := b34.bltFall (rs1 := .x20) (rs2 := .x30)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx24, hx28,
              hx29, hx30]
            rw [← hqr, ← hqdef, ← hwx, ← hwy]; exact blo1)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx24, hx28,
              hx29, hx30]
            rw [← hqr, ← hqdef, ← hwx, ← hwy]; exact bhi1)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx30]; exact blo2)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx30]; exact bhi2)
        (by simp only [upd, reduceCtorEq, reduceIte, sh1, sh19, pow_one, hx6, hx7, hx24, hx28,
              hx29, hx30]
            rw [← hqr, ← hqdef, ← hwx, ← hwy]; nlinarith [hbr])
      have d36 := b35.sd (rs1 := .x11) (rs2 := .x7) (off := 8) (addr := 2097200)
        (by rw [b35.regs]
            simp only [upd, reduceCtorEq, reduceIte, hx11]
            decide)
        (permOut hp1 hp (by omega) (by omega)) (by decide) (by decide)
      have d37 := d36.sd (rs1 := .x11) (rs2 := .x6) (off := 0) (addr := 2097192)
        (by rw [d36.regs]
            simp only [upd, reduceCtorEq, reduceIte, hx11]
            decide)
        (permOut hp1 hp (by omega) (by omega)) (by decide) (by decide)
      have d38 := d37.addi (rd := .x10) (rs1 := .x0) (imm := 0) (c := 0)
      refine ⟨_, d38.bounded (by norm_num), Or.inl
        ⟨d38.reaches.at_pc, ?_, ?_, ux, uy, wx, wy, al, be, ga - q * al, de - q * be,
          ?_, ?_, hux, huy, hwxg, hwyg, ?_, hnu, hnuB, hbr, ?_, ?_⟩⟩
      · rw [d38.regs]
        simp only [upd, reduceCtorEq, reduceIte, hx5, hsel]
      · rw [d38.regs]
        simp only [upd, reduceCtorEq, reduceIte, hx0v, add_zero, hstat]
      · rw [d38.mems]
        simp only [upd, reduceCtorEq, reduceIte, hx6] <;> rfl
      · rw [d38.mems]
        simp only [upd, reduceCtorEq, reduceIte, hx7] <;> rfl
      · rw [show al * (de - q * be) - be * (ga - q * al) = al * de - be * ga from by ring]
        exact huni
      · rw [hdot]; exact hdlo
      · rw [hdot]; linarith

theorem run2 {p : Nat} (hp2 : 2 ≤ p) (hp : p ≤ 2) (basis : Basis 2) (input : RiscvDimensionInput p basis)
    (fuel : Nat) (enough : 325 ≤ fuel) :
    let result := execute image fuel (riscvDimensionInitial p image basis 3840 3878865813611 10000000000)
      (some (dimensionRegions p 2 image 3840 3878865813611 10000000000))
    result.exit = .success ∧ result.cycles ≤ fuel ∧
      ∃ ux uy al be : Int,
        riscvDimensionOutput p 2 3878865813611 10000000000 result.state 0 = ux ∧
        riscvDimensionOutput p 2 3878865813611 10000000000 result.state 1 = uy ∧
        ux = al * basis 0 0 + be * basis 0 1 ∧
        uy = al * basis 1 0 + be * basis 1 1 ∧
        0 < ux ^ 2 + uy ^ 2 ∧
        ux ^ 2 + uy ^ 2 ≤ 34359214082 ∧
        (ux ^ 2 + uy ^ 2 ≤ 150456 ∨
          ∃ vx vy ga de : Int,
            vx = ga * basis 0 0 + de * basis 0 1 ∧
            vy = ga * basis 1 0 + de * basis 1 1 ∧
            (al * de - be * ga = 1 ∨ al * de - be * ga = -1) ∧
            ux ^ 2 + uy ^ 2 ≤ vx ^ 2 + vy ^ 2 ∧
            -(ux ^ 2 + uy ^ 2) ≤ 2 * (ux * vx + uy * vy) ∧
            2 * (ux * vx + uy * vy) ≤ ux ^ 2 + uy ^ 2) := by
  obtain ⟨s18, hpre, hinit⟩ := loop_init hp2 hp basis input
  obtain ⟨tf, hloop, hfin⟩ := RunsWithin.iterate (regions := rg2 p) (image := image)
    (I := Inv basis) (perIteration := 34) (N := 9)
    (fun i s _ hs => loop_body hp2 hp basis i s hs) hinit
  have htot : RunsWithin (rg2 p) image (st2 p basis) tf (18 + 9 * 34) := hpre.trans hloop
  -- at index `K + 1` the trip-counter clause is contradictory, so the machine has parked
  have hdone : Parked basis tf ∨ ParkedT basis tf := by
    rcases hfin with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨f, ux, uy, vx, vy, al, be, ga, de, hcnt, -⟩ := h
      omega
  rcases hdone with hpark | hparkT
  · obtain ⟨hpc, hsel, hstat, ux, uy, vx, vy, al, be, ga, de,
      hm0, hm1, hux, huy, hvx, hvy, huni, hnu, hnuB, hle, hlo, hhi⟩ := hpark
    obtain ⟨hexit, hstate, hcyc⟩ := htot.halt (W := fuel)
      (RiscvCandidate.fetch_of_code image tf 39 _ (by decide) hpc rfl) hsel hstat (by omega)
    obtain ⟨hrlo, hrhi⟩ := coord_range hnuB
    obtain ⟨hrlo', hrhi'⟩ := coord_range (by linarith [sq_nonneg ux, sq_nonneg uy] :
      uy ^ 2 + ux ^ 2 ≤ 34359214082)
    refine ⟨hexit, le_trans hcyc (by omega), ux, uy, al, be, ?_, ?_, hux, huy, hnu, hnuB,
      Or.inr ⟨vx, vy, ga, de, hvx, hvy, huni, hle, hlo, hhi⟩⟩
    · rw [output_k2_fst hp2 hp, hstate, hm0]
      exact toInt_iw hrlo hrhi
    · rw [output_k2_snd hp2 hp, hstate, hm1]
      exact toInt_iw hrlo' hrhi'
  · obtain ⟨hpc, hsel, hstat, ux, uy, al, be, hm0, hm1, hux, huy, hnu, hnuB, hBK⟩ := hparkT
    obtain ⟨hexit, hstate, hcyc⟩ := htot.halt (W := fuel)
      (RiscvCandidate.fetch_of_code image tf 39 _ (by decide) hpc rfl) hsel hstat (by omega)
    obtain ⟨hrlo, hrhi⟩ := coord_range hnuB
    obtain ⟨hrlo', hrhi'⟩ := coord_range (by linarith [sq_nonneg ux, sq_nonneg uy] :
      uy ^ 2 + ux ^ 2 ≤ 34359214082)
    refine ⟨hexit, le_trans hcyc (by omega), ux, uy, al, be, ?_, ?_, hux, huy, hnu, hnuB,
      Or.inl hBK⟩
    · rw [output_k2_fst hp2 hp, hstate, hm0]
      exact toInt_iw hrlo hrhi
    · rw [output_k2_snd hp2 hp, hstate, hm1]
      exact toInt_iw hrlo' hrhi'

end HermiteSVP.Gauss
