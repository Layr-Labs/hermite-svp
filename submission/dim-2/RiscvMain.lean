import DeterministicCertificate
import InputLayout
import RiscvCandidate.Execution
import RiscvArtifact

/-!
Dimension-two deterministic Gauss--Lagrange reduction.  The ABI, instruction
decoder, cost model, and certificate are the challenge's trusted definitions.
The termination test sits at the head of the loop, where the squared norm it
forms is the one the previous pass produced, so no separate candidate norm is
ever computed: thirty-five instruction words in all.
Instruction composition lemmas adapted from the Apache-2.0 licensed Yukon
Hermite-SVP dimension-two starter (Layr-Labs/hermite-svp).
-/

namespace HermiteSVP.Gauss2
set_option autoImplicit false
set_option linter.unusedSimpArgs false

abbrev V := Int × Int
def norm (u : V) : Int := u.1 ^ 2 + u.2 ^ 2
def dot (u v : V) : Int := u.1 * v.1 + u.2 * v.2
def det (u v : V) : Int := u.1 * v.2 - u.2 * v.1
def neg (u : V) : V := (-u.1, -u.2)
def red (u v : V) (q : Int) : V := (v.1 - q*u.1, v.2 - q*u.2)
def oriented (u v : V) : V := if dot u v < 0 then neg v else v
def quotient (u v : V) : Int := (2 * dot u v + norm u) / (2 * norm u)
def reduced (u v : V) : V := red u (oriented u v) (quotient u (oriented u v))

theorem norm_nonneg (u : V) : 0 ≤ norm u := by unfold norm; positivity
theorem norm_pos {u v : V} (h : det u v ≠ 0) : 0 < norm u := by
  by_contra hn
  have hx : u.1 = 0 := by unfold norm at hn; nlinarith
  have hy : u.2 = 0 := by unfold norm at hn; nlinarith
  exact h (by simp [det, hx, hy])
theorem swap_det (u v : V) : det v u = -det u v := by unfold det; ring
theorem swap_dot (u v : V) : dot v u = dot u v := by unfold dot; ring
theorem orient_norm (u v : V) : norm (oriented u v) = norm v := by
  unfold oriented; split <;> simp [norm, neg]
theorem orient_dot (u v : V) : dot u (oriented u v) = |dot u v| := by
  unfold oriented; split
  · rw [abs_of_neg (by assumption)]; unfold dot neg; dsimp; ring
  · rw [abs_of_nonneg (by omega)]
theorem orient_det (u v : V) : |det u (oriented u v)| = |det u v| := by
  unfold oriented; split
  · have h : det u (neg v) = -det u v := by unfold det neg; dsimp; ring
    rw [h, abs_neg]
  · rfl
theorem red_det (u v : V) (q : Int) : det u (red u v q) = det u v := by unfold det red; dsimp; ring
theorem red_dot (u v : V) (q : Int) : dot u (red u v q) = dot u v - q * norm u := by unfold dot red norm; dsimp; ring
theorem red_norm (u v : V) (q : Int) :
    norm (red u v q) = norm v + q * (q * norm u - 2 * dot u v) := by
  unfold norm red dot; dsimp; ring

theorem quotient_spec {u v : V} (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    0 ≤ quotient u v ∧
    2 * quotient u v * norm u ≤ 2 * dot u v + norm u ∧
    2 * dot u v + norm u < 2 * (quotient u v + 1) * norm u := by
  let m := 2 * dot u v + norm u
  let d := 2 * norm u
  have hd' : 0 < d := by dsimp [d]; omega
  have hm : 0 ≤ m := by dsimp [m]; omega
  have he := Int.emod_add_mul_ediv m d
  have h0 := Int.emod_nonneg m (by omega : d ≠ 0)
  have h1 := Int.emod_lt_of_pos m hd'
  have hq : 0 ≤ m / d := Int.ediv_nonneg hm hd'.le
  change 0 ≤ m/d ∧ 2*(m/d)*norm u ≤ m ∧ m < 2*(m/d+1)*norm u
  have e : d * (m / d) = 2*(m/d)*norm u := by dsimp [d]; ring
  rw [e] at he
  dsimp [d] at h1
  constructor
  · exact hq
  constructor
  · omega
  · nlinarith only [he, h1]

theorem reduced_dot {u v : V} (hn : 0 < norm u) :
    2 * |dot u (reduced u v)| ≤ norm u := by
  obtain ⟨_, h1, h2⟩ := quotient_spec (u:=u) (v:=oriented u v) hn (by rw [orient_dot]; positivity)
  unfold reduced
  rw [red_dot]
  rcases le_or_gt 0 (dot u (oriented u v) - quotient u (oriented u v) * norm u) with hs|hs
  · rw [abs_of_nonneg hs]; nlinarith only [h1,h2]
  · rw [abs_of_neg hs]; nlinarith only [h1,h2]

theorem reduced_norm {u v : V} (hn : 0 < norm u) : norm (reduced u v) ≤ norm v := by
  let o := oriented u v
  let q := quotient u o
  have hd : 0 ≤ dot u o := by dsimp [o]; rw [orient_dot]; positivity
  obtain ⟨hq, h1, _⟩ := quotient_spec hn hd
  change 0 ≤ q at hq
  change 2*q*norm u ≤ 2*dot u o + norm u at h1
  have h : q*(q * norm u - 2*dot u o) ≤ 0 := by
    by_cases hz : q = 0
    · simp [hz]
    · have hq1 : 0 ≤ q-1 := by omega
      have hh := mul_nonneg hq1 hn.le
      apply mul_nonpos_of_nonneg_of_nonpos hq
      nlinarith only [h1, hh]
  change norm (red u o q) ≤ norm v
  rw [red_norm, show norm o = norm v from orient_norm u v]
  omega

theorem reduced_det (u v : V) : |det u (reduced u v)| = |det u v| := by
  unfold reduced; rw [red_det, orient_det]

theorem dot_bound (u v : V) : 2 * |dot u v| ≤ norm u + norm v := by
  unfold norm dot
  rcases le_or_gt 0 (u.1 * v.1 + u.2 * v.2) with h|h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (u.1-v.1), sq_nonneg (u.2-v.2)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (u.1+v.1), sq_nonneg (u.2+v.2)]

theorem next_shrink {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2 * |dot u v| ≤ norm v) (hshort : norm (reduced u v) < norm u) :
    3 * norm u ≤ norm v := by
  let o := oriented u v
  let q := quotient u o
  have hd : 0 ≤ dot u o := by dsimp [o]; rw [orient_dot]; positivity
  obtain ⟨hq, h1, _⟩ := quotient_spec hn hd
  have hn' : norm o = norm v := orient_norm u v
  have hd' : dot u o = |dot u v| := orient_dot u v
  change norm (red u o q) < norm u at hshort
  change 0 ≤ q at hq
  change 2*q*norm u ≤ 2*dot u o+norm u at h1
  rw [red_norm, hn'] at hshort
  have hq2 : 2 ≤ q := by
    by_contra h
    have hcases : q=0 ∨ q=1 := by omega
    rcases hcases with hzero|hone
    · simp [hzero] at hshort
      omega
    · rw [hone] at hshort
      nlinarith only [hshort, prev, hd']
  have hh := mul_nonneg (show 0 ≤ q-2 by omega) hn.le
  nlinarith only [h1, prev, hd', hh]

theorem quotient_at_least_two {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2 * |dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u) :
    2 ≤ quotient u (oriented u v) := by
  let o := oriented u v
  let q := quotient u o
  have hd : 0 ≤ dot u o := by dsimp [o]; rw [orient_dot]; positivity
  obtain ⟨hq, _, _⟩ := quotient_spec hn hd
  have hn' : norm o = norm v := orient_norm u v
  have hd' : dot u o = |dot u v| := orient_dot u v
  change norm (red u o q) < norm u at hshort
  change 0 ≤ q at hq
  rw [red_norm, hn'] at hshort
  change 2 ≤ q
  by_contra h
  have hcases : q=0 ∨ q=1 := by omega
  rcases hcases with hzero|hone
  · simp [hzero] at hshort
    omega
  · rw [hone] at hshort
    nlinarith only [hshort, prev, hd']

/-- Two consecutive continuing passes imply a stronger inequality between
three successive squared norms. -/
theorem next_shrink_strong {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2*|dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u)
    (hw : 0 < norm (reduced u v))
    (hnext : norm (reduced (reduced u v) u) < norm (reduced u v)) :
    4 * norm u + 7 * norm (reduced u v) ≤ norm v := by
  let w := reduced u v
  let o := oriented u v
  let q := quotient u o
  have hq : 2 ≤ q := quotient_at_least_two hn order prev hshort
  have hW : 3 * norm w ≤ norm u :=
    next_shrink hw hshort.le (by rw [swap_dot]; exact reduced_dot hn) hnext
  have hq' := quotient_at_least_two hw hshort.le
    (by rw [swap_dot]; exact reduced_dot hn) hnext
  change 2 ≤ quotient w (oriented w u) at hq'
  change 0 < norm w at hw
  have hp' : 0 ≤ dot w (oriented w u) := by rw [orient_dot]; positivity
  obtain ⟨_, hb, _⟩ := quotient_spec hw hp'
  change 2 * quotient w (oriented w u) * norm w ≤ 2 * dot w (oriented w u) + norm w at hb
  rw [orient_dot,swap_dot] at hb
  have hmul := mul_nonneg (show 0 ≤ quotient w (oriented w u)-2 by omega) hw.le
  have hr : 3*norm w ≤ 2*|dot u w| := by nlinarith only [hb,hmul]
  have dp : dot u o = |dot u v| := orient_dot u v
  have nv : norm o = norm v := orient_norm u v
  have nw : norm w = norm v + q*(q*norm u-2*dot u o) := by
    change norm (red u o q) = _
    rw [red_norm,nv]
  have dw : dot u w = dot u o - q*norm u := by
    change dot u (red u o q) = _
    rw [red_dot]
  by_cases q2 : q=2
  · rw [q2] at nw dw
    by_cases ds : 0 ≤ dot u w
    · rw [abs_of_nonneg ds] at hr
      nlinarith only [nw,dw,hr]
    · rw [abs_of_neg (by omega : dot u w < 0)] at hr
      exfalso
      nlinarith only [nw,dw,prev,dp,hr,hw]
  · have q3 : 3 ≤ q := by omega
    obtain ⟨_, h1, _⟩ := quotient_spec hn (show 0 ≤ dot u o by rw [dp]; positivity)
    change 2*q*norm u ≤ 2*dot u o+norm u at h1
    have e1 := mul_nonneg (show 0 ≤ q by omega)
      (show 0 ≤ 2*dot u o+norm u-2*q*norm u by omega)
    have e2 := mul_nonneg (show 0 ≤ q-3 by omega)
      (show 0 ≤ q+2 by omega)
    have e3 := mul_nonneg e2 hn.le
    nlinarith only [nw,e1,e3,hW]


def potential (u v : V) : Int := 6*norm v+norm u+5*|dot u v|

theorem potential_min {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2*|dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u)
    (hw : 0 < norm (reduced u v)) : 53 ≤ potential u v := by
  have shr := next_shrink hn order prev hshort
  have hq := quotient_at_least_two hn order prev hshort
  obtain ⟨_, h1, _⟩ := quotient_spec hn (show 0 ≤ dot u (oriented u v) by rw [orient_dot]; positivity)
  rw [orient_dot] at h1
  have hmul := mul_nonneg (show 0 ≤ quotient u (oriented u v)-2 by omega) hn.le
  have hdot : 3*norm u ≤ 2*|dot u v| := by nlinarith only [h1,hmul]
  unfold potential
  omega

/-- A potential including the cached Gram inner product contracts by 29/5
whenever two consecutive passes continue. -/
theorem potential_shrink {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2*|dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u)
    (hw : 0 < norm (reduced u v))
    (hnext : norm (reduced (reduced u v) u) < norm (reduced u v)) :
    29*potential (reduced u v) u ≤ 5*potential u v := by
  let w := reduced u v
  let o := oriented u v
  let q := quotient u o
  have hq : 2 ≤ q := quotient_at_least_two hn order prev hshort
  have hq' := quotient_at_least_two hw hshort.le
    (by rw [swap_dot]; exact reduced_dot hn) hnext
  change 2 ≤ quotient w (oriented w u) at hq'
  change 0 < norm w at hw
  obtain ⟨_, hb, _⟩ := quotient_spec hw (show 0 ≤ dot w (oriented w u) by rw [orient_dot]; positivity)
  change 2 * quotient w (oriented w u) * norm w ≤ 2 * dot w (oriented w u) + norm w at hb
  rw [orient_dot,swap_dot] at hb
  have hmul := mul_nonneg (show 0 ≤ quotient w (oriented w u)-2 by omega) hw.le
  have hr : 3*norm w ≤ 2*|dot u w| := by nlinarith only [hb,hmul]
  have dp : dot u o = |dot u v| := orient_dot u v
  have nv : norm o = norm v := orient_norm u v
  have nw : norm w = norm v + q*(q*norm u-2*dot u o) := by
    change norm (red u o q) = _
    rw [red_norm,nv]
  have dw : dot u w = dot u o - q*norm u := by
    change dot u (red u o q) = _
    rw [red_dot]
  have ev : norm v = norm w + q*q*norm u+2*q*dot u w := by rw [dw,nw]; ring
  have ep : |dot u v| = q*norm u+dot u w := by rw [dw,←dp]; ring
  change 29*potential w u ≤ 5*potential u v
  unfold potential
  rw [swap_dot u w,ev,ep]
  by_cases ds : 0 ≤ dot u w
  · rw [abs_of_nonneg ds]
    have ha := mul_nonneg (mul_nonneg (show 0 ≤ q-2 by omega)
      (show 0 ≤ 30*q+85 by omega)) hn.le
    have hc := mul_nonneg (show 0 ≤ 60*(q-2) by omega) ds
    nlinarith only [ha,hc,hn,hw]
  · have dn : dot u w < 0 := by omega
    rw [abs_of_neg dn] at hr ⊢
    have q3 : 3 ≤ q := by
      by_contra h
      have q2 : q=2 := by omega
      rw [q2] at nw dw
      nlinarith only [nw,dw,prev,dp,hr,hw]
    have hd := reduced_dot (v:=v) hn
    change 2*|dot u w| ≤ norm u at hd
    rw [abs_of_neg dn] at hd
    have ha := mul_nonneg (mul_nonneg (show 0 ≤ q-3 by omega)
      (show 0 ≤ 30*q+85 by omega)) hn.le
    have hc := mul_nonneg (show 0 ≤ 30*q+85 by omega)
      (show 0 ≤ norm u+2*dot u w by omega)
    nlinarith only [ha,hc,hn,hw]


theorem hermite_sq {u v : V} (hn : norm u ≤ norm v) (hd : 2 * |dot u v| ≤ norm u) :
    3 * norm u ^ 2 ≤ 4 * det u v ^ 2 := by
  have e : norm u * norm v = dot u v ^ 2 + det u v ^ 2 := by unfold norm dot det; ring
  have nn := norm_nonneg u
  have h1 := mul_nonneg nn (show 0 ≤ norm v - norm u by omega)
  have h2 := mul_nonneg (show 0 ≤ norm u - 2 * |dot u v| by omega)
    (show 0 ≤ norm u + 2 * |dot u v| by positivity)
  nlinarith only [e, h1, h2, sq_abs (dot u v)]


open Riscv RiscvCandidate RiscvZkvm.Rv64

def image : Image := ⟨[
  0x00100293,  --  0: ('addi', (5, 0, 1))
  0x00853a03,  --  1: ('ld', (20, 10, 8))  -- dimension-1 value, and v1 when k = 2
  0x06560c63,  --  2: ('beq', (12, 5, 120))
  0x01853a83,  --  3: ('ld', (21, 10, 24))
  0x01053903,  --  4: ('ld', (18, 10, 16))
  0x02053983,  --  5: ('ld', (19, 10, 32))
  0x02329f13,  --  6: ('slli', (30, 5, 35))  -- sentinel 2^35 = cap, above every reachable norm
  0x03290b33,  --  7: ('mul', (22, 18, 18))  -- LOOP: |u|^2 — which is the previous pass |w|^2
  0x03398bb3,  --  8: ('mul', (23, 19, 19))
  0x017b0b33,  --  9: ('add', (22, 22, 23))
  0x05eb5a63,  -- 10: ('bge', (22, 30, 84))  -- stop unless the previous pass shortened u
  0x000b0f13,  -- 11: ('addi', (30, 22, 0))  -- carry it to the next test
  0x03490c33,  -- 12: ('mul', (24, 18, 20))
  0x03598cb3,  -- 13: ('mul', (25, 19, 21))
  0x019c0c33,  -- 14: ('add', (24, 24, 25))  -- p = <u,v>
  0x000c5863,  -- 15: ('bge', (24, 0, 16))
  0x41800c33,  -- 16: ('sub', (24, 0, 24))
  0x41400a33,  -- 17: ('sub', (20, 0, 20))
  0x41500ab3,  -- 18: ('sub', (21, 0, 21))
  0x001b5c93,  -- 19: ('srli', (25, 22, 1))
  0x019c0c33,  -- 20: ('add', (24, 24, 25))
  0x036c5c33,  -- 21: ('divu', (24, 24, 22))  -- q
  0x032c0d33,  -- 22: ('mul', (26, 24, 18))
  0x41aa0d33,  -- 23: ('sub', (26, 20, 26))  -- w1
  0x033c0db3,  -- 24: ('mul', (27, 24, 19))
  0x41ba8db3,  -- 25: ('sub', (27, 21, 27))  -- w2
  0x00090a13,  -- 26: ('addi', (20, 18, 0))  -- v <- u : the answer if this pass was the last
  0x00098a93,  -- 27: ('addi', (21, 19, 0))
  0x000d0913,  -- 28: ('addi', (18, 26, 0))
  0x000d8993,  -- 29: ('addi', (19, 27, 0))
  0xfa5ff06f,  -- 30: ('jal', (0, -92))  -- back to LOOP
  0x0155b423,  -- 31: ('sd', (11, 21, 8))  -- the answer is v
  0x0145b023,  -- 32: ('sd', (11, 20, 0))  -- dimension-1 entry point
  0x00000513,  -- 33: ('addi', (10, 0, 0))
  0x00000073,  -- 34: ('ecall', ())
], []⟩



private abbrev word := BitVec.ofInt 64
private def pcWord (i : Nat) : Word := BitVec.ofNat 64 (4096 + 4*i)
private def cap : Int := 34359738368
private def Fit (x : Int) : Prop := -(2^63 : Int) ≤ x ∧ x < 2^63

private theorem wfit {x : Int} (h : Fit x) : (word x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

@[local simp] private theorem wadd (a b : Int) : word a + word b = word (a+b) :=
  (BitVec.ofInt_add a b).symm
@[local simp] private theorem wmul (a b : Int) : word a * word b = word (a*b) :=
  (BitVec.ofInt_mul a b).symm
@[local simp] private theorem wneg (a : Int) : -word a = word (-a) :=
  BitVec.ofInt_neg.symm
@[local simp] private theorem wsub (a b : Int) : word a - word b = word (a-b) := by
  rw [BitVec.sub_eq_add_neg, wneg, wadd, sub_eq_add_neg]

private theorem wcmp {a b : Int} (ha : Fit a) (hb : Fit b) :
    BitVec.slt (word a) (word b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, wfit ha, wfit hb]

private theorem wnat {a : Int} (h : 0 ≤ a) (h' : a < 2^64) :
    (word a).toNat = a.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h (by exact_mod_cast h')]

private theorem wdiv {a b : Int} (ha : 0 ≤ a) (hb : 0 < b)
    (ha' : a < 2^64) (hb' : b < 2^64) : rv64_divu (word a) (word b) = word (a/b) := by
  have hne : word b ≠ 0 := by
    intro he
    have := congrArg BitVec.toNat he
    rw [wnat hb.le hb'] at this
    change b.toNat = 0 at this
    omega
  simp only [rv64_divu, beq_iff_eq]
  rw [if_neg (show word b ≠ 0#64 from hne)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, wnat ha ha', wnat hb.le hb',
    wnat (Int.ediv_nonneg ha hb.le) (lt_of_le_of_lt (Int.ediv_le_self b ha) ha')]
  apply Int.ofNat.inj
  change ((a.toNat / b.toNat : Nat) : Int) = ((a / b).toNat : Int)
  rw [Int.natCast_ediv, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb.le,
    Int.toNat_of_nonneg (Int.ediv_nonneg ha hb.le)]

private theorem norm_fit {u : V} (hu : norm u ≤ cap) : Fit (norm u) := by
  have := norm_nonneg u
  unfold Fit cap at *; omega
private theorem dot_fit {u v : V} (hu : norm u ≤ cap) (hv : norm v ≤ cap) : Fit (dot u v) := by
  have := dot_bound u v
  have h0 := le_abs_self (dot u v)
  have h1 := neg_le_abs (dot u v)
  unfold Fit cap at *; omega

/-- Dividing after adding floor(N/2) gives the same nearest integer as
doubling numerator and denominator; N is a positive integral squared norm. -/
private theorem quotient_half {u v : V} (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    (dot u v + norm u/2) / norm u = quotient u v := by
  let q := quotient u v
  obtain ⟨_,h1,h2⟩ := quotient_spec hn hd
  change 2*q*norm u ≤ 2*dot u v+norm u at h1
  change 2*dot u v+norm u < 2*(q+1)*norm u at h2
  rw [show 2*q*norm u = 2*(q*norm u) by ring] at h1
  rw [show 2*(q+1)*norm u = 2*(q*norm u)+2*norm u by ring] at h2
  have hlo : q*norm u ≤ dot u v+norm u/2 := by omega
  have hhi : dot u v+norm u/2 < q*norm u+norm u := by omega
  apply ((Int.ediv_emod_unique (r:=dot u v+norm u/2-q*norm u) hn).2 ?_).1
  exact ⟨by ring,by omega,by omega⟩

private theorem wshiftHalf {x : Int} (hx : 0 ≤ x) (hb : x < 2^64) :
    word x >>> (1:Nat) = word (x/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,wnat hx hb,
    wnat (by omega : 0 ≤ x/2) (by omega : x/2 < 2^64)]
  apply Int.ofNat.inj
  change ((x.toNat / 2 : Nat) : Int) = ((x / 2).toNat : Int)
  rw [Int.natCast_ediv,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg (by omega : 0 ≤ x/2)]
  rfl

private theorem halfDivWord {u v : V} (hu : norm u ≤ cap) (hv : norm v ≤ cap)
    (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    rv64_divu (word (dot u v + norm u/2)) (word (norm u)) = word (quotient u v) := by
  have db := dot_bound u v
  rw [abs_of_nonneg hd] at db
  rw [wdiv (by omega) hn (by unfold cap at *; omega) (by unfold cap at *; omega),
    quotient_half hn hd]


attribute [local simp] MachineState.getReg_setReg_eq MachineState.getReg_setReg_ne
@[local simp] private theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by cases r <;> rfl
@[local simp] private theorem zeroReg (s : State) : s.getReg .x0 = 0 := rfl
@[local simp] private theorem pc_setPC (s : State) (pc : Word) : (s.setPC pc).pc = pc := rfl

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles`,
then leaves all remaining fuel to its continuation. -/
def GuardedRuns (regions : MemoryRegions) (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) : GuardedRuns regions image state state 0 0 := by
  intro fuel
  simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions image start middle steps₁ cycles₁)
    (second : GuardedRuns regions image middle finish steps₂ cycles₂) :
    GuardedRuns regions image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

/-- One checked ordinary instruction with its precise modeled price. -/
theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions image state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

/-- HALT success requires the exact syscall and exit status from the contract. -/
theorem execute_guarded_halt_success (regions : MemoryRegions) (image : Image) (state : State) (fuel : Nat)
    (fetched : fetch image state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute image (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem GuardedRuns.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions image finish extra fetched halt status]
  rfl



/-- A checked ordinary trace with both instruction count and charged cycle
count at most budget. No faults or out-of-region access are permitted. -/
private def BRun (regions : MemoryRegions) (img : Image) (s t : State) (budget : Nat) : Prop :=
  ∃ steps cycles : Nat, steps ≤ cycles ∧ cycles ≤ budget ∧ GuardedRuns regions img s t steps cycles

private theorem BRun.thenDo {regions : MemoryRegions} {img : Image} {s t u : State}
    {a b : Nat} (h : BRun regions img s t a) (h' : BRun regions img t u b) :
    BRun regions img s u (a+b) := by
  obtain ⟨i,c,hi,hc,h⟩ := h
  obtain ⟨j,d,hj,hd,h'⟩ := h'
  exact ⟨i+j,c+d,by omega,by omega,h.thenDo h'⟩

private theorem BRun.mono {regions : MemoryRegions} {img : Image} {s t : State}
    {a b : Nat} (h : BRun regions img s t a) (hab : a ≤ b) : BRun regions img s t b := by
  obtain ⟨i,c,hi,hc,h⟩ := h
  exact ⟨i,c,hi,by omega,h⟩

private theorem oneStep {regions : MemoryRegions} {s : State} (i : Nat) (op : Instr)
    (pc : s.pc = pcWord i) (dec : (image.code[i]?).bind decodeInstruction = some (.base op))
    (allowed : instructionMemoryAllowed (some regions) image s (.base op) = true)
    (valid : ordinaryStep s (.base op) = some (execInstrBr s op)) :
    BRun regions image s (execInstrBr s op) (instructionCycles (.base op)) := by
  have bound : i < 2^40 := by
    have h : i < image.code.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at dec
      contradiction
    change i < 35 at h
    omega
  refine ⟨1, instructionCycles (.base op), ?_, le_rfl, ?_⟩
  · cases op <;> simp [instructionCycles]
  · exact GuardedRuns.ordinary (fetch_of_code image s i (.base op) bound pc dec) allowed valid



/-! The loop tests before it reduces.  The squared norm computed at the head of
a pass is the squared norm of the vector the previous pass produced, so no
separate `|w|^2` is ever formed: the head value is compared against the one the
previous head left in x30.  The pair starts as `(b, a)` so that the
dimension-1 value is loaded into the register the output block stores. -/

private structure AtHead (s : State) (u v : V) (M : Int) : Prop where
  pc : s.pc = pcWord 7
  ux : s.getReg .x18 = word u.1
  uy : s.getReg .x19 = word u.2
  vx : s.getReg .x20 = word v.1
  vy : s.getReg .x21 = word v.2
  bnd : s.getReg .x30 = word M
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private structure AtMid (s : State) (i : Nat) (u v : V) : Prop where
  pc : s.pc = pcWord i
  ux : s.getReg .x18 = word u.1
  uy : s.getReg .x19 = word u.2
  vx : s.getReg .x20 = word v.1
  vy : s.getReg .x21 = word v.2
  un : s.getReg .x22 = word (norm u)
  bnd : s.getReg .x30 = word (norm u)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private structure AtOutput (s : State) (u : V) : Prop where
  pc : s.pc = pcWord 31
  ux : s.getReg .x20 = word u.1
  uy : s.getReg .x21 = word u.2
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private theorem cap_fit : Fit cap := by unfold Fit cap; decide

/-- Head of a pass: form `|u|^2`, compare it with the previous pass's value and
either stop with `v` or record it and carry on. -/
private theorem testBlock {regions : MemoryRegions} {s : State} {u v : V} {M : Int}
    (h : AtHead s u v M) (hu : norm u ≤ cap) (hM : 0 ≤ M) (hMc : M ≤ cap) :
    ∃ t, if M ≤ norm u
      then BRun regions image s t 6 ∧ AtOutput t v
      else BRun regions image s t 7 ∧ AtMid t 12 u v := by
  let s1 := execInstrBr s (.MUL .x22 .x18 .x18)
  have run1 : BRun regions image s s1 2 := oneStep 7 (.MUL .x22 .x18 .x18) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 8 := by simp [s1,execInstrBr,h.pc,pcWord]
  let s2 := execInstrBr s1 (.MUL .x23 .x19 .x19)
  have run2 : BRun regions image s1 s2 2 := oneStep 8 (.MUL .x23 .x19 .x19) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 9 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.ADD .x22 .x22 .x23)
  have run3 : BRun regions image s2 s3 1 := oneStep 9 (.ADD .x22 .x22 .x23) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 10 := by simp [s3,execInstrBr,pc2,pcWord]

  have nreg : s3.getReg .x22 = word (norm u) := by
    simp [s3,s2,s1,execInstrBr,h.ux,h.uy,norm,pow_two]
  have breg : s3.getReg .x30 = word M := by
    simp [s3,s2,s1,execInstrBr,h.bnd]
  have fitM : Fit M := by
    unfold Fit
    unfold cap at hMc
    omega
  have cmp : BitVec.slt (s3.getReg .x22) (s3.getReg .x30) = decide (norm u < M) := by
    rw [nreg,breg,wcmp (norm_fit hu) fitM]
  let s4 := execInstrBr s3 (.BGE .x22 .x30 84)
  have run4 : BRun regions image s3 s4 1 := oneStep 10 (.BGE .x22 .x30 84) pc3 rfl rfl rfl
  change ∃ t, if M ≤ norm u then _ else _
  by_cases short : M ≤ norm u
  · have nlt : ¬ (norm u < M) := by omega
    have s4eq : s4 = s3.setPC (s3.pc+signExtend13 84) := by
      simp only [s4,execInstrBr,cmp,nlt,decide_false,not_false_eq_true,ite_true] <;> simp
    have pc4 : s4.pc = pcWord 31 := by simp [s4eq,pc3,pcWord,signExtend13]
    refine ⟨s4,?_⟩
    rw [if_pos short]
    refine ⟨run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4,⟨pc4,?_,?_,?_,?_⟩⟩
    all_goals simp [s4eq,s3,s2,s1,execInstrBr,h.vx,h.vy,h.dst,h.flag]
  · have nlt : norm u < M := by omega
    have s4eq : s4 = s3.setPC (s3.pc+4) := by
      simp only [s4,execInstrBr,cmp,nlt,decide_true,not_true_eq_false,ite_false] <;> simp
    have pc4 : s4.pc = pcWord 11 := by simp [s4eq,pc3,pcWord]
    let s5 := execInstrBr s4 (.ADDI .x30 .x22 0)
    have run5 : BRun regions image s4 s5 1 := oneStep 11 (.ADDI .x30 .x22 0) pc4 rfl rfl rfl
    have pc5 : s5.pc = pcWord 12 := by simp [s5,execInstrBr,pc4,pcWord]
    refine ⟨s5,?_⟩
    rw [if_neg short]
    refine ⟨run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,⟨pc5,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp [s5,s4eq,nreg,s3,s2,s1,execInstrBr,h.ux,h.uy,h.vx,h.vy,h.dst,h.flag,signExtend12,norm,pow_two]

/-- Gram product and orientation, exactly as in the rolled reference. -/
private theorem orientBlock {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtMid s 12 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) :
    ∃ t, BRun regions image s t 9 ∧ AtMid t 19 u (oriented u v) ∧
      t.getReg .x24 = word (dot u (oriented u v)) := by
  let s1 := execInstrBr s (.MUL .x24 .x18 .x20)
  have run1 : BRun regions image s s1 2 := oneStep 12 (.MUL .x24 .x18 .x20) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 13 := by simp [s1,execInstrBr,h.pc,pcWord]
  let s2 := execInstrBr s1 (.MUL .x25 .x19 .x21)
  have run2 : BRun regions image s1 s2 2 := oneStep 13 (.MUL .x25 .x19 .x21) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 14 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.ADD .x24 .x24 .x25)
  have run3 : BRun regions image s2 s3 1 := oneStep 14 (.ADD .x24 .x24 .x25) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 15 := by simp [s3,execInstrBr,pc2,pcWord]

  have dp : s3.getReg .x24 = word (dot u v) := by
    simp [s3,s2,s1,execInstrBr,h.ux,h.uy,h.vx,h.vy,dot]
  let s4 := execInstrBr s3 (.BGE .x24 .x0 16)
  have run4 : BRun regions image s3 s4 1 := oneStep 15 (.BGE .x24 .x0 16) pc3 rfl rfl rfl
  have cmp : BitVec.slt (s3.getReg .x24) 0 = decide (dot u v < 0) := by
    rw [dp, ← show word 0 = 0 from rfl, wcmp (dot_fit hu hv) (by unfold Fit; decide : Fit 0)]
  by_cases negative : dot u v < 0
  · have s4eq : s4 = s3.setPC (s3.pc+4) := by
      simp only [s4,execInstrBr,zeroReg,cmp,negative,decide_true,not_true_eq_false,ite_false]
    have pc4 : s4.pc = pcWord 16 := by simp [s4eq,pc3,pcWord]
    let s5 := execInstrBr s4 (.SUB .x24 .x0 .x24)
    have run5 : BRun regions image s4 s5 1 := oneStep 16 (.SUB .x24 .x0 .x24) pc4 rfl rfl rfl
    have pc5 : s5.pc = pcWord 17 := by simp [s5,execInstrBr,pc4,pcWord]
    let s6 := execInstrBr s5 (.SUB .x20 .x0 .x20)
    have run6 : BRun regions image s5 s6 1 := oneStep 17 (.SUB .x20 .x0 .x20) pc5 rfl rfl rfl
    have pc6 : s6.pc = pcWord 18 := by simp [s6,execInstrBr,pc5,pcWord]
    let s7 := execInstrBr s6 (.SUB .x21 .x0 .x21)
    have run7 : BRun regions image s6 s7 1 := oneStep 18 (.SUB .x21 .x0 .x21) pc6 rfl rfl rfl
    have pc7 : s7.pc = pcWord 19 := by simp [s7,execInstrBr,pc6,pcWord]

    have e : oriented u v = neg v := if_pos negative
    refine ⟨s7,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7,⟨pc7,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp [s7,s6,s5,s4eq,s3,s2,s1,execInstrBr,e,neg,norm,dot,pow_two,h.ux,h.uy,h.vx,h.vy,h.un,h.bnd,h.dst,h.flag] <;> try (congr 1 <;> ring)
  · have s4eq : s4 = s3.setPC (s3.pc + signExtend13 16) := by
      simp only [s4,execInstrBr,zeroReg,cmp,negative,decide_false,not_false_eq_true,ite_true] <;> simp
    have pc4 : s4.pc = pcWord 19 := by simp [s4eq,pc3,pcWord,signExtend13]
    have e : oriented u v = v := if_neg negative
    refine ⟨s4,(run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4).mono (by decide),⟨pc4,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp [s4eq,dp,s3,s2,s1,execInstrBr,e,h.ux,h.uy,h.vx,h.vy,h.un,h.bnd,h.dst,h.flag,dot]

/- Reduction and rotation.  No branch and no `|w|^2`: the next head computes
that norm itself. -/
set_option maxHeartbeats 1500000 in
private theorem reduceBlock {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtMid s 19 u v) (dp : s.getReg .x24 = word (dot u v))
    (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    ∃ t, BRun regions image s t 17 ∧ AtHead t (red u v (quotient u v)) u (norm u) := by
  let w := red u v (quotient u v)
  have sh : word (norm u) >>> (1:Nat) = word (norm u/2) :=
    wshiftHalf hn.le (by unfold cap at hu; omega)
  have div_eq := halfDivWord hu hv hn hd
  let s1 := execInstrBr s (.SRLI .x25 .x22 1)
  have run1 : BRun regions image s s1 1 := oneStep 19 (.SRLI .x25 .x22 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 20 := by simp [s1,execInstrBr,h.pc,pcWord]
  let s2 := execInstrBr s1 (.ADD .x24 .x24 .x25)
  have run2 : BRun regions image s1 s2 1 := oneStep 20 (.ADD .x24 .x24 .x25) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 21 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.DIVU .x24 .x24 .x22)
  have run3 : BRun regions image s2 s3 4 := oneStep 21 (.DIVU .x24 .x24 .x22) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 22 := by simp [s3,execInstrBr,pc2,pcWord]
  let s4 := execInstrBr s3 (.MUL .x26 .x24 .x18)
  have run4 : BRun regions image s3 s4 2 := oneStep 22 (.MUL .x26 .x24 .x18) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 23 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.SUB .x26 .x20 .x26)
  have run5 : BRun regions image s4 s5 1 := oneStep 23 (.SUB .x26 .x20 .x26) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 24 := by simp [s5,execInstrBr,pc4,pcWord]
  let s6 := execInstrBr s5 (.MUL .x27 .x24 .x19)
  have run6 : BRun regions image s5 s6 2 := oneStep 24 (.MUL .x27 .x24 .x19) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 25 := by simp [s6,execInstrBr,pc5,pcWord]
  let s7 := execInstrBr s6 (.SUB .x27 .x21 .x27)
  have run7 : BRun regions image s6 s7 1 := oneStep 25 (.SUB .x27 .x21 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 26 := by simp [s7,execInstrBr,pc6,pcWord]

  have qreg : s3.getReg .x24 = word (quotient u v) := by
    simp [s3,s2,s1,execInstrBr,h.un,dp,sh,div_eq]
  have xreg : s7.getReg .x26 = word w.1 := by
    simp [s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.ux,h.vx,h.un,dp,sh,div_eq,w,red]
  have yreg : s7.getReg .x27 = word w.2 := by
    simp [s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.uy,h.vy,h.un,dp,sh,div_eq,w,red]

  let s8 := execInstrBr s7 (.ADDI .x20 .x18 0)
  have run8 : BRun regions image s7 s8 1 := oneStep 26 (.ADDI .x20 .x18 0) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 27 := by simp [s8,execInstrBr,pc7,pcWord]
  let s9 := execInstrBr s8 (.ADDI .x21 .x19 0)
  have run9 : BRun regions image s8 s9 1 := oneStep 27 (.ADDI .x21 .x19 0) pc8 rfl rfl rfl
  have pc9 : s9.pc = pcWord 28 := by simp [s9,execInstrBr,pc8,pcWord]
  let s10 := execInstrBr s9 (.ADDI .x18 .x26 0)
  have run10 : BRun regions image s9 s10 1 := oneStep 28 (.ADDI .x18 .x26 0) pc9 rfl rfl rfl
  have pc10 : s10.pc = pcWord 29 := by simp [s10,execInstrBr,pc9,pcWord]
  let s11 := execInstrBr s10 (.ADDI .x19 .x27 0)
  have run11 : BRun regions image s10 s11 1 := oneStep 29 (.ADDI .x19 .x27 0) pc10 rfl rfl rfl
  have pc11 : s11.pc = pcWord 30 := by simp [s11,execInstrBr,pc10,pcWord]
  let s12 := execInstrBr s11 (.JAL .x0 (-92))
  have run12 : BRun regions image s11 s12 1 := oneStep 30 (.JAL .x0 (-92)) pc11 rfl rfl rfl
  have pc12 : s12.pc = pcWord 7 := by simp [s12,execInstrBr,pc11,pcWord,signExtend21]

  refine ⟨s12,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12,⟨pc12,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp [s12,s11,s10,s9,s8,xreg,yreg,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.ux,h.uy,h.vx,h.vy,h.un,h.bnd,h.dst,h.flag,signExtend12,w,red,dp,sh,div_eq]

/-- One pass: test, then reduce.  Stopping costs 6 cycles, continuing 33. -/
private theorem iteration {regions : MemoryRegions} {s : State} {u v : V} {M : Int}
    (h : AtHead s u v M) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u)
    (hM : 0 ≤ M) (hMc : M ≤ cap) :
    ∃ t, if M ≤ norm u
      then BRun regions image s t 6 ∧ AtOutput t v
      else BRun regions image s t 33 ∧ AtHead t (reduced u v) u (norm u) := by
  obtain ⟨s1,r1⟩ := testBlock h hu hM hMc
  by_cases short : M ≤ norm u
  · rw [if_pos short] at r1
    exact ⟨s1,by rw [if_pos short]; exact r1⟩
  · rw [if_neg short] at r1
    obtain ⟨run1,h1⟩ := r1
    obtain ⟨s2,r2,h2,dp⟩ := orientBlock h1 hu hv
    obtain ⟨t,r3,h3⟩ := reduceBlock h2 dp hu (by rw [orient_norm]; exact hv) hn
      (by rw [orient_dot]; positivity)
    exact ⟨t,by rw [if_neg short]; exact ⟨run1.thenDo r2 |>.thenDo r3,h3⟩⟩


private def combo (a b u : V) : Prop :=
  ∃ m n : Int, u.1 = a.1*m+b.1*n ∧ u.2 = a.2*m+b.2*n

private theorem combo_first (a b : V) : combo a b a := ⟨1,0,by simp,by simp⟩
private theorem combo_second (a b : V) : combo a b b := ⟨0,1,by simp,by simp⟩

private theorem combo_neg {a b u : V} (h : combo a b u) : combo a b (neg u) := by
  obtain ⟨m,n,hx,hy⟩ := h
  refine ⟨-m,-n,?_,?_⟩ <;> simp [neg,hx,hy] <;> ring

private theorem combo_red {a b u v : V} (hu : combo a b u) (hv : combo a b v) (q : Int) :
    combo a b (red u v q) := by
  obtain ⟨m,n,hx,hy⟩ := hu
  obtain ⟨m',n',hx',hy'⟩ := hv
  refine ⟨m'-q*m,n'-q*n,?_,?_⟩ <;> simp [red,hx,hy,hx',hy'] <;> ring

private theorem combo_reduced {a b u v : V} (hu : combo a b u) (hv : combo a b v) :
    combo a b (reduced u v) := by
  apply combo_red hu
  unfold oriented
  split
  · exact combo_neg hv
  · exact hv

/-- The basis operations are reversible over integers, so the complete span
is preserved, not just the membership of the two current columns. -/
private theorem combo_swap (u v z : V) : combo u v z ↔ combo v u z := by
  constructor <;> intro h <;> obtain ⟨m,n,hx,hy⟩ := h <;>
    exact ⟨n,m,by rw [hx]; ring,by rw [hy]; ring⟩

private theorem combo_neg_right (u v z : V) : combo u v z ↔ combo u (neg v) z := by
  constructor <;> intro h <;> obtain ⟨m,n,hx,hy⟩ := h <;>
    exact ⟨m,-n,by rw [hx]; simp [neg],by rw [hy]; simp [neg]⟩

private theorem combo_red_right (u v z : V) (q : Int) :
    combo u v z ↔ combo u (red u v q) z := by
  constructor
  · intro h
    obtain ⟨m,n,hx,hy⟩ := h
    exact ⟨m+q*n,n,by rw [hx]; simp [red]; ring,by rw [hy]; simp [red]; ring⟩
  · intro h
    obtain ⟨m,n,hx,hy⟩ := h
    exact ⟨m-q*n,n,by rw [hx]; simp [red]; ring,by rw [hy]; simp [red]; ring⟩

private theorem combo_reduce_span (u v z : V) : combo u v z ↔ combo u (reduced u v) z := by
  unfold reduced
  apply Iff.trans _ (combo_red_right u (oriented u v) z _)
  unfold oriented
  split
  · exact combo_neg_right u v z
  · rfl

private structure SameLat (a b u v : V) : Prop where
  left : combo a b u
  right : combo a b v
  det_eq : |det u v| = |det a b|
  span_eq : ∀ z, combo a b z ↔ combo u v z

private theorem SameLat.swapped {a b u v : V} (h : SameLat a b u v) : SameLat a b v u :=
  ⟨h.right,h.left,by rw [swap_det,abs_neg,h.det_eq],fun z => (h.span_eq z).trans (combo_swap u v z)⟩

private theorem SameLat.updated {a b u v : V} (h : SameLat a b u v) : SameLat a b u (reduced u v) :=
  ⟨h.left,combo_reduced h.left h.right,by rw [reduced_det,h.det_eq],fun z => (h.span_eq z).trans (combo_reduce_span u v z)⟩

private theorem SameLat.nonzero {a b u v : V} (h : SameLat a b u v) (hdet : det a b ≠ 0) : det u v ≠ 0 := by
  intro hz
  have he := h.det_eq
  rw [hz,abs_zero] at he
  exact hdet (abs_eq_zero.mp he.symm)

private structure Finished (a b u v : V) : Prop where
  lat : SameLat a b u v
  order : norm u ≤ norm v
  sizeReduced : 2 * |dot u v| ≤ norm u
  normBound : norm u ≤ cap


/-- The head test lags the reduction by one pass, so each induction step tests,
reduces, and then looks at the next test.  A stopping pass costs 6 cycles, a
reducing one 33, and at most fifteen passes reduce. -/
private theorem knownLoop {regions : MemoryRegions} (a b : V) (hdet : det a b ≠ 0)
    (k : Nat) (s : State) (u v : V) (M : Int) (h : AtHead s u v M)
    (lat : SameLat a b u v) (prev : 2*|dot u v| ≤ norm v) (hM : norm v = M)
    (hMz : 0 ≤ M) (hMc : M ≤ cap) (capu : norm u ≤ cap) (capv : norm v ≤ cap)
    (exp : (5:Int)^k * potential u v < 53*(29:Int)^k) :
    ∃ t x y, BRun regions image s t (33*k+39) ∧ AtOutput t x ∧ Finished a b x y := by
  induction k generalizing s u v M with
  | zero =>
    have hn := norm_pos (lat.nonzero hdet)
    obtain ⟨t,hnext⟩ := iteration h capu capv hn hMz hMc
    by_cases short : M ≤ norm u
    · rw [if_pos short] at hnext
      exact ⟨t,v,u,hnext.1.mono (by omega),hnext.2,
        ⟨lat.swapped,by omega,by rw [swap_dot]; exact prev,capv⟩⟩
    · rw [if_neg short] at hnext
      obtain ⟨run,h'⟩ := hnext
      have order : norm u ≤ norm v := by omega
      have hd := reduced_dot (v:=v) hn
      have newlat : SameLat a b u (reduced u v) := lat.updated
      have hw := norm_pos (newlat.swapped.nonzero hdet)
      have capw : norm (reduced u v) ≤ cap := (reduced_norm hn).trans capv
      obtain ⟨t2,hnext2⟩ := iteration h' capw capu hw (norm_nonneg u) capu
      by_cases short2 : norm u ≤ norm (reduced u v)
      · rw [if_pos short2] at hnext2
        exact ⟨t2,u,reduced u v,(run.thenDo hnext2.1).mono (by omega),hnext2.2,
          ⟨newlat,short2,hd,capu⟩⟩
      · exfalso
        have shr := potential_min hn order prev (by omega) hw
        norm_num at exp
        omega
  | succ k ih =>
    have hn := norm_pos (lat.nonzero hdet)
    obtain ⟨t,hnext⟩ := iteration h capu capv hn hMz hMc
    by_cases short : M ≤ norm u
    · rw [if_pos short] at hnext
      exact ⟨t,v,u,hnext.1.mono (by omega),hnext.2,
        ⟨lat.swapped,by omega,by rw [swap_dot]; exact prev,capv⟩⟩
    · rw [if_neg short] at hnext
      obtain ⟨run,h'⟩ := hnext
      have order : norm u ≤ norm v := by omega
      have hd := reduced_dot (v:=v) hn
      have newlat : SameLat a b u (reduced u v) := lat.updated
      have hw := norm_pos (newlat.swapped.nonzero hdet)
      have capw : norm (reduced u v) ≤ cap := (reduced_norm hn).trans capv
      have hdw : 2*|dot (reduced u v) u| ≤ norm u := by rw [swap_dot]; exact hd
      by_cases short2 : norm u ≤ norm (reduced u v)
      · obtain ⟨t2,hnext2⟩ := iteration h' capw capu hw (norm_nonneg u) capu
        rw [if_pos short2] at hnext2
        exact ⟨t2,u,reduced u v,(run.thenDo hnext2.1).mono (by omega),hnext2.2,
          ⟨newlat,short2,hd,capu⟩⟩
      · have shorter : norm (reduced u v) < norm u := by omega
        by_cases nextShorter : norm (reduced (reduced u v) u) < norm (reduced u v)
        · have pot := potential_shrink hn order prev shorter hw nextShorter
          have mul := mul_le_mul_of_nonneg_left pot (show 0 ≤ (5:Int)^k by positivity)
          rw [pow_succ,pow_succ] at exp
          have en : (5:Int)^k * potential (reduced u v) u < 53*(29:Int)^k := by
            nlinarith only [mul,exp]
          obtain ⟨finish,x,y,rr,hr,quality⟩ := ih t (reduced u v) u (norm u) h'
            newlat.swapped hdw rfl (norm_nonneg u) capu capw capu en
          exact ⟨finish,x,y,(run.thenDo rr).mono (by omega),hr,quality⟩
        · obtain ⟨t2,hnext2⟩ := iteration h' capw capu hw (norm_nonneg u) capu
          rw [if_neg (by omega : ¬ (norm u ≤ norm (reduced u v)))] at hnext2
          obtain ⟨run2,h2⟩ := hnext2
          have hw2 := norm_pos ((newlat.swapped.updated).swapped.nonzero hdet)
          obtain ⟨t3,hnext3⟩ := iteration h2 ((reduced_norm hw).trans capu) capw hw2
            (norm_nonneg (reduced u v)) capw
          rw [if_pos (by omega : norm (reduced u v) ≤ norm (reduced (reduced u v) u))] at hnext3
          exact ⟨t3,reduced u v,reduced (reduced u v) u,
            ((run.thenDo run2).thenDo hnext3.1).mono (by omega),hnext3.2,
            ⟨newlat.swapped.updated,by omega,reduced_dot hw,capw⟩⟩

private theorem firstLoop {regions : MemoryRegions} {a b u v : V} {s : State}
    (hdet : det a b ≠ 0) (h : AtHead s u v cap) (lat : SameLat a b u v)
    (capu : norm u < cap) (capv : norm v < cap) :
    ∃ t x y, BRun regions image s t 501 ∧ AtOutput t x ∧ Finished a b x y := by
  have hn := norm_pos (lat.nonzero hdet)
  obtain ⟨t,hnext⟩ := iteration h capu.le capv.le hn (by unfold cap; decide) le_rfl
  rw [if_neg (by omega : ¬ (cap ≤ norm u))] at hnext
  obtain ⟨run,h'⟩ := hnext
  have hd := reduced_dot (v:=v) hn
  have newlat : SameLat a b u (reduced u v) := lat.updated
  have capw : norm (reduced u v) ≤ cap := (reduced_norm hn).trans capv.le
  have en : (5:Int)^13 * potential (reduced u v) u < 53*(29:Int)^13 := by
    have hdot : 2*|dot (reduced u v) u| ≤ norm u := by rw [swap_dot]; exact hd
    have hwn := norm_nonneg (reduced u v)
    unfold potential cap at *
    norm_num
    omega
  obtain ⟨finish,x,y,rr,hr,quality⟩ := knownLoop a b hdet 13 t (reduced u v) u (norm u) h'
    newlat.swapped (by rw [swap_dot]; exact hd) rfl (norm_nonneg u) capu.le capw capu.le en
  exact ⟨finish,x,y,(run.thenDo rr).mono (by decide),hr,quality⟩



private abbrev regions2 := dimensionRegions 2 2 image 3680 107457 100000
private def regions1 (p : Nat) := dimensionRegions p 1 image 3680 107457 100000

private theorem loadStep {regions : MemoryRegions} {s : State} (i : Nat) (rd base : Reg)
    (off : BitVec 12) (addr : Word)
    (pc : s.pc = pcWord i)
    (decoded : (image.code[i]?).bind decodeInstruction = some (.base (.LD rd base off)))
    (address : s.getReg base + signExtend12 off = addr)
    (allowed : regions.permits image addr.toNat 8 false = true)
    (valid : accessValid addr 8 = true) :
    BRun regions image s (execInstrBr s (.LD rd base off)) 1 := by
  apply oneStep i (.LD rd base off) pc decoded
  · change regions.permits image (s.getReg base + signExtend12 off).toNat 8 false = true
    rw [address]; exact allowed
  · change (if accessValid (s.getReg base + signExtend12 off) 8 then
        some (execInstrBr s (.LD rd base off)) else none) = _
    rw [address,valid]
    rfl

private theorem storeStep {regions : MemoryRegions} {s : State} (i : Nat) (base rs : Reg)
    (off : BitVec 12) (addr : Word)
    (pc : s.pc = pcWord i)
    (decoded : (image.code[i]?).bind decodeInstruction = some (.base (.SD base rs off)))
    (address : s.getReg base + signExtend12 off = addr)
    (allowed : regions.permits image addr.toNat 8 true = true)
    (valid : accessValid addr 8 = true) :
    BRun regions image s (execInstrBr s (.SD base rs off)) 1 := by
  apply oneStep i (.SD base rs off) pc decoded
  · change regions.permits image (s.getReg base + signExtend12 off).toNat 8 true = true
    rw [address]; exact allowed
  · change (if accessValid (s.getReg base + signExtend12 off) 8 then
        some (execInstrBr s (.SD base rs off)) else none) = _
    rw [address,valid]
    rfl

private theorem finishRun {regions : MemoryRegions} {s t : State} {budget W : Nat}
    (run : BRun regions image s t budget) (hw : budget + 1 ≤ W)
    (pc : t.pc = pcWord 34) (halt : t.getReg .x5 = 1) (status : t.getReg .x10 = 0) :
    ∃ c ≤ W, execute image W s (some regions) = ⟨.success,t,c⟩ := by
  obtain ⟨steps,cycles,hs,hc,trace⟩ := run
  have hh := trace.halt_success (fetch_of_code image t 34 (.base .ECALL) (by decide) pc rfl)
    halt status (W-steps-1)
  rw [show steps + (W-steps-1+1) = W by omega] at hh
  exact ⟨cycles+1,by omega,hh⟩

/-- `1 <<< 35` is the sentinel the first head is compared against. -/
private theorem wordShift35 : (word 1) <<< (35:Nat) = word cap := by
  unfold cap; decide

/-- Entry: load the basis as the pair `(b, a)` and seed the head test. -/
private theorem entry2 {s : State} {a b : V}
    (pc : s.pc = pcWord 0) (ptr : s.getReg .x10 = 0x200000)
    (dst : s.getReg .x11 = 0x200028) (dim : s.getReg .x12 = 2)
    (m1 : s.getMem 0x200008 = word a.1) (m2 : s.getMem 0x200010 = word b.1)
    (m3 : s.getMem 0x200018 = word a.2) (m4 : s.getMem 0x200020 = word b.2) :
    ∃ t, BRun regions2 image s t 7 ∧ AtHead t b a cap := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have run1 : BRun regions2 image s s1 1 := oneStep 0 (.ADDI .x5 .x0 1) pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 1 := by simp [s1,execInstrBr,pc,pcWord]
  let s2 := execInstrBr s1 (.LD .x20 .x10 8)
  have run2 : BRun regions2 image s1 s2 1 := loadStep (regions := regions2) 1 .x20 .x10 8 0x200008 pc1 rfl
    (by simp [s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc2 : s2.pc = pcWord 2 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.BEQ .x12 .x5 120)
  have run3 : BRun regions2 image s2 s3 1 := oneStep 2 (.BEQ .x12 .x5 120) pc2 rfl rfl rfl
  have s3eq : s3 = s2.setPC (s2.pc+4) := by
    have d : s2.getReg .x12 = 2 := by simp [s2,s1,execInstrBr,dim]
    have f : s2.getReg .x5 = 1 := by simp [s2,s1,execInstrBr,signExtend12]
    simp [s3,execInstrBr,d,f]
  have pc3 : s3.pc = pcWord 3 := by simp [s3eq,pc2,pcWord]
  let s4 := execInstrBr s3 (.LD .x21 .x10 24)
  have run4 : BRun regions2 image s3 s4 1 := loadStep (regions := regions2) 3 .x21 .x10 24 0x200018 pc3 rfl
    (by simp [s3eq,s2,s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc4 : s4.pc = pcWord 4 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.LD .x18 .x10 16)
  have run5 : BRun regions2 image s4 s5 1 := loadStep (regions := regions2) 4 .x18 .x10 16 0x200010 pc4 rfl
    (by simp [s4,s3eq,s2,s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc5 : s5.pc = pcWord 5 := by simp [s5,execInstrBr,pc4,pcWord]
  let s6 := execInstrBr s5 (.LD .x19 .x10 32)
  have run6 : BRun regions2 image s5 s6 1 := loadStep (regions := regions2) 5 .x19 .x10 32 0x200020 pc5 rfl
    (by simp [s5,s4,s3eq,s2,s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc6 : s6.pc = pcWord 6 := by simp [s6,execInstrBr,pc5,pcWord]
  let s7 := execInstrBr s6 (.SLLI .x30 .x5 35)
  have run7 : BRun regions2 image s6 s7 1 := oneStep 6 (.SLLI .x30 .x5 35) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 7 := by simp [s7,execInstrBr,pc6,pcWord]

  refine ⟨s7,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7,⟨pc7,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals
    change s.getMem 2097160#64 = word a.1 at m1
    change s.getMem 2097168#64 = word b.1 at m2
    change s.getMem 2097176#64 = word a.2 at m3
    change s.getMem 2097184#64 = word b.2 at m4
    simp [s7,s6,s5,s4,s3eq,s2,s1,execInstrBr,ptr,dst,m1,m2,m3,m4,signExtend12,wordShift35] <;> decide

private theorem output2 {s : State} {u : V} (h : AtOutput s u) :
    ∃ t, BRun regions2 image s t 3 ∧ t.pc = pcWord 34 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200028 = word u.1 ∧ t.getMem 0x200030 = word u.2 := by
  let s1 := execInstrBr s (.SD .x11 .x21 8)
  have r1 : BRun regions2 image s s1 1 := storeStep (regions := regions2) 31 .x11 .x21 8 0x200030 h.pc rfl
    (by simp [h.dst,signExtend12]) (by decide) (by decide)
  have pc1 : s1.pc = pcWord 32 := by simp [s1,execInstrBr,h.pc,pcWord]
  let s2 := execInstrBr s1 (.SD .x11 .x20 0)
  have r2 : BRun regions2 image s1 s2 1 := storeStep (regions := regions2) 32 .x11 .x20 0 0x200028 pc1 rfl
    (by simp [s1,execInstrBr,h.dst,signExtend12]) (by decide) (by decide)
  have pc2 : s2.pc = pcWord 33 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.ADDI .x10 .x0 0)
  have r3 : BRun regions2 image s2 s3 1 := oneStep 33 (.ADDI .x10 .x0 0) pc2 rfl rfl rfl
  refine ⟨s3,r1.thenDo r2 |>.thenDo r3,?_,?_,?_,?_,?_⟩
  all_goals simp [s3,s2,s1,execInstrBr,pc2,pcWord,h.pc,h.ux,h.uy,h.dst,h.flag,signExtend12]

private theorem entry1 {s : State} (p : Nat) (hp : p=1 ∨ p=2) (a : Int)
    (pc : s.pc = pcWord 0) (ptr : s.getReg .x10 = 0x200000)
    (dst : s.getReg .x11 = 0x200010) (dim : s.getReg .x12 = 1)
    (m1 : s.getMem 0x200008 = word a) :
    ∃ t, BRun (regions1 p) image s t 5 ∧ t.pc = pcWord 34 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200010 = word a := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have run1 : BRun (regions1 p) image s s1 1 := oneStep 0 (.ADDI .x5 .x0 1) pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 1 := by simp [s1,execInstrBr,pc,pcWord]
  let s2 := execInstrBr s1 (.LD .x20 .x10 8)
  have run2 : BRun (regions1 p) image s1 s2 1 := loadStep (regions := regions1 p) 1 .x20 .x10 8 0x200008 pc1 rfl
    (by simp [s1,execInstrBr,ptr,signExtend12]) (by rcases hp with rfl|rfl <;> decide) (by decide)
  have pc2 : s2.pc = pcWord 2 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.BEQ .x12 .x5 120)
  have run3 : BRun (regions1 p) image s2 s3 1 := oneStep 2 (.BEQ .x12 .x5 120) pc2 rfl rfl rfl
  have s3eq : s3 = s2.setPC (s2.pc+signExtend13 120) := by
    have d : s2.getReg .x12 = 1 := by simp [s2,s1,execInstrBr,dim]
    have f : s2.getReg .x5 = 1 := by simp [s2,s1,execInstrBr,signExtend12]
    simp [s3,execInstrBr,d,f]
  have pc3 : s3.pc = pcWord 32 := by simp [s3eq,pc2,pcWord,signExtend13]
  let s4 := execInstrBr s3 (.SD .x11 .x20 0)
  have run4 : BRun (regions1 p) image s3 s4 1 := storeStep (regions := regions1 p) 32 .x11 .x20 0 0x200010 pc3 rfl
    (by simp [s3eq,s2,s1,execInstrBr,dst,signExtend12])
    (by rcases hp with rfl|rfl <;> decide) (by decide)
  have pc4 : s4.pc = pcWord 33 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)
  have run5 : BRun (regions1 p) image s4 s5 1 := oneStep 33 (.ADDI .x10 .x0 0) pc4 rfl rfl rfl
  refine ⟨s5,run1.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,?_,?_,?_,?_⟩
  all_goals
    change s.getMem 2097160#64 = word a at m1
    simp [s5,s4,s3eq,s2,s1,execInstrBr,pc4,pc,pcWord,ptr,m1,dst,signExtend12,signExtend13]



private def first (B : Basis 2) : V := (B 0 0, B 1 0)
private def second (B : Basis 2) : V := (B 0 1, B 1 1)
private def ambient (u : V) : Vector 2 := ![u.1,u.2]

private theorem det_basis (B : Basis 2) : det (first B) (second B) = B.det := by
  rw [Matrix.det_fin_two]; unfold det first second; dsimp; ring

private theorem abs_entry {x : Int} (h : x.natAbs < 131072) : |x| < 131072 := by
  rw [← Int.natCast_natAbs]; exact_mod_cast h

private theorem entry_square {x : Int} (h : x.natAbs < 131072) : x^2 < 131072^2 := by
  have hh := abs_entry h
  have hpos := mul_pos (show 0 < 131072 - |x| by omega)
    (show 0 < 131072 + |x| by positivity)
  nlinarith only [hpos,sq_abs x]

private theorem input_norms (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    norm (first B) < cap ∧ norm (second B) < cap := by
  have hin := input.2
  have he (i j : Fin 2) : (B i j).natAbs < 131072 := hin i j
  have h00 := entry_square (he 0 0)
  have h01 := entry_square (he 0 1)
  have h10 := entry_square (he 1 0)
  have h11 := entry_square (he 1 1)
  unfold norm first second cap
  constructor <;> dsimp <;> omega

private theorem fit_of_square {x : Int} (h : x^2 ≤ cap) : Fit x := by
  unfold Fit cap at *
  constructor
  · by_contra hn
    have hh := mul_nonneg (show 0 ≤ -x-9223372036854775808 by omega)
      (show 0 ≤ -x+9223372036854775808 by omega)
    nlinarith only [h,hh]
  · by_contra hn
    have hh := mul_nonneg (show 0 ≤ x-9223372036854775808 by omega)
      (show 0 ≤ x+9223372036854775808 by omega)
    nlinarith only [h,hh]

private theorem coord_fit {u : V} (h : norm u ≤ cap) : Fit u.1 ∧ Fit u.2 := by
  unfold norm at h
  exact ⟨fit_of_square (by nlinarith [sq_nonneg u.2]),fit_of_square (by nlinarith [sq_nonneg u.1])⟩

private theorem coef_bound (m n : Int) (h : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ m^2+n^2-|m*n| := by
  rw [abs_mul]
  have hm := abs_nonneg m
  have hn := abs_nonneg n
  by_cases hm0 : m = 0
  · subst m
    have hn0 : n ≠ 0 := by simpa using h
    have h1 : 1 ≤ |n| := by have := abs_pos.mpr hn0; omega
    have h2 := mul_nonneg (show 0 ≤ |n|-1 by omega) (show 0 ≤ |n|+1 by omega)
    simp
    exact h1
  · by_cases hn0 : n = 0
    · subst n
      have h1 : 1 ≤ |m| := by have := abs_pos.mpr hm0; omega
      have h2 := mul_nonneg (show 0 ≤ |m|-1 by omega) (show 0 ≤ |m|+1 by omega)
      simp
      exact h1
    · have h1 : 1 ≤ |m| := by have := abs_pos.mpr hm0; omega
      have h2 : 1 ≤ |n| := by have := abs_pos.mpr hn0; omega
      have h3 := mul_le_mul h1 h2 (by decide : (0:Int) ≤ 1) hm
      nlinarith only [h3,sq_nonneg (|m|-|n|),sq_abs m,sq_abs n]

/-- Every nonzero vector in a size-reduced ordered two-dimensional basis has
squared norm at least that of its first column. -/
private theorem reduced_min {u v z : V} (ho : norm u ≤ norm v)
    (hd : 2*|dot u v| ≤ norm u) (hz : z ≠ (0,0)) (hc : combo u v z) :
    norm u ≤ norm z := by
  obtain ⟨m,n,hx,hy⟩ := hc
  have hn := norm_nonneg u
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra he
    push_neg at he
    obtain ⟨hm,hn⟩ := he
    apply hz
    apply Prod.ext <;> simp [hx,hy,hm,hn]
  have hcoef := coef_bound m n hmn
  have hcross : -|m*n| * norm u ≤ 2*m*n*dot u v := by
    have h1 := le_abs_self (dot u v)
    have h2 := neg_le_abs (dot u v)
    by_cases h : 0 ≤ m*n
    · rw [abs_of_nonneg h]
      have hmul := mul_nonneg h (show 0 ≤ norm u + 2*dot u v by omega)
      nlinarith only [hmul]
    · rw [abs_of_neg (show m*n < 0 by omega)]
      have hmul := mul_nonneg (show 0 ≤ -(m*n) by omega)
        (show 0 ≤ norm u - 2*dot u v by omega)
      nlinarith only [hmul]
  have hlong := mul_nonneg (sq_nonneg n) (show 0 ≤ norm v - norm u by omega)
  have hc' := mul_nonneg (show 0 ≤ m^2+n^2-|m*n|-1 by omega) hn
  have e : norm z = m^2*norm u + n^2*norm v + 2*m*n*dot u v := by
    unfold norm dot
    rw [hx,hy]
    ring
  nlinarith only [e,hcross,hlong,hc']

private theorem exact_min2 {B : Basis 2} {u v : V}
    (fin : Finished (first B) (second B) u v) (w : Vector 2) (hw : InLattice B w) (hne : w ≠ 0) :
    squaredNorm (ambient u) ≤ squaredNorm w := by
  let z : V := (w 0,w 1)
  have hnon : z ≠ (0,0) := by
    intro he
    apply hne
    funext j
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have hspan : combo (first B) (second B) z := by
    obtain ⟨c,hc⟩ := hw
    refine ⟨c 0,c 1,?_,?_⟩
    · simpa [z,first,second,Fin.sum_univ_two] using hc 0
    · simpa [z,first,second,Fin.sum_univ_two] using hc 1
  have hmin := reduced_min fin.order fin.sizeReduced hnon ((fin.lat.span_eq z).mp hspan)
  simpa [squaredNorm,ambient,norm,z,Fin.sum_univ_two] using hmin

private theorem short2 {B : Basis 2} {u v : V} (hdet : B.det ≠ 0)
    (fin : Finished (first B) (second B) u v) : HermiteShortVector 107457 100000 B (ambient u) := by
  have hd : det u v ≠ 0 := fin.lat.nonzero (by rw [det_basis]; exact hdet)
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hx : u.1 = 0 := congrFun hz 0
    have hy : u.2 = 0 := congrFun hz 1
    exact hd (by simp [det,hx,hy])
  · obtain ⟨m,n,hx,hy⟩ := fin.lat.left
    refine ⟨![m,n],?_⟩
    intro i
    fin_cases i <;> simp [ambient, Fin.sum_univ_two, first, second] at hx hy ⊢
    · exact hx
    · exact hy
  · have hs := hermite_sq fin.order fin.sizeReduced
    have hdabs : |det u v| = |B.det| := by rw [← det_basis]; exact fin.lat.det_eq
    have hsq : det u v ^ 2 = B.det ^ 2 := by
      rw [← sq_abs (det u v), hdabs, sq_abs]
    rw [hsq] at hs
    have hr : 3 * (norm u : ℝ)^2 ≤ 4 * (B.det : ℝ)^2 := by exact_mod_cast hs
    have hpos : 0 < |(B.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
    have hnn : 0 ≤ (norm u : ℝ) := by exact_mod_cast norm_nonneg u
    have hbound : (norm u : ℝ) ≤ (107457/100000:ℝ)^2 * |(B.det : ℝ)| := by
      by_contra hbad
      have hmul := mul_pos (show 0 < (norm u : ℝ) - (107457/100000:ℝ)^2 * |(B.det : ℝ)| by linarith)
        (show 0 < (norm u : ℝ) + (107457/100000:ℝ)^2 * |(B.det : ℝ)| by positivity)
      nlinarith only [hr,hmul,sq_abs (B.det : ℝ),sq_nonneg (B.det : ℝ)]
    have hn : squaredNorm (ambient u) = norm u := by simp [squaredNorm, ambient, Fin.sum_univ_two,norm]
    unfold HermiteLengthBound
    rw [hn]
    norm_num only [Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
      exact hbound

private theorem short1 {B : Basis 1} (hdet : B.det ≠ 0) :
    HermiteShortVector 107457 100000 B (fun _ => B 0 0) := by
  rw [Matrix.det_fin_one] at hdet
  refine ⟨?_,?_,?_⟩
  · intro h
    exact hdet (congrFun h 0)
  · refine ⟨fun _ => 1, ?_⟩
    intro i
    fin_cases i
    simp [Fin.sum_univ_one]
  · unfold HermiteLengthBound squaredNorm
    rw [Matrix.det_fin_one]
    simp only [Fin.sum_univ_one, Nat.cast_ofNat, Nat.cast_one, inv_one, Real.rpow_one, Int.cast_pow]
    rw [Real.sqrt_sq_eq_abs]
    nlinarith [abs_nonneg (B 0 0 : ℝ)]

private theorem run2 (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    let result := execute image 512 (riscvDimensionInitial 2 image B 3680 107457 100000) (some regions2)
    result.exit = .success ∧ HermiteShortVector 107457 100000 B (riscvDimensionOutput 2 2 107457 100000 result.state) ∧
      result.cycles ≤ 512 ∧
      (∀ w : Vector 2, InLattice B w → w ≠ 0 →
        squaredNorm (riscvDimensionOutput 2 2 107457 100000 result.state) ≤ squaredNorm w) := by
  let s := riscvDimensionInitial 2 image B 3680 107457 100000
  have m1 : s.getMem 0x200008 = word (first B).1 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 3680 107457 100000 0 0 0 (by decide)
  have m2 : s.getMem 0x200010 = word (second B).1 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 3680 107457 100000 0 1 0 (by decide)
  have m3 : s.getMem 0x200018 = word (first B).2 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 3680 107457 100000 1 0 0 (by decide)
  have m4 : s.getMem 0x200020 = word (second B).2 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 3680 107457 100000 1 1 0 (by decide)
  obtain ⟨t,rentry,h⟩ := entry2 (s:=s) rfl rfl rfl rfl m1 m2 m3 m4
  obtain ⟨ha,hb⟩ := input_norms B input
  have hdet : det (first B) (second B) ≠ 0 := by rw [det_basis]; exact input.1
  have lat : SameLat (first B) (second B) (first B) (second B) :=
    ⟨combo_first _ _,combo_second _ _,rfl,fun _ => Iff.rfl⟩
  obtain ⟨tf,x,y,rloop,hf,quality⟩ := firstLoop hdet h lat.swapped hb ha
  obtain ⟨tout,rout,hpc,hflag,hstatus,mx,my⟩ := output2 hf
  obtain ⟨c,hc,he⟩ := finishRun (rentry.thenDo rloop |>.thenDo rout) (W:=512) (by decide) hpc hflag hstatus
  change (execute image 512 s (some regions2)).exit = .success ∧ _ ∧ _
  rw [he]
  have coords : riscvDimensionOutput 2 2 107457 100000 tout = ambient x := by
    have fit := coord_fit quality.normBound
    funext j
    fin_cases j
    · change (tout.getMem 0x200028).toInt = x.1
      rw [mx,wfit fit.1]
    · change (tout.getMem 0x200030).toInt = x.2
      rw [my,wfit fit.2]
  refine ⟨rfl,?_,hc,?_⟩
  · rw [coords]; exact short2 input.1 quality
  · rw [coords]; exact exact_min2 quality

private theorem run1 (p : Nat) (hp : p=1 ∨ p=2) (B : Basis 1) (input : RiscvDimensionInput p B) :
    let result := execute image 512 (riscvDimensionInitial p image B 3680 107457 100000) (some (regions1 p))
    result.exit = .success ∧ HermiteShortVector 107457 100000 B (riscvDimensionOutput p 1 107457 100000 result.state) ∧
      result.cycles ≤ 512 := by
  let s := riscvDimensionInitial p image B 3680 107457 100000
  have hwidth : inputLimbs p = 1 := by rcases hp with rfl|rfl <;> decide
  have hp2 : p ≤ 1024 := by omega
  have hk : 1 ≤ p := by omega
  have m1 : s.getMem 0x200008 = word (B 0 0) := by
    have hh := dimensionInitial_limb hp2 hk image B 3680 107457 100000 0 0 0 (by omega : 0 < inputLimbs p)
    simp only [hwidth, Nat.mul_one, Nat.zero_mul, Nat.zero_add, signedLimb] at hh
    exact hh
  have dst : s.getReg .x11 = 0x200010 := by rcases hp with rfl|rfl <;> rfl
  obtain ⟨tout,run,hpc,hflag,hstatus,mem⟩ := entry1 (s:=s) p hp (B 0 0) rfl rfl dst rfl m1
  obtain ⟨c,hc,he⟩ := finishRun run (W:=512) (by decide) hpc hflag hstatus
  change (execute image 512 s (some (regions1 p))).exit = .success ∧ _ ∧ _
  rw [he]
  refine ⟨rfl,?_,hc⟩
  have hentry : (B 0 0).natAbs < 131072 := by rcases hp with rfl|rfl <;> exact input.2 0 0
  have hf := fit_of_square (x:=B 0 0) (by have he := entry_square hentry; unfold cap; omega)
  have coords : riscvDimensionOutput p 1 107457 100000 tout = (fun _ => B 0 0) := by
    funext i
    fin_cases i
    rcases hp with rfl|rfl <;>
      (change (tout.getMem 0x200010).toInt = B 0 0; rw [mem,wfit hf])
  rw [coords]
  exact short1 input.1

end HermiteSVP.Gauss2

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 2
def cycleBound : Nat := 512
def spaceBound : Nat := 3680
def gammaNumerator : Nat := 107457
def gammaDenominator : Nat := 100000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide,by decide,by decide,by decide,?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hk2 : k ≤ 2 := by omega
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro B input
    interval_cases k
    · exact Gauss2.run1 p (by omega) B input
    · have hp : p = 2 := by omega
      subst p
      obtain ⟨ok,short,cyc,_⟩ := Gauss2.run2 B input
      exact ⟨ok,short,cyc⟩

/-- In dimension two the submitted output is an exact shortest nonzero
lattice vector, not merely a vector below the Hermite bound. -/
theorem exact_svp2 (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    let result := Riscv.execute image cycleBound
      (riscvDimensionInitial 2 image B spaceBound gammaNumerator gammaDenominator)
      (some (dimensionRegions 2 2 image spaceBound gammaNumerator gammaDenominator))
    ∀ w : Vector 2, InLattice B w → w ≠ 0 →
      squaredNorm (riscvDimensionOutput 2 2 gammaNumerator gammaDenominator result.state) ≤ squaredNorm w :=
  (Gauss2.run2 B input).2.2.2

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

theorem checked_program_matches_artifact : Gauss2.image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
