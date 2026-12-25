import DeterministicCertificate
import InputLayout
import RiscvCandidate.Execution
import RiscvArtifact

/-!
Dimension-two deterministic Gauss--Lagrange reduction.  The ABI, instruction
decoder, cost model, and certificate are the challenge's trusted definitions.
The reduction loop is unrolled twice and writes every updated quantity over a
dead register, so a pass costs 20 cycles instead of 26 and the loop closes
with one backward branch rather than a jump.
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
  0x00853983,  --  1: ('ld', (19, 10, 8))  -- dimension-1 value lands in x19
  0x0c560463,  --  2: ('beq', (12, 5, 200))
  0x01853903,  --  3: ('ld', (18, 10, 24))
  0x01053a03,  --  4: ('ld', (20, 10, 16))
  0x02053a83,  --  5: ('ld', (21, 10, 32))
  0x03398b33,  --  6: ('mul', (22, 19, 19))
  0x03290bb3,  --  7: ('mul', (23, 18, 18))
  0x017b0b33,  --  8: ('add', (22, 22, 23))
  0x034a0bb3,  --  9: ('mul', (23, 20, 20))
  0x035a8c33,  -- 10: ('mul', (24, 21, 21))
  0x018b8bb3,  -- 11: ('add', (23, 23, 24))
  0x03498c33,  -- 12: ('mul', (24, 19, 20))
  0x03590cb3,  -- 13: ('mul', (25, 18, 21))
  0x019c0c33,  -- 14: ('add', (24, 24, 25))
  0x02091913,  -- 15: ('slli', (18, 18, 32))
  0x01390933,  -- 16: ('add', (18, 18, 19))  -- U = pack(a)
  0x020a9a93,  -- 17: ('slli', (21, 21, 32))
  0x015a0a33,  -- 18: ('add', (20, 20, 21))  -- V = pack(b)
  0x000c5663,  -- 19: ('bge', (24, 0, 12))  -- body A: U=x18 V=x20 Nu=x22 Nv=x23 p=x24
  0x41800c33,  -- 20: ('sub', (24, 0, 24))
  0x41400a33,  -- 21: ('sub', (20, 0, 20))
  0x001b5d13,  -- 22: ('srli', (26, 22, 1))
  0x01ac0d33,  -- 23: ('add', (26, 24, 26))
  0x036d5d33,  -- 24: ('divu', (26, 26, 22))  -- q
  0x036d0db3,  -- 25: ('mul', (27, 26, 22))
  0x41bc0cb3,  -- 26: ('sub', (25, 24, 27))  -- p' = p - q*N(u)
  0x019c0db3,  -- 27: ('add', (27, 24, 25))
  0x03bd0db3,  -- 28: ('mul', (27, 26, 27))
  0x41bb8bb3,  -- 29: ('sub', (23, 23, 27))  -- N(w) = N(v) - q*(p+p'), written over N(v)
  0x056bd463,  -- 30: ('bge', (23, 22, 72))  -- terminate: answer packed in x18
  0x032d0db3,  -- 31: ('mul', (27, 26, 18))
  0x41ba0a33,  -- 32: ('sub', (20, 20, 27))  -- pack(w) = pack(v) - q*pack(u), written over v
  0x000cd663,  -- 33: ('bge', (25, 0, 12))  -- body B: U=x20 V=x18 Nu=x23 Nv=x22 p=x25
  0x41900cb3,  -- 34: ('sub', (25, 0, 25))
  0x41200933,  -- 35: ('sub', (18, 0, 18))
  0x001bdd13,  -- 36: ('srli', (26, 23, 1))
  0x01ac8d33,  -- 37: ('add', (26, 25, 26))
  0x037d5d33,  -- 38: ('divu', (26, 26, 23))
  0x037d0db3,  -- 39: ('mul', (27, 26, 23))
  0x41bc8c33,  -- 40: ('sub', (24, 25, 27))
  0x018c8db3,  -- 41: ('add', (27, 25, 24))
  0x03bd0db3,  -- 42: ('mul', (27, 26, 27))
  0x41bb0b33,  -- 43: ('sub', (22, 22, 27))
  0x034d0db3,  -- 44: ('mul', (27, 26, 20))
  0x41b90933,  -- 45: ('sub', (18, 18, 27))
  0xf97b4ae3,  -- 46: ('blt', (22, 23, -108))  -- continue: the loop closes with one backward branch
  0x000a0913,  -- 47: ('addi', (18, 20, 0))  -- body B terminated: move its answer into x18
  0x0009099b,  -- 48: ('addiw', (19, 18, 0))  -- unpack
  0x41390a33,  -- 49: ('sub', (20, 18, 19))
  0x420a5a13,  -- 50: ('srai', (20, 20, 32))
  0x0145b423,  -- 51: ('sd', (11, 20, 8))
  0x0135b023,  -- 52: ('sd', (11, 19, 0))  -- dimension-1 entry point
  0x00000513,  -- 53: ('addi', (10, 0, 0))
  0x00000073,  -- 54: ('ecall', ())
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

/-- A signed, linear radix-2^32 encoding, considered modulo 2^64.
The arithmetic operations may wrap, but all subsequent unpacking is
exact because each ambient coordinate stays inside the signed 32-bit range. -/
private def pack (u : V) : Int := u.1 + 4294967296*u.2

private theorem pack_neg (u : V) : pack (neg u) = -pack u := by
  unfold pack neg; dsimp; ring

private theorem pack_red (u v : V) (q : Int) :
    pack (red u v q) = pack v-q*pack u := by
  unfold pack red; dsimp; ring

private theorem wordShiftLeft32 (x : Int) :
    word x <<< (32:Nat) = word (4294967296*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 32 = word 4294967296 by decide, ← BitVec.ofInt_mul]
  congr 1 <;> ring

private theorem fit32_of_square {x : Int} (h : x^2 ≤ cap) :
    -(2^31:Int) ≤ x ∧ x < 2^31 := by
  unfold cap at h
  constructor
  · by_contra hn
    have hh := mul_nonneg (show 0 ≤ -x-2147483648 by omega)
      (show 0 ≤ -x+2147483648 by omega)
    nlinarith only [h,hh]
  · by_contra hn
    have hh := mul_nonneg (show 0 ≤ x-2147483648 by omega)
      (show 0 ≤ x+2147483648 by omega)
    nlinarith only [h,hh]

private theorem coord_fit32 {u : V} (h : norm u ≤ cap) :
    (-(2^31:Int) ≤ u.1 ∧ u.1 < 2^31) ∧ (-(2^31:Int) ≤ u.2 ∧ u.2 < 2^31) := by
  unfold norm at h
  exact ⟨fit32_of_square (by nlinarith [sq_nonneg u.2]),fit32_of_square (by nlinarith [sq_nonneg u.1])⟩

private theorem unpackLow (u : V) (h : norm u ≤ cap) :
    ((word (pack u)).truncate 32).signExtend 64 = word u.1 := by
  obtain ⟨hx,hy⟩ := coord_fit32 h
  have eq : (word (pack u)).truncate 32 = BitVec.ofInt 32 u.1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofInt,pack]
    norm_num
    omega
  rw [eq]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide),BitVec.toInt_ofInt_eq_self (by decide) hx.1 hx.2,
    wfit (by unfold Fit; omega)]

private theorem unpackHigh (u : V) (h : norm u ≤ cap) :
    (word (pack u-u.1)).sshiftRight 32 = word u.2 := by
  obtain ⟨hx,hy⟩ := coord_fit32 h
  have f : Fit (pack u-u.1) := by unfold Fit pack; omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight,wfit f,Int.shiftRight_eq_div_pow,
    wfit (by unfold Fit; omega)]
  unfold pack
  norm_num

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
    change i < 55 at h
    omega
  refine ⟨1, instructionCycles (.base op), ?_, le_rfl, ?_⟩
  · cases op <;> simp [instructionCycles]
  · exact GuardedRuns.ordinary (fetch_of_code image s i (.base op) bound pc dec) allowed valid


/-! The loop is unrolled twice.  The reduced vector, its squared norm and the
Gram product are all written on top of the dead `v` registers, so the register
roles alternate with period two and a pass performs no copies at all.  Body A
holds `u` packed in x18, body B in x20. -/

private structure AtPair (s : State) (i : Nat) (u v : V) : Prop where
  pc : s.pc = pcWord i
  ux : s.getReg .x18 = word (pack u)
  vx : s.getReg .x20 = word (pack v)
  un : s.getReg .x22 = word (norm u)
  vn : s.getReg .x23 = word (norm v)
  dp : s.getReg .x24 = word (dot u v)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private structure AtPairB (s : State) (i : Nat) (u v : V) : Prop where
  pc : s.pc = pcWord i
  ux : s.getReg .x20 = word (pack u)
  vx : s.getReg .x18 = word (pack v)
  un : s.getReg .x23 = word (norm u)
  vn : s.getReg .x22 = word (norm v)
  dp : s.getReg .x25 = word (dot u v)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private structure AtOutput (s : State) (u : V) : Prop where
  pc : s.pc = pcWord 48
  ux : s.getReg .x18 = word (pack u)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private structure AtOutputB (s : State) (u : V) : Prop where
  pc : s.pc = pcWord 47
  ux : s.getReg .x20 = word (pack u)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

private theorem orientA {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPair s 19 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) :
    ∃ t, BRun regions image s t 3 ∧ AtPair t 22 u (oriented u v) := by
  let s1 := execInstrBr s (.BGE .x24 .x0 12)
  have run1 : BRun regions image s s1 1 := oneStep 19 (.BGE .x24 .x0 12) h.pc rfl rfl rfl
  have cmp : BitVec.slt (s.getReg .x24) 0 = decide (dot u v < 0) := by
    rw [h.dp, ← show word 0 = 0 from rfl, wcmp (dot_fit hu hv) (by unfold Fit; decide : Fit 0)]
  by_cases negative : dot u v < 0
  · have s1eq : s1 = s.setPC (s.pc + 4) := by
      simp only [s1,execInstrBr,zeroReg,cmp,negative,decide_true,not_true_eq_false,ite_false]
    have pc1 : s1.pc = pcWord 20 := by simp [s1eq,h.pc,pcWord]
    let s2 := execInstrBr s1 (.SUB .x24 .x0 .x24)
    have run2 : BRun regions image s1 s2 1 := oneStep 20 (.SUB .x24 .x0 .x24) pc1 rfl rfl rfl
    have pc2 : s2.pc = pcWord 21 := by simp [s2,execInstrBr,pc1,pcWord]
    let s3 := execInstrBr s2 (.SUB .x20 .x0 .x20)
    have run3 : BRun regions image s2 s3 1 := oneStep 21 (.SUB .x20 .x0 .x20) pc2 rfl rfl rfl
    have pc3 : s3.pc = pcWord 22 := by simp [s3,execInstrBr,pc2,pcWord]

    have e : oriented u v = neg v := if_pos negative
    refine ⟨s3,run1.thenDo run2 |>.thenDo run3,⟨pc3,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp [s3,s2,s1eq,execInstrBr,e,pack_neg,pack,neg,norm,dot,pow_two,h.ux,h.vx,h.un,h.vn,h.dp,h.dst,h.flag] <;> try (congr 1 <;> ring)
  · have s1eq : s1 = s.setPC (s.pc + signExtend13 12) := by
      simp only [s1,execInstrBr,zeroReg,cmp,negative,decide_false,not_false_eq_true,ite_true] <;> simp
    have pc1 : s1.pc = pcWord 22 := by simp [s1eq,h.pc,pcWord,signExtend13]
    have e : oriented u v = v := if_neg negative
    refine ⟨s1,run1.mono (by decide),⟨pc1,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp [s1eq,execInstrBr,e,h.ux,h.vx,h.un,h.vn,h.dp,h.dst,h.flag]

set_option maxHeartbeats 1500000 in
private theorem reduceA {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPair s 22 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap)
    (hn : 0 < norm u) (hd : 0 ≤ dot u v)
    (hred : norm (red u v (quotient u v)) ≤ cap) :
    ∃ t, if norm (red u v (quotient u v)) < norm u
      then BRun regions image s t 17 ∧ AtPairB t 33 (red u v (quotient u v)) u
      else BRun regions image s t 14 ∧ AtOutput t u := by
  let w := red u v (quotient u v)
  have sh : word (norm u) >>> (1:Nat) = word (norm u/2) :=
    wshiftHalf hn.le (by unfold cap at hu; omega)
  have div_eq := halfDivWord hu hv hn hd
  let s1 := execInstrBr s (.SRLI .x26 .x22 1)
  have run1 : BRun regions image s s1 1 := oneStep 22 (.SRLI .x26 .x22 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 23 := by simp [s1,execInstrBr,h.pc,pcWord]
  let s2 := execInstrBr s1 (.ADD .x26 .x24 .x26)
  have run2 : BRun regions image s1 s2 1 := oneStep 23 (.ADD .x26 .x24 .x26) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 24 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.DIVU .x26 .x26 .x22)
  have run3 : BRun regions image s2 s3 4 := oneStep 24 (.DIVU .x26 .x26 .x22) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 25 := by simp [s3,execInstrBr,pc2,pcWord]
  let s4 := execInstrBr s3 (.MUL .x27 .x26 .x22)
  have run4 : BRun regions image s3 s4 2 := oneStep 25 (.MUL .x27 .x26 .x22) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 26 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.SUB .x25 .x24 .x27)
  have run5 : BRun regions image s4 s5 1 := oneStep 26 (.SUB .x25 .x24 .x27) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 27 := by simp [s5,execInstrBr,pc4,pcWord]
  let s6 := execInstrBr s5 (.ADD .x27 .x24 .x25)
  have run6 : BRun regions image s5 s6 1 := oneStep 27 (.ADD .x27 .x24 .x25) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 28 := by simp [s6,execInstrBr,pc5,pcWord]
  let s7 := execInstrBr s6 (.MUL .x27 .x26 .x27)
  have run7 : BRun regions image s6 s7 2 := oneStep 28 (.MUL .x27 .x26 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 29 := by simp [s7,execInstrBr,pc6,pcWord]
  let s8 := execInstrBr s7 (.SUB .x23 .x23 .x27)
  have run8 : BRun regions image s7 s8 1 := oneStep 29 (.SUB .x23 .x23 .x27) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 30 := by simp [s8,execInstrBr,pc7,pcWord]

  have qreg : s3.getReg .x26 = word (quotient u v) := by
    simp [s3,s2,s1,execInstrBr,h.un,h.dp,sh,div_eq]
  have dotreg : s8.getReg .x25 = word (dot u w) := by
    simp [s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.un,h.dp,sh,div_eq,w,red_dot]
  have normreg : s8.getReg .x23 = word (norm w) := by
    simp [s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.vn,h.un,h.dp,sh,div_eq,w,red_norm]
    congr 1 <;> ring
  have unreg : s8.getReg .x22 = word (norm u) := by
    simp [s8,s7,s6,s5,s4,s3,s2,s1,execInstrBr,h.un]
  have cmp : BitVec.slt (s8.getReg .x23) (s8.getReg .x22) = decide (norm w < norm u) := by
    rw [normreg,unreg,wcmp (norm_fit hred) (norm_fit hu)]
  let s9 := execInstrBr s8 (.BGE .x23 .x22 72)
  have run9 : BRun regions image s8 s9 1 := oneStep 30 (.BGE .x23 .x22 72) pc8 rfl rfl rfl
  change ∃ t, if norm w < norm u then _ else _
  by_cases shorter : norm w < norm u
  · have s9eq : s9 = s8.setPC (s8.pc+4) := by
      simp only [s9,execInstrBr,cmp,shorter,decide_true,not_true_eq_false,ite_false]
    have pc9 : s9.pc = pcWord 31 := by simp [s9eq,pc8,pcWord]
    let s10 := execInstrBr s9 (.MUL .x27 .x26 .x18)
    have run10 : BRun regions image s9 s10 2 := oneStep 31 (.MUL .x27 .x26 .x18) pc9 rfl rfl rfl
    have pc10 : s10.pc = pcWord 32 := by simp [s10,execInstrBr,pc9,pcWord]
    let s11 := execInstrBr s10 (.SUB .x20 .x20 .x27)
    have run11 : BRun regions image s10 s11 1 := oneStep 32 (.SUB .x20 .x20 .x27) pc10 rfl rfl rfl
    have pc11 : s11.pc = pcWord 33 := by simp [s11,execInstrBr,pc10,pcWord]

    have ht : AtPairB s11 33 w u := by
      refine ⟨pc11,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp [s11,s10,s9eq,normreg,dotreg,s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.ux,h.vx,h.un,h.vn,h.dp,h.dst,h.flag,sh,div_eq,w,pack_red,red_dot,red_norm,swap_dot] <;> try (congr 1 <;> ring)
      all_goals simp [norm,dot,pack,pow_two] <;> ring
    exact ⟨s11,by rw [if_pos shorter]; exact ⟨run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11,ht⟩⟩
  · have s9eq : s9 = s8.setPC (s8.pc+signExtend13 72) := by
      simp only [s9,execInstrBr,cmp,shorter,decide_false,not_false_eq_true,ite_true] <;> simp
    have pc9 : s9.pc = pcWord 48 := by simp [s9eq,pc8,pcWord,signExtend13]
    refine ⟨s9,?_⟩
    rw [if_neg shorter]
    refine ⟨run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9,⟨pc9,?_,?_,?_⟩⟩
    all_goals simp [s9eq,s8,s7,s6,s5,s4,s3,s2,s1,execInstrBr,h.ux,h.dst,h.flag]

private theorem bodyA {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPair s 19 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) :
    ∃ t, if norm (reduced u v) < norm u
      then BRun regions image s t 20 ∧ AtPairB t 33 (reduced u v) u
      else BRun regions image s t 17 ∧ AtOutput t u := by
  obtain ⟨s1,r1,h1⟩ := orientA h hu hv
  obtain ⟨t,r2⟩ := reduceA h1 hu (by rw [orient_norm]; exact hv) hn
    (by rw [orient_dot]; positivity) ((reduced_norm hn).trans hv)
  change if norm (reduced u v) < norm u then _ else _ at r2
  by_cases shorter : norm (reduced u v) < norm u
  · rw [if_pos shorter] at r2
    exact ⟨t,by rw [if_pos shorter]; exact ⟨r1.thenDo r2.1,r2.2⟩⟩
  · rw [if_neg shorter] at r2
    exact ⟨t,by rw [if_neg shorter]; exact ⟨r1.thenDo r2.1,r2.2⟩⟩

private theorem orientB {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPairB s 33 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) :
    ∃ t, BRun regions image s t 3 ∧ AtPairB t 36 u (oriented u v) := by
  let s1 := execInstrBr s (.BGE .x25 .x0 12)
  have run1 : BRun regions image s s1 1 := oneStep 33 (.BGE .x25 .x0 12) h.pc rfl rfl rfl
  have cmp : BitVec.slt (s.getReg .x25) 0 = decide (dot u v < 0) := by
    rw [h.dp, ← show word 0 = 0 from rfl, wcmp (dot_fit hu hv) (by unfold Fit; decide : Fit 0)]
  by_cases negative : dot u v < 0
  · have s1eq : s1 = s.setPC (s.pc + 4) := by
      simp only [s1,execInstrBr,zeroReg,cmp,negative,decide_true,not_true_eq_false,ite_false]
    have pc1 : s1.pc = pcWord 34 := by simp [s1eq,h.pc,pcWord]
    let s2 := execInstrBr s1 (.SUB .x25 .x0 .x25)
    have run2 : BRun regions image s1 s2 1 := oneStep 34 (.SUB .x25 .x0 .x25) pc1 rfl rfl rfl
    have pc2 : s2.pc = pcWord 35 := by simp [s2,execInstrBr,pc1,pcWord]
    let s3 := execInstrBr s2 (.SUB .x18 .x0 .x18)
    have run3 : BRun regions image s2 s3 1 := oneStep 35 (.SUB .x18 .x0 .x18) pc2 rfl rfl rfl
    have pc3 : s3.pc = pcWord 36 := by simp [s3,execInstrBr,pc2,pcWord]

    have e : oriented u v = neg v := if_pos negative
    refine ⟨s3,run1.thenDo run2 |>.thenDo run3,⟨pc3,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp [s3,s2,s1eq,execInstrBr,e,pack_neg,pack,neg,norm,dot,pow_two,h.ux,h.vx,h.un,h.vn,h.dp,h.dst,h.flag] <;> try (congr 1 <;> ring)
  · have s1eq : s1 = s.setPC (s.pc + signExtend13 12) := by
      simp only [s1,execInstrBr,zeroReg,cmp,negative,decide_false,not_false_eq_true,ite_true] <;> simp
    have pc1 : s1.pc = pcWord 36 := by simp [s1eq,h.pc,pcWord,signExtend13]
    have e : oriented u v = v := if_neg negative
    refine ⟨s1,run1.mono (by decide),⟨pc1,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp [s1eq,execInstrBr,e,h.ux,h.vx,h.un,h.vn,h.dp,h.dst,h.flag]

/- Straight-line part of body B.  Everything is computed before the test, so
the loop closes with a single backward `BLT` and the two exits of this body
cost the same. -/
set_option maxHeartbeats 1500000 in
private theorem reduceB {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPairB s 36 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap)
    (hn : 0 < norm u) (hd : 0 ≤ dot u v)
    (hred : norm (red u v (quotient u v)) ≤ cap) :
    ∃ t, if norm (red u v (quotient u v)) < norm u
      then BRun regions image s t 17 ∧ AtPair t 19 (red u v (quotient u v)) u
      else BRun regions image s t 17 ∧ AtOutputB t u := by
  let w := red u v (quotient u v)
  have sh : word (norm u) >>> (1:Nat) = word (norm u/2) :=
    wshiftHalf hn.le (by unfold cap at hu; omega)
  have div_eq := halfDivWord hu hv hn hd
  let s1 := execInstrBr s (.SRLI .x26 .x23 1)
  have run1 : BRun regions image s s1 1 := oneStep 36 (.SRLI .x26 .x23 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 37 := by simp [s1,execInstrBr,h.pc,pcWord]
  let s2 := execInstrBr s1 (.ADD .x26 .x25 .x26)
  have run2 : BRun regions image s1 s2 1 := oneStep 37 (.ADD .x26 .x25 .x26) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 38 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.DIVU .x26 .x26 .x23)
  have run3 : BRun regions image s2 s3 4 := oneStep 38 (.DIVU .x26 .x26 .x23) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 39 := by simp [s3,execInstrBr,pc2,pcWord]
  let s4 := execInstrBr s3 (.MUL .x27 .x26 .x23)
  have run4 : BRun regions image s3 s4 2 := oneStep 39 (.MUL .x27 .x26 .x23) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 40 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.SUB .x24 .x25 .x27)
  have run5 : BRun regions image s4 s5 1 := oneStep 40 (.SUB .x24 .x25 .x27) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 41 := by simp [s5,execInstrBr,pc4,pcWord]
  let s6 := execInstrBr s5 (.ADD .x27 .x25 .x24)
  have run6 : BRun regions image s5 s6 1 := oneStep 41 (.ADD .x27 .x25 .x24) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 42 := by simp [s6,execInstrBr,pc5,pcWord]
  let s7 := execInstrBr s6 (.MUL .x27 .x26 .x27)
  have run7 : BRun regions image s6 s7 2 := oneStep 42 (.MUL .x27 .x26 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 43 := by simp [s7,execInstrBr,pc6,pcWord]
  let s8 := execInstrBr s7 (.SUB .x22 .x22 .x27)
  have run8 : BRun regions image s7 s8 1 := oneStep 43 (.SUB .x22 .x22 .x27) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 44 := by simp [s8,execInstrBr,pc7,pcWord]
  let s9 := execInstrBr s8 (.MUL .x27 .x26 .x20)
  have run9 : BRun regions image s8 s9 2 := oneStep 44 (.MUL .x27 .x26 .x20) pc8 rfl rfl rfl
  have pc9 : s9.pc = pcWord 45 := by simp [s9,execInstrBr,pc8,pcWord]
  let s10 := execInstrBr s9 (.SUB .x18 .x18 .x27)
  have run10 : BRun regions image s9 s10 1 := oneStep 45 (.SUB .x18 .x18 .x27) pc9 rfl rfl rfl
  have pc10 : s10.pc = pcWord 46 := by simp [s10,execInstrBr,pc9,pcWord]

  have qreg : s3.getReg .x26 = word (quotient u v) := by
    simp [s3,s2,s1,execInstrBr,h.un,h.dp,sh,div_eq]
  have dotreg : s10.getReg .x24 = word (dot u w) := by
    simp [s10,s9,s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.un,h.dp,sh,div_eq,w,red_dot]
  have normreg : s10.getReg .x22 = word (norm w) := by
    simp [s10,s9,s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.vn,h.un,h.dp,sh,div_eq,w,red_norm]
    congr 1 <;> ring
  have packreg : s10.getReg .x18 = word (pack w) := by
    simp [s10,s9,s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.ux,h.vx,h.un,h.dp,sh,div_eq,w,pack_red]
  have unreg : s10.getReg .x23 = word (norm u) := by
    simp [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,execInstrBr,h.un]
  have cmp : BitVec.slt (s10.getReg .x22) (s10.getReg .x23) = decide (norm w < norm u) := by
    rw [normreg,unreg,wcmp (norm_fit hred) (norm_fit hu)]
  let s11 := execInstrBr s10 (.BLT .x22 .x23 (-108))
  have run11 : BRun regions image s10 s11 1 := oneStep 46 (.BLT .x22 .x23 (-108)) pc10 rfl rfl rfl
  change ∃ t, if norm w < norm u then _ else _
  refine ⟨s11,?_⟩
  have runs : BRun regions image s s11 17 :=
    run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11
  by_cases shorter : norm w < norm u
  · have s11eq : s11 = s10.setPC (s10.pc+signExtend13 (-108)) := by
      simp only [s11,execInstrBr,cmp,shorter,decide_true,ite_true]
    have pc11 : s11.pc = pcWord 19 := by simp [s11eq,pc10,pcWord,signExtend13]
    rw [if_pos shorter]
    refine ⟨runs,⟨pc11,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp [s11eq,packreg,normreg,dotreg,s10,s9,s8,s7,s6,s5,s4,qreg,s3,s2,s1,execInstrBr,h.ux,h.vx,h.un,h.vn,h.dp,h.dst,h.flag,sh,div_eq,w,pack_red,red_dot,red_norm,swap_dot] <;> try (congr 1 <;> ring)
    all_goals simp [norm,dot,pack,pow_two] <;> ring
  · have s11eq : s11 = s10.setPC (s10.pc+4) := by
      simp only [s11,execInstrBr,cmp,shorter,decide_false,ite_false] <;> simp
    have pc11 : s11.pc = pcWord 47 := by simp [s11eq,pc10,pcWord]
    rw [if_neg shorter]
    refine ⟨runs,⟨pc11,?_,?_,?_⟩⟩
    all_goals simp [s11eq,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,execInstrBr,h.ux,h.dst,h.flag]

private theorem bodyB {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPairB s 33 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) :
    ∃ t, if norm (reduced u v) < norm u
      then BRun regions image s t 20 ∧ AtPair t 19 (reduced u v) u
      else BRun regions image s t 20 ∧ AtOutputB t u := by
  obtain ⟨s1,r1,h1⟩ := orientB h hu hv
  obtain ⟨t,r2⟩ := reduceB h1 hu (by rw [orient_norm]; exact hv) hn
    (by rw [orient_dot]; positivity) ((reduced_norm hn).trans hv)
  change if norm (reduced u v) < norm u then _ else _ at r2
  by_cases shorter : norm (reduced u v) < norm u
  · rw [if_pos shorter] at r2
    exact ⟨t,by rw [if_pos shorter]; exact ⟨r1.thenDo r2.1,r2.2⟩⟩
  · rw [if_neg shorter] at r2
    exact ⟨t,by rw [if_neg shorter]; exact ⟨r1.thenDo r2.1,r2.2⟩⟩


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

private abbrev AtLoop (s : State) (u v : V) : Prop := AtPair s 19 u v ∨ AtPairB s 33 u v
private abbrev AtOut (s : State) (u : V) : Prop := AtOutput s u ∨ AtOutputB s u

/-- One pass of the unrolled loop, from whichever of the two bodies the machine
is in.  Every pass costs 20 cycles: body B computes before it tests, so the single
backward branch that closes the loop is paid on each exit alike. -/
private theorem iteration {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtLoop s u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) :
    ∃ t, if norm (reduced u v) < norm u
      then BRun regions image s t 20 ∧ AtLoop t (reduced u v) u
      else BRun regions image s t 20 ∧ AtOut t u := by
  rcases h with h | h
  · obtain ⟨t,r⟩ := bodyA h hu hv hn
    refine ⟨t,?_⟩
    by_cases shorter : norm (reduced u v) < norm u
    · rw [if_pos shorter] at r ⊢
      exact ⟨r.1.mono (by decide),Or.inr r.2⟩
    · rw [if_neg shorter] at r ⊢
      exact ⟨r.1.mono (by decide),Or.inl r.2⟩
  · obtain ⟨t,r⟩ := bodyB h hu hv hn
    refine ⟨t,?_⟩
    by_cases shorter : norm (reduced u v) < norm u
    · rw [if_pos shorter] at r ⊢
      exact ⟨r.1,Or.inl r.2⟩
    · rw [if_neg shorter] at r ⊢
      exact ⟨r.1,Or.inr r.2⟩


private structure Finished (a b u v : V) : Prop where
  lat : SameLat a b u v
  order : norm u ≤ norm v
  sizeReduced : 2 * |dot u v| ≤ norm u
  normBound : norm u ≤ cap
/-- For two consecutive continuing reductions, the potential 6*N(v)+N(u)+5*|p|
decreases by a factor at least 29/5. The threshold 53 excludes a continuing
pass because the reduced vector is nonzero and the squared norms are integral.
The final (non-continuing) pass costs at most 20 cycles. -/
private theorem knownLoop {regions : MemoryRegions} (a b : V) (hdet : det a b ≠ 0)
    (k : Nat) (s : State) (u v : V) (h : AtLoop s u v)
    (lat : SameLat a b u v) (order : norm u ≤ norm v)
    (prev : 2*|dot u v| ≤ norm v) (capv : norm v ≤ cap)
    (exp : (5:Int)^k * potential u v < 53*(29:Int)^k) :
    ∃ t x y, BRun regions image s t (20*k+20) ∧ AtOut t x ∧ Finished a b x y := by
  induction k generalizing s u v with
  | zero =>
    have hn := norm_pos (lat.nonzero hdet)
    have capu := order.trans capv
    obtain ⟨t,hnext⟩ := iteration h capu capv hn
    let w := reduced u v
    have hd := reduced_dot (v:=v) hn
    change 2*|dot u w| ≤ norm u at hd
    have newlat : SameLat a b u w := lat.updated
    have hw := norm_pos (newlat.swapped.nonzero hdet)
    by_cases shorter : norm w < norm u
    · have shr := potential_min hn order prev shorter hw
      norm_num at exp
      omega
    · change (if norm w < norm u then BRun regions image s t 20 ∧ AtLoop t w u else BRun regions image s t 20 ∧ AtOut t u) at hnext
      rw [if_neg shorter] at hnext
      obtain ⟨run,hnext⟩ := hnext
      exact ⟨t,u,w,run.mono (by omega),hnext,⟨newlat,by omega,hd,capu⟩⟩
  | succ k ih =>
    have hn := norm_pos (lat.nonzero hdet)
    have capu := order.trans capv
    obtain ⟨t,hnext⟩ := iteration h capu capv hn
    let w := reduced u v
    have hd := reduced_dot (v:=v) hn
    change 2*|dot u w| ≤ norm u at hd
    have newlat : SameLat a b u w := lat.updated
    have hw := norm_pos (newlat.swapped.nonzero hdet)
    by_cases shorter : norm w < norm u
    · change (if norm w < norm u then BRun regions image s t 20 ∧ AtLoop t w u else BRun regions image s t 20 ∧ AtOut t u) at hnext
      rw [if_pos shorter] at hnext
      obtain ⟨run,hs⟩ := hnext
      by_cases nextShorter : norm (reduced w u) < norm w
      · have pot := potential_shrink hn order prev shorter hw nextShorter
        change 29*potential w u ≤ 5*potential u v at pot
        have mul := mul_le_mul_of_nonneg_left pot (show 0 ≤ (5:Int)^k by positivity)
        rw [pow_succ,pow_succ] at exp
        have en : (5:Int)^k * potential w u < 53*(29:Int)^k := by
          nlinarith only [mul,exp]
        obtain ⟨finish,x,y,rr,hr,quality⟩ := ih t w u hs newlat.swapped
          shorter.le (by rw [swap_dot]; exact hd) capu en
        exact ⟨finish,x,y,(run.thenDo rr).mono (by omega),hr,quality⟩
      · obtain ⟨finish,hr⟩ := iteration hs (shorter.le.trans capu) capu hw
        rw [if_neg nextShorter] at hr
        obtain ⟨rr,hr⟩ := hr
        have d := reduced_dot (v:=u) hw
        exact ⟨finish,w,reduced w u,(run.thenDo rr).mono (by omega),hr,
          ⟨newlat.swapped.updated,by omega,d,shorter.le.trans capu⟩⟩
    · change (if norm w < norm u then BRun regions image s t 20 ∧ AtLoop t w u else BRun regions image s t 20 ∧ AtOut t u) at hnext
      rw [if_neg shorter] at hnext
      obtain ⟨run,hnext⟩ := hnext
      exact ⟨t,u,w,run.mono (by omega),hnext,⟨newlat,by omega,hd,capu⟩⟩

private theorem firstLoop {regions : MemoryRegions} {a b u v : V} {s : State}
    (hdet : det a b ≠ 0) (h : AtLoop s u v) (lat : SameLat a b u v)
    (capu : norm u < cap) (capv : norm v < cap) :
    ∃ t x y, BRun regions image s t 300 ∧ AtOut t x ∧ Finished a b x y := by
  have hn := norm_pos (lat.nonzero hdet)
  obtain ⟨t,hnext⟩ := iteration h capu.le capv.le hn
  let w := reduced u v
  have hd := reduced_dot (v:=v) hn
  change 2*|dot u w| ≤ norm u at hd
  have newlat : SameLat a b u w := lat.updated
  by_cases shorter : norm w < norm u
  · change (if norm w < norm u then BRun regions image s t 20 ∧ AtLoop t w u else BRun regions image s t 20 ∧ AtOut t u) at hnext
    rw [if_pos shorter] at hnext
    obtain ⟨run,hs⟩ := hnext
    have en : (5:Int)^13 * potential w u < 53*(29:Int)^13 := by
      have hdot : 2*|dot w u| ≤ norm u := by rw [swap_dot]; exact hd
      unfold potential cap at *
      norm_num
      omega
    obtain ⟨finish,x,y,rr,hr,quality⟩ := knownLoop a b hdet 13 t w u hs newlat.swapped
      shorter.le (by rw [swap_dot]; exact hd) capu.le en
    exact ⟨finish,x,y,(run.thenDo rr).mono (by decide),hr,quality⟩
  · change (if norm w < norm u then BRun regions image s t 20 ∧ AtLoop t w u else BRun regions image s t 20 ∧ AtOut t u) at hnext
    rw [if_neg shorter] at hnext
    obtain ⟨run,hnext⟩ := hnext
    exact ⟨t,u,w,run.mono (by decide),hnext,⟨newlat,by omega,hd,capu.le⟩⟩

private abbrev regions2 := dimensionRegions 2 2 image 4320 107457 100000
private def regions1 (p : Nat) := dimensionRegions p 1 image 4320 107457 100000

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
    (pc : t.pc = pcWord 54) (halt : t.getReg .x5 = 1) (status : t.getReg .x10 = 0) :
    ∃ c ≤ W, execute image W s (some regions) = ⟨.success,t,c⟩ := by
  obtain ⟨steps,cycles,hs,hc,trace⟩ := run
  have hh := trace.halt_success (fetch_of_code image t 54 (.base .ECALL) (by decide) pc rfl)
    halt status (W-steps-1)
  rw [show steps + (W-steps-1+1) = W by omega] at hh
  exact ⟨cycles+1,by omega,hh⟩


private theorem entry2 {s : State} {a b : V}
    (pc : s.pc = pcWord 0) (ptr : s.getReg .x10 = 0x200000)
    (dst : s.getReg .x11 = 0x200028) (dim : s.getReg .x12 = 2)
    (m1 : s.getMem 0x200008 = word a.1) (m2 : s.getMem 0x200010 = word b.1)
    (m3 : s.getMem 0x200018 = word a.2) (m4 : s.getMem 0x200020 = word b.2) :
    ∃ t, BRun regions2 image s t 25 ∧ AtPair t 19 a b := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have run1 : BRun regions2 image s s1 1 := oneStep 0 (.ADDI .x5 .x0 1) pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 1 := by simp [s1,execInstrBr,pc,pcWord]
  let s2 := execInstrBr s1 (.LD .x19 .x10 8)
  have run2 : BRun regions2 image s1 s2 1 := loadStep (regions := regions2) 1 .x19 .x10 8 0x200008 pc1 rfl
    (by simp [s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc2 : s2.pc = pcWord 2 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.BEQ .x12 .x5 200)
  have run3 : BRun regions2 image s2 s3 1 := oneStep 2 (.BEQ .x12 .x5 200) pc2 rfl rfl rfl
  have s3eq : s3 = s2.setPC (s2.pc+4) := by
    have d : s2.getReg .x12 = 2 := by simp [s2,s1,execInstrBr,dim]
    have f : s2.getReg .x5 = 1 := by simp [s2,s1,execInstrBr,signExtend12]
    simp [s3,execInstrBr,d,f]
  have pc3 : s3.pc = pcWord 3 := by simp [s3eq,pc2,pcWord]
  let s4 := execInstrBr s3 (.LD .x18 .x10 24)
  have run4 : BRun regions2 image s3 s4 1 := loadStep (regions := regions2) 3 .x18 .x10 24 0x200018 pc3 rfl
    (by simp [s3eq,s2,s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc4 : s4.pc = pcWord 4 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.LD .x20 .x10 16)
  have run5 : BRun regions2 image s4 s5 1 := loadStep (regions := regions2) 4 .x20 .x10 16 0x200010 pc4 rfl
    (by simp [s4,s3eq,s2,s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc5 : s5.pc = pcWord 5 := by simp [s5,execInstrBr,pc4,pcWord]
  let s6 := execInstrBr s5 (.LD .x21 .x10 32)
  have run6 : BRun regions2 image s5 s6 1 := loadStep (regions := regions2) 5 .x21 .x10 32 0x200020 pc5 rfl
    (by simp [s5,s4,s3eq,s2,s1,execInstrBr,ptr,signExtend12]) (by decide) (by decide)
  have pc6 : s6.pc = pcWord 6 := by simp [s6,execInstrBr,pc5,pcWord]
  let s7 := execInstrBr s6 (.MUL .x22 .x19 .x19)
  have run7 : BRun regions2 image s6 s7 2 := oneStep 6 (.MUL .x22 .x19 .x19) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 7 := by simp [s7,execInstrBr,pc6,pcWord]
  let s8 := execInstrBr s7 (.MUL .x23 .x18 .x18)
  have run8 : BRun regions2 image s7 s8 2 := oneStep 7 (.MUL .x23 .x18 .x18) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 8 := by simp [s8,execInstrBr,pc7,pcWord]
  let s9 := execInstrBr s8 (.ADD .x22 .x22 .x23)
  have run9 : BRun regions2 image s8 s9 1 := oneStep 8 (.ADD .x22 .x22 .x23) pc8 rfl rfl rfl
  have pc9 : s9.pc = pcWord 9 := by simp [s9,execInstrBr,pc8,pcWord]
  let s10 := execInstrBr s9 (.MUL .x23 .x20 .x20)
  have run10 : BRun regions2 image s9 s10 2 := oneStep 9 (.MUL .x23 .x20 .x20) pc9 rfl rfl rfl
  have pc10 : s10.pc = pcWord 10 := by simp [s10,execInstrBr,pc9,pcWord]
  let s11 := execInstrBr s10 (.MUL .x24 .x21 .x21)
  have run11 : BRun regions2 image s10 s11 2 := oneStep 10 (.MUL .x24 .x21 .x21) pc10 rfl rfl rfl
  have pc11 : s11.pc = pcWord 11 := by simp [s11,execInstrBr,pc10,pcWord]
  let s12 := execInstrBr s11 (.ADD .x23 .x23 .x24)
  have run12 : BRun regions2 image s11 s12 1 := oneStep 11 (.ADD .x23 .x23 .x24) pc11 rfl rfl rfl
  have pc12 : s12.pc = pcWord 12 := by simp [s12,execInstrBr,pc11,pcWord]
  let s13 := execInstrBr s12 (.MUL .x24 .x19 .x20)
  have run13 : BRun regions2 image s12 s13 2 := oneStep 12 (.MUL .x24 .x19 .x20) pc12 rfl rfl rfl
  have pc13 : s13.pc = pcWord 13 := by simp [s13,execInstrBr,pc12,pcWord]
  let s14 := execInstrBr s13 (.MUL .x25 .x18 .x21)
  have run14 : BRun regions2 image s13 s14 2 := oneStep 13 (.MUL .x25 .x18 .x21) pc13 rfl rfl rfl
  have pc14 : s14.pc = pcWord 14 := by simp [s14,execInstrBr,pc13,pcWord]
  let s15 := execInstrBr s14 (.ADD .x24 .x24 .x25)
  have run15 : BRun regions2 image s14 s15 1 := oneStep 14 (.ADD .x24 .x24 .x25) pc14 rfl rfl rfl
  have pc15 : s15.pc = pcWord 15 := by simp [s15,execInstrBr,pc14,pcWord]
  let s16 := execInstrBr s15 (.SLLI .x18 .x18 32)
  have run16 : BRun regions2 image s15 s16 1 := oneStep 15 (.SLLI .x18 .x18 32) pc15 rfl rfl rfl
  have pc16 : s16.pc = pcWord 16 := by simp [s16,execInstrBr,pc15,pcWord]
  let s17 := execInstrBr s16 (.ADD .x18 .x18 .x19)
  have run17 : BRun regions2 image s16 s17 1 := oneStep 16 (.ADD .x18 .x18 .x19) pc16 rfl rfl rfl
  have pc17 : s17.pc = pcWord 17 := by simp [s17,execInstrBr,pc16,pcWord]
  let s18 := execInstrBr s17 (.SLLI .x21 .x21 32)
  have run18 : BRun regions2 image s17 s18 1 := oneStep 17 (.SLLI .x21 .x21 32) pc17 rfl rfl rfl
  have pc18 : s18.pc = pcWord 18 := by simp [s18,execInstrBr,pc17,pcWord]
  let s19 := execInstrBr s18 (.ADD .x20 .x20 .x21)
  have run19 : BRun regions2 image s18 s19 1 := oneStep 18 (.ADD .x20 .x20 .x21) pc18 rfl rfl rfl
  have pc19 : s19.pc = pcWord 19 := by simp [s19,execInstrBr,pc18,pcWord]

  refine ⟨s19,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15 |>.thenDo run16 |>.thenDo run17 |>.thenDo run18 |>.thenDo run19,⟨pc19,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals
    change s.getMem 2097160#64 = word a.1 at m1
    change s.getMem 2097168#64 = word b.1 at m2
    change s.getMem 2097176#64 = word a.2 at m3
    change s.getMem 2097184#64 = word b.2 at m4
    simp [s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3eq,s2,s1,execInstrBr,
      ptr,dst,m1,m2,m3,m4,norm,dot,pow_two,signExtend12,wordShiftLeft32,pack]
  exact congrArg word (add_comm (4294967296 * a.2) a.1)




/- Both unrolled exits meet here, with the answer packed in x18: unpack the
two limbs and store them. -/
set_option maxHeartbeats 1000000 in
private theorem outputCore {s : State} {u : V} (hpc : s.pc = pcWord 48)
    (hux : s.getReg .x18 = word (pack u)) (hdst : s.getReg .x11 = 0x200028)
    (hflag : s.getReg .x5 = 1) (hu : norm u ≤ cap) :
    ∃ t, BRun regions2 image s t 6 ∧ t.pc = pcWord 54 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200028 = word u.1 ∧ t.getMem 0x200030 = word u.2 := by
  let s1 := execInstrBr s (.ADDIW .x19 .x18 0)
  have run1 : BRun regions2 image s s1 1 := oneStep 48 (.ADDIW .x19 .x18 0) hpc rfl rfl rfl
  have pc1 : s1.pc = pcWord 49 := by simp [s1,execInstrBr,hpc,pcWord]
  let s2 := execInstrBr s1 (.SUB .x20 .x18 .x19)
  have run2 : BRun regions2 image s1 s2 1 := oneStep 49 (.SUB .x20 .x18 .x19) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 50 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.SRAI .x20 .x20 32)
  have run3 : BRun regions2 image s2 s3 1 := oneStep 50 (.SRAI .x20 .x20 32) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 51 := by simp [s3,execInstrBr,pc2,pcWord]

  have low : s1.getReg .x19 = word u.1 := by
    simp [s1,execInstrBr,hux,signExtend12,unpackLow u hu]
  have high : s3.getReg .x20 = word u.2 := by
    simp [s3,s2,execInstrBr,low,s1,hux,signExtend12,unpackLow u hu,unpackHigh u hu]
  let s4 := execInstrBr s3 (.SD .x11 .x20 8)
  have run4 : BRun regions2 image s3 s4 1 := storeStep (regions := regions2) 51 .x11 .x20 8 0x200030 pc3 rfl
    (by simp [s3,s2,s1,execInstrBr,hdst,signExtend12]) (by decide) (by decide)
  have pc4 : s4.pc = pcWord 52 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.SD .x11 .x19 0)
  have run5 : BRun regions2 image s4 s5 1 := storeStep (regions := regions2) 52 .x11 .x19 0 0x200028 pc4 rfl
    (by simp [s4,s3,s2,s1,execInstrBr,hdst,signExtend12]) (by decide) (by decide)
  have pc5 : s5.pc = pcWord 53 := by simp [s5,execInstrBr,pc4,pcWord]
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have run6 : BRun regions2 image s5 s6 1 := oneStep 53 (.ADDI .x10 .x0 0) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 54 := by simp [s6,execInstrBr,pc5,pcWord]

  refine ⟨s6,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6,pc6,?_,?_,?_,?_⟩
  all_goals simp [s6,s5,s4,high,s3,s2,low,s1,execInstrBr,hux,hdst,hflag,signExtend12,unpackLow u hu,unpackHigh u hu]

/-- Body B's exit first moves its packed answer into x18, one instruction. -/
private theorem output2 {s : State} {u : V} (h : AtOut s u) (hu : norm u ≤ cap) :
    ∃ t, BRun regions2 image s t 7 ∧ t.pc = pcWord 54 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200028 = word u.1 ∧ t.getMem 0x200030 = word u.2 := by
  rcases h with h | h
  · obtain ⟨t,r,rest⟩ := outputCore h.pc h.ux h.dst h.flag hu
    exact ⟨t,r.mono (by decide),rest⟩
  · let s1 := execInstrBr s (.ADDI .x18 .x20 0)
    have run1 : BRun regions2 image s s1 1 := oneStep 47 (.ADDI .x18 .x20 0) h.pc rfl rfl rfl
    have pc1 : s1.pc = pcWord 48 := by simp [s1,execInstrBr,h.pc,pcWord]
    obtain ⟨t,r,rest⟩ := outputCore pc1
      (by simp [s1,execInstrBr,h.ux,signExtend12])
      (by simp [s1,execInstrBr,h.dst]) (by simp [s1,execInstrBr,h.flag]) hu
    exact ⟨t,run1.thenDo r,rest⟩

private theorem entry1 {s : State} (p : Nat) (hp : p=1 ∨ p=2) (a : Int)
    (pc : s.pc = pcWord 0) (ptr : s.getReg .x10 = 0x200000)
    (dst : s.getReg .x11 = 0x200010) (dim : s.getReg .x12 = 1)
    (m1 : s.getMem 0x200008 = word a) :
    ∃ t, BRun (regions1 p) image s t 5 ∧ t.pc = pcWord 54 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200010 = word a := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have run1 : BRun (regions1 p) image s s1 1 := oneStep 0 (.ADDI .x5 .x0 1) pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 1 := by simp [s1,execInstrBr,pc,pcWord]
  let s2 := execInstrBr s1 (.LD .x19 .x10 8)
  have run2 : BRun (regions1 p) image s1 s2 1 := loadStep (regions := regions1 p) 1 .x19 .x10 8 0x200008 pc1 rfl
    (by simp [s1,execInstrBr,ptr,signExtend12]) (by rcases hp with rfl|rfl <;> decide) (by decide)
  have pc2 : s2.pc = pcWord 2 := by simp [s2,execInstrBr,pc1,pcWord]
  let s3 := execInstrBr s2 (.BEQ .x12 .x5 200)
  have run3 : BRun (regions1 p) image s2 s3 1 := oneStep 2 (.BEQ .x12 .x5 200) pc2 rfl rfl rfl
  have s3eq : s3 = s2.setPC (s2.pc+signExtend13 200) := by
    have d : s2.getReg .x12 = 1 := by simp [s2,s1,execInstrBr,dim]
    have f : s2.getReg .x5 = 1 := by simp [s2,s1,execInstrBr,signExtend12]
    simp [s3,execInstrBr,d,f]
  have pc3 : s3.pc = pcWord 52 := by simp [s3eq,pc2,pcWord,signExtend13]
  let s4 := execInstrBr s3 (.SD .x11 .x19 0)
  have run4 : BRun (regions1 p) image s3 s4 1 := storeStep (regions := regions1 p) 52 .x11 .x19 0 0x200010 pc3 rfl
    (by simp [s3eq,s2,s1,execInstrBr,dst,signExtend12])
    (by rcases hp with rfl|rfl <;> decide) (by decide)
  have pc4 : s4.pc = pcWord 53 := by simp [s4,execInstrBr,pc3,pcWord]
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)
  have run5 : BRun (regions1 p) image s4 s5 1 := oneStep 53 (.ADDI .x10 .x0 0) pc4 rfl rfl rfl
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
    let result := execute image 333 (riscvDimensionInitial 2 image B 4320 107457 100000) (some regions2)
    result.exit = .success ∧ HermiteShortVector 107457 100000 B (riscvDimensionOutput 2 2 107457 100000 result.state) ∧
      result.cycles ≤ 333 ∧
      (∀ w : Vector 2, InLattice B w → w ≠ 0 →
        squaredNorm (riscvDimensionOutput 2 2 107457 100000 result.state) ≤ squaredNorm w) := by
  let s := riscvDimensionInitial 2 image B 4320 107457 100000
  have m1 : s.getMem 0x200008 = word (first B).1 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 4320 107457 100000 0 0 0 (by decide)
  have m2 : s.getMem 0x200010 = word (second B).1 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 4320 107457 100000 0 1 0 (by decide)
  have m3 : s.getMem 0x200018 = word (first B).2 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 4320 107457 100000 1 0 0 (by decide)
  have m4 : s.getMem 0x200020 = word (second B).2 :=
    dimensionInitial_limb (p:=2) (k:=2) (by decide) (by decide) image B 4320 107457 100000 1 1 0 (by decide)
  obtain ⟨t,rentry,h⟩ := entry2 (s:=s) rfl rfl rfl rfl m1 m2 m3 m4
  obtain ⟨ha,hb⟩ := input_norms B input
  have hdet : det (first B) (second B) ≠ 0 := by rw [det_basis]; exact input.1
  have lat : SameLat (first B) (second B) (first B) (second B) :=
    ⟨combo_first _ _,combo_second _ _,rfl,fun _ => Iff.rfl⟩
  obtain ⟨tf,x,y,rloop,hf,quality⟩ := firstLoop hdet (Or.inl h) lat ha hb
  obtain ⟨tout,rout,hpc,hflag,hstatus,mx,my⟩ := output2 hf quality.normBound
  obtain ⟨c,hc,he⟩ := finishRun (rentry.thenDo rloop |>.thenDo rout) (W:=333) (by decide) hpc hflag hstatus
  change (execute image 333 s (some regions2)).exit = .success ∧ _ ∧ _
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
    let result := execute image 333 (riscvDimensionInitial p image B 4320 107457 100000) (some (regions1 p))
    result.exit = .success ∧ HermiteShortVector 107457 100000 B (riscvDimensionOutput p 1 107457 100000 result.state) ∧
      result.cycles ≤ 333 := by
  let s := riscvDimensionInitial p image B 4320 107457 100000
  have hwidth : inputLimbs p = 1 := by rcases hp with rfl|rfl <;> decide
  have hp2 : p ≤ 1024 := by omega
  have hk : 1 ≤ p := by omega
  have m1 : s.getMem 0x200008 = word (B 0 0) := by
    have hh := dimensionInitial_limb hp2 hk image B 4320 107457 100000 0 0 0 (by omega : 0 < inputLimbs p)
    simp only [hwidth, Nat.mul_one, Nat.zero_mul, Nat.zero_add, signedLimb] at hh
    exact hh
  have dst : s.getReg .x11 = 0x200010 := by rcases hp with rfl|rfl <;> rfl
  obtain ⟨tout,run,hpc,hflag,hstatus,mem⟩ := entry1 (s:=s) p hp (B 0 0) rfl rfl dst rfl m1
  obtain ⟨c,hc,he⟩ := finishRun run (W:=333) (by decide) hpc hflag hstatus
  change (execute image 333 s (some (regions1 p))).exit = .success ∧ _ ∧ _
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
def cycleBound : Nat := 333
def spaceBound : Nat := 4320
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
