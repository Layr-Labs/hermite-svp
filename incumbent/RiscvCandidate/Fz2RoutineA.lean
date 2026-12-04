import RiscvCandidate.FzCode2
import RiscvCandidate.FzRoutineD

/-!
Mid fused later-row routine (`R4`, image words 3944..4176), part A: the two 256-bit products,
their signed combination, and the Hensel-step arithmetic.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- add with carry-in `c ≤ 1`: `s2 = a + b + c`, carry-out `cb ||| ca`. -/
theorem adc (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    let s1 := a + b
    let ca := (if BitVec.ult s1 b then (1 : BitVec 64) else 0)
    let s2 := s1 + c
    let cb := (if BitVec.ult s2 c then (1 : BitVec 64) else 0)
    s2.toNat + (cb ||| ca).toNat * 2 ^ 64 = a.toNat + b.toNat + c.toNat ∧ (cb ||| ca).toNat ≤ 1 := by
  intro s1 ca s2 cb
  have := a.isLt; have := b.isLt
  have e1 : s1.toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have e2 : s2.toNat = (s1.toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have va : ca.toNat = if s1.toNat < b.toNat then 1 else 0 := by
    simp only [ca, BitVec.ult]; split <;> simp_all
  have vb : cb.toNat = if s2.toNat < c.toNat then 1 else 0 := by
    simp only [cb, BitVec.ult]; split <;> simp_all
  have vo : (cb ||| ca).toNat = cb.toNat + ca.toNat := by
    rw [BitVec.toNat_or, vb, va]
    by_cases x : s2.toNat < c.toNat <;> by_cases y : s1.toNat < b.toNat <;> simp only [x, y, if_true, if_false]
    · exfalso; rw [e2, e1] at x; rw [e1] at y; omega
    all_goals rfl
  rw [vo, va, vb, e2, e1]
  constructor <;> split <;> split <;> omega

/-- subtract with borrow-in `c ≤ 1`: `d = a - b - c`, borrow-out `ba ||| bb`. -/
theorem sbb (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    let ba := (if BitVec.ult a b then (1 : BitVec 64) else 0)
    let d1 := a - b
    let bb := (if BitVec.ult d1 c then (1 : BitVec 64) else 0)
    let d2 := d1 - c
    d2.toNat + b.toNat + c.toNat = a.toNat + (ba ||| bb).toNat * 2 ^ 64 ∧ (ba ||| bb).toNat ≤ 1 := by
  intro ba d1 bb d2
  have := a.isLt; have := b.isLt
  have e1 : d1.toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by simp only [d1, BitVec.toNat_sub]; omega
  have e2 : d2.toNat = (d1.toNat + (2 ^ 64 - c.toNat)) % 2 ^ 64 := by simp only [d2, BitVec.toNat_sub]; omega
  have va : ba.toNat = if a.toNat < b.toNat then 1 else 0 := by
    simp only [ba, BitVec.ult]; split <;> simp_all
  have vb : bb.toNat = if d1.toNat < c.toNat then 1 else 0 := by
    simp only [bb, BitVec.ult]; split <;> simp_all
  have vo : (ba ||| bb).toNat = ba.toNat + bb.toNat := by
    rw [BitVec.toNat_or, vb, va]
    by_cases x : a.toNat < b.toNat <;> by_cases y : d1.toNat < c.toNat <;> simp only [x, y, if_true, if_false]
    · exfalso; rw [e1] at y; omega
    all_goals rfl
  rw [vo, va, vb, e2, e1]
  constructor <;> split <;> split <;> omega


theorem addc (a b : BitVec 64) :
    (a + b).toNat + (if BitVec.ult (a + b) b then (1 : BitVec 64) else 0).toNat * 2 ^ 64 = a.toNat + b.toNat ∧
    (if BitVec.ult (a + b) b then (1 : BitVec 64) else 0).toNat ≤ 1 := by
  simp only [BitVec.ult, BitVec.toNat_add]; have := a.isLt; have := b.isLt
  split <;> simp_all <;> omega

theorem subb (a b : BitVec 64) :
    (a - b).toNat + b.toNat = a.toNat + (if BitVec.ult a b then (1 : BitVec 64) else 0).toNat * 2 ^ 64 ∧
    (if BitVec.ult a b then (1 : BitVec 64) else 0).toNat ≤ 1 := by
  simp only [BitVec.ult, BitVec.toNat_sub]; have := a.isLt; have := b.isLt
  split <;> simp_all <;> omega

theorem add256 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    let s0 := a0 + b0
    let c0 := (if BitVec.ult (a0 + b0) b0 then (1 : BitVec 64) else 0)
    let t1 := a1 + b1
    let d1 := (if BitVec.ult t1 b1 then (1 : BitVec 64) else 0)
    let s1 := t1 + c0
    let e1 := (if BitVec.ult s1 c0 then (1 : BitVec 64) else 0)
    let c1 := e1 ||| d1
    let t2 := a2 + b2
    let d2 := (if BitVec.ult t2 b2 then (1 : BitVec 64) else 0)
    let s2 := t2 + c1
    let e2 := (if BitVec.ult s2 c1 then (1 : BitVec 64) else 0)
    let c2 := e2 ||| d2
    let t3 := a3 + b3
    let d3 := (if BitVec.ult t3 b3 then (1 : BitVec 64) else 0)
    let s3 := t3 + c2
    let e3 := (if BitVec.ult s3 c2 then (1 : BitVec 64) else 0)
    let c3 := e3 ||| d3
    s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 + c3.toNat * 2 ^ 256 =
      (a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192) +
      (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192) ∧ c3.toNat ≤ 1 := by
  intro s0 c0 t1 d1 s1 e1 c1 t2 d2 s2 e2 c2 t3 d3 s3 e3 c3
  have h0 : s0.toNat + c0.toNat * 2 ^ 64 = a0.toNat + b0.toNat := (addc a0 b0).1
  have k0 : c0.toNat ≤ 1 := (addc a0 b0).2
  have h1 : s1.toNat + c1.toNat * 2 ^ 64 = a1.toNat + b1.toNat + c0.toNat := (adc a1 b1 c0 k0).1
  have k1 : c1.toNat ≤ 1 := (adc a1 b1 c0 k0).2
  have h2 : s2.toNat + c2.toNat * 2 ^ 64 = a2.toNat + b2.toNat + c1.toNat := (adc a2 b2 c1 k1).1
  have k2 : c2.toNat ≤ 1 := (adc a2 b2 c1 k1).2
  have h3 : s3.toNat + c3.toNat * 2 ^ 64 = a3.toNat + b3.toNat + c2.toNat := (adc a3 b3 c2 k2).1
  have k3 : c3.toNat ≤ 1 := (adc a3 b3 c2 k2).2
  exact ⟨by omega, k3⟩

theorem sub256 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    let c0 := (if BitVec.ult a0 b0 then (1 : BitVec 64) else 0)
    let s0 := a0 - b0
    let x1 := (if BitVec.ult a1 b1 then (1 : BitVec 64) else 0)
    let d1 := a1 - b1
    let y1 := (if BitVec.ult d1 c0 then (1 : BitVec 64) else 0)
    let s1 := d1 - c0
    let c1 := x1 ||| y1
    let x2 := (if BitVec.ult a2 b2 then (1 : BitVec 64) else 0)
    let d2 := a2 - b2
    let y2 := (if BitVec.ult d2 c1 then (1 : BitVec 64) else 0)
    let s2 := d2 - c1
    let c2 := x2 ||| y2
    let x3 := (if BitVec.ult a3 b3 then (1 : BitVec 64) else 0)
    let d3 := a3 - b3
    let y3 := (if BitVec.ult d3 c2 then (1 : BitVec 64) else 0)
    let s3 := d3 - c2
    let c3 := x3 ||| y3
    s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 +
      (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192) =
      (a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192) + c3.toNat * 2 ^ 256 ∧
      c3.toNat ≤ 1 := by
  intro c0 s0 x1 d1 y1 s1 c1 x2 d2 y2 s2 c2 x3 d3 y3 s3 c3
  have h0 : s0.toNat + b0.toNat = a0.toNat + c0.toNat * 2 ^ 64 := (subb a0 b0).1
  have k0 : c0.toNat ≤ 1 := (subb a0 b0).2
  have h1 : s1.toNat + b1.toNat + c0.toNat = a1.toNat + c1.toNat * 2 ^ 64 := (sbb a1 b1 c0 k0).1
  have k1 : c1.toNat ≤ 1 := (sbb a1 b1 c0 k0).2
  have h2 : s2.toNat + b2.toNat + c1.toNat = a2.toNat + c2.toNat * 2 ^ 64 := (sbb a2 b2 c1 k1).1
  have k2 : c2.toNat ≤ 1 := (sbb a2 b2 c1 k1).2
  have h3 : s3.toNat + b3.toNat + c2.toNat = a3.toNat + c3.toNat * 2 ^ 64 := (sbb a3 b3 c2 k2).1
  have k3 : c3.toNat ≤ 1 := (sbb a3 b3 c2 k2).2
  exact ⟨by omega, k3⟩

theorem neg256 (v0 v1 v2 v3 : BitVec 64) :
    let n0 := 0 - v0
    let k0 := (if BitVec.ult n0 (signExtend12 1) then (1 : BitVec 64) else 0)
    let n1 := (v1 ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + k0
    let k1 := (if BitVec.ult n1 k0 then (1 : BitVec 64) else 0)
    let n2 := (v2 ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + k1
    let k2 := (if BitVec.ult n2 k1 then (1 : BitVec 64) else 0)
    let n3 := (v3 ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + k2
    (n0.toNat + n1.toNat * 2 ^ 64 + n2.toNat * 2 ^ 128 + n3.toNat * 2 ^ 192 +
      (v0.toNat + v1.toNat * 2 ^ 64 + v2.toNat * 2 ^ 128 + v3.toNat * 2 ^ 192)) % 2 ^ 256 = 0 := by
  intro n0 k0 n1 k1 n2 k2 n3
  have e1 : signExtend12 1 = 1#64 := by decide
  have em : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
  have xv : ∀ v : BitVec 64, (v ^^^ BitVec.allOnes 64).toNat = 2 ^ 64 - 1 - v.toNat := by
    intro v; rw [BitVec.xor_allOnes, BitVec.toNat_not]
  have := v0.isLt; have := v1.isLt; have := v2.isLt; have := v3.isLt
  have t0 : n0.toNat = (2 ^ 64 - v0.toNat) % 2 ^ 64 := by simp only [n0, BitVec.toNat_sub]; simp
  have u0 : k0.toNat = if n0.toNat < 1 then 1 else 0 := by
    simp only [k0, BitVec.ult, e1]; split <;> simp_all
  have t1 : n1.toNat = (2 ^ 64 - 1 - v1.toNat + k0.toNat) % 2 ^ 64 := by
    simp only [n1, em, BitVec.toNat_add, xv]
  have u1 : k1.toNat = if n1.toNat < k0.toNat then 1 else 0 := by
    simp only [k1, BitVec.ult]; split <;> simp_all
  have t2 : n2.toNat = (2 ^ 64 - 1 - v2.toNat + k1.toNat) % 2 ^ 64 := by
    simp only [n2, em, BitVec.toNat_add, xv]
  have u2 : k2.toNat = if n2.toNat < k1.toNat then 1 else 0 := by
    simp only [k2, BitVec.ult]; split <;> simp_all
  have t3 : n3.toNat = (2 ^ 64 - 1 - v3.toNat + k2.toNat) % 2 ^ 64 := by
    simp only [n3, em, BitVec.toNat_add, xv]
  rw [t3, u2, t2, u1, t1, u0, t0] at *
  rw [t0] at u0 ⊢
  split <;> split <;> split <;> omega
theorem mul2x2 (x0 x1 y0 y1 : BitVec 64) :
    let a := x0 * y1
    let t1 := rv64_mulhu x0 y0 + a
    let c1 := (if BitVec.ult t1 a then (1 : BitVec 64) else 0)
    let u1 := rv64_mulhu x0 y1 + c1
    let b := x1 * y0
    let t2 := t1 + b
    let c2 := (if BitVec.ult t2 b then (1 : BitVec 64) else 0)
    let v := rv64_mulhu x1 y0 + c2
    let u2 := u1 + v
    let c3 := (if BitVec.ult u2 v then (1 : BitVec 64) else 0)
    let cc := x1 * y1
    let u3 := u2 + cc
    let c4 := (if BitVec.ult u3 cc then (1 : BitVec 64) else 0)
    let w := rv64_mulhu x1 y1 + c3 + c4
    (x0 * y0).toNat + t2.toNat * 2 ^ 64 + u3.toNat * 2 ^ 128 + w.toNat * 2 ^ 192 =
      (x0.toNat + x1.toNat * 2 ^ 64) * (y0.toNat + y1.toNat * 2 ^ 64) := by
  intro a t1 c1 u1 b t2 c2 v u2 c3 cc u3 c4 w
  obtain ⟨h1, k1⟩ := addc (rv64_mulhu x0 y0) a
  obtain ⟨h2, k2⟩ := addc t1 b
  obtain ⟨h3, k3⟩ := addc u1 v
  obtain ⟨h4, k4⟩ := addc u2 cc
  have m00 := mulhu_toNat x0 y0; have m01 := mulhu_toNat x0 y1
  have m10 := mulhu_toNat x1 y0; have m11 := mulhu_toNat x1 y1
  have ta : a.toNat = x0.toNat * y1.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  have tb : b.toNat = x1.toNat * y0.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  have tc : cc.toNat = x1.toNat * y1.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  have td : (x0 * y0).toNat = x0.toNat * y0.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  have tu1 : u1.toNat = ((rv64_mulhu x0 y1).toNat + c1.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have tv : v.toNat = ((rv64_mulhu x1 y0).toNat + c2.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have tw : w.toNat = (((rv64_mulhu x1 y1).toNat + c3.toNat) % 2 ^ 64 + c4.toNat) % 2 ^ 64 := by
    show (rv64_mulhu x1 y1 + c3 + c4).toNat = _; rw [BitVec.toNat_add, BitVec.toNat_add]
  have b0 := x0.isLt; have b1 := x1.isLt; have b2 := y0.isLt; have b3 := y1.isLt
  have l01 : x0.toNat * y1.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  have l10 : x1.toNat * y0.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  have l11 : x1.toNat * y1.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  have l00 : x0.toNat * y0.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  have ex : (x0.toNat + x1.toNat * 2 ^ 64) * (y0.toNat + y1.toNat * 2 ^ 64) =
      x0.toNat * y0.toNat + (x0.toNat * y1.toNat + x1.toNat * y0.toNat) * 2 ^ 64 + x1.toNat * y1.toNat * 2 ^ 128 := by ring
  rw [ex]
  have := (x0 * y1).isLt
  change (rv64_mulhu x0 y0 + a).toNat + c1.toNat * 2 ^ 64 = _ at h1
  change t2.toNat + c2.toNat * 2 ^ 64 = t1.toNat + b.toNat at h2
  change u2.toNat + c3.toNat * 2 ^ 64 = u1.toNat + v.toNat at h3
  change u3.toNat + c4.toNat * 2 ^ 64 = u2.toNat + cc.toNat at h4
  change c1.toNat ≤ 1 at k1; change c2.toNat ≤ 1 at k2; change c3.toNat ≤ 1 at k3; change c4.toNat ≤ 1 at k4
  have ht1 : t1.toNat = (rv64_mulhu x0 y0 + a).toNat := rfl
  rw [← ht1] at h1
  generalize x0.toNat * y0.toNat = P00 at *
  generalize x0.toNat * y1.toNat = P01 at *
  generalize x1.toNat * y0.toNat = P10 at *
  generalize x1.toNat * y1.toNat = P11 at *
  omega

set_option maxRecDepth 100000 in
theorem rP1End_fields (s : State) (A W x0 x1 y0 y1 : BitVec 64)
    (r10 : s.getReg .x10 = A) (r15 : s.getReg .x15 = W)
    (m0 : s.getMem (A + signExtend12 0) = x0) (m1 : s.getMem (A + signExtend12 8) = x1)
    (m2 : s.getMem (A + signExtend12 16) = y0) (m3 : s.getMem (A + signExtend12 24) = y1) :
    ∃ p0 p1 p2 p3 : BitVec 64, (rP1End s).pc = s.pc + 112#64 ∧
      p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 + p3.toNat * 2 ^ 192 =
        (x0.toNat + x1.toNat * 2 ^ 64) * (y0.toNat + y1.toNat * 2 ^ 64) ∧
      (∀ a, (rP1End s).getMem a =
        if a = W + signExtend12 168 then p3 else if a = W + signExtend12 160 then p2
        else if a = W + signExtend12 152 then p1 else if a = W + signExtend12 144 then p0 else s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        reg ≠ .x14 → (rP1End s).getReg reg = s.getReg reg) := by
  simp only [rP1End, rP1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, reg_zero, r10, r15, m0, m1, m2, m3]
  refine ⟨_, _, _, _, by bv_omega, mul2x2 x0 x1 y0 y1, fun a => by first | trivial | rfl, ?_⟩
  intro reg h3 h4 h5 h6 h11 h12 h13 h14
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h4, h5, h6, h11, h12, h13, h14, ↓reduceIte]
theorem hstep (q o inv k : Nat) (hinv : o * inv % 2 ^ 64 = 1) (ho : o < 2 ^ 64) (hk : 1 ≤ k) :
    let R := q * o % 2 ^ (64 * (k + 1))
    let q0 := R % 2 ^ 64 * inv % 2 ^ 64
    let h := q0 * o / 2 ^ 64
    q0 = q % 2 ^ 64 ∧ h < 2 ^ 64 ∧
      (R / 2 ^ 64 + (2 ^ (64 * k) - h)) % 2 ^ (64 * k) = q / 2 ^ 64 * o % 2 ^ (64 * k) := by
  intro R q0 h
  have pk : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by rw [← pow_add]; ring_nf
  have hR : R % 2 ^ 64 = q * o % 2 ^ 64 := by
    show q * o % 2 ^ (64 * (k + 1)) % 2 ^ 64 = _
    rw [pk, Nat.mod_mul_right_mod]
  have hq0 : q0 = q % 2 ^ 64 := by
    show R % 2 ^ 64 * inv % 2 ^ 64 = _
    rw [hR, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  have q0lt : q0 < 2 ^ 64 := by rw [hq0]; exact Nat.mod_lt _ (by positivity)
  have hlt : h < 2 ^ 64 := by
    show q0 * o / 2 ^ 64 < 2 ^ 64
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul'' q0lt ho
  refine ⟨hq0, hlt, ?_⟩
  -- q*o = (q%2^64)*o + (q/2^64)*o*2^64 and (q%2^64)*o = h*2^64 + q*o%2^64
  have e1 : q * o = (q % 2 ^ 64) * o + q / 2 ^ 64 * o * 2 ^ 64 := by
    conv_lhs => rw [← Nat.mod_add_div q (2 ^ 64)]
    ring
  have e2 : (q % 2 ^ 64) * o = h * 2 ^ 64 + q * o % 2 ^ 64 := by
    have m : (q % 2 ^ 64) * o % 2 ^ 64 = q * o % 2 ^ 64 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have := Nat.div_add_mod ((q % 2 ^ 64) * o) (2 ^ 64)
    rw [m] at this; rw [← hq0] at this ⊢; show q0 * o = q0 * o / 2 ^ 64 * 2 ^ 64 + _; linarith
  have e3 : q * o / 2 ^ 64 = h + q / 2 ^ 64 * o := by
    rw [e1, e2]
    rw [show h * 2 ^ 64 + q * o % 2 ^ 64 + q / 2 ^ 64 * o * 2 ^ 64 =
      q * o % 2 ^ 64 + (h + q / 2 ^ 64 * o) * 2 ^ 64 by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
    ring
  have e4 : R / 2 ^ 64 = (h + q / 2 ^ 64 * o) % 2 ^ (64 * k) := by
    show q * o % 2 ^ (64 * (k + 1)) / 2 ^ 64 = _
    rw [pk, Nat.mod_mul_right_div_self, e3]
  rw [e4]
  have pos : 2 ^ 64 ≤ 2 ^ (64 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set M := 2 ^ (64 * k)
  set X := q / 2 ^ 64 * o
  have hM : 0 < M := by positivity
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : h + X + (M - h) = X + M := by omega
  rw [this, Nat.add_mod_right]

set_option maxRecDepth 100000 in
theorem rP2End_fields (s : State) (A W x0 x1 y0 y1 l0 l1 l2 l3 : BitVec 64)
    (r10 : s.getReg .x10 = A) (r15 : s.getReg .x15 = W)
    (m0 : s.getMem (A + signExtend12 32) = x0) (m1 : s.getMem (A + signExtend12 40) = x1)
    (m2 : s.getMem (A + signExtend12 48) = y0) (m3 : s.getMem (A + signExtend12 56) = y1)
    (n0 : s.getMem (W + signExtend12 144) = l0) (n1 : s.getMem (W + signExtend12 152) = l1)
    (n2 : s.getMem (W + signExtend12 160) = l2) (n3 : s.getMem (W + signExtend12 168) = l3) :
    (rP2End s).pc = s.pc + 112#64 ∧
      ((rP2End s).getReg .x11).toNat + ((rP2End s).getReg .x12).toNat * 2 ^ 64 +
        ((rP2End s).getReg .x14).toNat * 2 ^ 128 + ((rP2End s).getReg .x4).toNat * 2 ^ 192 =
        (x0.toNat + x1.toNat * 2 ^ 64) * (y0.toNat + y1.toNat * 2 ^ 64) ∧
      (rP2End s).getReg .x3 = l0 ∧ (rP2End s).getReg .x5 = l1 ∧ (rP2End s).getReg .x6 = l2 ∧
      (rP2End s).getReg .x13 = l3 ∧
      (∀ a, (rP2End s).getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        reg ≠ .x14 → (rP2End s).getReg reg = s.getReg reg) := by
  simp only [rP2End, rP2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r10, r15, m0, m1, m2, m3,
    n0, n1, n2, n3]
  refine ⟨by bv_omega, mul2x2 x0 x1 y0 y1, trivial, trivial, trivial, trivial, fun a => by first | trivial | rfl, ?_⟩
  intro reg h3 h4 h5 h6 h11 h12 h13 h14
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h4, h5, h6, h11, h12, h13, h14, ↓reduceIte]

/-- Value of the five numerator words `(x3, x5, x6, x13, x8)`. -/
def num5 (s : State) : Nat :=
  (s.getReg .x3).toNat + (s.getReg .x5).toNat * 2 ^ 64 + (s.getReg .x6).toNat * 2 ^ 128 +
    (s.getReg .x13).toNat * 2 ^ 192 + (s.getReg .x8).toNat * 2 ^ 256

def val4 (a0 a1 a2 a3 : BitVec 64) : Nat :=
  a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192

set_option maxRecDepth 100000 in
theorem rAddEnd_fields (s : State) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (r3 : s.getReg .x3 = a0) (r5 : s.getReg .x5 = a1) (r6 : s.getReg .x6 = a2) (r13 : s.getReg .x13 = a3)
    (r11 : s.getReg .x11 = b0) (r12 : s.getReg .x12 = b1) (r14 : s.getReg .x14 = b2) (r4 : s.getReg .x4 = b3) :
    (rAddEnd s).pc = s.pc + 68#64 ∧
      num5 (rAddEnd s) = val4 a0 a1 a2 a3 + val4 b0 b1 b2 b3 ∧ ((rAddEnd s).getReg .x8).toNat ≤ 1 ∧
      (∀ a, (rAddEnd s).getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        (rAddEnd s).getReg reg = s.getReg reg) := by
  unfold num5 val4
  simp only [rAddEnd, rAddInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r3, r5, r6, r13, r11, r12, r14, r4]
  refine ⟨by bv_omega, (add256 a0 a1 a2 a3 b0 b1 b2 b3).1, (add256 a0 a1 a2 a3 b0 b1 b2 b3).2, fun a => by first | trivial | rfl, ?_⟩
  intro reg h3 h5 h6 h8 h11 h12 h13
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h5, h6, h8, h11, h12, h13, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rDifEnd_fields (s : State) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (r3 : s.getReg .x3 = a0) (r5 : s.getReg .x5 = a1) (r6 : s.getReg .x6 = a2) (r13 : s.getReg .x13 = a3)
    (r11 : s.getReg .x11 = b0) (r12 : s.getReg .x12 = b1) (r14 : s.getReg .x14 = b2) (r4 : s.getReg .x4 = b3) :
    (rDifEnd s).pc = s.pc + 68#64 ∧
      val4 ((rDifEnd s).getReg .x3) ((rDifEnd s).getReg .x5) ((rDifEnd s).getReg .x6) ((rDifEnd s).getReg .x13) +
        val4 b0 b1 b2 b3 = val4 a0 a1 a2 a3 + ((rDifEnd s).getReg .x15).toNat * 2 ^ 256 ∧
      ((rDifEnd s).getReg .x15).toNat ≤ 1 ∧
      (∀ a, (rDifEnd s).getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 →
        (rDifEnd s).getReg reg = s.getReg reg) := by
  unfold val4
  simp only [rDifEnd, rDifInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r3, r5, r6, r13, r11, r12, r14, r4]
  refine ⟨by bv_omega, (sub256 a0 a1 a2 a3 b0 b1 b2 b3).1, (sub256 a0 a1 a2 a3 b0 b1 b2 b3).2, fun a => by first | trivial | rfl, ?_⟩
  intro reg h3 h5 h6 h11 h12 h13 h15
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h5, h6, h11, h12, h13, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rNegEnd_fields (s : State) (v0 v1 v2 v3 : BitVec 64)
    (r3 : s.getReg .x3 = v0) (r5 : s.getReg .x5 = v1) (r6 : s.getReg .x6 = v2) (r13 : s.getReg .x13 = v3) :
    (rNegEnd s).pc = s.pc + 44#64 ∧
      (val4 ((rNegEnd s).getReg .x3) ((rNegEnd s).getReg .x5) ((rNegEnd s).getReg .x6) ((rNegEnd s).getReg .x13) +
        val4 v0 v1 v2 v3) % 2 ^ 256 = 0 ∧
      (rNegEnd s).getReg .x7 = s.getReg .x8 ∧
      (∀ a, (rNegEnd s).getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x13 →
        (rNegEnd s).getReg reg = s.getReg reg) := by
  unfold val4
  simp only [rNegEnd, rNegInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r3, r5, r6, r13]
  refine ⟨by bv_omega, neg256 v0 v1 v2 v3, ?_, fun a => by first | trivial | rfl, ?_⟩
  · rw [show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  · intro reg h3 h5 h6 h7 h11 h13
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h5, h6, h7, h11, h13, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rZEnd_fields (s : State) :
    (rZEnd s).pc = s.pc + 4#64 ∧ (rZEnd s).getReg .x8 = 0#64 ∧
      (∀ a, (rZEnd s).getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x8 → (rZEnd s).getReg reg = s.getReg reg) := by
  simp only [rZEnd, rZInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte]
  refine ⟨by bv_omega, ?_, fun a => by first | trivial | rfl, ?_⟩
  · rw [show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [reg_zero]
  · intro reg h8
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h8, ↓reduceIte]

end HermiteSVP.RiscvCandidate.Fz
