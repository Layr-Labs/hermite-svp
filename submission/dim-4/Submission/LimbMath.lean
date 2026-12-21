import Submission.AsmFramework

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64

/-!
# Pure 4-Limb 256-Bit Arithmetic Lemmas

Pure `BitVec 64` / `Nat` / `BitVec 256` correctness theorems matching the exact limb
operations executed by `i256_add`, `i256_sub`, `i256_neg`, `i256_lt_u`, `i256_mul`,
`i256_udiv`, `i256_sdiv`, and `i256_round_div` in `Submission.Program`.
-/

def pack4 (w0 w1 w2 w3 : Word) : Nat :=
  w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat

def pack4Bv (w0 w1 w2 w3 : Word) : BitVec 256 :=
  BitVec.ofNat 256 (pack4 w0 w1 w2 w3)

theorem pack4_lt (w0 w1 w2 w3 : Word) : pack4 w0 w1 w2 w3 < 2 ^ 256 := by
  unfold pack4
  have h0 := w0.isLt; have h1 := w1.isLt; have h2 := w2.isLt; have h3 := w3.isLt
  omega

theorem pack4Bv_toNat (w0 w1 w2 w3 : Word) : (pack4Bv w0 w1 w2 w3).toNat = pack4 w0 w1 w2 w3 := by
  unfold pack4Bv; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (pack4_lt w0 w1 w2 w3)

theorem read256Nat_eq_pack4 (s : State) (addr : Nat) :
    read256Nat s addr = pack4
      (s.getMem (BitVec.ofNat 64 addr))
      (s.getMem (BitVec.ofNat 64 (addr + 8)))
      (s.getMem (BitVec.ofNat 64 (addr + 16)))
      (s.getMem (BitVec.ofNat 64 (addr + 24))) := rfl

/-! ## Single-Limb Carry, Borrow, and Multiply-High Identities -/

theorem add_carry_nat (a b : Word) :
    (a + b).toNat + 2 ^ 64 * (if BitVec.ult (a + b) a then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  split_ifs <;> omega

theorem sub_borrow_nat (a b : Word) :
    (a - b).toNat + b.toNat = a.toNat + 2 ^ 64 * (if BitVec.ult a b then 1 else 0) := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_true_eq]
  split_ifs <;> omega

theorem mul_mulhu_nat (a b : Word) :
    (a * b).toNat + 2 ^ 64 * (rv64_mulhu a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := by simp [BitVec.toNat_mul]
  have hhi : (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    unfold rv64_mulhu
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_mul]
    have hlt128 : a.toNat * b.toNat < 2 ^ 128 := by nlinarith
    have hmod_a : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (by omega)
    have hmod_b : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod_a, hmod_b, Nat.mod_eq_of_lt hlt128, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hlo, hhi]
  have := Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 64)
  linarith

/-! ## 4-Limb Addition, Subtraction, Negation, Comparison -/

theorem limb4_add_spec (x0 x1 x2 x3 y0 y1 y2 y3 : Word) :
    let a3 := x0 + y0
    let c0 := if BitVec.ult a3 x0 then 1#64 else 0#64
    let t3_1 := x1 + y1
    let c1a := if BitVec.ult t3_1 x1 then 1#64 else 0#64
    let a4 := t3_1 + c0
    let c1b := if BitVec.ult a4 t3_1 then 1#64 else 0#64
    let c1 := c1a + c1b
    let t3_2 := x2 + y2
    let c2a := if BitVec.ult t3_2 x2 then 1#64 else 0#64
    let a5 := t3_2 + c1
    let c2b := if BitVec.ult a5 t3_2 then 1#64 else 0#64
    let c2 := c2a + c2b
    let a6 := (x3 + y3) + c2
    pack4Bv a3 a4 a5 a6 = pack4Bv x0 x1 x2 x3 + pack4Bv y0 y1 y2 y3 := by
  intro a3 c0 t3_1 c1a a4 c1b c1 t3_2 c2a a5 c2b c2 a6
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_add, pack4Bv_toNat, pack4Bv_toNat]
  have hc0 : c0.toNat = if BitVec.ult a3 x0 then 1 else 0 := by dsimp [c0]; split_ifs <;> rfl
  have hc1a : c1a.toNat = if BitVec.ult t3_1 x1 then 1 else 0 := by dsimp [c1a]; split_ifs <;> rfl
  have hc1b : c1b.toNat = if BitVec.ult a4 t3_1 then 1 else 0 := by dsimp [c1b]; split_ifs <;> rfl
  have hc1 : c1.toNat = c1a.toNat + c1b.toNat := by
    change (c1a + c1b).toNat = _; rw [BitVec.toNat_add, hc1a, hc1b]; split_ifs <;> omega
  have hc2a : c2a.toNat = if BitVec.ult t3_2 x2 then 1 else 0 := by dsimp [c2a]; split_ifs <;> rfl
  have hc2b : c2b.toNat = if BitVec.ult a5 t3_2 then 1 else 0 := by dsimp [c2b]; split_ifs <;> rfl
  have hc2 : c2.toNat = c2a.toNat + c2b.toNat := by
    change (c2a + c2b).toNat = _; rw [BitVec.toNat_add, hc2a, hc2b]; split_ifs <;> omega
  have h0 := add_carry_nat x0 y0
  have h1a := add_carry_nat x1 y1
  have h1b := add_carry_nat t3_1 c0
  have h2a := add_carry_nat x2 y2
  have h2b := add_carry_nat t3_2 c1
  have h3 : a6.toNat = (x3.toNat + y3.toNat + c2.toNat) % 2 ^ 64 := by
    dsimp [a6]; simp [BitVec.toNat_add, Nat.add_mod]
  -- Now show `pack4 a3 a4 a5 a6 ≡ pack4 x + pack4 y (mod 2^256)`!
  have hsum : pack4 a3 a4 a5 a6 + 2 ^ 256 * ((x3.toNat + y3.toNat + c2.toNat) / 2 ^ 64) =
      pack4 x0 x1 x2 x3 + pack4 y0 y1 y2 y3 := by
    unfold pack4
    have hdiv := Nat.mod_add_div (x3.toNat + y3.toNat + c2.toNat) (2 ^ 64)
    rw [h3]
    change a3.toNat + 2 ^ 64 * a4.toNat + 2 ^ 128 * a5.toNat +
        2 ^ 192 * ((x3.toNat + y3.toNat + c2.toNat) % 2 ^ 64) +
        2 ^ 256 * ((x3.toNat + y3.toNat + c2.toNat) / 2 ^ 64) = _
    linarith
  have hlt := pack4_lt a3 a4 a5 a6
  rw [← hsum]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem limb4_sub_spec (x0 x1 x2 x3 y0 y1 y2 y3 : Word) :
    let b0 := if BitVec.ult x0 y0 then 1#64 else 0#64
    let a3 := x0 - y0
    let b1a := if BitVec.ult x1 y1 then 1#64 else 0#64
    let t3_1 := x1 - y1
    let b1b := if BitVec.ult t3_1 b0 then 1#64 else 0#64
    let a4 := t3_1 - b0
    let b1 := b1a + b1b
    let b2a := if BitVec.ult x2 y2 then 1#64 else 0#64
    let t3_2 := x2 - y2
    let b2b := if BitVec.ult t3_2 b1 then 1#64 else 0#64
    let a5 := t3_2 - b1
    let b2 := b2a + b2b
    let a6 := (x3 - y3) - b2
    pack4Bv a3 a4 a5 a6 = pack4Bv x0 x1 x2 x3 - pack4Bv y0 y1 y2 y3 := by
  intro b0 a3 b1a t3_1 b1b a4 b1 b2a t3_2 b2b a5 b2 a6
  -- Equivalent to `pack4Bv a3 a4 a5 a6 + pack4Bv y0 y1 y2 y3 = pack4Bv x0 x1 x2 x3`!
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_sub, pack4Bv_toNat, pack4Bv_toNat]
  have hb0 : b0.toNat = if BitVec.ult x0 y0 then 1 else 0 := by dsimp [b0]; split_ifs <;> rfl
  have hb1a : b1a.toNat = if BitVec.ult x1 y1 then 1 else 0 := by dsimp [b1a]; split_ifs <;> rfl
  have hb1b : b1b.toNat = if BitVec.ult t3_1 b0 then 1 else 0 := by dsimp [b1b]; split_ifs <;> rfl
  have hb1 : b1.toNat = b1a.toNat + b1b.toNat := by
    change (b1a + b1b).toNat = _; rw [BitVec.toNat_add, hb1a, hb1b]; split_ifs <;> omega
  have hb2a : b2a.toNat = if BitVec.ult x2 y2 then 1 else 0 := by dsimp [b2a]; split_ifs <;> rfl
  have hb2b : b2b.toNat = if BitVec.ult t3_2 b1 then 1 else 0 := by dsimp [b2b]; split_ifs <;> rfl
  have hb2 : b2.toNat = b2a.toNat + b2b.toNat := by
    change (b2a + b2b).toNat = _; rw [BitVec.toNat_add, hb2a, hb2b]; split_ifs <;> omega
  have h0 := sub_borrow_nat x0 y0
  have h1a := sub_borrow_nat x1 y1
  have h1b := sub_borrow_nat t3_1 b0
  have h2a := sub_borrow_nat x2 y2
  have h2b := sub_borrow_nat t3_2 b1
  have h3a := sub_borrow_nat x3 y3
  have h3b := sub_borrow_nat (x3 - y3) b2
  set b3 : Nat := (if BitVec.ult x3 y3 then 1 else 0) + (if BitVec.ult (x3 - y3) b2 then 1 else 0)
  have hsum : pack4 a3 a4 a5 a6 + pack4 y0 y1 y2 y3 = pack4 x0 x1 x2 x3 + 2 ^ 256 * b3 := by
    unfold pack4
    change (x0 - y0).toNat + 2 ^ 64 * (t3_1 - b0).toNat + 2 ^ 128 * (t3_2 - b1).toNat +
        2 ^ 192 * ((x3 - y3) - b2).toNat + _ = _
    have ht31 : t3_1.toNat = (x1 - y1).toNat := rfl
    have ht32 : t3_2.toNat = (x2 - y2).toNat := rfl
    rw [ht31] at h1b; rw [ht32] at h2b
    dsimp only [b3]; linarith
  have hlt_a := pack4_lt a3 a4 a5 a6
  have hlt_x := pack4_lt x0 x1 x2 x3
  have hlt_y := pack4_lt y0 y1 y2 y3
  omega

theorem limb4_neg_spec (y0 y1 y2 y3 : Word) :
    let b0 := if BitVec.ult 0#64 y0 then 1#64 else 0#64
    let a3 := 0#64 - y0
    let b1a := if BitVec.ult 0#64 y1 then 1#64 else 0#64
    let t3_1 := 0#64 - y1
    let b1b := if BitVec.ult t3_1 b0 then 1#64 else 0#64
    let a4 := t3_1 - b0
    let b1 := b1a + b1b
    let b2a := if BitVec.ult 0#64 y2 then 1#64 else 0#64
    let t3_2 := 0#64 - y2
    let b2b := if BitVec.ult t3_2 b1 then 1#64 else 0#64
    let a5 := t3_2 - b1
    let b2 := b2a + b2b
    let a6 := (0#64 - y3) - b2
    pack4Bv a3 a4 a5 a6 = -pack4Bv y0 y1 y2 y3 := by
  have h := limb4_sub_spec 0#64 0#64 0#64 0#64 y0 y1 y2 y3
  have h0 : pack4Bv 0#64 0#64 0#64 0#64 = 0#256 := rfl
  rw [h0] at h
  simpa [BitVec.zero_sub] using h

theorem limb4_lt_u_spec (x0 x1 x2 x3 y0 y1 y2 y3 : Word) :
    (pack4 x0 x1 x2 x3 < pack4 y0 y1 y2 y3) ↔
      (x3.toNat < y3.toNat ∨
        (x3 = y3 ∧ (x2.toNat < y2.toNat ∨
          (x2 = y2 ∧ (x1.toNat < y1.toNat ∨
            (x1 = y1 ∧ x0.toNat < y0.toNat)))))) := by
  unfold pack4
  have hx0 := x0.isLt; have hx1 := x1.isLt; have hx2 := x2.isLt; have hx3 := x3.isLt
  have hy0 := y0.isLt; have hy1 := y1.isLt; have hy2 := y2.isLt; have hy3 := y3.isLt
  constructor
  · intro h
    by_cases h3 : x3.toNat < y3.toNat
    · exact Or.inl h3
    · have h3eq : x3 = y3 := BitVec.eq_of_toNat_eq (by omega)
      right; refine ⟨h3eq, ?_⟩
      by_cases h2 : x2.toNat < y2.toNat
      · exact Or.inl h2
      · have h2eq : x2 = y2 := BitVec.eq_of_toNat_eq (by omega)
        right; refine ⟨h2eq, ?_⟩
        by_cases h1 : x1.toNat < y1.toNat
        · exact Or.inl h1
        · have h1eq : x1 = y1 := BitVec.eq_of_toNat_eq (by omega)
          right; exact ⟨h1eq, by omega⟩
  · intro h
    rcases h with h3 | ⟨rfl, h2 | ⟨rfl, h1 | ⟨rfl, h0⟩⟩⟩ <;> omega

/-! ## 4-Limb Schoolbook Multiply Helpers (`add_to_acc` at positions 1, 2, 3) -/

/-- `add_to_acc(1, lo, hi)`: adds `lo * 2^64 + hi * 2^128` into `(t0, t1, t2, t3)` mod `2^256`. -/
theorem acc_add_at1 (t0 t1 t2 t3 lo hi : Word) :
    let t1' := t1 + lo
    let gp1 := if BitVec.ult t1' lo then 1#64 else 0#64
    let tp := t2 + hi
    let a7 := if BitVec.ult tp hi then 1#64 else 0#64
    let t2' := tp + gp1
    let gp2 := if BitVec.ult t2' tp then 1#64 else 0#64
    let gp3 := a7 + gp2
    let t3' := t3 + gp3
    pack4Bv t0 t1' t2' t3' = pack4Bv t0 t1 t2 t3 + BitVec.ofNat 256 (2 ^ 64 * (lo.toNat + 2 ^ 64 * hi.toNat)) := by
  intro t1' gp1 tp a7 t2' gp2 gp3 t3'
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_add, pack4Bv_toNat, BitVec.toNat_ofNat]
  have hgp1 : gp1.toNat = if BitVec.ult t1' lo then 1 else 0 := by dsimp [gp1]; split_ifs <;> rfl
  have ha7 : a7.toNat = if BitVec.ult tp hi then 1 else 0 := by dsimp [a7]; split_ifs <;> rfl
  have hgp2 : gp2.toNat = if BitVec.ult t2' tp then 1 else 0 := by dsimp [gp2]; split_ifs <;> rfl
  have hgp3 : gp3.toNat = a7.toNat + gp2.toNat := by
    change (a7 + gp2).toNat = _; rw [BitVec.toNat_add, ha7, hgp2]; split_ifs <;> omega
  have h1 := add_carry_nat lo t1
  have h1' : t1'.toNat + 2 ^ 64 * gp1.toNat = t1.toNat + lo.toNat := by
    rw [hgp1]; dsimp only [t1']; have hcomm : t1 + lo = lo + t1 := BitVec.add_comm t1 lo
    simp only [hcomm]; linarith
  have h2a := add_carry_nat hi t2
  have h2a' : tp.toNat + 2 ^ 64 * a7.toNat = t2.toNat + hi.toNat := by
    rw [ha7]; dsimp only [tp]; have hcomm : t2 + hi = hi + t2 := BitVec.add_comm t2 hi
    simp only [hcomm]; linarith
  have h2b := add_carry_nat tp gp1
  have h3 : t3'.toNat = (t3.toNat + gp3.toNat) % 2 ^ 64 := by
    change (t3 + gp3).toNat = _; exact BitVec.toNat_add t3 gp3
  have hdiv := Nat.mod_add_div (t3.toNat + gp3.toNat) (2 ^ 64)
  have hlt_add : 2 ^ 64 * (lo.toNat + 2 ^ 64 * hi.toNat) < 2 ^ 256 := by
    have := lo.isLt; have := hi.isLt; omega
  rw [Nat.mod_eq_of_lt hlt_add]
  have hsum : pack4 t0 t1' t2' t3' + 2 ^ 256 * ((t3.toNat + gp3.toNat) / 2 ^ 64) =
      pack4 t0 t1 t2 t3 + 2 ^ 64 * (lo.toNat + 2 ^ 64 * hi.toNat) := by
    unfold pack4; rw [h3]; linarith
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack4_lt t0 t1' t2' t3')]

/-- `add_to_acc(2, lo, hi)`: adds `lo * 2^128 + hi * 2^192` into `(t0, t1, t2, t3)` mod `2^256`. -/
theorem acc_add_at2 (t0 t1 t2 t3 lo hi : Word) :
    let t2' := t2 + lo
    let gp1 := if BitVec.ult t2' lo then 1#64 else 0#64
    let tp := t3 + hi
    let t3' := tp + gp1
    pack4Bv t0 t1 t2' t3' = pack4Bv t0 t1 t2 t3 + BitVec.ofNat 256 (2 ^ 128 * (lo.toNat + 2 ^ 64 * hi.toNat)) := by
  intro t2' gp1 tp t3'
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_add, pack4Bv_toNat, BitVec.toNat_ofNat]
  have hgp1 : gp1.toNat = if BitVec.ult t2' lo then 1 else 0 := by dsimp [gp1]; split_ifs <;> rfl
  have h2 := add_carry_nat lo t2
  have h2' : t2'.toNat + 2 ^ 64 * gp1.toNat = t2.toNat + lo.toNat := by
    rw [hgp1]; dsimp only [t2']; have hcomm : t2 + lo = lo + t2 := BitVec.add_comm t2 lo
    simp only [hcomm]; linarith
  have h3 : t3'.toNat = (t3.toNat + hi.toNat + gp1.toNat) % 2 ^ 64 := by
    dsimp [t3', tp]; simp [BitVec.toNat_add, Nat.add_mod]
  have hdiv := Nat.mod_add_div (t3.toNat + hi.toNat + gp1.toNat) (2 ^ 64)
  have hlt_add : 2 ^ 128 * (lo.toNat + 2 ^ 64 * hi.toNat) < 2 ^ 256 := by
    have := lo.isLt; have := hi.isLt; omega
  rw [Nat.mod_eq_of_lt hlt_add]
  have hsum : pack4 t0 t1 t2' t3' + 2 ^ 256 * ((t3.toNat + hi.toNat + gp1.toNat) / 2 ^ 64) =
      pack4 t0 t1 t2 t3 + 2 ^ 128 * (lo.toNat + 2 ^ 64 * hi.toNat) := by
    unfold pack4; rw [h3]; linarith
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack4_lt t0 t1 t2' t3')]

/-- `add_to_acc(3, lo)`: adds `lo * 2^192` into `(t0, t1, t2, t3)` mod `2^256`. -/
theorem acc_add_at3 (t0 t1 t2 t3 lo : Word) :
    pack4Bv t0 t1 t2 (t3 + lo) = pack4Bv t0 t1 t2 t3 + BitVec.ofNat 256 (2 ^ 192 * lo.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_add, pack4Bv_toNat, BitVec.toNat_ofNat]
  have hlt : 2 ^ 192 * lo.toNat < 2 ^ 256 := by have := lo.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]
  have h3 : (t3 + lo).toNat = (t3.toNat + lo.toNat) % 2 ^ 64 := BitVec.toNat_add t3 lo
  have hdiv := Nat.mod_add_div (t3.toNat + lo.toNat) (2 ^ 64)
  have hsum : pack4 t0 t1 t2 (t3 + lo) + 2 ^ 256 * ((t3.toNat + lo.toNat) / 2 ^ 64) =
      pack4 t0 t1 t2 t3 + 2 ^ 192 * lo.toNat := by
    unfold pack4; rw [h3]; linarith
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack4_lt t0 t1 t2 (t3 + lo))]

/-- Product of two `pack4Bv` values decomposes cleanly into the 10 schoolbook limb products mod `2^256`. -/
theorem pack4Bv_mul_decomp (a3 a4 a5 a6 b0 b1 b2 b3 : Word) :
    pack4Bv a3 a4 a5 a6 * pack4Bv b0 b1 b2 b3 =
      BitVec.ofNat 256 (a3.toNat * b0.toNat) +
      BitVec.ofNat 256 (2 ^ 64 * (a4.toNat * b0.toNat)) +
      BitVec.ofNat 256 (2 ^ 128 * (a5.toNat * b0.toNat)) +
      BitVec.ofNat 256 (2 ^ 192 * ((a6 * b0).toNat)) +
      BitVec.ofNat 256 (2 ^ 64 * (a3.toNat * b1.toNat)) +
      BitVec.ofNat 256 (2 ^ 128 * (a4.toNat * b1.toNat)) +
      BitVec.ofNat 256 (2 ^ 192 * ((a5 * b1).toNat)) +
      BitVec.ofNat 256 (2 ^ 128 * (a3.toNat * b2.toNat)) +
      BitVec.ofNat 256 (2 ^ 192 * ((a4 * b2).toNat)) +
      BitVec.ofNat 256 (2 ^ 192 * ((a3 * b3).toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack4Bv, pack4, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hmod : ∀ z : Nat, (2 ^ 192 * (z % 2 ^ 64)) % 2 ^ 256 = (2 ^ 192 * z) % 2 ^ 256 := by
    intro z
    have hdiv := Nat.mod_add_div z (2 ^ 64)
    have : 2 ^ 192 * z = 2 ^ 192 * (z % 2 ^ 64) + 2 ^ 256 * (z / 2 ^ 64) := by linarith
    rw [this, Nat.add_mul_mod_self_left]
  change ((a3.toNat + 2 ^ 64 * a4.toNat + 2 ^ 128 * a5.toNat + 2 ^ 192 * a6.toNat) % 2 ^ 256 *
    ((b0.toNat + 2 ^ 64 * b1.toNat + 2 ^ 128 * b2.toNat + 2 ^ 192 * b3.toNat) % 2 ^ 256)) % 2 ^ 256 = _
  rw [← Nat.mul_mod]
  have hmul_eq : (a3.toNat + 2 ^ 64 * a4.toNat + 2 ^ 128 * a5.toNat + 2 ^ 192 * a6.toNat) *
      (b0.toNat + 2 ^ 64 * b1.toNat + 2 ^ 128 * b2.toNat + 2 ^ 192 * b3.toNat) =
      (a3.toNat * b0.toNat + 2 ^ 64 * (a4.toNat * b0.toNat) + 2 ^ 128 * (a5.toNat * b0.toNat) +
       2 ^ 192 * (a6.toNat * b0.toNat) + 2 ^ 64 * (a3.toNat * b1.toNat) + 2 ^ 128 * (a4.toNat * b1.toNat) +
       2 ^ 192 * (a5.toNat * b1.toNat) + 2 ^ 128 * (a3.toNat * b2.toNat) + 2 ^ 192 * (a4.toNat * b2.toNat) +
       2 ^ 192 * (a3.toNat * b3.toNat)) +
      2 ^ 256 * (a6.toNat * b1.toNat + a5.toNat * b2.toNat + a4.toNat * b3.toNat +
        2 ^ 64 * (a6.toNat * b2.toNat + a5.toNat * b3.toNat) + 2 ^ 128 * (a6.toNat * b3.toNat)) := by
    ring
  rw [hmul_eq, Nat.add_mul_mod_self_left]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  have hmeq : ∀ x1 x2 y1 y2 : Nat, x1 % 2 ^ 256 = y1 % 2 ^ 256 → x2 % 2 ^ 256 = y2 % 2 ^ 256 →
      (x1 + x2) % 2 ^ 256 = (y1 + y2) % 2 ^ 256 := by
    intro x1 x2 y1 y2 hx hy; rw [Nat.add_mod, hx, hy, ← Nat.add_mod]
  symm
  repeat (first | apply hmeq | exact hmod _ | rfl)

/-! ## 4-Limb Binary Long Division Step Helpers -/

theorem shl1_or_bit_toNat (w : Word) (bit : Word) (hbit : bit.toNat ≤ 1) :
    ((w <<< 1) ||| bit).toNat = (2 * w.toNat) % 2 ^ 64 + bit.toNat := by
  have hw := w.isLt
  have hshl : (w <<< 1).toNat = (2 * w.toNat) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; ring_nf
  have heven : (w <<< 1).toNat % 2 = 0 := by rw [hshl]; omega
  -- Since bit 0 of `w <<< 1` is 0 and `bit ≤ 1`, bitwise OR equals addition!
  have hor : ((w <<< 1) ||| bit).toNat = (w <<< 1).toNat + bit.toNat := by
    rw [BitVec.toNat_or]
    have hcases : bit.toNat = 0 ∨ bit.toNat = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]; simp
    · rw [h1]
      set m : Nat := (w <<< 1).toNat / 2
      have hm : (w <<< 1).toNat = 2 * m := by omega
      rw [hm]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        have h1bit : (1 : Nat).testBit (k + 1) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ≤ 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
            simpa using this
          omega
        simp only [h1bit, Bool.or_false, Nat.testBit_succ]
        rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
  rw [hor, hshl]

theorem srli63_toNat (w : Word) : (w >>> 63).toNat = w.toNat / 2 ^ 63 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem limb4_shl1_with_bit (w0 w1 w2 w3 bit : Word) (hbit : bit.toNat ≤ 1) :
    let w3' := (w3 <<< 1) ||| (w2 >>> 63)
    let w2' := (w2 <<< 1) ||| (w1 >>> 63)
    let w1' := (w1 <<< 1) ||| (w0 >>> 63)
    let w0' := (w0 <<< 1) ||| bit
    pack4 w0' w1' w2' w3' = (2 * pack4 w0 w1 w2 w3 + bit.toNat) % 2 ^ 256 := by
  intro w3' w2' w1' w0'
  have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
  have h0 : w0'.toNat = (2 * w0.toNat) % 2 ^ 64 + bit.toNat := shl1_or_bit_toNat w0 bit hbit
  have h1 : w1'.toNat = (2 * w1.toNat) % 2 ^ 64 + w0.toNat / 2 ^ 63 := by
    rw [← srli63_toNat]; exact shl1_or_bit_toNat w1 (w0 >>> 63) (by rw [srli63_toNat]; omega)
  have h2 : w2'.toNat = (2 * w2.toNat) % 2 ^ 64 + w1.toNat / 2 ^ 63 := by
    rw [← srli63_toNat]; exact shl1_or_bit_toNat w2 (w1 >>> 63) (by rw [srli63_toNat]; omega)
  have h3 : w3'.toNat = (2 * w3.toNat) % 2 ^ 64 + w2.toNat / 2 ^ 63 := by
    rw [← srli63_toNat]; exact shl1_or_bit_toNat w3 (w2 >>> 63) (by rw [srli63_toNat]; omega)
  have hd0 : (2 * w0.toNat) % 2 ^ 64 + 2 ^ 64 * (w0.toNat / 2 ^ 63) = 2 * w0.toNat := by omega
  have hd1 : (2 * w1.toNat) % 2 ^ 64 + 2 ^ 64 * (w1.toNat / 2 ^ 63) = 2 * w1.toNat := by omega
  have hd2 : (2 * w2.toNat) % 2 ^ 64 + 2 ^ 64 * (w2.toNat / 2 ^ 63) = 2 * w2.toNat := by omega
  have hd3 : (2 * w3.toNat) % 2 ^ 64 + 2 ^ 64 * (w3.toNat / 2 ^ 63) = 2 * w3.toNat := by omega
  have hsum : pack4 w0' w1' w2' w3' + 2 ^ 256 * (w3.toNat / 2 ^ 63) =
      2 * pack4 w0 w1 w2 w3 + bit.toNat := by
    unfold pack4; rw [h0, h1, h2, h3]; linarith
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack4_lt w0' w1' w2' w3')]

theorem limb4_shl1_zero (w0 w1 w2 w3 : Word) :
    let w3' := (w3 <<< 1) ||| (w2 >>> 63)
    let w2' := (w2 <<< 1) ||| (w1 >>> 63)
    let w1' := (w1 <<< 1) ||| (w0 >>> 63)
    let w0' := w0 <<< 1
    pack4 w0' w1' w2' w3' = (2 * pack4 w0 w1 w2 w3) % 2 ^ 256 := by
  have h := limb4_shl1_with_bit w0 w1 w2 w3 0#64 (by decide)
  simpa [BitVec.or_zero] using h

/-! ## Radix-`2^31` Multi-Limb Helpers for `udiv248_r31` -/

def pack3 (w0 w1 w2 : Word) : Nat :=
  w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat

def pack2 (w0 w1 : Word) : Nat :=
  w0.toNat + 2 ^ 64 * w1.toNat

theorem pack3_lt (w0 w1 w2 : Word) : pack3 w0 w1 w2 < 2 ^ 192 := by
  unfold pack3; have := w0.isLt; have := w1.isLt; have := w2.isLt; omega

theorem pack2_lt (w0 w1 : Word) : pack2 w0 w1 < 2 ^ 128 := by
  unfold pack2; have := w0.isLt; have := w1.isLt; omega

theorem rv64_divu_toNat (a b : Word) (hb : b.toNat ≠ 0) :
    (rv64_divu a b).toNat = a.toNat / b.toNat := by
  unfold rv64_divu
  have hne : (b == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; apply hb; rw [h]; rfl
  rw [hne]; simp

/-- General disjoint-bit OR: if `lo < 2^k`, then `(hi <<< k) ||| lo` equals `((hi * 2^k) % 2^64) + lo`! -/
theorem shl_or_toNat (hi lo : Word) (k : Nat) (hk : k ≤ 64) (hlo : lo.toNat < 2 ^ k) :
    ((hi <<< k) ||| lo).toNat = (hi.toNat * 2 ^ k) % 2 ^ 64 + lo.toNat := by
  have hshl : (hi <<< k).toNat = (hi.toNat * 2 ^ k) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [BitVec.toNat_or, hshl]
  set m := (hi.toNat * 2 ^ k) % 2 ^ 64
  have hm_div : 2 ^ k ∣ m := by
    have h1 : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    exact (Nat.dvd_mod_iff h1).mpr (Nat.dvd_mul_left _ _)
  rcases hm_div with ⟨q, hq⟩
  rw [hq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi_lt : i < k
  · have hq0 : (2 ^ k * q).testBit i = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬(k ≤ i) by omega]
    have hsum : (2 ^ k * q + lo.toNat).testBit i = lo.toNat.testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have h2i : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      rcases h2i with ⟨c, hc⟩
      have hdiv : (2 ^ k * q + lo.toNat) / 2 ^ i = 2 * (c * q) + lo.toNat / 2 ^ i := by
        rw [hc, show 2 ^ (i + 1) * c * q = 2 ^ i * (2 * (c * q)) by rw [pow_succ]; ring,
            Nat.mul_add_div (Nat.two_pow_pos i)]
      rw [hdiv]; simp [Nat.add_mod]
    rw [hq0, Bool.false_or, hsum]
  · have hlo0 : lo.toNat.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))
    have hsum : (2 ^ k * q + lo.toNat).testBit i = (2 ^ k * q).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hge : k ≤ i := by omega
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
      have hdiv1 : (2 ^ k * q + lo.toNat) / 2 ^ i = q / 2 ^ (i - k) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos k),
            Nat.div_eq_of_lt hlo, Nat.add_zero]
      have hdiv2 : (2 ^ k * q) / 2 ^ i = q / 2 ^ (i - k) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      rw [hdiv1, hdiv2]
    rw [hlo0, Bool.or_false, hsum]

theorem srli_toNat (w : Word) (k : Nat) : (w >>> k).toNat = w.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Exact 2-limb right shift `(lo >>> sh) ||| (hi <<< (64 - sh))` when `1 ≤ sh < 64`. -/
theorem pair_shr_toNat (lo hi : Word) (sh : Nat) (h1 : 1 ≤ sh) (h2 : sh < 64) :
    ((lo >>> sh) ||| (hi <<< (64 - sh))).toNat = (pack2 lo hi / 2 ^ sh) % 2 ^ 64 := by
  have hp : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hlt1 : lo.toNat / 2 ^ sh < 2 ^ (64 - sh) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr (by rw [mul_comm, ← hp]; exact lo.isLt)
  rw [BitVec.or_comm, shl_or_toNat hi (lo >>> sh) (64 - sh) (by omega) (by rw [srli_toNat]; exact hlt1)]
  rw [srli_toNat]
  unfold pack2
  have hdiv : (lo.toNat + 2 ^ 64 * hi.toNat) / 2 ^ sh = lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh) := by
    rw [hp, show 2 ^ sh * 2 ^ (64 - sh) * hi.toNat = (hi.toNat * 2 ^ (64 - sh)) * 2 ^ sh by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos sh)]
  rw [hdiv]
  have hdvd : 2 ^ (64 - sh) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have hmod_le : (hi.toNat * 2 ^ (64 - sh)) % 2 ^ 64 + lo.toNat / 2 ^ sh < 2 ^ 64 := by
    have hq : 2 ^ (64 - sh) ∣ (hi.toNat * 2 ^ (64 - sh)) % 2 ^ 64 :=
      (Nat.dvd_mod_iff hdvd).mpr (Nat.dvd_mul_left _ _)
    rcases hq with ⟨q, hq⟩
    have hlt2 : (hi.toNat * 2 ^ (64 - sh)) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    rw [hq] at hlt2 ⊢
    have hpow2 : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow2] at hlt2 ⊢
    have : q < 2 ^ sh := (Nat.mul_lt_mul_left (Nat.two_pow_pos (64 - sh))).mp hlt2
    have hmul : 2 ^ (64 - sh) * (q + 1) ≤ 2 ^ (64 - sh) * 2 ^ sh := Nat.mul_le_mul_left _ this
    linarith
  have hlt1_64 : lo.toNat / 2 ^ sh < 2 ^ 64 :=
    lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [Nat.add_mod (lo.toNat / 2 ^ sh), Nat.mod_eq_of_lt hlt1_64, Nat.add_comm (lo.toNat / 2 ^ sh),
      Nat.mod_eq_of_lt hmod_le]

/-- Shift 3-limb `R` left by 31 bits and insert 31-bit chunk `c`. -/
theorem pack3_shl31 (r0 r1 r2 c : Word) (hc : c.toNat < 2 ^ 31) :
    let r2' := (r2 <<< 31) ||| (r1 >>> 33)
    let r1' := (r1 <<< 31) ||| (r0 >>> 33)
    let r0' := (r0 <<< 31) ||| c
    pack3 r0' r1' r2' = (2 ^ 31 * pack3 r0 r1 r2 + c.toNat) % 2 ^ 192 := by
  intro r2' r1' r0'
  have h0 : r0'.toNat = (r0.toNat * 2 ^ 31) % 2 ^ 64 + c.toNat := shl_or_toNat r0 c 31 (by decide) hc
  have h1 : r1'.toNat = (r1.toNat * 2 ^ 31) % 2 ^ 64 + r0.toNat / 2 ^ 33 := by
    rw [← srli_toNat r0 33]; exact shl_or_toNat r1 (r0 >>> 33) 31 (by decide) (by rw [srli_toNat]; have := r0.isLt; omega)
  have h2 : r2'.toNat = (r2.toNat * 2 ^ 31) % 2 ^ 64 + r1.toNat / 2 ^ 33 := by
    rw [← srli_toNat r1 33]; exact shl_or_toNat r2 (r1 >>> 33) 31 (by decide) (by rw [srli_toNat]; have := r1.isLt; omega)
  have hdecomp : ∀ x : Nat, (x * 2 ^ 31) % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 33) = 2 ^ 31 * x := fun x => by
    have hdiv : (x * 2 ^ 31) / 2 ^ 64 = x / 2 ^ 33 := by
      rw [show (2 ^ 64 : Nat) = 2 ^ 33 * 2 ^ 31 by decide, Nat.mul_div_mul_right _ _ (by decide)]
    rw [← hdiv, Nat.mod_add_div, mul_comm]
  have hd0 := hdecomp r0.toNat; have hd1 := hdecomp r1.toNat; have hd2 := hdecomp r2.toNat
  have hsum : pack3 r0' r1' r2' + 2 ^ 192 * (r2.toNat / 2 ^ 33) = 2 ^ 31 * pack3 r0 r1 r2 + c.toNat := by
    unfold pack3; rw [h0, h1, h2]
    have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
    have h192 : (2 ^ 192 : Nat) = 2 ^ 128 * 2 ^ 64 := by decide
    linarith [
      show 2 ^ 64 * ((r1.toNat * 2 ^ 31) % 2 ^ 64) + 2 ^ 128 * (r1.toNat / 2 ^ 33) = 2 ^ 64 * (2 ^ 31 * r1.toNat) by rw [h128]; linarith,
      show 2 ^ 128 * ((r2.toNat * 2 ^ 31) % 2 ^ 64) + 2 ^ 192 * (r2.toNat / 2 ^ 33) = 2 ^ 128 * (2 ^ 31 * r2.toNat) by rw [h192]; linarith]
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack3_lt r0' r1' r2')]

/-- Shift 4-limb `(w0,w1,w2,w3)` left by `k` (`1 ≤ k < 64`) and insert `lo < 2^k`. -/
theorem pack4_shl_k (w0 w1 w2 w3 lo : Word) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) (hlo : lo.toNat < 2 ^ k) :
    let w3' := (w3 <<< k) ||| (w2 >>> (64 - k))
    let w2' := (w2 <<< k) ||| (w1 >>> (64 - k))
    let w1' := (w1 <<< k) ||| (w0 >>> (64 - k))
    let w0' := (w0 <<< k) ||| lo
    pack4 w0' w1' w2' w3' = (2 ^ k * pack4 w0 w1 w2 w3 + lo.toNat) % 2 ^ 256 := by
  intro w3' w2' w1' w0'
  have hpow : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hlt_shr : ∀ w : Word, (w >>> (64 - k)).toNat < 2 ^ k := fun w => by
    rw [srli_toNat]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (64 - k))).mpr (by rw [mul_comm, ← hpow]; exact w.isLt)
  have h0 : w0'.toNat = (w0.toNat * 2 ^ k) % 2 ^ 64 + lo.toNat := shl_or_toNat w0 lo k (by omega) hlo
  have h1 : w1'.toNat = (w1.toNat * 2 ^ k) % 2 ^ 64 + w0.toNat / 2 ^ (64 - k) := by
    rw [← srli_toNat w0 (64 - k)]; exact shl_or_toNat w1 (w0 >>> (64 - k)) k (by omega) (hlt_shr w0)
  have h2 : w2'.toNat = (w2.toNat * 2 ^ k) % 2 ^ 64 + w1.toNat / 2 ^ (64 - k) := by
    rw [← srli_toNat w1 (64 - k)]; exact shl_or_toNat w2 (w1 >>> (64 - k)) k (by omega) (hlt_shr w1)
  have h3 : w3'.toNat = (w3.toNat * 2 ^ k) % 2 ^ 64 + w2.toNat / 2 ^ (64 - k) := by
    rw [← srli_toNat w2 (64 - k)]; exact shl_or_toNat w3 (w2 >>> (64 - k)) k (by omega) (hlt_shr w2)
  have hdecomp : ∀ x : Nat, (x * 2 ^ k) % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ (64 - k)) = 2 ^ k * x := fun x => by
    have hdiv : (x * 2 ^ k) / 2 ^ 64 = x / 2 ^ (64 - k) := by
      rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
    rw [← hdiv, Nat.mod_add_div, mul_comm]
  have hsum : pack4 w0' w1' w2' w3' + 2 ^ 256 * (w3.toNat / 2 ^ (64 - k)) =
      2 ^ k * pack4 w0 w1 w2 w3 + lo.toNat := by
    have hd0 := hdecomp w0.toNat; have hd1 := hdecomp w1.toNat
    have hd2 := hdecomp w2.toNat; have hd3 := hdecomp w3.toNat
    unfold pack4; rw [h0, h1, h2, h3]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 192 * 2 ^ 64 := by decide
    have h192 : (2 ^ 192 : Nat) = 2 ^ 128 * 2 ^ 64 := by decide
    have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
    linarith [
      show 2 ^ 64 * ((w1.toNat * 2 ^ k) % 2 ^ 64) + 2 ^ 128 * (w1.toNat / 2 ^ (64 - k)) = 2 ^ 64 * (2 ^ k * w1.toNat) by rw [h128]; linarith,
      show 2 ^ 128 * ((w2.toNat * 2 ^ k) % 2 ^ 64) + 2 ^ 192 * (w2.toNat / 2 ^ (64 - k)) = 2 ^ 128 * (2 ^ k * w2.toNat) by rw [h192]; linarith,
      show 2 ^ 192 * ((w3.toNat * 2 ^ k) % 2 ^ 64) + 2 ^ 256 * (w3.toNat / 2 ^ (64 - k)) = 2 ^ 192 * (2 ^ k * w3.toNat) by rw [h256]; linarith]
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack4_lt w0' w1' w2' w3')]

/-- Exact 2-limb × 1-limb multiplication into 3 limbs `(p0, p1, p2)`. -/
theorem pack3_mul_qhat (qhat d0 d1 : Word) :
    let p0 := qhat * d0
    let c0 := rv64_mulhu qhat d0
    let lo1 := qhat * d1
    let hi1 := rv64_mulhu qhat d1
    let p1 := c0 + lo1
    let c1 := if BitVec.ult p1 lo1 then 1#64 else 0#64
    let p2 := hi1 + c1
    pack3 p0 p1 p2 = qhat.toNat * pack2 d0 d1 := by
  intro p0 c0 lo1 hi1 p1 c1 p2
  have hm0 := mul_mulhu_nat qhat d0
  have hm1 := mul_mulhu_nat qhat d1
  have ha := add_carry_nat c0 lo1
  have hc1_eq : c1.toNat = if BitVec.ult p1 c0 then 1 else 0 := by
    dsimp [c1, p1]
    simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
    have hc0 := c0.isLt; have hlo1 := lo1.isLt
    by_cases h : c0.toNat + lo1.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h]; split_ifs <;> simp_all <;> omega
    · have hmod : (c0.toNat + lo1.toNat) % 2 ^ 64 = c0.toNat + lo1.toNat - 2 ^ 64 := by omega
      rw [hmod]; split_ifs <;> simp_all <;> omega
  have hhi1_lt : hi1.toNat < 2 ^ 64 - 1 := by
    have hq := qhat.isLt; have hd := d1.isLt
    have hmul : qhat.toNat * d1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    change (rv64_mulhu qhat d1).toNat < 2 ^ 64 - 1
    omega
  have hp2 : p2.toNat = hi1.toNat + c1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [hc1_eq]; split_ifs <;> omega)]
  unfold pack3 pack2
  rw [hp2, hc1_eq]
  nlinarith [hm0, hm1, ha]

private theorem sub_two_step (x y bin : Word) (hbin : bin.toNat ≤ 1) :
    let tmp := x - y
    let ba := if BitVec.ult x y then (1#64 : Word) else 0#64
    let res := tmp - bin
    let bb := if BitVec.ult tmp bin then (1#64 : Word) else 0#64
    let bout := ba ||| bb
    bout.toNat ≤ 1 ∧ res.toNat + y.toNat + bin.toNat = x.toNat + 2 ^ 64 * bout.toNat := by
  intro tmp ba res bb bout
  have h1 := sub_borrow_nat x y
  have h2 := sub_borrow_nat tmp bin
  have hba : ba.toNat = if BitVec.ult x y then 1 else 0 := by dsimp [ba]; split_ifs <;> rfl
  have hbb : bb.toNat = if BitVec.ult tmp bin then 1 else 0 := by dsimp [bb]; split_ifs <;> rfl
  have hnot_both : ¬(BitVec.ult x y = true ∧ BitVec.ult tmp bin = true) := by
    rintro ⟨hxy, htb⟩
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.ult, decide_eq_true_eq] at hxy htb
    have htmp : tmp.toNat = x.toNat + 2 ^ 64 - y.toNat := by
      change (x - y).toNat = _
      rw [BitVec.toNat_sub]; omega
    omega
  have hbout : bout.toNat = (if BitVec.ult x y then 1 else 0) + (if BitVec.ult tmp bin then 1 else 0) := by
    change (ba ||| bb).toNat = _
    simp only [BitVec.toNat_or, hba, hbb]
    by_cases h1' : BitVec.ult x y = true <;> by_cases h2' : BitVec.ult tmp bin = true
    · exact absurd ⟨h1', h2'⟩ hnot_both
    · simp [h1', h2']
    · simp [h1', h2']
    · simp [h1', h2']
  refine ⟨?_, ?_⟩
  · rw [hbout]
    by_cases h1' : BitVec.ult x y = true <;> by_cases h2' : BitVec.ult tmp bin = true
    · exact absurd ⟨h1', h2'⟩ hnot_both
    · simp [h1', h2']
    · simp [h1', h2']
    · simp [h1', h2']
  · rw [hbout]; linarith

/-- Exact 3-limb subtraction with borrow_out (`R - P`, modular mod `2^192`). -/
theorem pack3_sub_exact (r0 r1 r2 p0 p1 p2 : Word) :
    let b0 := if BitVec.ult r0 p0 then 1#64 else 0#64
    let r0' := r0 - p0
    let tmp1 := r1 - p1
    let b1a := if BitVec.ult r1 p1 then 1#64 else 0#64
    let r1' := tmp1 - b0
    let b1b := if BitVec.ult tmp1 b0 then 1#64 else 0#64
    let b1 := b1a ||| b1b
    let tmp2 := r2 - p2
    let b2a := if BitVec.ult r2 p2 then 1#64 else 0#64
    let r2' := tmp2 - b1
    let b2b := if BitVec.ult tmp2 b1 then 1#64 else 0#64
    let bout := b2a ||| b2b
    (bout.toNat ≤ 1) ∧
    (pack3 r0' r1' r2' + pack3 p0 p1 p2 = pack3 r0 r1 r2 + 2 ^ 192 * bout.toNat) := by
  intro b0 r0' tmp1 b1a r1' b1b b1 tmp2 b2a r2' b2b bout
  have h0 := sub_borrow_nat r0 p0
  have hb0 : b0.toNat = if BitVec.ult r0 p0 then 1 else 0 := by dsimp [b0]; split_ifs <;> rfl
  have hb0_le : b0.toNat ≤ 1 := by rw [hb0]; split_ifs <;> omega
  have h1 := sub_two_step r1 p1 b0 hb0_le
  have h2 := sub_two_step r2 p2 b1 h1.1
  refine ⟨h2.1, ?_⟩
  unfold pack3
  have h0' : r0'.toNat + p0.toNat = r0.toNat + 2 ^ 64 * b0.toNat := by rw [hb0]; exact h0
  linarith [h0', h1.2, h2.2]

/-- Exact 3-limb + 2-limb addition (`R + D`, modular mod `2^192`). -/
theorem pack3_add2_exact (r0 r1 r2 d0 d1 : Word) :
    let t0 := r0 + d0
    let c0 := if BitVec.ult t0 r0 then 1#64 else 0#64
    let s1 := r1 + d1
    let c1a := if BitVec.ult s1 r1 then 1#64 else 0#64
    let t1 := s1 + c0
    let c1b := if BitVec.ult t1 s1 then 1#64 else 0#64
    let t2 := (r2 + c1a) + c1b
    pack3 t0 t1 t2 = (pack3 r0 r1 r2 + pack2 d0 d1) % 2 ^ 192 := by
  intro t0 c0 s1 c1a t1 c1b t2
  have ha0 := add_carry_nat r0 d0
  have ha1a := add_carry_nat r1 d1
  have ha1b := add_carry_nat s1 c0
  have hc0 : c0.toNat = if BitVec.ult t0 r0 then 1 else 0 := by dsimp [c0]; split_ifs <;> rfl
  have hc1a : c1a.toNat = if BitVec.ult s1 r1 then 1 else 0 := by dsimp [c1a]; split_ifs <;> rfl
  have hc1b : c1b.toNat = if BitVec.ult t1 s1 then 1 else 0 := by dsimp [c1b]; split_ifs <;> rfl
  have ht2 : t2.toNat + 2 ^ 64 * ((r2.toNat + c1a.toNat + c1b.toNat) / 2 ^ 64) =
      r2.toNat + c1a.toNat + c1b.toNat := by
    have : t2.toNat = (r2.toNat + c1a.toNat + c1b.toNat) % 2 ^ 64 := by
      change ((r2 + c1a) + c1b).toNat = _
      simp only [BitVec.toNat_add, Nat.mod_add_mod]
    rw [this, Nat.mod_add_div]
  have hsum : pack3 t0 t1 t2 + 2 ^ 192 * ((r2.toNat + c1a.toNat + c1b.toNat) / 2 ^ 64) =
      pack3 r0 r1 r2 + pack2 d0 d1 := by
    unfold pack3 pack2
    rw [← hc0] at ha0; rw [← hc1a] at ha1a; rw [← hc1b] at ha1b
    linarith [ha0, ha1a, ha1b, ht2]
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack3_lt t0 t1 t2)]

/-- Core mathematical theorem of Radix-`2^31` division. -/
theorem radix31_div_step {R D s : Nat} (hD1 : 1 ≤ D) (hR : R < 2 ^ 31 * D)
    (hs : (s = 0 ∧ D < 2 ^ 32) ∨ (2 ^ 31 ≤ D / 2 ^ s ∧ D / 2 ^ s < 2 ^ 32)) :
    let d_hi := D / 2 ^ s
    let r_hi := R / 2 ^ s
    let qhat := min (2 ^ 31 - 1) (r_hi / d_hi)
    0 < d_hi ∧ r_hi < 2 ^ 64 ∧
    (if R < qhat * D then qhat - 1 else qhat) = R / D ∧
    (if R < qhat * D then R + D - qhat * D else R - qhat * D) = R % D := by
  intro d_hi r_hi qhat
  have hdhi_pos : 0 < d_hi := by
    rcases hs with ⟨rfl, _⟩ | ⟨hlo, _⟩
    · simp [d_hi]; omega
    · omega
  have hrhi_lt : r_hi < 2 ^ 64 := by
    rcases hs with ⟨rfl, hDlt⟩ | ⟨_, hhi⟩
    · simp [r_hi]; nlinarith
    · have hDlt : D < 2 ^ 32 * 2 ^ s := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mp hhi
      have hRlt : R < 2 ^ 63 * 2 ^ s := by nlinarith
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr (by
        linarith [show 2 ^ 63 * 2 ^ s < 2 ^ 64 * 2 ^ s from Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos s)])
  have hq_lt : R / D < 2 ^ 31 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
  have hq_le_qhat : R / D ≤ qhat := by
    have hmul : (R / D) * d_hi ≤ r_hi := by
      have h1 : (R / D) * (d_hi * 2 ^ s) ≤ (R / D) * D := Nat.mul_le_mul_left _ (Nat.div_mul_le_self D (2 ^ s))
      have h2 : (R / D) * D ≤ R := Nat.div_mul_le_self R D
      have h3 : R < (r_hi + 1) * 2 ^ s := by
        have := Nat.lt_div_mul_add (a := R) (Nat.two_pow_pos s)
        dsimp [r_hi] at *; linarith
      have h4 : ((R / D) * d_hi) * 2 ^ s < (r_hi + 1) * 2 ^ s := by linarith
      have h5 := (Nat.mul_lt_mul_right (Nat.two_pow_pos s)).mp h4
      omega
    have hle1 : R / D ≤ r_hi / d_hi := (Nat.le_div_iff_mul_le hdhi_pos).mpr hmul
    dsimp [qhat]; omega
  have hqhat_le : qhat ≤ R / D + 1 := by
    rcases hs with ⟨rfl, _⟩ | ⟨hlo, _⟩
    · have : qhat ≤ R / D := by
        have : r_hi / d_hi = R / D := by simp [r_hi, d_hi]
        dsimp [qhat]; omega
      omega
    · have h1 : qhat * d_hi ≤ r_hi := by
        have hle : qhat ≤ r_hi / d_hi := Nat.min_le_right _ _
        exact le_trans (Nat.mul_le_mul_right d_hi hle) (Nat.div_mul_le_self r_hi d_hi)
      have h2 : qhat < 2 ^ 31 := by
        have : qhat ≤ 2 ^ 31 - 1 := Nat.min_le_left _ _
        omega
      have hD_decomp : D = d_hi * 2 ^ s + D % 2 ^ s := by
        rw [mul_comm]; exact (Nat.div_add_mod D (2 ^ s)).symm
      have hDmod : D % 2 ^ s < 2 ^ s := Nat.mod_lt D (Nat.two_pow_pos s)
      have hR_ge : r_hi * 2 ^ s ≤ R := Nat.div_mul_le_self R (2 ^ s)
      have hprod_lt : qhat * D < R + D := by
        have ha : qhat * (d_hi * 2 ^ s) ≤ r_hi * 2 ^ s := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right (2 ^ s) h1
        have hb : qhat * (D % 2 ^ s) < 2 ^ 31 * 2 ^ s := by
          have h1' : qhat * (D % 2 ^ s) ≤ (2 ^ 31 - 1) * (2 ^ s) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
          have h2' : (2 ^ 31 - 1) * 2 ^ s + 2 ^ s = 2 ^ 31 * 2 ^ s := by
            rw [← Nat.add_one_mul]; rfl
          omega
        have hc : 2 ^ 31 * 2 ^ s ≤ d_hi * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) hlo
        have hd : d_hi * 2 ^ s ≤ D := Nat.div_mul_le_self D (2 ^ s)
        have he : qhat * D = qhat * (d_hi * 2 ^ s) + qhat * (D % 2 ^ s) := by
          conv_lhs => rw [hD_decomp]; rw [Nat.mul_add]
        omega
      have hRlt2 : R < (R / D + 1) * D := by
        have := Nat.lt_div_mul_add (a := R) (by omega : 0 < D)
        linarith
      have hqlt : qhat * D < (R / D + 2) * D := by linarith
      have := (Nat.mul_lt_mul_right (by omega : 0 < D)).mp hqlt
      omega
  have hq_iff : (if R < qhat * D then qhat - 1 else qhat) = R / D ∧
      (if R < qhat * D then R + D - qhat * D else R - qhat * D) = R % D := by
    have hdivmod := Nat.div_add_mod R D
    have hdm_le := Nat.div_mul_le_self R D
    have hdm_lt : R < (R / D + 1) * D := by
      have := Nat.lt_div_mul_add (a := R) (by omega : 0 < D); linarith
    have hcases : qhat = R / D ∨ qhat = R / D + 1 := by
      generalize qhat = qh at hq_le_qhat hqhat_le; omega
    rcases hcases with hq | hq
    · have hnotlt : ¬(R < qhat * D) := by rw [hq]; omega
      rw [if_neg hnotlt, if_neg hnotlt, hq]
      exact ⟨rfl, by rw [mul_comm]; omega⟩
    · have hlt : R < qhat * D := by rw [hq]; exact hdm_lt
      rw [if_pos hlt, if_pos hlt]
      refine ⟨by rw [hq]; exact Nat.add_sub_cancel _ 1, ?_⟩
      rw [hq]; have : (R / D + 1) * D = D * (R / D) + D := by ring
      omega
  exact ⟨hdhi_pos, hrhi_lt, hq_iff.1, hq_iff.2⟩

/-- 256-bit two's-complement negation on 4 limbs `(~w + 1)` matches `(-pack4) % 2^256`! -/
theorem neg4_limbs_exact (w0 w1 w2 w3 : Word) :
    let x0 := (w0 ^^^ signExtend12 (-1#12)) + 1#64
    let c0 := if BitVec.ult x0 (signExtend12 1#12) then 1#64 else 0#64
    let x1 := (w1 ^^^ signExtend12 (-1#12)) + c0
    let c1 := if BitVec.ult x1 c0 then 1#64 else 0#64
    let x2 := (w2 ^^^ signExtend12 (-1#12)) + c1
    let c2 := if BitVec.ult x2 c1 then 1#64 else 0#64
    let x3 := (w3 ^^^ signExtend12 (-1#12)) + c2
    BitVec.ofNat 256 (pack4 x0 x1 x2 x3) = -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) := by
  intro x0 c0 x1 c1 x2 c2 x3
  have hnot : ∀ w : Word, (w ^^^ signExtend12 (-1#12)).toNat = 2 ^ 64 - 1 - w.toNat := fun w => by
    have hse : w ^^^ signExtend12 (-1#12) = ~~~w := by
      have h1 : signExtend12 (-1#12) = BitVec.allOnes 64 := by decide
      rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not]
      by_cases h : i < 64 <;> simp [h]
    rw [hse, BitVec.toNat_not]
  have hult_symm : ∀ a b : Word,
      (if BitVec.ult (a + b) b then (1#64 : Word) else 0#64).toNat =
      if BitVec.ult (a + b) a then 1 else 0 := fun a b => by
    simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
    have ha := a.isLt; have hb := b.isLt
    by_cases h : a.toNat + b.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h]; split_ifs <;> simp_all <;> omega
    · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
      rw [hmod]; split_ifs <;> simp_all <;> omega
  have ha0 := add_carry_nat (w0 ^^^ signExtend12 (-1#12)) 1#64
  have hc0 : c0.toNat = if BitVec.ult x0 (w0 ^^^ signExtend12 (-1#12)) then 1 else 0 := by
    have hse1 : signExtend12 (1#12) = 1#64 := by decide
    dsimp [c0, x0]; rw [hse1]; exact hult_symm _ _
  have ha1 := add_carry_nat (w1 ^^^ signExtend12 (-1#12)) c0
  have hc1 : c1.toNat = if BitVec.ult x1 (w1 ^^^ signExtend12 (-1#12)) then 1 else 0 :=
    hult_symm _ _
  have ha2 := add_carry_nat (w2 ^^^ signExtend12 (-1#12)) c1
  have hc2 : c2.toNat = if BitVec.ult x2 (w2 ^^^ signExtend12 (-1#12)) then 1 else 0 :=
    hult_symm _ _
  have ha3 := add_carry_nat (w3 ^^^ signExtend12 (-1#12)) c2
  have hsum : pack4 x0 x1 x2 x3 + pack4 w0 w1 w2 w3 +
      2 ^ 256 * (if BitVec.ult x3 (w3 ^^^ signExtend12 (-1#12)) then 1 else 0) = 2 ^ 256 := by
    unfold pack4
    have hn0 := hnot w0; have hn1 := hnot w1; have hn2 := hnot w2; have hn3 := hnot w3
    have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
    rw [← hc0] at ha0; rw [← hc1] at ha1; rw [← hc2] at ha2
    have hx0 : x0.toNat + 2 ^ 64 * c0.toNat = (w0 ^^^ signExtend12 (-1#12)).toNat + 1 := ha0
    have hx1 : x1.toNat + 2 ^ 64 * c1.toNat = (w1 ^^^ signExtend12 (-1#12)).toNat + c0.toNat := ha1
    have hx2 : x2.toNat + 2 ^ 64 * c2.toNat = (w2 ^^^ signExtend12 (-1#12)).toNat + c1.toNat := ha2
    have hx3 : x3.toNat + 2 ^ 64 * (if BitVec.ult x3 (w3 ^^^ signExtend12 (-1#12)) then 1 else 0) =
        (w3 ^^^ signExtend12 (-1#12)).toNat + c2.toNat := ha3
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (pack4_lt x0 x1 x2 x3), Nat.mod_eq_of_lt (pack4_lt w0 w1 w2 w3)]
  have hlt1 := pack4_lt x0 x1 x2 x3; have hlt2 := pack4_lt w0 w1 w2 w3
  by_cases hz : pack4 w0 w1 w2 w3 = 0
  · rw [hz] at hsum ⊢; simp; split_ifs at hsum <;> omega
  · have : pack4 x0 x1 x2 x3 = 2 ^ 256 - pack4 w0 w1 w2 w3 := by split_ifs at hsum <;> omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

end HermiteSVP.Dim4
