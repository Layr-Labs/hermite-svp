import RiscvCandidate.Fz2RoutineD

/-!
Mid fused later-row routine, part E: the long quotient (five Hensel words, nine limbs) from the
window state.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The canonical limb count of a value below `2^288`. -/
def len9 (q : Nat) : Nat :=
  (if q < 2 ^ 256 then 0 else 1) + (if q < 2 ^ 224 then 0 else 1) + (if q < 2 ^ 192 then 0 else 1) +
    (if q < 2 ^ 160 then 0 else 1) + (if q < 2 ^ 128 then 0 else 1) + (if q < 2 ^ 96 then 0 else 1) +
    (if q < 2 ^ 64 then 0 else 1) + (if q < 2 ^ 32 then 0 else 1) + (if q < 1 then 0 else 1)

theorem len9_spec (q : Nat) (hq : q < 2 ^ 288) :
    len9 q ≤ 9 ∧ q < 2 ^ (32 * len9 q) ∧ (0 < len9 q → 2 ^ (32 * (len9 q - 1)) ≤ q) ∧ (len9 q = 0 → q = 0) := by
  unfold len9
  by_cases a : q < 1
  · have : q = 0 := by omega
    subst this; norm_num
  by_cases b : q < 2 ^ 32
  · simp only [a, b, show q < 2 ^ 64 by omega, show q < 2 ^ 96 by omega, show q < 2 ^ 128 by omega,
      show q < 2 ^ 160 by omega, show q < 2 ^ 192 by omega, show q < 2 ^ 224 by omega, show q < 2 ^ 256 by omega,
      if_true, if_false]
    norm_num; omega
  by_cases c : q < 2 ^ 64
  · simp only [a, b, c, show q < 2 ^ 96 by omega, show q < 2 ^ 128 by omega,
      show q < 2 ^ 160 by omega, show q < 2 ^ 192 by omega, show q < 2 ^ 224 by omega, show q < 2 ^ 256 by omega,
      if_true, if_false]
    norm_num; omega
  by_cases d : q < 2 ^ 96
  · simp only [a, b, c, d, show q < 2 ^ 128 by omega,
      show q < 2 ^ 160 by omega, show q < 2 ^ 192 by omega, show q < 2 ^ 224 by omega, show q < 2 ^ 256 by omega,
      if_true, if_false]
    norm_num; omega
  by_cases e : q < 2 ^ 128
  · simp only [a, b, c, d, e, show q < 2 ^ 160 by omega, show q < 2 ^ 192 by omega, show q < 2 ^ 224 by omega,
      show q < 2 ^ 256 by omega, if_true, if_false]
    norm_num; omega
  by_cases f : q < 2 ^ 160
  · simp only [a, b, c, d, e, f, show q < 2 ^ 192 by omega, show q < 2 ^ 224 by omega,
      show q < 2 ^ 256 by omega, if_true, if_false]
    norm_num; omega
  by_cases g : q < 2 ^ 192
  · simp only [a, b, c, d, e, f, g, show q < 2 ^ 224 by omega, show q < 2 ^ 256 by omega, if_true, if_false]
    norm_num; omega
  by_cases h : q < 2 ^ 224
  · simp only [a, b, c, d, e, f, g, h, show q < 2 ^ 256 by omega, if_true, if_false]
    norm_num; omega
  by_cases i : q < 2 ^ 256
  · simp only [a, b, c, d, e, f, g, h, i, if_true, if_false]; norm_num; omega
  · simp only [a, b, c, d, e, f, g, h, i, if_true, if_false]; norm_num; omega

theorem wa_eq_iff (dst : Nat) (hd : dst < 288) (p r : Nat) (hp : p < 4096) (hr : r < 4096) :
    wordAddress (workSlot dst) p = wordAddress (workSlot dst) r ↔ p = r :=
  ⟨fun h => by_contra fun hne => ExactDiv.wordAddress_ne dst p r hd (by omega) (by omega) hne h,
   fun h => by rw [h]⟩

theorem sign_and (S : Bool) (q : Nat) :
    signWordOf S &&& BitVec.ofNat 64 (if q < 2 ^ (32 * (8 - 8)) then 0 else 1) = signWordOf (S && decide (q ≠ 0)) := by
  unfold signWordOf
  cases S <;> by_cases h : q = 0 <;> simp [h] <;> first | decide | (simp at h; omega)

theorem toNat_mulhu (a b : BitVec 64) : (rv64_mulhu a b).toNat = a.toNat * b.toNat / 2 ^ 64 := mulhu_toNat a b

set_option maxRecDepth 100000 in
theorem long4_tail (f1 : State) (dst : Nat) (hd : dst < 288) (q o : Nat) (inv : BitVec 64) (S : Bool)
    (hq : q < 2 ^ 288) (hA : q * o < 2 ^ 320) (ho : o < 2 ^ 64) (hinv : o * inv.toNat % 2 ^ 64 = 1)
    (pc : f1.pc = BitVec.ofNat 64 (4096 + 4 * 4102))
    (r3 : f1.getReg .x3 = BitVec.ofNat 64 (q * o % 2 ^ 64))
    (r5 : f1.getReg .x5 = BitVec.ofNat 64 (q * o / 2 ^ 64 % 2 ^ 64))
    (r6 : f1.getReg .x6 = BitVec.ofNat 64 (q * o / 2 ^ 128 % 2 ^ 64))
    (r13 : f1.getReg .x13 = BitVec.ofNat 64 (q * o / 2 ^ 192 % 2 ^ 64))
    (r8 : f1.getReg .x8 = BitVec.ofNat 64 (q * o / 2 ^ 256))
    (r12 : f1.getReg .x12 = BitVec.ofNat 64 o) (r4 : f1.getReg .x4 = inv)
    (r7 : f1.getReg .x7 = signWordOf S) (r9 : f1.getReg .x9 = workSlot dst) :
    ∃ fin, Runs Program.image f1 fin 75 102 ∧ TailOut f1 fin dst (sv S q) := by
  have oT : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  have ofl : ∀ x : Nat, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  -- step 0
  obtain ⟨pc0, x3a, v1, mem0, regs0⟩ := rH0End_fields f1 _ _ _ _ _ _ _ r3 r5 r6 r13 r8 r12 r4
  have run0 := run_rH0 f1 pc
  set g0 := rH0End f1
  obtain ⟨s0e, s0h, s0v⟩ := hstep q o inv.toNat 4 hinv ho (by norm_num)
  have R0 : q * o % 2 ^ (64 * (4 + 1)) = q * o := Nat.mod_eq_of_lt (by norm_num; exact hA)
  rw [R0] at s0e s0h s0v
  have hq0 : (BitVec.ofNat 64 (q * o % 2 ^ 64) * inv).toNat = q % 2 ^ 64 := by
    rw [BitVec.toNat_mul, ofl _ (Nat.mod_lt _ (by positivity))]; exact s0e
  have hh0 : (rv64_mulhu (BitVec.ofNat 64 (q * o % 2 ^ 64) * inv) (BitVec.ofNat 64 o)).toNat = q % 2 ^ 64 * o / 2 ^ 64 := by
    rw [toNat_mulhu, hq0, oT]
  have A4 : q * o / 2 ^ 256 < 2 ^ 64 := by omega
  have V0 : val4 (BitVec.ofNat 64 (q * o / 2 ^ 64 % 2 ^ 64)) (BitVec.ofNat 64 (q * o / 2 ^ 128 % 2 ^ 64))
      (BitVec.ofNat 64 (q * o / 2 ^ 192 % 2 ^ 64)) (BitVec.ofNat 64 (q * o / 2 ^ 256)) = q * o / 2 ^ 64 := by
    unfold val4
    rw [ofl _ (Nat.mod_lt _ (by positivity)), ofl _ (Nat.mod_lt _ (by positivity)), ofl _ (Nat.mod_lt _ (by positivity)),
      ofl _ A4]
    omega
  rw [V0, hh0] at v1
  rw [show q * o % 2 ^ 64 * inv.toNat % 2 ^ 64 * o / 2 ^ 64 = q % 2 ^ 64 * o / 2 ^ 64 by rw [s0e]] at s0v
  have V1 : val4 (g0.getReg .x5) (g0.getReg .x6) (g0.getReg .x13) (g0.getReg .x8) = q / 2 ^ 64 * o % 2 ^ 256 := by
    rw [v1]; norm_num at s0v ⊢; exact s0v
  -- step 1
  set b1 := g0.getReg .x5; set b2 := g0.getReg .x6; set b3 := g0.getReg .x13; set b4 := g0.getReg .x8
  have pc0' : g0.pc = BitVec.ofNat 64 (4096 + 4 * 4111) := by rw [pc0, pc]; decide
  have r12a : g0.getReg .x12 = BitVec.ofNat 64 o := by
    rw [regs0 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12]
  have r4a : g0.getReg .x4 = inv := by
    rw [regs0 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r4]
  obtain ⟨pc1, x5b, v2, mem1, regs1⟩ := rH1End_fields g0 b1 b2 b3 b4 _ _ rfl rfl rfl rfl r12a r4a
  have run1 := run_rH1 g0 pc0'
  set g1 := rH1End g0
  obtain ⟨s1e, s1h, s1v⟩ := hstep (q / 2 ^ 64) o inv.toNat 3 hinv ho (by norm_num)
  have b1lt := b1.isLt; have b2lt := b2.isLt; have b3lt := b3.isLt; have b4lt := b4.isLt
  have R1 : q / 2 ^ 64 * o % 2 ^ (64 * (3 + 1)) = b1.toNat + (b2.toNat + b3.toNat * 2 ^ 64 + b4.toNat * 2 ^ 128) * 2 ^ 64 := by
    rw [show 64 * (3 + 1) = 256 by norm_num, ← V1]; unfold val4; ring
  rw [R1] at s1e s1h s1v
  have m1 : (b1.toNat + (b2.toNat + b3.toNat * 2 ^ 64 + b4.toNat * 2 ^ 128) * 2 ^ 64) % 2 ^ 64 = b1.toNat := by omega
  have d1 : (b1.toNat + (b2.toNat + b3.toNat * 2 ^ 64 + b4.toNat * 2 ^ 128) * 2 ^ 64) / 2 ^ 64 =
      b2.toNat + b3.toNat * 2 ^ 64 + b4.toNat * 2 ^ 128 := by omega
  rw [m1] at s1e s1h s1v; rw [d1] at s1v
  have hq1 : (b1 * inv).toNat = q / 2 ^ 64 % 2 ^ 64 := by rw [BitVec.toNat_mul]; exact s1e
  have hh1 : (rv64_mulhu (b1 * inv) (BitVec.ofNat 64 o)).toNat = b1.toNat * inv.toNat % 2 ^ 64 * o / 2 ^ 64 := by
    rw [toNat_mulhu, BitVec.toNat_mul, oT]
  rw [hh1] at v2
  have V2 : (g1.getReg .x6).toNat + (g1.getReg .x13).toNat * 2 ^ 64 + (g1.getReg .x8).toNat * 2 ^ 128 =
      q / 2 ^ 128 * o % 2 ^ 192 := by
    rw [v2]; rw [show q / 2 ^ 128 = q / 2 ^ 64 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num]; norm_num at s1v ⊢; exact s1v
  -- step 2
  set c2 := g1.getReg .x6; set c3 := g1.getReg .x13; set c4 := g1.getReg .x8
  have pc1' : g1.pc = BitVec.ofNat 64 (4096 + 4 * 4118) := by rw [pc1, pc0']; decide
  have r12b : g1.getReg .x12 = BitVec.ofNat 64 o := by
    rw [regs1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12a]
  have r4b : g1.getReg .x4 = inv := by
    rw [regs1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r4a]
  obtain ⟨pc2, x6c, v3, mem2, regs2⟩ := rH2End_fields g1 c2 c3 c4 _ _ rfl rfl rfl r12b r4b
  have run2 := run_rH2 g1 pc1'
  set g2 := rH2End g1
  obtain ⟨s2e, s2h, s2v⟩ := hstep (q / 2 ^ 128) o inv.toNat 2 hinv ho (by norm_num)
  have c2lt := c2.isLt; have c3lt := c3.isLt; have c4lt := c4.isLt
  have R2 : q / 2 ^ 128 * o % 2 ^ (64 * (2 + 1)) = c2.toNat + (c3.toNat + c4.toNat * 2 ^ 64) * 2 ^ 64 := by
    rw [show 64 * (2 + 1) = 192 by norm_num, ← V2]; ring
  rw [R2] at s2e s2h s2v
  have m2 : (c2.toNat + (c3.toNat + c4.toNat * 2 ^ 64) * 2 ^ 64) % 2 ^ 64 = c2.toNat := by omega
  have d2 : (c2.toNat + (c3.toNat + c4.toNat * 2 ^ 64) * 2 ^ 64) / 2 ^ 64 = c3.toNat + c4.toNat * 2 ^ 64 := by omega
  rw [m2] at s2e s2h s2v; rw [d2] at s2v
  have hq2 : (c2 * inv).toNat = q / 2 ^ 128 % 2 ^ 64 := by rw [BitVec.toNat_mul]; exact s2e
  have hh2 : (rv64_mulhu (c2 * inv) (BitVec.ofNat 64 o)).toNat = c2.toNat * inv.toNat % 2 ^ 64 * o / 2 ^ 64 := by
    rw [toNat_mulhu, BitVec.toNat_mul, oT]
  rw [hh2] at v3
  have V3 : (g2.getReg .x13).toNat + (g2.getReg .x8).toNat * 2 ^ 64 = q / 2 ^ 192 * o % 2 ^ 128 := by
    rw [v3]; rw [show q / 2 ^ 192 = q / 2 ^ 128 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num]; norm_num at s2v ⊢; exact s2v
  -- step 3
  set e3 := g2.getReg .x13; set e4 := g2.getReg .x8
  have pc2' : g2.pc = BitVec.ofNat 64 (4096 + 4 * 4123) := by rw [pc2, pc1']; decide
  have r12c : g2.getReg .x12 = BitVec.ofNat 64 o := by
    rw [regs2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), r12b]
  have r4c : g2.getReg .x4 = inv := by
    rw [regs2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), r4b]
  obtain ⟨pc3, x13e, x8e, mem3, regs3⟩ := rH3End_fields g2 e3 e4 _ _ rfl rfl r12c r4c
  have run3 := run_rH3 g2 pc2'
  set g3 := rH3End g2
  obtain ⟨s3e, s3h, s3v⟩ := hstep (q / 2 ^ 192) o inv.toNat 1 hinv ho (by norm_num)
  have e3lt := e3.isLt; have e4lt := e4.isLt
  have R3 : q / 2 ^ 192 * o % 2 ^ (64 * (1 + 1)) = e3.toNat + e4.toNat * 2 ^ 64 := by rw [show 64 * (1 + 1) = 128 by norm_num, ← V3]
  rw [R3] at s3e s3h s3v
  have m3 : (e3.toNat + e4.toNat * 2 ^ 64) % 2 ^ 64 = e3.toNat := by omega
  have d3 : (e3.toNat + e4.toNat * 2 ^ 64) / 2 ^ 64 = e4.toNat := by omega
  rw [m3] at s3e s3h s3v; rw [d3] at s3v
  have hq3 : (e3 * inv).toNat = q / 2 ^ 192 % 2 ^ 64 := by rw [BitVec.toNat_mul]; exact s3e
  have q4lt : q / 2 ^ 256 < 2 ^ 64 := by omega
  have hq4 : ((e4 - rv64_mulhu (e3 * inv) (BitVec.ofNat 64 o)) * inv).toNat = q / 2 ^ 256 := by
    rw [BitVec.toNat_mul, lastsub, toNat_mulhu, BitVec.toNat_mul, oT]
    rw [show 64 * 1 = 64 by norm_num] at s3v
    rw [s3v, show q / 2 ^ 256 = q / 2 ^ 192 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num,
      (hensel_step _ o inv.toNat hinv).1, Nat.mod_eq_of_lt (by rw [Nat.div_div_eq_div_mul]; omega)]
  -- the quotient words
  have pc3' : g3.pc = BitVec.ofNat 64 (4096 + 4 * 4127) := by rw [pc3, pc2']; decide
  have x3f : g3.getReg .x3 = BitVec.ofNat 64 (q * o % 2 ^ 64) * inv := by
    rw [regs3 .x3 (by decide) (by decide) (by decide), regs2 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x3a]
  have x5f : g3.getReg .x5 = b1 * inv := by
    rw [regs3 .x5 (by decide) (by decide) (by decide), regs2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), x5b]
  have x6f : g3.getReg .x6 = c2 * inv := by rw [regs3 .x6 (by decide) (by decide) (by decide), x6c]
  have keep : ∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      g3.getReg r = f1.getReg r := by
    intro r a b c d e f g h
    rw [regs3 r d e f, regs2 r c d e f g, regs1 r b c d e f g h, regs0 r a b c d e f g h]
  obtain ⟨pcL, memL, regsL⟩ := rLSEnd_fields g3 _ _ _ _ _ _ _ x3f x5f x6f x13e x8e
    (by rw [keep .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r7])
    (by rw [keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9])
  have runL := run_rLS g3 dst hd pc3'
    (by rw [keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9])
  set fin := rLSEnd g3
  set Q0 := BitVec.ofNat 64 (q * o % 2 ^ 64) * inv
  set Q1 := b1 * inv
  set Q2 := c2 * inv
  set Q3 := e3 * inv
  set Q4 := (e4 - rv64_mulhu (e3 * inv) (BitVec.ofNat 64 o)) * inv
  have T0 : Q0.toNat = q % 2 ^ 64 := hq0
  have T1 : Q1.toNat = q / 2 ^ 64 % 2 ^ 64 := hq1
  have T2 : Q2.toNat = q / 2 ^ 128 % 2 ^ 64 := hq2
  have T3 : Q3.toNat = q / 2 ^ 192 % 2 ^ 64 := hq3
  have T4 : Q4.toNat = q / 2 ^ 256 := hq4
  have zv : ∀ j : Nat, j < 9 → (((zc Q0 Q1 Q2 Q3 Q4).getD j 0).toNat = 0 ↔ q < 2 ^ (32 * (8 - j))) := by
    intro j hj
    interval_cases j <;>
      simp only [zc, List.getD_cons_succ, List.getD_cons_zero, toNat_or_zero, shr32_toNat, T0, T1, T2, T3, T4] <;>
      omega
  have ind : ∀ j : Nat, j < 9 → ltBit ((zc Q0 Q1 Q2 Q3 Q4).getD j 0) =
      BitVec.ofNat 64 (if q < 2 ^ (32 * (8 - j)) then 0 else 1) := fun j hj => ind_eq _ _ (zv j hj)
  have lenW : lenW9 Q0 Q1 Q2 Q3 Q4 = BitVec.ofNat 64 (len9 q) := by
    unfold lenW9
    simp only
    rw [ind 0 (by norm_num), ind 1 (by norm_num), ind 2 (by norm_num), ind 3 (by norm_num), ind 4 (by norm_num),
      ind 5 (by norm_num), ind 6 (by norm_num), ind 7 (by norm_num), ind 8 (by norm_num)]
    simp only [← BitVec.ofNat_add]; rfl
  have signW : signWordOf S &&& ltBit ((zc Q0 Q1 Q2 Q3 Q4).getD 8 0) = signWordOf (S && decide (q ≠ 0)) := by
    rw [ind 8 (by norm_num)]; exact sign_and S q
  have a0 : workSlot dst + signExtend12 0 = wordAddress (workSlot dst) 0 := by unfold wordAddress; congr 1
  have a8 : workSlot dst + signExtend12 8 = wordAddress (workSlot dst) 8 := by unfold wordAddress; congr 1
  have a16 : workSlot dst + signExtend12 16 = wordAddress (workSlot dst) 16 := by unfold wordAddress; congr 1
  have a24 : workSlot dst + signExtend12 24 = wordAddress (workSlot dst) 24 := by unfold wordAddress; congr 1
  have a32 : workSlot dst + signExtend12 32 = wordAddress (workSlot dst) 32 := by unfold wordAddress; congr 1
  have a40 : workSlot dst + signExtend12 40 = wordAddress (workSlot dst) 40 := by unfold wordAddress; congr 1
  have a48 : workSlot dst + signExtend12 48 = wordAddress (workSlot dst) 48 := by unfold wordAddress; congr 1
  have a56 : workSlot dst + signExtend12 56 = wordAddress (workSlot dst) 56 := by unfold wordAddress; congr 1
  have a64 : workSlot dst + signExtend12 64 = wordAddress (workSlot dst) 64 := by unfold wordAddress; congr 1
  have a72 : workSlot dst + signExtend12 72 = wordAddress (workSlot dst) 72 := by unfold wordAddress; congr 1
  have a80 : workSlot dst + signExtend12 80 = wordAddress (workSlot dst) 80 := by unfold wordAddress; congr 1
  have memF : ∀ a, fin.getMem a =
      if a = wordAddress (workSlot dst) 64 then BitVec.ofNat 64 (q / 2 ^ 192 % 2 ^ 64 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 48 then BitVec.ofNat 64 (q / 2 ^ 128 % 2 ^ 64 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 32 then BitVec.ofNat 64 (q / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 16 then BitVec.ofNat 64 (q % 2 ^ 64 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 8 then BitVec.ofNat 64 (len9 q)
      else if a = wordAddress (workSlot dst) 0 then signWordOf (S && decide (q ≠ 0))
      else if a = wordAddress (workSlot dst) 24 then BitVec.ofNat 64 (q % 2 ^ 64 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 40 then BitVec.ofNat 64 (q / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 56 then BitVec.ofNat 64 (q / 2 ^ 128 % 2 ^ 64 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 72 then BitVec.ofNat 64 (q / 2 ^ 192 % 2 ^ 64 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 80 then BitVec.ofNat 64 (q / 2 ^ 256)
      else f1.getMem a := by
    intro a
    rw [memL, a64, a48, a32, a16, a8, a0, a24, a40, a56, a72, a80, lenW, signW, lo32_val, lo32_val, lo32_val, lo32_val,
      hi32_val, hi32_val, hi32_val, hi32_val, T0, T1, T2, T3, ofT Q4, T4, mem3, mem2, mem1, mem0]
  have q288 : q < 2 ^ 288 := hq
  obtain ⟨nle, hP, htop9, hzero⟩ := len9_spec q q288
  have lv : ∀ k : Nat, k < 9 → (fun j => q / 2 ^ (32 * j) % 2 ^ 32) k =
      [q % 2 ^ 64 % 2 ^ 32, q % 2 ^ 64 / 2 ^ 32, q / 2 ^ 64 % 2 ^ 64 % 2 ^ 32, q / 2 ^ 64 % 2 ^ 64 / 2 ^ 32,
        q / 2 ^ 128 % 2 ^ 64 % 2 ^ 32, q / 2 ^ 128 % 2 ^ 64 / 2 ^ 32, q / 2 ^ 192 % 2 ^ 64 % 2 ^ 32,
        q / 2 ^ 192 % 2 ^ 64 / 2 ^ 32, q / 2 ^ 256].getD k 0 := by
    intro k hk; interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;> omega
  have W : ∀ p r : Nat, p < 4096 → r < 4096 →
      (wordAddress (workSlot dst) p = wordAddress (workSlot dst) r ↔ p = r) := fun p r hp hr => wa_eq_iff dst hd p r hp hr
  obtain ⟨st, vl⟩ := fz_stores fin (workSlot dst) (workSlot_safe dst hd) q (len9 q) (S && decide (q ≠ 0)) (by omega)
    hP htop9 (by intro h; have := hzero h; simp [this])
    (by
      rw [← ExactDiv.wordAddress_zero (workSlot dst), memF]
      simp only [W 0 64 (by norm_num) (by norm_num), W 0 48 (by norm_num) (by norm_num), W 0 32 (by norm_num) (by norm_num),
        W 0 16 (by norm_num) (by norm_num), W 0 8 (by norm_num) (by norm_num), Nat.reduceEqDiff, ↓reduceIte])
    (by
      rw [show workSlot dst + 8 = wordAddress (workSlot dst) 8 from rfl, memF]
      simp only [W 8 64 (by norm_num) (by norm_num), W 8 48 (by norm_num) (by norm_num), W 8 32 (by norm_num) (by norm_num),
        W 8 16 (by norm_num) (by norm_num), Nat.reduceEqDiff, ↓reduceIte])
    (by
      intro i hi
      have hi9 : i < 9 := by omega
      rw [show limbAddress (workSlot dst) i = wordAddress (workSlot dst) (16 + 8 * i) from rfl, memF]
      have e := lv i hi9
      simp only at e
      rw [e]
      interval_cases i <;>
        simp (disch := norm_num) only [Nat.reduceMul, Nat.reduceAdd, W, Nat.reduceEqDiff, ↓reduceIte,
          List.getD_cons_zero, List.getD_cons_succ])
  refine ⟨fin, (((run0.thenDo run1).thenDo run2).thenDo run3).thenDo runL, ⟨?_, ⟨_, _, st, ?_⟩, ?_, ?_⟩⟩
  · rw [pcL, keep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [signedLimbValue, vl]
    unfold sv; cases S <;> by_cases h : q = 0 <;> simp [h]
  · intro a outside
    rw [memF, if_neg (outside 64 (by norm_num)), if_neg (outside 48 (by norm_num)), if_neg (outside 32 (by norm_num)),
      if_neg (outside 16 (by norm_num)), if_neg (outside 8 (by norm_num)), if_neg (outside 0 (by norm_num)),
      if_neg (outside 24 (by norm_num)), if_neg (outside 40 (by norm_num)), if_neg (outside 56 (by norm_num)),
      if_neg (outside 72 (by norm_num)), if_neg (outside 80 (by norm_num))]
  · intro reg h3 h4 h5 h6 h7 h8 h11 h12 h13 h14 h15
    rw [regsL reg h3 h5 h6 h7 h11 h12 h13 h14 h15, keep reg h3 h5 h6 h8 h11 h13 h14 h15]

end HermiteSVP.RiscvCandidate.Fz
