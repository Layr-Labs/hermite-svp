import Submission.BigIntMul

/-!
# Verified Register-Held Baugh–Wooley `8×8` Signed Multiplication (`bi_mul_s`)

`bi_mul_s` (`PC 269 → 1473..1652`): computes `getS s' dst 16 = getS s pa 8 * getS s pb 8`
in `≤ 835` cycles using ONLY caller-saved registers (`x2..x7, x10..x15, x28..x31`), zero header/temp
memory writes, and exact Baugh–Wooley two's-complement correction modulo `2^1024` (valid for ALL
8-limb signed inputs, including `-2^511 * -2^511 = 2^1022 < 2^1023`).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem taddr_mul_eq {tb slot L : Nat} (_htb : tb + slot * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 tb + BitVec.ofNat 64 slot * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (tb + slot * (8 * L)) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

private theorem rdW_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  simp [rdW, MachineState.getMem, h]

private theorem getU_mem_eq {s s' : State} (h : s'.mem = s.mem) (ptr L : Nat) : getU s' ptr L = getU s ptr L :=
  getU_congr fun t _ => rdW_mem_eq h (ptr + 8 * t)

private theorem getU_split_local (s : State) (ptr : Nat) :
    ∀ (m n : Nat), getU s ptr (m + n) = getU s ptr m + 2 ^ (64 * m) * getU s (ptr + 8 * m) n := by
  intro m n
  induction n with
  | zero => simp [getU]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, getU_succ, getU_succ, ih]
    have haddr : ptr + 8 * (m + n) = ptr + 8 * m + 8 * n := by ring
    have hpow : 2 ^ (64 * (m + n)) = 2 ^ (64 * m) * 2 ^ (64 * n) := by
      rw [← pow_add]; congr 1; ring
    rw [haddr, hpow]; ring

private theorem step_addi_imm {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {val off : Nat} (hidx : idx < 2 ^ 40) (hoff : off < 2048) (hrd0 : rd ≠ .x0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (BitVec.ofNat 12 off))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 val) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (val + off) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (val + off))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, bv64_add_sext12_nat hoff]) hrd0

theorem getS_msb_is_neg {s : State} {ptr L : Nat} (hL : 0 < L) :
    (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63 ↔ 0 ≤ getS s ptr L := by
  unfold getS; dsimp only
  rw [getU_split_top s ptr L hL]
  have h1 := getU_lt s ptr (L - 1)
  have hp : 2 ^ (64 * L) = 2 ^ 64 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L = 64 + 64 * (L - 1) by omega, Nat.pow_add]
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u := getU s ptr (L - 1)
  set w := (rdW s (ptr + 8 * (L - 1))).toNat
  have hw := (rdW s (ptr + 8 * (L - 1))).isLt
  have hcond : u + w * P < 2 ^ (64 * L - 1) ↔ w < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  by_cases hs : w < 2 ^ 63
  · rw [if_pos (hcond.mpr hs)]; exact ⟨fun _ => by positivity, fun _ => hs⟩
  · rw [if_neg (fun h => hs (hcond.mp h))]
    constructor
    · intro h; exact (hs h).elim
    · intro h; have : (u : Int) + (w : Int) * P < (2 ^ 64 : Int) * P := by
        have h1Z : (u : Int) < P := by exact_mod_cast h1
        have hwZ : (w : Int) < 2 ^ 64 := by exact_mod_cast hw
        have hPZ : (0 : Int) < P := by exact_mod_cast hP
        nlinarith
      have hsub : ((u + w * P : Nat) : Int) - ((2 ^ (64 * L) : Nat) : Int) < 0 := by
        rw [hp]; push_cast; linarith
      linarith

theorem getU_abs_of_getS {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (habs : if 0 ≤ getS s src L then getU s' dst L = getU s src L
            else getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L)) :
    (getU s' dst L : Int) = |getS s src L| := by
  unfold getS at habs ⊢; dsimp only at habs ⊢
  have hlt := getU_lt s src L
  have hp : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
    conv_lhs => rw [show 64 * L = (64 * L - 1) + 1 by omega, Nat.pow_succ]
    ring
  by_cases hs : getU s src L < 2 ^ (64 * L - 1)
  · rw [if_pos hs] at habs ⊢
    rw [if_pos (by positivity)] at habs
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast habs
  · rw [if_neg hs] at habs ⊢
    have hneg : (getU s src L : Int) - (2 ^ (64 * L) : Nat) < 0 := by omega
    rw [if_neg (by omega)] at habs
    have hmod : (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L) = 2 ^ (64 * L) - getU s src L :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at habs
    rw [abs_of_neg hneg]
    have : (getU s' dst L : Int) = (2 ^ (64 * L) : Int) - (getU s src L : Int) := by
      rw [habs, Nat.cast_sub hlt.le]; push_cast; rfl
    push_cast at hneg ⊢; linarith

/-- Header slots compatibility predicate (unused by register-held `bi_mul_s8`, kept for frame uniformity). -/
def MulsHdr (sb a : Nat) : Prop :=
  a = sb + 24 ∨ a = sb + 32 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208

/-- Worst-case cycle upper bound for register-held Baugh–Wooley `8×8` `bi_mul_s` (name kept for caller compat). -/
def cyBiMulS10 : Nat := 835

-- =====================================================================
-- 1. Pure arithmetic lemmas for 8×8 schoolbook + Baugh–Wooley
-- =====================================================================

private def u8 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 +
  w4.toNat * 2 ^ 256 + w5.toNat * 2 ^ 320 + w6.toNat * 2 ^ 384 + w7.toNat * 2 ^ 448

private theorem getU_8_eq (s : State) (ptr : Nat) :
    getU s ptr 8 = u8 (rdW s ptr) (rdW s (ptr + 8)) (rdW s (ptr + 16)) (rdW s (ptr + 24))
                      (rdW s (ptr + 32)) (rdW s (ptr + 40)) (rdW s (ptr + 48)) (rdW s (ptr + 56)) := by
  simp only [getU, u8, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring_nf

private theorem getU_16_split (s : State) (ptr : Nat) :
    getU s ptr 16 =
      getU s ptr 8 +
      u8 (rdW s (ptr + 64)) (rdW s (ptr + 72)) (rdW s (ptr + 80)) (rdW s (ptr + 88))
         (rdW s (ptr + 96)) (rdW s (ptr + 104)) (rdW s (ptr + 112)) (rdW s (ptr + 120)) * 2 ^ 512 := by
  have hsp := getU_split_local s ptr 8 8
  rw [show 8 + 8 = 16 by decide, show 8 * 8 = 64 by decide, show 64 * 8 = 512 by decide] at hsp
  rw [hsp, getU_8_eq s (ptr + 64)]
  simp only [show ptr + 64 + 8 = ptr + 72 by omega, show ptr + 64 + 16 = ptr + 80 by omega,
    show ptr + 64 + 24 = ptr + 88 by omega, show ptr + 64 + 32 = ptr + 96 by omega,
    show ptr + 64 + 40 = ptr + 104 by omega, show ptr + 64 + 48 = ptr + 112 by omega,
    show ptr + 64 + 56 = ptr + 120 by omega]
  ring

private theorem mul_acc0_eq (d a b : BitVec 64) :
    let p := a * b
    let hi := rv64_mulhu a b
    let r := d + p
    let c1 : BitVec 64 := if r.toNat < p.toNat then 1#64 else 0#64
    let cy := hi + c1
    r.toNat + cy.toNat * 2 ^ 64 = d.toNat + a.toNat * b.toNat := by
  intro p hi r c1 cy
  have ha := a.isLt; have hb := b.isLt; have hd := d.isLt
  have hp_t : p.toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  have hhi_t : hi.toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    dsimp only [hi]; rw [rv64_mulhu_eq, bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb))]
  have hmul : p.toNat + hi.toNat * 2 ^ 64 = a.toNat * b.toNat := by omega
  have hr_add : r.toNat + c1.toNat * 2 ^ 64 = d.toNat + p.toNat := by
    have hr_t : r.toNat = (d.toNat + p.toNat) % 2 ^ 64 := BitVec.toNat_add d p
    have hp_lt := p.isLt
    have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
    dsimp only [c1]
    by_cases h : r.toNat < p.toNat
    · rw [if_pos h, h10.1]; omega
    · rw [if_neg h, h10.2]; omega
  have hsum_le : d.toNat + a.toNat * b.toNat ≤ (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    have := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 64 - 1 by omega) (show b.toNat ≤ 2 ^ 64 - 1 by omega)
    omega
  have hcy_lt : hi.toNat + c1.toNat < 2 ^ 64 := by
    have h1 : (hi.toNat + c1.toNat) * 2 ^ 64 ≤ d.toNat + a.toNat * b.toNat := by
      have : r.toNat + (hi.toNat + c1.toNat) * 2 ^ 64 = d.toNat + a.toNat * b.toNat := by linarith
      omega
    omega
  have hcy_t : cy.toNat = hi.toNat + c1.toNat := by
    dsimp only [cy]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hcy_lt]
  rw [hcy_t]; linarith

private theorem mul_acc_eq (d a b c : BitVec 64) :
    let p := a * b
    let hi := rv64_mulhu a b
    let w1 := d + p
    let c1 : BitVec 64 := if w1.toNat < p.toNat then 1#64 else 0#64
    let hi1 := hi + c1
    let r := w1 + c
    let c2 : BitVec 64 := if r.toNat < c.toNat then 1#64 else 0#64
    let cy := hi1 + c2
    r.toNat + cy.toNat * 2 ^ 64 = d.toNat + a.toNat * b.toNat + c.toNat := by
  intro p hi w1 c1 hi1 r c2 cy
  have ha := a.isLt; have hb := b.isLt; have hd := d.isLt; have hc := c.isLt
  have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
  have hp_t : p.toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  have hhi_t : hi.toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    dsimp only [hi]; rw [rv64_mulhu_eq, bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb))]
  have hmul : p.toNat + hi.toNat * 2 ^ 64 = a.toNat * b.toNat := by omega
  have hw1_add : w1.toNat + c1.toNat * 2 ^ 64 = d.toNat + p.toNat := by
    have hw1_t : w1.toNat = (d.toNat + p.toNat) % 2 ^ 64 := BitVec.toNat_add d p
    have hp_lt := p.isLt
    dsimp only [c1]
    by_cases h : w1.toNat < p.toNat
    · rw [if_pos h, h10.1]; omega
    · rw [if_neg h, h10.2]; omega
  have hr_add : r.toNat + c2.toNat * 2 ^ 64 = w1.toNat + c.toNat := by
    have hr_t : r.toNat = (w1.toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add w1 c
    have hw1_lt := w1.isLt
    dsimp only [c2]
    by_cases h : r.toNat < c.toNat
    · rw [if_pos h, h10.1]; omega
    · rw [if_neg h, h10.2]; omega
  have htot : r.toNat + (hi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 = d.toNat + a.toNat * b.toNat + c.toNat := by
    linarith
  have hsum_le : d.toNat + a.toNat * b.toNat + c.toNat ≤ (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) := by
    have := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 64 - 1 by omega) (show b.toNat ≤ 2 ^ 64 - 1 by omega)
    omega
  have hcy_lt : hi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by omega
  have hhi1_t : hi1.toNat = hi.toNat + c1.toNat := by
    dsimp only [hi1]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hcy_t : cy.toNat = hi.toNat + c1.toNat + c2.toNat := by
    dsimp only [cy]; rw [BitVec.toNat_add, hhi1_t, Nat.mod_eq_of_lt hcy_lt]
  rw [hcy_t]; exact htot

private theorem sub_word0_eq (d x : BitVec 64) :
    let bw : BitVec 64 := if d.toNat < x.toNat then 1#64 else 0#64
    let r := d - x
    bw.toNat ≤ 1 ∧ (r.toNat : Int) + (x.toNat : Int) = (d.toNat : Int) + (bw.toNat : Int) * (2 ^ 64 : Int) := by
  intro bw r
  have hd := d.isLt; have hx := x.isLt
  have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
  have hr : r.toNat = (2 ^ 64 - x.toNat + d.toNat) % 2 ^ 64 := BitVec.toNat_sub d x
  dsimp only [bw]
  by_cases h : d.toNat < x.toNat
  · rw [if_pos h, h10.1]; omega
  · rw [if_neg h, h10.2]; omega

private theorem sub_word_mid_eq (d x bw : BitVec 64) (hbw : bw.toNat ≤ 1) :
    let b1 : BitVec 64 := if d.toNat < x.toNat then 1#64 else 0#64
    let w1 := d - x
    let b2 : BitVec 64 := if w1.toNat < bw.toNat then 1#64 else 0#64
    let r := w1 - bw
    let bw' := b1 + b2
    bw'.toNat ≤ 1 ∧
    (r.toNat : Int) + (x.toNat : Int) + (bw.toNat : Int) = (d.toNat : Int) + (bw'.toNat : Int) * (2 ^ 64 : Int) := by
  intro b1 w1 b2 r bw'
  have hd := d.isLt; have hx := x.isLt; have hw1_lt := w1.isLt
  have h10 : (1#64 : BitVec 64).toNat = 1 ∧ (0#64 : BitVec 64).toNat = 0 := by decide
  have h1 := sub_word0_eq d x
  have h2 := sub_word0_eq w1 bw
  have hb1_le : b1.toNat ≤ 1 := h1.1
  have hb2_le : b2.toNat ≤ 1 := h2.1
  have hnot_both : ¬(b1.toNat = 1 ∧ b2.toNat = 1) := by
    rintro ⟨hb1, hb2⟩
    have hlt1 : d.toNat < x.toNat := by dsimp only [b1] at hb1; split_ifs at hb1 <;> omega
    have hlt2 : w1.toNat < bw.toNat := by dsimp only [b2] at hb2; split_ifs at hb2 <;> omega
    have : w1.toNat = 2 ^ 64 + d.toNat - x.toNat := by
      have hr : w1.toNat = (2 ^ 64 - x.toNat + d.toNat) % 2 ^ 64 := BitVec.toNat_sub d x
      omega
    omega
  have hbw'_t : bw'.toNat = b1.toNat + b2.toNat := by
    dsimp only [bw']; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  rw [hbw'_t]; push_cast; linarith [h1.2, h2.2]

private theorem sub_word_top_mod (d x bw : BitVec 64) :
    (((d - x - bw).toNat : Int) - ((d.toNat : Int) - (x.toNat : Int) - (bw.toNat : Int))) % (2 ^ 64 : Int) = 0 := by
  have h1 := sub_word0_eq d x
  have h2 := sub_word0_eq (d - x) bw
  have heq : ((d - x - bw).toNat : Int) - ((d.toNat : Int) - (x.toNat : Int) - (bw.toNat : Int)) =
      (2 ^ 64 : Int) * (((if d.toNat < x.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int) +
                        ((if (d - x).toNat < bw.toNat then (1#64 : BitVec 64) else 0#64).toNat : Int)) := by
    linarith [h1.2, h2.2]
  rw [heq]; exact Int.mul_emod_right _ _

set_option exponentiation.threshold 1024 in
private theorem sub8_mod512 (d0 d1 d2 d3 d4 d5 d6 d7 x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64)
    (r0 r1 r2 r3 r4 r5 r6 r7 b0 b1 b2 b3 b4 b5 b6 : BitVec 64)
    (h0 : b0.toNat ≤ 1 ∧ (r0.toNat : Int) + (x0.toNat : Int) = (d0.toNat : Int) + (b0.toNat : Int) * (2 ^ 64 : Int))
    (h1 : b1.toNat ≤ 1 ∧ (r1.toNat : Int) + (x1.toNat : Int) + (b0.toNat : Int) = (d1.toNat : Int) + (b1.toNat : Int) * (2 ^ 64 : Int))
    (h2 : b2.toNat ≤ 1 ∧ (r2.toNat : Int) + (x2.toNat : Int) + (b1.toNat : Int) = (d2.toNat : Int) + (b2.toNat : Int) * (2 ^ 64 : Int))
    (h3 : b3.toNat ≤ 1 ∧ (r3.toNat : Int) + (x3.toNat : Int) + (b2.toNat : Int) = (d3.toNat : Int) + (b3.toNat : Int) * (2 ^ 64 : Int))
    (h4 : b4.toNat ≤ 1 ∧ (r4.toNat : Int) + (x4.toNat : Int) + (b3.toNat : Int) = (d4.toNat : Int) + (b4.toNat : Int) * (2 ^ 64 : Int))
    (h5 : b5.toNat ≤ 1 ∧ (r5.toNat : Int) + (x5.toNat : Int) + (b4.toNat : Int) = (d5.toNat : Int) + (b5.toNat : Int) * (2 ^ 64 : Int))
    (h6 : b6.toNat ≤ 1 ∧ (r6.toNat : Int) + (x6.toNat : Int) + (b5.toNat : Int) = (d6.toNat : Int) + (b6.toNat : Int) * (2 ^ 64 : Int))
    (h7 : ((r7.toNat : Int) - ((d7.toNat : Int) - (x7.toNat : Int) - (b6.toNat : Int))) % (2 ^ 64 : Int) = 0) :
    ((u8 r0 r1 r2 r3 r4 r5 r6 r7 : Int) -
      ((u8 d0 d1 d2 d3 d4 d5 d6 d7 : Int) - (u8 x0 x1 x2 x3 x4 x5 x6 x7 : Int))) % (2 ^ 512 : Int) = 0 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h7
  have hr7 : (r7.toNat : Int) = (d7.toNat : Int) - (x7.toNat : Int) - (b6.toNat : Int) + (2 ^ 64 : Int) * q := by linarith
  have heq : (u8 r0 r1 r2 r3 r4 r5 r6 r7 : Int) -
      ((u8 d0 d1 d2 d3 d4 d5 d6 d7 : Int) - (u8 x0 x1 x2 x3 x4 x5 x6 x7 : Int)) =
      (2 ^ 512 : Int) * q := by
    simp only [u8]; push_cast; rw [hr7]
    linear_combination h0.2 + (2 ^ 64 : Int) * h1.2 + (2 ^ 128 : Int) * h2.2 + (2 ^ 192 : Int) * h3.2 +
      (2 ^ 256 : Int) * h4.2 + (2 ^ 320 : Int) * h5.2 + (2 ^ 384 : Int) * h6.2
  rw [heq]; exact Int.mul_emod_right _ _

private theorem bv64_add_sext12_neg {a d : Nat} (hd : d ≤ a) (ha : a < 2 ^ 64)
    (hd1 : 0 < d) (hd2 : d ≤ 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 (4096 - d)) = BitVec.ofNat 64 (a - d) := by
  have hse : (signExtend12 (BitVec.ofNat 12 (4096 - d))).toNat = 2 ^ 64 - d := by
    have hmsb : (BitVec.ofNat 12 (4096 - d)).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
    simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

private theorem bv64_slt_zero_iff (w : BitVec 64) :
    (w.slt 0#64 = true) ↔ ¬(w.toNat < 2 ^ 63) := by
  rw [bv64_slt_iff, bv64_toInt_eq]
  have h0 : (0#64 : BitVec 64).toInt = 0 := by decide
  rw [h0]
  have hw := w.isLt
  split_ifs with hlt <;> omega

private theorem baugh_wooley_8_mod1024 (s : State) (pa pb : Nat) :
    let uA := getU s pa 8
    let uB := getU s pb 8
    let corrA : Int := if (rdW s (pa + 56)).toNat < 2 ^ 63 then 0 else (uB : Int)
    let corrB : Int := if (rdW s (pb + 56)).toNat < 2 ^ 63 then 0 else (uA : Int)
    (((uA * uB : Nat) : Int) - (corrA + corrB) * (2 ^ 512 : Int) - getS s pa 8 * getS s pb 8) % (2 ^ 1024 : Int) = 0 := by
  intro uA uB corrA corrB
  have hA_iff : (rdW s (pa + 56)).toNat < 2 ^ 63 ↔ 0 ≤ getS s pa 8 := by
    simpa using getS_msb_is_neg (s := s) (ptr := pa) (L := 8) (by decide)
  have hB_iff : (rdW s (pb + 56)).toNat < 2 ^ 63 ↔ 0 ≤ getS s pb 8 := by
    simpa using getS_msb_is_neg (s := s) (ptr := pb) (L := 8) (by decide)
  have hA_eq : getS s pa 8 = if (rdW s (pa + 56)).toNat < 2 ^ 63 then (uA : Int) else (uA : Int) - (2 ^ 512 : Int) := by
    have hltA : (uA : Int) < (2 ^ 512 : Int) := by exact_mod_cast getU_lt s pa 8
    have hnnA : (0 : Int) ≤ (uA : Int) := Nat.cast_nonneg _
    unfold getS; dsimp only
    by_cases hs : (rdW s (pa + 56)).toNat < 2 ^ 63
    · have hnn := hA_iff.mp hs; unfold getS at hnn; dsimp only at hnn
      split_ifs at hnn with h
      · simp only [hs, h, ite_true, uA]
      · push_cast at hnn; linarith
    · have hneg : ¬(0 ≤ getS s pa 8) := fun h => hs (hA_iff.mpr h)
      unfold getS at hneg; dsimp only at hneg
      split_ifs at hneg with h
      · exact absurd hnnA hneg
      · simp only [hs, h, ite_false, uA]; push_cast; rfl
  have hB_eq : getS s pb 8 = if (rdW s (pb + 56)).toNat < 2 ^ 63 then (uB : Int) else (uB : Int) - (2 ^ 512 : Int) := by
    have hltB : (uB : Int) < (2 ^ 512 : Int) := by exact_mod_cast getU_lt s pb 8
    have hnnB : (0 : Int) ≤ (uB : Int) := Nat.cast_nonneg _
    unfold getS; dsimp only
    by_cases hs : (rdW s (pb + 56)).toNat < 2 ^ 63
    · have hnn := hB_iff.mp hs; unfold getS at hnn; dsimp only at hnn
      split_ifs at hnn with h
      · simp only [hs, h, ite_true, uB]
      · push_cast at hnn; linarith
    · have hneg : ¬(0 ≤ getS s pb 8) := fun h => hs (hB_iff.mpr h)
      unfold getS at hneg; dsimp only at hneg
      split_ifs at hneg with h
      · exact absurd hnnB hneg
      · simp only [hs, h, ite_false, uB]; push_cast; rfl
  rw [hA_eq, hB_eq]; dsimp only [corrA, corrB]
  by_cases ha : (rdW s (pa + 56)).toNat < 2 ^ 63 <;> by_cases hb : (rdW s (pb + 56)).toNat < 2 ^ 63
  · simp only [ha, hb, ite_true, ite_false]; push_cast; ring_nf; exact Int.zero_emod _
  · simp only [ha, hb, ite_true, ite_false]; push_cast; ring_nf; exact Int.zero_emod _
  · simp only [ha, hb, ite_true, ite_false]; push_cast; ring_nf; exact Int.zero_emod _
  · simp only [ha, hb, ite_true, ite_false]; push_cast
    have h1024 : (2 ^ 1024 : Int) = (2 ^ 512 : Int) * (2 ^ 512 : Int) := by rw [← pow_add]
    have heq : (uA : Int) * (uB : Int) - ((uB : Int) + (uA : Int)) * (2 ^ 512 : Int) -
        ((uA : Int) - (2 ^ 512 : Int)) * ((uB : Int) - (2 ^ 512 : Int)) = (2 ^ 1024 : Int) * (-1) := by
      rw [h1024]; ring
    rw [heq]; exact Int.mul_emod_right _ _

set_option exponentiation.threshold 1024 in
private theorem mul8_col_step (d0 d1 d2 d3 d4 d5 d6 d7 ai b0 b1 b2 b3 b4 b5 b6 b7
    rv0 e0 e1 e2 e3 e4 e5 e6 e7 cy0 cy1 cy2 cy3 cy4 cy5 cy6 : BitVec 64)
    (h0 : rv0.toNat + cy0.toNat * 2 ^ 64 = d0.toNat + ai.toNat * b0.toNat)
    (h1 : e0.toNat + cy1.toNat * 2 ^ 64 = d1.toNat + ai.toNat * b1.toNat + cy0.toNat)
    (h2 : e1.toNat + cy2.toNat * 2 ^ 64 = d2.toNat + ai.toNat * b2.toNat + cy1.toNat)
    (h3 : e2.toNat + cy3.toNat * 2 ^ 64 = d3.toNat + ai.toNat * b3.toNat + cy2.toNat)
    (h4 : e3.toNat + cy4.toNat * 2 ^ 64 = d4.toNat + ai.toNat * b4.toNat + cy3.toNat)
    (h5 : e4.toNat + cy5.toNat * 2 ^ 64 = d5.toNat + ai.toNat * b5.toNat + cy4.toNat)
    (h6 : e5.toNat + cy6.toNat * 2 ^ 64 = d6.toNat + ai.toNat * b6.toNat + cy5.toNat)
    (h7 : e6.toNat + e7.toNat * 2 ^ 64 = d7.toNat + ai.toNat * b7.toNat + cy6.toNat) :
    rv0.toNat + u8 e0 e1 e2 e3 e4 e5 e6 e7 * 2 ^ 64 =
      u8 d0 d1 d2 d3 d4 d5 d6 d7 + ai.toNat * u8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  simp only [u8]
  linear_combination h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 + 2 ^ 192 * h3 +
    2 ^ 256 * h4 + 2 ^ 320 * h5 + 2 ^ 384 * h6 + 2 ^ 448 * h7

-- =====================================================================
-- 2. Reusable 9-instruction multiply-accumulate lane (j = 1..7)
-- =====================================================================

private theorem step_mul8_lane {regions : MemoryRegions} {s : State} {idx pb off : Nat}
    {r_in r_out r_cy_out : Reg} {ai d c : BitVec 64}
    (hidx : idx + 20 < 2 ^ 40)
    (hoff : off < 2048)
    (haddr_ok : pb + off + 8 ≤ MEMORY_BYTES ∧ (pb + off) % 8 = 0 ∧ regions.permits image (pb + off) 8 false = true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (BitVec.ofNat 12 off))))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADD r_out r_in .x30)))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SLTU r_in r_out .x30)))
    (hdec5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 r_in)))
    (hdec6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADD r_out r_out .x31)))
    (hdec7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SLTU r_in r_out .x31)))
    (hdec8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.ADD r_cy_out .x29 r_in)))
    (hr_out0 : r_out ≠ .x0) (hr_in0 : r_in ≠ .x0) (hr_cy0 : r_cy_out ≠ .x0)
    (hdisj : r_in ≠ .x29 ∧ r_in ≠ .x30 ∧ r_in ≠ .x31 ∧ r_out ≠ .x29 ∧ r_out ≠ .x30 ∧ r_out ≠ .x31 ∧
             r_out ≠ r_in ∧ r_out ≠ r_cy_out)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx28 : s.getReg .x28 = ai) (hrin : s.getReg r_in = d) (hx31 : s.getReg .x31 = c) :
    let b := rdW s (pb + off)
    ∃ (s' : State) (r cy : BitVec 64),
      GuardedRuns regions image s s' 9 11 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 9)) ∧
      s'.mem = s.mem ∧
      s'.getReg r_out = r ∧
      s'.getReg r_cy_out = cy ∧
      (∀ reg, reg ≠ .x29 → reg ≠ .x30 → reg ≠ r_in → reg ≠ r_out → reg ≠ r_cy_out → s'.getReg reg = s.getReg reg) ∧
      r.toNat + cy.toNat * 2 ^ 64 = d.toNat + ai.toNat * b.toNat + c.toNat := by
  intro b
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := idx)
    (addr := pb + off) (by omega) hpc hdec0 (by rw [hx12, bv64_add_sext12_nat hoff])
    haddr_ok.1 haddr_ok.2.1 haddr_ok.2.2 (by decide)
  let p := ai * b
  let hi := rv64_mulhu ai b
  let w1 := d + p
  let c1 : BitVec 64 := if w1.toNat < p.toNat then 1#64 else 0#64
  let hi1 := hi + c1
  let r := w1 + c
  let c2 : BitVec 64 := if r.toNat < c.toNat then 1#64 else 0#64
  let cy := hi1 + c2
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := idx + 1)
    (rd := .x30) (val := p) (by omega) hpc1 hdec1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 .x28 (by decide)).trans hx28, hx29_1]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := idx + 2)
    (rd := .x29) (val := hi) (by omega) hpc2 hdec2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28), (hr2 .x29 (by decide)).trans hx29_1]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hrout_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := idx + 3)
    (rd := r_out) (val := w1) (by omega) hpc3 hdec3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr3 r_in hdisj.1).trans ((hr2 r_in hdisj.2.1).trans ((hr1 r_in hdisj.1).trans hrin)),
            (hr3 .x30 (by decide)).trans hx30_2]) hr_out0
  obtain ⟨s5, r5, hpc5, hm5, hrin_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := idx + 4)
    (rd := r_in) (val := c1) (by omega) hpc4 hdec4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [hrout_4, (hr4 .x30 hdisj.2.2.2.2.1.symm).trans ((hr3 .x30 (by decide)).trans hx30_2)]
        dsimp only [c1]; by_cases h : w1.toNat < p.toNat <;> simp [BitVec.ult, h]) hr_in0
  obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := idx + 5)
    (rd := .x29) (val := hi1) (by omega) hpc5 hdec5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr5 .x29 hdisj.1.symm).trans ((hr4 .x29 hdisj.2.2.2.1.symm).trans hx29_3), hrin_5]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hrout_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := idx + 6)
    (rd := r_out) (val := r) (by omega) hpc6 hdec6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr6 r_out hdisj.2.2.2.1).trans ((hr5 r_out hdisj.2.2.2.2.2.2.1).trans hrout_4),
            (hr6 .x31 (by decide)).trans ((hr5 .x31 hdisj.2.2.1.symm).trans ((hr4 .x31 hdisj.2.2.2.2.2.1.symm).trans
              ((hr3 .x31 (by decide)).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31)))))]) hr_out0
  obtain ⟨s8, r8, hpc8, hm8, hrin_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := idx + 7)
    (rd := r_in) (val := c2) (by omega) hpc7 hdec7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [hrout_7, (hr7 .x31 hdisj.2.2.2.2.2.1.symm).trans ((hr6 .x31 (by decide)).trans ((hr5 .x31 hdisj.2.2.1.symm).trans
          ((hr4 .x31 hdisj.2.2.2.2.2.1.symm).trans ((hr3 .x31 (by decide)).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31))))))]
        dsimp only [c2]; by_cases h : r.toNat < c.toNat <;> simp [BitVec.ult, h]) hr_in0
  obtain ⟨s9, r9, hpc9, hm9, hrcy_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := idx + 8)
    (rd := r_cy_out) (val := cy) (by omega) hpc8 hdec8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr8 .x29 hdisj.1.symm).trans ((hr7 .x29 hdisj.2.2.2.1.symm).trans hx29_6), hrin_8]) hr_cy0
  have hrun := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  simp only [instructionCycles] at hrun
  exact ⟨s9, r, cy, hrun,
    by rwa [show idx + 8 + 1 = idx + 9 by omega] at hpc9,
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))),
    (hr9 r_out hdisj.2.2.2.2.2.2.2).trans ((hr8 r_out hdisj.2.2.2.2.2.2.1).trans hrout_7),
    hrcy_9,
    fun reg h29 h30 hin hout hcy =>
      (hr9 reg hcy).trans ((hr8 reg hin).trans ((hr7 reg hout).trans ((hr6 reg h29).trans
        ((hr5 reg hin).trans ((hr4 reg hout).trans ((hr3 reg h29).trans ((hr2 reg h30).trans (hr1 reg h29)))))))),
    mul_acc_eq d ai b c⟩

-- =====================================================================
-- 3. Reusable 6-instruction borrow-subtract lane for Baugh–Wooley (j = 1..6)
-- =====================================================================

private theorem step_sub8_lane {regions : MemoryRegions} {s : State} {idx src_addr : Nat}
    {r_src r_d : Reg} {imm : BitVec 12} {d bw : BitVec 64}
    (hidx : idx + 10 < 2 ^ 40)
    (haddr_eq : s.getReg r_src + signExtend12 imm = BitVec.ofNat 64 src_addr)
    (haddr_ok : src_addr + 8 ≤ MEMORY_BYTES ∧ src_addr % 8 = 0 ∧ regions.permits image src_addr 8 false = true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x29 r_src imm)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SLTU .x30 r_d .x29)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SUB r_d r_d .x29)))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SLTU .x29 r_d .x31)))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SUB r_d r_d .x31)))
    (hdec5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)))
    (hrd0 : r_d ≠ .x0) (hdisj : r_d ≠ .x29 ∧ r_d ≠ .x30 ∧ r_d ≠ .x31)
    (hrd : s.getReg r_d = d) (hx31 : s.getReg .x31 = bw) (hbw : bw.toNat ≤ 1) :
    let x := rdW s src_addr
    ∃ (s' : State) (r bw' : BitVec 64),
      GuardedRuns regions image s s' 6 6 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 6)) ∧
      s'.mem = s.mem ∧
      s'.getReg r_d = r ∧
      s'.getReg .x31 = bw' ∧
      (∀ reg, reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → reg ≠ r_d → s'.getReg reg = s.getReg reg) ∧
      (bw'.toNat ≤ 1 ∧ (r.toNat : Int) + (x.toNat : Int) + (bw.toNat : Int) = (d.toNat : Int) + (bw'.toNat : Int) * (2 ^ 64 : Int)) := by
  intro x
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := idx)
    (addr := src_addr) (by omega) hpc hdec0 haddr_eq haddr_ok.1 haddr_ok.2.1 haddr_ok.2.2 (by decide)
  let b1 : BitVec 64 := if d.toNat < x.toNat then 1#64 else 0#64
  let w1 := d - x
  let b2 : BitVec 64 := if w1.toNat < bw.toNat then 1#64 else 0#64
  let r := w1 - bw
  let bw' := b1 + b2
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := idx + 1)
    (rd := .x30) (val := b1) (by omega) hpc1 hdec1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 r_d hdisj.1).trans hrd, hx29_1]
        dsimp only [b1, x]; by_cases h : d.toNat < (rdW s src_addr).toNat <;> simp [BitVec.ult, h]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hrd_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := idx + 2)
    (rd := r_d) (val := w1) (by omega) hpc2 hdec2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr2 r_d hdisj.2.1).trans ((hr1 r_d hdisj.1).trans hrd), (hr2 .x29 (by decide)).trans hx29_1]) hrd0
  obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := idx + 3)
    (rd := .x29) (val := b2) (by omega) hpc3 hdec3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [hrd_3, (hr3 .x31 hdisj.2.2.symm).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31))]
        dsimp only [b2]; by_cases h : w1.toNat < bw.toNat <;> simp [BitVec.ult, h]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hrd_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := idx + 4)
    (rd := r_d) (val := r) (by omega) hpc4 hdec4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr4 r_d hdisj.1).trans hrd_3,
            (hr4 .x31 (by decide)).trans ((hr3 .x31 hdisj.2.2.symm).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31)))]) hrd0
  obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := idx + 5)
    (rd := .x31) (val := bw') (by omega) hpc5 hdec5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr5 .x30 hdisj.2.1.symm).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 hdisj.2.1.symm).trans hx30_2)),
            (hr5 .x29 hdisj.1.symm).trans hx29_4]) (by decide)
  have hrun := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  simp only [instructionCycles] at hrun
  exact ⟨s6, r, bw', hrun,
    by rwa [show idx + 5 + 1 = idx + 6 by omega] at hpc6,
    hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))),
    (hr6 r_d hdisj.2.2).trans hrd_5,
    hx31_6,
    fun reg h29 h30 h31 hd =>
      (hr6 reg h31).trans ((hr5 reg hd).trans ((hr4 reg h29).trans ((hr3 reg hd).trans ((hr2 reg h30).trans (hr1 reg h29))))),
    sub_word_mid_eq d x bw hbw⟩

-- =====================================================================
-- 4. Outer schoolbook loop (`lbl_m10_loop = 1482..1556 -> 1557`)
-- =====================================================================
private theorem mul8_outer_loop {regions : MemoryRegions} {dst pa pb : Nat}
    (hdst : BufOk regions dst 16 true) (hpa : BufOk regions pa 8 false) (hpb : BufOk regions pb 8 false)
    (hpa_lt : pa + 64 < 2 ^ 64)
    (hdisj_da : dst + 128 ≤ pa ∨ pa + 64 ≤ dst)
    (hdisj_db : dst + 128 ≤ pb ∨ pb + 64 ≤ dst) :
    ∀ (rem i : Nat) (s0 s : State) (d0 d1 d2 d3 d4 d5 d6 d7 prevA : BitVec 64),
      i + rem = 8 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_loop) →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * i) →
      s.getReg .x11 = BitVec.ofNat 64 (pa + 8 * i) →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 (pa + 64) →
      s.getReg .x2 = d0 →
      s.getReg .x3 = d1 →
      s.getReg .x4 = d2 →
      s.getReg .x5 = d3 →
      s.getReg .x6 = d4 →
      s.getReg .x7 = d5 →
      s.getReg .x14 = d6 →
      s.getReg .x15 = d7 →
      (i > 0 → s.getReg .x28 = rdW s0 (pa + 8 * (i - 1))) →
      MemOnlyIn s0 s dst (dst + 8 * i) →
      getU s dst i + u8 d0 d1 d2 d3 d4 d5 d6 d7 * 2 ^ (64 * i) = getU s0 pa i * getU s0 pb 8 →
      ∃ (s' : State) (d0' d1' d2' d3' d4' d5' d6' d7' : BitVec 64),
        GuardedRuns regions image s s' (1 + 75 * rem) (1 + 91 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_bwa) ∧
        s'.getReg .x10 = BitVec.ofNat 64 (dst + 64) ∧
        s'.getReg .x11 = BitVec.ofNat 64 (pa + 64) ∧
        s'.getReg .x12 = BitVec.ofNat 64 pb ∧
        s'.getReg .x28 = rdW s0 (pa + 56) ∧
        s'.getReg .x2 = d0' ∧
        s'.getReg .x3 = d1' ∧
        s'.getReg .x4 = d2' ∧
        s'.getReg .x5 = d3' ∧
        s'.getReg .x6 = d4' ∧
        s'.getReg .x7 = d5' ∧
        s'.getReg .x14 = d6' ∧
        s'.getReg .x15 = d7' ∧
        (∀ r, (r = .x1 ∨ IsCalleeSaved r) → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s0 s' dst (dst + 64) ∧
        getU s' dst 8 + u8 d0' d1' d2' d3' d4' d5' d6' d7' * 2 ^ 512 = getU s0 pa 8 * getU s0 pb 8 := by
  have hdst_lt := hdst.lt_pow64
  have hpa_lt' := hpa.lt_pow64
  have hpb_lt := hpb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro i s0 s d0 d1 d2 d3 d4 d5 d6 d7 prevA hir hpc hx10 hx11 hx12 hx13 hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hprevA hmem hinv
    have hi8 : i = 8 := by omega
    subst hi8
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1482) (target := 1557)
      (by omega) hpc dec_1482 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx11, hx13, hpc]
        have hult : (BitVec.ofNat 64 (pa + 8 * 8)).ult (BitVec.ofNat 64 (pa + 64)) = false := by
          rw [show pa + 8 * 8 = pa + 64 by omega, BitVec.ult]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [hult]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (300 : BitVec 13) = BitVec.ofNat 13 300 from rfl]
        exact congrArg s.setPC (pc_branch_fwd (idx := 1482) (target := 1557) (off := 300) (by decide) (by omega)))
    refine ⟨s1, d0, d1, d2, d3, d4, d5, d6, d7, r1, hpc1, (hr1 .x10).trans hx10, (hr1 .x11).trans hx11, (hr1 .x12).trans hx12,
      (hr1 .x28).trans (by simpa using hprevA (by decide)),
      (hr1 .x2).trans hd0, (hr1 .x3).trans hd1, (hr1 .x4).trans hd2, (hr1 .x5).trans hd3, (hr1 .x6).trans hd4, (hr1 .x7).trans hd5, (hr1 .x14).trans hd6, (hr1 .x15).trans hd7,
      fun r _ => hr1 r,
      hmem.trans (MemOnlyIn.of_mem_eq hm1 _ _),
      by rw [getU_mem_eq hm1]; exact hinv⟩
  | succ rem ih =>
    intro i s0 s d0 d1 d2 d3 d4 d5 d6 d7 prevA hir hpc hx10 hx11 hx12 hx13 hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 _ hmem hinv
    have hi_lt : i < 8 := by omega
    have hwa := hpa.word hi_lt
    have hwd := hdst.word (show i < 16 by omega)
    have hwb0 := hpb.word (show 0 < 8 by decide)
    -- 1482: BGEU not taken
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1482) (target := 1483)
      (by omega) hpc dec_1482 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx11, hx13, hpc]
        have hult : (BitVec.ofNat 64 (pa + 8 * i)).ult (BitVec.ofNat 64 (pa + 64)) = true := by
          rw [BitVec.ult, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact decide_eq_true (by omega)
        rw [hult]; simp [lbl_m10_loop])
    -- 1483: LD x28 = ai
    let ai : BitVec 64 := rdW s0 (pa + 8 * i)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1483)
      (addr := pa + 8 * i) (by omega) hpc1 dec_1483
      (by rw [(hr1 .x11).trans hx11, sext12_zero, BitVec.add_zero])
      hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx28_ai : s2.getReg .x28 = ai :=
      hx28_2.trans ((rdW_mem_eq hm1 _).trans (hmem.rdW_eq (by omega) (by omega)))
    -- 1484..1490: j = 0 (LD b0, MUL, MULHU, ADD d0, SLTU, ADD cy, SD dst[i])
    let b0 : BitVec 64 := rdW s0 pb
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 1484)
      (addr := pb) (by omega) hpc2 dec_1484
      (by rw [(hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12), sext12_zero, BitVec.add_zero])
      (by simpa using hwb0.1) (by simpa using hwb0.2.1) (by simpa using hwb0.2.2) (by decide)
    have hx29_b0 : s3.getReg .x29 = b0 :=
      hx29_3.trans ((rdW_mem_eq (hm2.trans hm1) _).trans (hmem.rdW_eq (by omega) (by omega)))
    let p0 := ai * b0; let hi0 := rv64_mulhu ai b0; let rv0 := d0 + p0
    let c0 : BitVec 64 := if rv0.toNat < p0.toNat then 1#64 else 0#64
    let cy0 := hi0 + c0
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1485)
      (rd := .x30) (val := p0) (by omega) hpc3 dec_1485 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x28 (by decide)).trans hx28_ai, hx29_b0]) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1486)
      (rd := .x31) (val := hi0) (by omega) hpc4 dec_1486 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans hx28_ai), (hr4 .x29 (by decide)).trans hx29_b0]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx2_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 1487)
      (rd := .x2) (val := rv0) (by omega) hpc5 dec_1487 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide)).trans ((hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2).trans hd0)))),
              (hr5 .x30 (by decide)).trans hx30_4]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1488)
      (rd := .x30) (val := c0) (by omega) hpc6 dec_1488 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx2_6, (hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans hx30_4)]
          dsimp only [c0]; by_cases h : rv0.toNat < p0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx31_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 1489)
      (rd := .x31) (val := cy0) (by omega) hpc7 dec_1489 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr7 .x31 (by decide)).trans ((hr6 .x31 (by decide)).trans hx31_5), hx30_7]) (by decide)
    have hkeep8 : ∀ reg, reg ≠ .x2 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s8.getReg reg = s.getReg reg :=
      fun reg h2 h28 h29 h30 h31 =>
        (hr8 reg h31).trans ((hr7 reg h30).trans ((hr6 reg h2).trans ((hr5 reg h31).trans
          ((hr4 reg h30).trans ((hr3 reg h29).trans ((hr2 reg h28).trans (hr1 reg)))))))
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8) (idx := 1490)
      (addr := dst + 8 * i) (by omega) hpc8 dec_1490
      (by rw [(hkeep8 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10, sext12_zero, BitVec.add_zero])
      hwd.1 hwd.2.1 hwd.2.2
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have hmem9 : MemOnlyIn s0 s9 dst (dst + 8 * (i + 1)) := by
      have h1 : MemOnlyIn s0 s8 dst (dst + 8 * i) := hmem.trans (MemOnlyIn.of_mem_eq hm8_s _ _)
      intro a ha hdisj
      rw [hfr9 a ha (by omega)]
      exact h1 a ha (by omega)
    have hx28_9 : s9.getReg .x28 = ai :=
      (hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans
        ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans hx28_ai))))))
    have hx31_9 : s9.getReg .x31 = cy0 := (hr9 .x31).trans hx31_8
    have hx12_9 : s9.getReg .x12 = BitVec.ofNat 64 pb :=
      (hr9 .x12).trans ((hkeep8 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
    have hmul0 : rv0.toNat + cy0.toNat * 2 ^ 64 = d0.toNat + ai.toNat * b0.toNat := mul_acc0_eq d0 ai b0
    have hpb_mem9 : ∀ off, off < 64 → rdW s9 (pb + off) = rdW s0 (pb + off) := fun off hoff =>
      hmem9.rdW_eq (by omega) (by omega)
    have hwb1 := hpb.word (show 1 < 8 by decide)
    obtain ⟨l1, e0, cy1, rl1, hpcl1, hml1, he0, hcy1, hkl1, hmul1⟩ :=
      step_mul8_lane (regions := regions) (s := s9) (idx := 1491) (pb := pb) (off := 8)
        (r_in := .x3) (r_out := .x2) (r_cy_out := .x31) (ai := ai) (d := d1) (c := cy0)
        (by omega) (by decide) (by simpa [show 8 * 1 = 8 by decide] using hwb1) hpc9
        dec_1491 dec_1492 dec_1493 dec_1494 dec_1495 dec_1496 dec_1497 dec_1498 dec_1499
        (by decide) (by decide) (by decide) (by decide)
        (hx12_9) (hx28_9) ((hr9 .x3).trans ((hkeep8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd1)) (hx31_9)
    have hx12_l1 : l1.getReg .x12 = BitVec.ofNat 64 pb := (hkl1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_9)
    have hx28_l1 : l1.getReg .x28 = ai := (hkl1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_9)
    have hwb2 := hpb.word (show 2 < 8 by decide)
    obtain ⟨l2, e1, cy2, rl2, hpcl2, hml2, he1, hcy2, hkl2, hmul2⟩ :=
      step_mul8_lane (regions := regions) (s := l1) (idx := 1500) (pb := pb) (off := 16)
        (r_in := .x4) (r_out := .x3) (r_cy_out := .x31) (ai := ai) (d := d2) (c := cy1)
        (by omega) (by decide) (by simpa [show 8 * 2 = 16 by decide] using hwb2) hpcl1
        dec_1500 dec_1501 dec_1502 dec_1503 dec_1504 dec_1505 dec_1506 dec_1507 dec_1508
        (by decide) (by decide) (by decide) (by decide)
        (hx12_l1) (hx28_l1) (((hkl1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr9 .x4).trans ((hkeep8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd2)))) (hcy1)
    have hx12_l2 : l2.getReg .x12 = BitVec.ofNat 64 pb := (hkl2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_l1)
    have hx28_l2 : l2.getReg .x28 = ai := (hkl2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_l1)
    have hwb3 := hpb.word (show 3 < 8 by decide)
    obtain ⟨l3, e2, cy3, rl3, hpcl3, hml3, he2, hcy3, hkl3, hmul3⟩ :=
      step_mul8_lane (regions := regions) (s := l2) (idx := 1509) (pb := pb) (off := 24)
        (r_in := .x5) (r_out := .x4) (r_cy_out := .x31) (ai := ai) (d := d3) (c := cy2)
        (by omega) (by decide) (by simpa [show 8 * 3 = 24 by decide] using hwb3) hpcl2
        dec_1509 dec_1510 dec_1511 dec_1512 dec_1513 dec_1514 dec_1515 dec_1516 dec_1517
        (by decide) (by decide) (by decide) (by decide)
        (hx12_l2) (hx28_l2) (((hkl2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr9 .x5).trans ((hkeep8 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd3))))) (hcy2)
    have hx12_l3 : l3.getReg .x12 = BitVec.ofNat 64 pb := (hkl3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_l2)
    have hx28_l3 : l3.getReg .x28 = ai := (hkl3 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_l2)
    have hkeep_l3 : ∀ reg, (reg = .x1 ∨ IsCalleeSaved reg ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x12 ∨ reg = .x13 ∨
        reg = .x6 ∨ reg = .x7 ∨ reg = .x14 ∨ reg = .x15) → l3.getReg reg = s.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x2 ∧ reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧
          reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hr with rfl|hcs|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
      exact (hkl3 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.1 hne.2.2.1 hne.2.2.2.2.2.2.2).trans
        ((hkl2 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.1 hne.2.1 hne.2.2.2.2.2.2.2).trans
        ((hkl1 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.1 hne.1 hne.2.2.2.2.2.2.2).trans
        ((hr9 reg).trans (hkeep8 reg hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2))))
    have hwb4 := hpb.word (show 4 < 8 by decide)
    obtain ⟨l4, e3, cy4, rl4, hpcl4, hml4, he3, hcy4, hkl4, hmul4⟩ :=
      step_mul8_lane (regions := regions) (s := l3) (idx := 1518) (pb := pb) (off := 32)
        (r_in := .x6) (r_out := .x5) (r_cy_out := .x31) (ai := ai) (d := d4) (c := cy3)
        (by omega) (by decide) (by simpa [show 8 * 4 = 32 by decide] using hwb4) hpcl3
        dec_1518 dec_1519 dec_1520 dec_1521 dec_1522 dec_1523 dec_1524 dec_1525 dec_1526
        (by decide) (by decide) (by decide) (by decide)
        (hx12_l3) (hx28_l3) (((hkl3 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr9 .x6).trans ((hkeep8 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd4)))))) (hcy3)
    have hx12_l4 : l4.getReg .x12 = BitVec.ofNat 64 pb := (hkl4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_l3)
    have hx28_l4 : l4.getReg .x28 = ai := (hkl4 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_l3)
    have hwb5 := hpb.word (show 5 < 8 by decide)
    obtain ⟨l5, e4, cy5, rl5, hpcl5, hml5, he4, hcy5, hkl5, hmul5⟩ :=
      step_mul8_lane (regions := regions) (s := l4) (idx := 1527) (pb := pb) (off := 40)
        (r_in := .x7) (r_out := .x6) (r_cy_out := .x31) (ai := ai) (d := d5) (c := cy4)
        (by omega) (by decide) (by simpa [show 8 * 5 = 40 by decide] using hwb5) hpcl4
        dec_1527 dec_1528 dec_1529 dec_1530 dec_1531 dec_1532 dec_1533 dec_1534 dec_1535
        (by decide) (by decide) (by decide) (by decide)
        (hx12_l4) (hx28_l4) (((hkl4 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_l3 .x7 (by simp)).trans hd5))) (hcy4)
    have hx12_l5 : l5.getReg .x12 = BitVec.ofNat 64 pb := (hkl5 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_l4)
    have hx28_l5 : l5.getReg .x28 = ai := (hkl5 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_l4)
    have hwb6 := hpb.word (show 6 < 8 by decide)
    obtain ⟨l6, e5, cy6, rl6, hpcl6, hml6, he5, hcy6, hkl6, hmul6⟩ :=
      step_mul8_lane (regions := regions) (s := l5) (idx := 1536) (pb := pb) (off := 48)
        (r_in := .x14) (r_out := .x7) (r_cy_out := .x31) (ai := ai) (d := d6) (c := cy5)
        (by omega) (by decide) (by simpa [show 8 * 6 = 48 by decide] using hwb6) hpcl5
        dec_1536 dec_1537 dec_1538 dec_1539 dec_1540 dec_1541 dec_1542 dec_1543 dec_1544
        (by decide) (by decide) (by decide) (by decide)
        (hx12_l5) (hx28_l5) (((hkl5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl4 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_l3 .x14 (by simp)).trans hd6)))) (hcy5)
    have hx12_l6 : l6.getReg .x12 = BitVec.ofNat 64 pb := (hkl6 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_l5)
    have hx28_l6 : l6.getReg .x28 = ai := (hkl6 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_l5)
    have hwb7 := hpb.word (show 7 < 8 by decide)
    obtain ⟨l7, e6, e7, rl7, hpcl7, hml7, he6, hcy7, hkl7, hmul7⟩ :=
      step_mul8_lane (regions := regions) (s := l6) (idx := 1545) (pb := pb) (off := 56)
        (r_in := .x15) (r_out := .x14) (r_cy_out := .x15) (ai := ai) (d := d7) (c := cy6)
        (by omega) (by decide) (by simpa [show 8 * 7 = 56 by decide] using hwb7) hpcl6
        dec_1545 dec_1546 dec_1547 dec_1548 dec_1549 dec_1550 dec_1551 dec_1552 dec_1553
        (by decide) (by decide) (by decide) (by decide)
        (hx12_l6) (hx28_l6) (((hkl6 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl5 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl4 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_l3 .x15 (by simp)).trans hd7))))) (hcy6)
    have hx12_l7 : l7.getReg .x12 = BitVec.ofNat 64 pb := (hkl7 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx12_l6)
    have hx28_l7 : l7.getReg .x28 = ai := (hkl7 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx28_l6)
    have hkeep_eq : ∀ reg, (reg = .x1 ∨ IsCalleeSaved reg ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x12 ∨ reg = .x13) →
        l7.getReg reg = s.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧
          reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hr with rfl|hcs|rfl|rfl|rfl|rfl
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
        · decide
      exact (hkl7 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1).trans
        ((hkl6 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.1 hne.2.2.1 hne.2.2.2.2.2.2.2).trans
        ((hkl5 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.1 hne.2.1 hne.2.2.2.2.2.2.2).trans
        ((hkl4 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.1 hne.1 hne.2.2.2.2.2.2.2).trans
        (hkeep_l3 reg (by rcases hr with h|h|h|h|h|h <;> simp [h])))))
    have hml_all : l7.mem = s9.mem :=
      hml7.trans (hml6.trans (hml5.trans (hml4.trans (hml3.trans (hml2.trans hml1)))))
    -- 1554..1556: ADDI x10, x10, 8; ADDI x11, x11, 8; J 1482
    obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_addi_imm (regions := regions) (s := l7) (idx := 1554)
      (rd := .x10) (rs1 := .x10) (val := dst + 8 * i) (off := 8) (by omega) (by decide) (by decide) hpcl7 dec_1554
      ((hkeep_eq .x10 (by simp)).trans hx10)
    obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ := step_addi_imm (regions := regions) (s := t1) (idx := 1555)
      (rd := .x11) (rs1 := .x11) (val := pa + 8 * i) (off := 8) (by omega) (by decide) (by decide) hpct1 dec_1555
      ((hrt1 .x11 (by decide)).trans ((hkeep_eq .x11 (by simp)).trans hx11))
    obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ := step_j_ex (regions := regions) (s := t2) (idx := 1556) (target := 1482)
      (by omega) hpct2 dec_1556 (pc_jal_bwd (idx := 1556) (off := 2096856) (target := 1482) (by decide) (by decide) (by omega) (by omega))
    have hmt3_9 : t3.mem = s9.mem := hmt3.trans (hmt2.trans (hmt1.trans hml_all))
    have hbj1 : rdW s9 (pb + 8) = rdW s0 (pb + 8) := hpb_mem9 8 (by decide)
    rw [hbj1] at hmul1
    have hbj2 : rdW l1 (pb + 16) = rdW s0 (pb + 16) := (rdW_mem_eq hml1 _).trans (hpb_mem9 16 (by decide))
    rw [hbj2] at hmul2
    have hbj3 : rdW l2 (pb + 24) = rdW s0 (pb + 24) := (rdW_mem_eq (hml2.trans hml1) _).trans (hpb_mem9 24 (by decide))
    rw [hbj3] at hmul3
    have hbj4 : rdW l3 (pb + 32) = rdW s0 (pb + 32) := (rdW_mem_eq (hml3.trans (hml2.trans hml1)) _).trans (hpb_mem9 32 (by decide))
    rw [hbj4] at hmul4
    have hbj5 : rdW l4 (pb + 40) = rdW s0 (pb + 40) := (rdW_mem_eq (hml4.trans (hml3.trans (hml2.trans hml1))) _).trans (hpb_mem9 40 (by decide))
    rw [hbj5] at hmul5
    have hbj6 : rdW l5 (pb + 48) = rdW s0 (pb + 48) := (rdW_mem_eq (hml5.trans (hml4.trans (hml3.trans (hml2.trans hml1)))) _).trans (hpb_mem9 48 (by decide))
    rw [hbj6] at hmul6
    have hbj7 : rdW l6 (pb + 56) = rdW s0 (pb + 56) := (rdW_mem_eq (hml6.trans (hml5.trans (hml4.trans (hml3.trans (hml2.trans hml1))))) _).trans (hpb_mem9 56 (by decide))
    rw [hbj7] at hmul7
    -- Prove loop invariant at i + 1!
    have hgetU_next : getU t3 dst (i + 1) = getU s dst i + rv0.toNat * 2 ^ (64 * i) := by
      rw [getU_mem_eq hmt3_9, getU_succ]
      have hpre : getU s9 dst i = getU s dst i :=
        getU_congr fun u hu => (hfr9 (dst + 8 * u) (by omega) (by omega)).trans (rdW_mem_eq hm8_s _)
      have htop : rdW s9 (dst + 8 * i) = rv0 := by
        rw [hwr9, hr8 .x2 (by decide), hr7 .x2 (by decide), hx2_6]
      rw [hpre, htop]
    have hinv_next : getU t3 dst (i + 1) + u8 e0 e1 e2 e3 e4 e5 e6 e7 * 2 ^ (64 * (i + 1)) =
        getU s0 pa (i + 1) * getU s0 pb 8 := by
      rw [hgetU_next, getU_succ s0 pa i, getU_8_eq s0 pb]
      have hpow_step : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_step]
      have hcol := mul8_col_step d0 d1 d2 d3 d4 d5 d6 d7 ai (rdW s0 pb) (rdW s0 (pb + 8)) (rdW s0 (pb + 16))
        (rdW s0 (pb + 24)) (rdW s0 (pb + 32)) (rdW s0 (pb + 40)) (rdW s0 (pb + 48)) (rdW s0 (pb + 56))
        rv0 e0 e1 e2 e3 e4 e5 e6 e7 cy0 cy1 cy2 cy3 cy4 cy5 cy6
        hmul0 hmul1 hmul2 hmul3 hmul4 hmul5 hmul6 hmul7
      have hcol_mul := congrArg (· * 2 ^ (64 * i)) hcol
      have hmul_b : (getU s0 pa i + ai.toNat * 2 ^ (64 * i)) * getU s0 pb 8 =
          getU s0 pa i * getU s0 pb 8 + ai.toNat * getU s0 pb 8 * 2 ^ (64 * i) := by ring
      rw [getU_8_eq s0 pb] at hmul_b hinv
      dsimp only [ai] at hcol_mul hmul_b ⊢
      linarith
    have hkeep_e02 : ∀ reg, (reg = .x2 ∨ reg = .x3 ∨ reg = .x4) → l7.getReg reg = l3.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧
          reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by rcases hr with rfl|rfl|rfl <;> decide
      exact (hkl7 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1).trans
        ((hkl6 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.1 hne.2.2.1 hne.2.2.2.2.2.2.2).trans
        ((hkl5 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.1 hne.2.1 hne.2.2.2.2.2.2.2).trans
        (hkl4 reg hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.1 hne.1 hne.2.2.2.2.2.2.2)))
    have hte0 : t3.getReg .x2 = e0 := (hrt3 .x2).trans ((hrt2 .x2 (by decide)).trans ((hrt1 .x2 (by decide)).trans (((hkeep_e02 .x2 (by simp)).trans ((hkl3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans he0))))))
    have hte1 : t3.getReg .x3 = e1 := (hrt3 .x3).trans ((hrt2 .x3 (by decide)).trans ((hrt1 .x3 (by decide)).trans (((hkeep_e02 .x3 (by simp)).trans ((hkl3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans he1)))))
    have hte2 : t3.getReg .x4 = e2 := (hrt3 .x4).trans ((hrt2 .x4 (by decide)).trans ((hrt1 .x4 (by decide)).trans (((hkeep_e02 .x4 (by simp)).trans he2))))
    have hte3 : t3.getReg .x5 = e3 := (hrt3 .x5).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5 (by decide)).trans (((hkl7 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl6 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl5 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans he3))))))
    have hte4 : t3.getReg .x6 = e4 := (hrt3 .x6).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6 (by decide)).trans (((hkl7 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl6 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans he4)))))
    have hte5 : t3.getReg .x7 = e5 := (hrt3 .x7).trans ((hrt2 .x7 (by decide)).trans ((hrt1 .x7 (by decide)).trans (((hkl7 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans he5))))
    have hte6 : t3.getReg .x14 = e6 := (hrt3 .x14).trans ((hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans (he6)))
    have hte7 : t3.getReg .x15 = e7 := (hrt3 .x15).trans ((hrt2 .x15 (by decide)).trans ((hrt1 .x15 (by decide)).trans (hcy7)))
    obtain ⟨sf, d0', d1', d2', d3', d4', d5', d6', d7', rih, hpcf, hx10f, hx11f, hx12f, hx28f,
        hd0f, hd1f, hd2f, hd3f, hd4f, hd5f, hd6f, hd7f, hcsf, hmemf, hinvf⟩ :=
      ih (i + 1) s0 t3 e0 e1 e2 e3 e4 e5 e6 e7 ai (by omega) hpct3
        (by rw [hrt3 .x10, hrt2 .x10 (by decide), hx10_t1, show dst + 8 * i + 8 = dst + 8 * (i + 1) by omega])
        (by rw [hrt3 .x11, hx11_t2, show pa + 8 * i + 8 = pa + 8 * (i + 1) by omega])
        ((hrt3 .x12).trans ((hrt2 .x12 (by decide)).trans ((hrt1 .x12 (by decide)).trans ((hkeep_eq .x12 (by simp)).trans hx12))))
        ((hrt3 .x13).trans ((hrt2 .x13 (by decide)).trans ((hrt1 .x13 (by decide)).trans ((hkeep_eq .x13 (by simp)).trans hx13))))
        hte0 hte1 hte2 hte3 hte4 hte5 hte6 hte7
        (fun _ => by rw [hrt3 .x28, hrt2 .x28 (by decide), hrt1 .x28 (by decide), hx28_l7, show i + 1 - 1 = i by omega])
        (hmem9.trans (MemOnlyIn.of_mem_eq hmt3_9 _ _))
        hinv_next
    have r_pre := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
    have r_lanes := (((((rl1.thenDo rl2).thenDo rl3).thenDo rl4).thenDo rl5).thenDo rl6).thenDo rl7
    have r_tail := (rt1.thenDo rt2).thenDo rt3
    simp only [instructionCycles] at r_pre r_tail
    have r_all := ((r_pre.thenDo r_lanes).thenDo r_tail).thenDo rih
    have hcs_all : ∀ r, (r = .x1 ∨ IsCalleeSaved r) → sf.getReg r = s.getReg r := fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hr with rfl | hcs
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hcsf r hr).trans ((hrt3 r).trans ((hrt2 r hne.2).trans ((hrt1 r hne.1).trans (hkeep_eq r (by rcases hr with h|h <;> simp [h])))))
    refine ⟨sf, d0', d1', d2', d3', d4', d5', d6', d7', ?_, hpcf, hx10f, hx11f, hx12f, hx28f,
      hd0f, hd1f, hd2f, hd3f, hd4f, hd5f, hd6f, hd7f, hcs_all, hmemf, hinvf⟩
    convert r_all using 1 <;> ring

-- =====================================================================
-- 5. Baugh–Wooley pass A (`lbl_m10_bwa = 1557..1599 -> 1600`)
-- =====================================================================

private theorem mul8_bw_sub_b {regions : MemoryRegions} {pb : Nat}
    (hpb : BufOk regions pb 8 false) :
    ∀ (s : State) (d0 d1 d2 d3 d4 d5 d6 d7 a7 : BitVec 64),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_bwa) →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x28 = a7 →
      s.getReg .x2 = d0 →
      s.getReg .x3 = d1 →
      s.getReg .x4 = d2 →
      s.getReg .x5 = d3 →
      s.getReg .x6 = d4 →
      s.getReg .x7 = d5 →
      s.getReg .x14 = d6 →
      s.getReg .x15 = d7 →
      ∃ (s' : State) (d0' d1' d2' d3' d4' d5' d6' d7' : BitVec 64),
        GuardedRunsLe regions s s' 43 43 ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_bwb) ∧
        s'.mem = s.mem ∧
        s'.getReg .x2 = d0' ∧
        s'.getReg .x3 = d1' ∧
        s'.getReg .x4 = d2' ∧
        s'.getReg .x5 = d3' ∧
        s'.getReg .x6 = d4' ∧
        s'.getReg .x7 = d5' ∧
        s'.getReg .x14 = d6' ∧
        s'.getReg .x15 = d7' ∧
        (∀ r, (r = .x1 ∨ IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12) → s'.getReg r = s.getReg r) ∧
        (((u8 d0' d1' d2' d3' d4' d5' d6' d7' : Int) - ((u8 d0 d1 d2 d3 d4 d5 d6 d7 : Int) -
          (if a7.toNat < 2 ^ 63 then 0 else (getU s pb 8 : Int)))) % (2 ^ 512 : Int) = 0) := by
  intro s d0 d1 d2 d3 d4 d5 d6 d7 a7 hpc hx12 hx28 hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7
  by_cases ha : a7.toNat < 2 ^ 63
  · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1557) (target := 1600)
      (by omega) hpc dec_1557 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx28, getReg_x0, hpc]
        have hslt : a7.slt 0#64 = false := by
          cases h : a7.slt 0#64
          · rfl
          · exact absurd ha ((bv64_slt_zero_iff a7).mp h)
        rw [hslt]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (172 : BitVec 13) = BitVec.ofNat 13 172 from rfl]
        exact congrArg s.setPC (pc_branch_fwd (idx := 1557) (target := 1600) (off := 172) (by decide) (by omega)))
    exact ⟨s1, d0, d1, d2, d3, d4, d5, d6, d7, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1, hm1,
      (hr1 .x2).trans hd0, (hr1 .x3).trans hd1, (hr1 .x4).trans hd2, (hr1 .x5).trans hd3, (hr1 .x6).trans hd4, (hr1 .x7).trans hd5, (hr1 .x14).trans hd6, (hr1 .x15).trans hd7,
      fun r _ => hr1 r, by rw [if_pos ha, sub_zero, sub_self]; exact Int.zero_emod _⟩
  · obtain ⟨s1, rs1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1557) (target := 1558)
      (by omega) hpc dec_1557 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx28, getReg_x0, hpc]
        have hslt : a7.slt 0#64 = true := (bv64_slt_zero_iff a7).mpr ha
        rw [hslt]; simp [lbl_m10_bwa])
    have hwb0 := hpb.word (show 0 < 8 by decide)
    obtain ⟨s2, rs2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1558)
      (addr := pb) (by omega) hpc1 dec_1558 (by rw [(hr1 .x12).trans hx12, sext12_zero, BitVec.add_zero])
      (by simpa using hwb0.1) (by simpa using hwb0.2.1) (by simpa using hwb0.2.2) (by decide)
    let x0 := rdW s pb
    have hx29_x0 : s2.getReg .x29 = x0 := hx29_2.trans (rdW_mem_eq hm1 _)
    let bw0 : BitVec 64 := if d0.toNat < x0.toNat then 1#64 else 0#64
    let r0 := d0 - x0
    obtain ⟨s3, rs3, hpc3, hm3, hx31_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1559)
      (rd := .x31) (val := bw0) (by omega) hpc2 dec_1559 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x2 (by decide)).trans ((hr1 .x2).trans hd0), hx29_x0]
          dsimp only [bw0]; by_cases h : d0.toNat < x0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s4, rs4, hpc4, hm4, hx2_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1560)
      (rd := .x2) (val := r0) (by omega) hpc3 dec_1560 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2).trans hd0)), (hr3 .x29 (by decide)).trans hx29_x0]) (by decide)
    have hbw0 := sub_word0_eq d0 x0
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hkeep4 : ∀ reg, reg ≠ .x2 → reg ≠ .x29 → reg ≠ .x31 → s4.getReg reg = s.getReg reg :=
      fun reg h2 h29 h31 => (hr4 reg h2).trans ((hr3 reg h31).trans ((hr2 reg h29).trans (hr1 reg)))
    have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 pb := (hkeep4 .x12 (by decide) (by decide) (by decide)).trans hx12
    have hx31_4 : s4.getReg .x31 = bw0 := (hr4 .x31 (by decide)).trans hx31_3
    have hw_1 := hpb.word (show 1 < 8 by decide)
    obtain ⟨b1, r1, bw1, rb1, hpcb1, hmb1, hr1_val, hbwreg1, hkb1, hbw1⟩ :=
      step_sub8_lane (regions := regions) (s := s4) (idx := 1561) (src_addr := pb + 8)
        (r_src := .x12) (r_d := .x3) (imm := BitVec.ofNat 12 8) (d := d1) (bw := bw0)
        (by decide) (by rw [hx12_4, bv64_add_sext12_nat (by decide)]) (by simpa [show 8 * 1 = 8 by decide] using hw_1) hpc4
        dec_1561 dec_1562 dec_1563 dec_1564 dec_1565 dec_1566
        (by decide) (by decide) (((hkeep4 .x3 (by decide) (by decide) (by decide)).trans hd1)) (hx31_4) (hbw0.1)
    have hx12_b1 : b1.getReg .x12 = BitVec.ofNat 64 pb :=
      (hkb1 .x12 (by decide) (by decide) (by decide) (by decide)).trans (hx12_4)
    have hw_2 := hpb.word (show 2 < 8 by decide)
    obtain ⟨b2, r2, bw2, rb2, hpcb2, hmb2, hr2_val, hbwreg2, hkb2, hbw2⟩ :=
      step_sub8_lane (regions := regions) (s := b1) (idx := 1567) (src_addr := pb + 16)
        (r_src := .x12) (r_d := .x4) (imm := BitVec.ofNat 12 16) (d := d2) (bw := bw1)
        (by decide) (by rw [hx12_b1, bv64_add_sext12_nat (by decide)]) (by simpa [show 8 * 2 = 16 by decide] using hw_2) hpcb1
        dec_1567 dec_1568 dec_1569 dec_1570 dec_1571 dec_1572
        (by decide) (by decide) (((hkb1 .x4 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep4 .x4 (by decide) (by decide) (by decide)).trans hd2))) (hbwreg1) (hbw1.1)
    have hx12_b2 : b2.getReg .x12 = BitVec.ofNat 64 pb :=
      (hkb2 .x12 (by decide) (by decide) (by decide) (by decide)).trans (hx12_b1)
    have hw_3 := hpb.word (show 3 < 8 by decide)
    obtain ⟨b3, r3, bw3, rb3, hpcb3, hmb3, hr3_val, hbwreg3, hkb3, hbw3⟩ :=
      step_sub8_lane (regions := regions) (s := b2) (idx := 1573) (src_addr := pb + 24)
        (r_src := .x12) (r_d := .x5) (imm := BitVec.ofNat 12 24) (d := d3) (bw := bw2)
        (by decide) (by rw [hx12_b2, bv64_add_sext12_nat (by decide)]) (by simpa [show 8 * 3 = 24 by decide] using hw_3) hpcb2
        dec_1573 dec_1574 dec_1575 dec_1576 dec_1577 dec_1578
        (by decide) (by decide) (((hkb2 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkb1 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep4 .x5 (by decide) (by decide) (by decide)).trans hd3)))) (hbwreg2) (hbw2.1)
    have hx12_b3 : b3.getReg .x12 = BitVec.ofNat 64 pb :=
      (hkb3 .x12 (by decide) (by decide) (by decide) (by decide)).trans (hx12_b2)
    have hkeep_b3 : ∀ reg, (reg = .x1 ∨ IsCalleeSaved reg ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x12 ∨
        reg = .x6 ∨ reg = .x7 ∨ reg = .x14 ∨ reg = .x15) → b3.getReg reg = s.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x2 ∧ reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧
          reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hr with rfl|hcs|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
      exact (hkb3 reg hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hne.2.2.2.1).trans
        ((hkb2 reg hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hne.2.2.1).trans
        ((hkb1 reg hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hne.2.1).trans
        (hkeep4 reg hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.2)))
    have hw_4 := hpb.word (show 4 < 8 by decide)
    obtain ⟨b4, r4, bw4, rb4, hpcb4, hmb4, hr4_val, hbwreg4, hkb4, hbw4⟩ :=
      step_sub8_lane (regions := regions) (s := b3) (idx := 1579) (src_addr := pb + 32)
        (r_src := .x12) (r_d := .x6) (imm := BitVec.ofNat 12 32) (d := d4) (bw := bw3)
        (by decide) (by rw [hx12_b3, bv64_add_sext12_nat (by decide)]) (by simpa [show 8 * 4 = 32 by decide] using hw_4) hpcb3
        dec_1579 dec_1580 dec_1581 dec_1582 dec_1583 dec_1584
        (by decide) (by decide) (((hkb3 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkb2 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkb1 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep4 .x6 (by decide) (by decide) (by decide)).trans hd4))))) (hbwreg3) (hbw3.1)
    have hx12_b4 : b4.getReg .x12 = BitVec.ofNat 64 pb :=
      (hkb4 .x12 (by decide) (by decide) (by decide) (by decide)).trans (hx12_b3)
    have hw_5 := hpb.word (show 5 < 8 by decide)
    obtain ⟨b5, r5, bw5, rb5, hpcb5, hmb5, hr5_val, hbwreg5, hkb5, hbw5⟩ :=
      step_sub8_lane (regions := regions) (s := b4) (idx := 1585) (src_addr := pb + 40)
        (r_src := .x12) (r_d := .x7) (imm := BitVec.ofNat 12 40) (d := d5) (bw := bw4)
        (by decide) (by rw [hx12_b4, bv64_add_sext12_nat (by decide)]) (by simpa [show 8 * 5 = 40 by decide] using hw_5) hpcb4
        dec_1585 dec_1586 dec_1587 dec_1588 dec_1589 dec_1590
        (by decide) (by decide) (((hkb4 .x7 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_b3 .x7 (by simp)).trans hd5))) (hbwreg4) (hbw4.1)
    have hx12_b5 : b5.getReg .x12 = BitVec.ofNat 64 pb :=
      (hkb5 .x12 (by decide) (by decide) (by decide) (by decide)).trans (hx12_b4)
    have hw_6 := hpb.word (show 6 < 8 by decide)
    obtain ⟨b6, r6, bw6, rb6, hpcb6, hmb6, hr6_val, hbwreg6, hkb6, hbw6⟩ :=
      step_sub8_lane (regions := regions) (s := b5) (idx := 1591) (src_addr := pb + 48)
        (r_src := .x12) (r_d := .x14) (imm := BitVec.ofNat 12 48) (d := d6) (bw := bw5)
        (by decide) (by rw [hx12_b5, bv64_add_sext12_nat (by decide)]) (by simpa [show 8 * 6 = 48 by decide] using hw_6) hpcb5
        dec_1591 dec_1592 dec_1593 dec_1594 dec_1595 dec_1596
        (by decide) (by decide) (((hkb5 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hkb4 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_b3 .x14 (by simp)).trans hd6)))) (hbwreg5) (hbw5.1)
    have hx12_b6 : b6.getReg .x12 = BitVec.ofNat 64 pb :=
      (hkb6 .x12 (by decide) (by decide) (by decide) (by decide)).trans (hx12_b5)
    have hkeep_b6_hi : ∀ reg, (reg = .x1 ∨ IsCalleeSaved reg ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x12 ∨
        reg = .x2 ∨ reg = .x3 ∨ reg = .x4 ∨ reg = .x5 ∨ reg = .x15) → b6.getReg reg = b3.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hr with rfl|hcs|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
      exact (hkb6 reg hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.2.2.1).trans
        ((hkb5 reg hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.2.1).trans
        (hkb4 reg hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.1))
    have hw_7 := hpb.word (show 7 < 8 by decide)
    have hmb_all : b6.mem = s.mem :=
      (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))).trans hm4_s
    obtain ⟨e1, re1, hpce1, hme1, hx29_e1, hre1⟩ := step_ld_ex (regions := regions) (s := b6) (idx := 1597)
      (addr := pb + 56) (by omega) hpcb6 dec_1597
      (by rw [hx12_b6, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      (by simpa using hw_7.1) (by simpa using hw_7.2.1) (by simpa using hw_7.2.2) (by decide)
    let x7 := rdW s (pb + 56)
    have hx29_x7 : e1.getReg .x29 = x7 := hx29_e1.trans (rdW_mem_eq hmb_all _)
    have hd7_b6 : b6.getReg .x15 = d7 := (hkeep_b6_hi .x15 (by simp)).trans ((hkeep_b3 .x15 (by simp)).trans hd7)
    obtain ⟨e2, re2, hpce2, hme2, hx15_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1598)
      (rd := .x15) (val := d7 - x7) (by omega) hpce1 dec_1598 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hre1 .x15 (by decide)).trans hd7_b6, hx29_x7]) (by decide)
    obtain ⟨e3, re3, hpce3, hme3, hx15_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1599)
      (rd := .x15) (val := d7 - x7 - bw6) (by omega) hpce2 dec_1599 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx15_e2, (hre2 .x31 (by decide)).trans ((hre1 .x31 (by decide)).trans hbwreg6)]) (by decide)
    have hrun := ((((rs1.thenDo rs2).thenDo rs3).thenDo rs4).thenDo
      (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6)).thenDo
      ((re1.thenDo re2).thenDo re3)
    simp only [instructionCycles] at hrun
    have hbx1 : rdW s4 (pb + 8) = rdW s (pb + 8) := rdW_mem_eq hm4_s _
    rw [hbx1] at hbw1
    have hbx2 : rdW b1 (pb + 16) = rdW s (pb + 16) := rdW_mem_eq (hmb1.trans hm4_s) _
    rw [hbx2] at hbw2
    have hbx3 : rdW b2 (pb + 24) = rdW s (pb + 24) := rdW_mem_eq (hmb2.trans (hmb1.trans hm4_s)) _
    rw [hbx3] at hbw3
    have hbx4 : rdW b3 (pb + 32) = rdW s (pb + 32) := rdW_mem_eq (hmb3.trans (hmb2.trans (hmb1.trans hm4_s))) _
    rw [hbx4] at hbw4
    have hbx5 : rdW b4 (pb + 40) = rdW s (pb + 40) := rdW_mem_eq (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm4_s)))) _
    rw [hbx5] at hbw5
    have hbx6 : rdW b5 (pb + 48) = rdW s (pb + 48) := rdW_mem_eq (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm4_s))))) _
    rw [hbx6] at hbw6
    have hre3_0 : e3.getReg .x2 = r0 := (hre3 .x2 (by decide)).trans ((hre2 .x2 (by decide)).trans ((hre1 .x2 (by decide)).trans (((hkeep_b6_hi .x2 (by simp)).trans ((hkb3 .x2 (by decide) (by decide) (by decide) (by decide)).trans ((hkb2 .x2 (by decide) (by decide) (by decide) (by decide)).trans ((hkb1 .x2 (by decide) (by decide) (by decide) (by decide)).trans hx2_4)))))))
    have hre3_1 : e3.getReg .x3 = r1 := (hre3 .x3 (by decide)).trans ((hre2 .x3 (by decide)).trans ((hre1 .x3 (by decide)).trans (((hkeep_b6_hi .x3 (by simp)).trans ((hkb3 .x3 (by decide) (by decide) (by decide) (by decide)).trans ((hkb2 .x3 (by decide) (by decide) (by decide) (by decide)).trans hr1_val))))))
    have hre3_2 : e3.getReg .x4 = r2 := (hre3 .x4 (by decide)).trans ((hre2 .x4 (by decide)).trans ((hre1 .x4 (by decide)).trans (((hkeep_b6_hi .x4 (by simp)).trans ((hkb3 .x4 (by decide) (by decide) (by decide) (by decide)).trans hr2_val)))))
    have hre3_3 : e3.getReg .x5 = r3 := (hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans ((hre1 .x5 (by decide)).trans (((hkeep_b6_hi .x5 (by simp)).trans hr3_val))))
    have hre3_4 : e3.getReg .x6 = r4 := (hre3 .x6 (by decide)).trans ((hre2 .x6 (by decide)).trans ((hre1 .x6 (by decide)).trans (((hkb6 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkb5 .x6 (by decide) (by decide) (by decide) (by decide)).trans hr4_val)))))
    have hre3_5 : e3.getReg .x7 = r5 := (hre3 .x7 (by decide)).trans ((hre2 .x7 (by decide)).trans ((hre1 .x7 (by decide)).trans (((hkb6 .x7 (by decide) (by decide) (by decide) (by decide)).trans hr5_val))))
    have hre3_6 : e3.getReg .x14 = r6 := (hre3 .x14 (by decide)).trans ((hre2 .x14 (by decide)).trans ((hre1 .x14 (by decide)).trans (hr6_val)))
    have hmod := sub8_mod512 d0 d1 d2 d3 d4 d5 d6 d7 (rdW s pb) (rdW s (pb + 8)) (rdW s (pb + 16))
      (rdW s (pb + 24)) (rdW s (pb + 32)) (rdW s (pb + 40)) (rdW s (pb + 48)) (rdW s (pb + 56))
      r0 r1 r2 r3 r4 r5 r6 (d7 - x7 - bw6)
      bw0 bw1 bw2 bw3 bw4 bw5 bw6 hbw0 hbw1 hbw2 hbw3 hbw4 hbw5 hbw6 (sub_word_top_mod d7 x7 bw6)
    rw [← getU_8_eq s pb] at hmod
    refine ⟨e3, r0, r1, r2, r3, r4, r5, r6, d7 - x7 - bw6,
      (GuardedRunsLe.of_exact hrun).mono (by decide) (by decide), hpce3,
      hme3.trans (hme2.trans (hme1.trans hmb_all)),
      hre3_0, hre3_1, hre3_2, hre3_3, hre3_4, hre3_5, hre3_6, hx15_e3,
      fun r hr => by
        have hne : r ≠ .x15 ∧ r ≠ .x29 := by
          rcases hr with rfl|hcs|rfl|rfl|rfl
          · decide
          · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          · decide
          · decide
          · decide
        exact (hre3 r hne.1).trans ((hre2 r hne.1).trans ((hre1 r hne.2).trans
          ((hkeep_b6_hi r (by rcases hr with h|h|h|h|h <;> simp [h])).trans
           (hkeep_b3 r (by rcases hr with h|h|h|h|h <;> simp [h]))))),
      by rw [if_neg ha]; exact hmod⟩

-- =====================================================================
-- 6. Baugh–Wooley pass B (`lbl_m10_bwb = 1600..1643 -> 1644`)
-- =====================================================================

set_option maxHeartbeats 400000 in
private theorem mul8_bw_sub_a {regions : MemoryRegions} {pa pb : Nat}
    (hpa : BufOk regions pa 8 false) (hpb : BufOk regions pb 8 false) (hpa_lt : pa + 64 < 2 ^ 64) :
    ∀ (s : State) (d0 d1 d2 d3 d4 d5 d6 d7 : BitVec 64),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_bwb) →
      s.getReg .x11 = BitVec.ofNat 64 (pa + 64) →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x2 = d0 →
      s.getReg .x3 = d1 →
      s.getReg .x4 = d2 →
      s.getReg .x5 = d3 →
      s.getReg .x6 = d4 →
      s.getReg .x7 = d5 →
      s.getReg .x14 = d6 →
      s.getReg .x15 = d7 →
      ∃ (s' : State) (d0' d1' d2' d3' d4' d5' d6' d7' : BitVec 64),
        GuardedRunsLe regions s s' 44 44 ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_store) ∧
        s'.mem = s.mem ∧
        s'.getReg .x2 = d0' ∧
        s'.getReg .x3 = d1' ∧
        s'.getReg .x4 = d2' ∧
        s'.getReg .x5 = d3' ∧
        s'.getReg .x6 = d4' ∧
        s'.getReg .x7 = d5' ∧
        s'.getReg .x14 = d6' ∧
        s'.getReg .x15 = d7' ∧
        (∀ r, (r = .x1 ∨ IsCalleeSaved r ∨ r = .x10) → s'.getReg r = s.getReg r) ∧
        (((u8 d0' d1' d2' d3' d4' d5' d6' d7' : Int) - ((u8 d0 d1 d2 d3 d4 d5 d6 d7 : Int) -
          (if (rdW s (pb + 56)).toNat < 2 ^ 63 then 0 else (getU s pa 8 : Int)))) % (2 ^ 512 : Int) = 0) := by
  intro s d0 d1 d2 d3 d4 d5 d6 d7 hpc hx11 hx12 hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7
  have hwb7 := hpb.word (show 7 < 8 by decide)
  obtain ⟨s0, r0s, hpc0, hm0, hx29_0, hr0⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1600)
    (addr := pb + 56) (by omega) hpc dec_1600
    (by rw [hx12, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwb7.1) (by simpa using hwb7.2.1) (by simpa using hwb7.2.2) (by decide)
  let b7 := rdW s (pb + 56)
  by_cases hb : b7.toNat < 2 ^ 63
  · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s0) (idx := 1601) (target := 1644)
      (by omega) hpc0 dec_1601 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx29_0, getReg_x0, hpc0]
        have hslt : b7.slt 0#64 = false := by
          cases h : b7.slt 0#64
          · rfl
          · exact absurd hb ((bv64_slt_zero_iff b7).mp h)
        rw [hslt]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (172 : BitVec 13) = BitVec.ofNat 13 172 from rfl]
        exact congrArg s0.setPC (pc_branch_fwd (idx := 1601) (target := 1644) (off := 172) (by decide) (by omega)))
    have hrun := r0s.thenDo r1
    exact ⟨s1, d0, d1, d2, d3, d4, d5, d6, d7, (GuardedRunsLe.of_exact hrun).mono (by decide) (by decide), hpc1, hm1.trans hm0,
      (hr1 .x2).trans ((hr0 .x2 (by decide)).trans hd0), (hr1 .x3).trans ((hr0 .x3 (by decide)).trans hd1), (hr1 .x4).trans ((hr0 .x4 (by decide)).trans hd2), (hr1 .x5).trans ((hr0 .x5 (by decide)).trans hd3), (hr1 .x6).trans ((hr0 .x6 (by decide)).trans hd4), (hr1 .x7).trans ((hr0 .x7 (by decide)).trans hd5), (hr1 .x14).trans ((hr0 .x14 (by decide)).trans hd6), (hr1 .x15).trans ((hr0 .x15 (by decide)).trans hd7),
      fun r hr => by
        have hne : r ≠ .x29 := by
          rcases hr with rfl | hcs | rfl
          · decide
          · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          · decide
        exact (hr1 r).trans (hr0 r hne),
      by dsimp only [b7] at hb; rw [if_pos hb, sub_zero, sub_self]; exact Int.zero_emod _⟩
  · obtain ⟨s1, rs1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s0) (idx := 1601) (target := 1602)
      (by omega) hpc0 dec_1601 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx29_0, getReg_x0, hpc0]
        have hslt : b7.slt 0#64 = true := (bv64_slt_zero_iff b7).mpr hb
        rw [hslt]; simp)
    have hwa0 := hpa.word (show 0 < 8 by decide)
    have hx11_1 : s1.getReg .x11 = BitVec.ofNat 64 (pa + 64) := (hr1 .x11).trans ((hr0 .x11 (by decide)).trans hx11)
    obtain ⟨s2, rs2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1602)
      (addr := pa) (by omega) hpc1 dec_1602
      (by rw [hx11_1, show (4032 : BitVec 12) = BitVec.ofNat 12 (4096 - 64) from rfl,
              bv64_add_sext12_neg (by omega) hpa_lt (by decide) (by decide), show pa + 64 - 64 = pa by omega])
      (by simpa using hwa0.1) (by simpa using hwa0.2.1) (by simpa using hwa0.2.2) (by decide)
    let x0 := rdW s pa
    have hx29_x0 : s2.getReg .x29 = x0 := hx29_2.trans (rdW_mem_eq (hm1.trans hm0) _)
    let bw0 : BitVec 64 := if d0.toNat < x0.toNat then 1#64 else 0#64
    let r0 := d0 - x0
    obtain ⟨s3, rs3, hpc3, hm3, hx31_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1603)
      (rd := .x31) (val := bw0) (by omega) hpc2 dec_1603 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x2 (by decide)).trans ((hr1 .x2).trans ((hr0 .x2 (by decide)).trans hd0)), hx29_x0]
          dsimp only [bw0]; by_cases h : d0.toNat < x0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s4, rs4, hpc4, hm4, hx2_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1604)
      (rd := .x2) (val := r0) (by omega) hpc3 dec_1604 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2).trans ((hr0 .x2 (by decide)).trans hd0))), (hr3 .x29 (by decide)).trans hx29_x0]) (by decide)
    have hbw0 := sub_word0_eq d0 x0
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))
    have hkeep4 : ∀ reg, reg ≠ .x2 → reg ≠ .x29 → reg ≠ .x31 → s4.getReg reg = s.getReg reg :=
      fun reg h2 h29 h31 => (hr4 reg h2).trans ((hr3 reg h31).trans ((hr2 reg h29).trans ((hr1 reg).trans (hr0 reg h29))))
    have hx11_4 : s4.getReg .x11 = BitVec.ofNat 64 (pa + 64) := (hkeep4 .x11 (by decide) (by decide) (by decide)).trans hx11
    have hx31_4 : s4.getReg .x31 = bw0 := (hr4 .x31 (by decide)).trans hx31_3
    have hpa_neg_addr : ∀ off, 0 < off → off ≤ 64 →
        BitVec.ofNat 64 (pa + 64) + signExtend12 (BitVec.ofNat 12 (4096 - off)) = BitVec.ofNat 64 (pa + (64 - off)) := fun off h1 h2 => by
      rw [bv64_add_sext12_neg (by omega) hpa_lt h1 (by omega)]; congr 1; omega
    have hw_1 := hpa.word (show 1 < 8 by decide)
    obtain ⟨b1, r1, bw1, rb1, hpcb1, hmb1, hr1_val, hbwreg1, hkb1, hbw1⟩ :=
      step_sub8_lane (regions := regions) (s := s4) (idx := 1605) (src_addr := pa + 8)
        (r_src := .x11) (r_d := .x3) (imm := BitVec.ofNat 12 4040) (d := d1) (bw := bw0)
        (by decide) (by rw [hx11_4]; exact hpa_neg_addr 56 (by decide) (by decide)) (by simpa [show 8 * 1 = 8 by decide] using hw_1) hpc4
        dec_1605 dec_1606 dec_1607 dec_1608 dec_1609 dec_1610
        (by decide) (by decide) (((hkeep4 .x3 (by decide) (by decide) (by decide)).trans hd1)) (hx31_4) (hbw0.1)
    have hx11_b1 : b1.getReg .x11 = BitVec.ofNat 64 (pa + 64) :=
      (hkb1 .x11 (by decide) (by decide) (by decide) (by decide)).trans (hx11_4)
    have hw_2 := hpa.word (show 2 < 8 by decide)
    obtain ⟨b2, r2, bw2, rb2, hpcb2, hmb2, hr2_val, hbwreg2, hkb2, hbw2⟩ :=
      step_sub8_lane (regions := regions) (s := b1) (idx := 1611) (src_addr := pa + 16)
        (r_src := .x11) (r_d := .x4) (imm := BitVec.ofNat 12 4048) (d := d2) (bw := bw1)
        (by decide) (by rw [hx11_b1]; exact hpa_neg_addr 48 (by decide) (by decide)) (by simpa [show 8 * 2 = 16 by decide] using hw_2) hpcb1
        dec_1611 dec_1612 dec_1613 dec_1614 dec_1615 dec_1616
        (by decide) (by decide) (((hkb1 .x4 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep4 .x4 (by decide) (by decide) (by decide)).trans hd2))) (hbwreg1) (hbw1.1)
    have hx11_b2 : b2.getReg .x11 = BitVec.ofNat 64 (pa + 64) :=
      (hkb2 .x11 (by decide) (by decide) (by decide) (by decide)).trans (hx11_b1)
    have hw_3 := hpa.word (show 3 < 8 by decide)
    obtain ⟨b3, r3, bw3, rb3, hpcb3, hmb3, hr3_val, hbwreg3, hkb3, hbw3⟩ :=
      step_sub8_lane (regions := regions) (s := b2) (idx := 1617) (src_addr := pa + 24)
        (r_src := .x11) (r_d := .x5) (imm := BitVec.ofNat 12 4056) (d := d3) (bw := bw2)
        (by decide) (by rw [hx11_b2]; exact hpa_neg_addr 40 (by decide) (by decide)) (by simpa [show 8 * 3 = 24 by decide] using hw_3) hpcb2
        dec_1617 dec_1618 dec_1619 dec_1620 dec_1621 dec_1622
        (by decide) (by decide) (((hkb2 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkb1 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep4 .x5 (by decide) (by decide) (by decide)).trans hd3)))) (hbwreg2) (hbw2.1)
    have hx11_b3 : b3.getReg .x11 = BitVec.ofNat 64 (pa + 64) :=
      (hkb3 .x11 (by decide) (by decide) (by decide) (by decide)).trans (hx11_b2)
    have hkeep_b3 : ∀ reg, (reg = .x1 ∨ IsCalleeSaved reg ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x12 ∨
        reg = .x6 ∨ reg = .x7 ∨ reg = .x14 ∨ reg = .x15) → b3.getReg reg = s.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x2 ∧ reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧
          reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hr with rfl|hcs|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
      exact (hkb3 reg hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hne.2.2.2.1).trans
        ((hkb2 reg hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hne.2.2.1).trans
        ((hkb1 reg hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hne.2.1).trans
        (hkeep4 reg hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.2)))
    have hw_4 := hpa.word (show 4 < 8 by decide)
    obtain ⟨b4, r4, bw4, rb4, hpcb4, hmb4, hr4_val, hbwreg4, hkb4, hbw4⟩ :=
      step_sub8_lane (regions := regions) (s := b3) (idx := 1623) (src_addr := pa + 32)
        (r_src := .x11) (r_d := .x6) (imm := BitVec.ofNat 12 4064) (d := d4) (bw := bw3)
        (by decide) (by rw [hx11_b3]; exact hpa_neg_addr 32 (by decide) (by decide)) (by simpa [show 8 * 4 = 32 by decide] using hw_4) hpcb3
        dec_1623 dec_1624 dec_1625 dec_1626 dec_1627 dec_1628
        (by decide) (by decide) (((hkb3 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkb2 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkb1 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep4 .x6 (by decide) (by decide) (by decide)).trans hd4))))) (hbwreg3) (hbw3.1)
    have hx11_b4 : b4.getReg .x11 = BitVec.ofNat 64 (pa + 64) :=
      (hkb4 .x11 (by decide) (by decide) (by decide) (by decide)).trans (hx11_b3)
    have hw_5 := hpa.word (show 5 < 8 by decide)
    obtain ⟨b5, r5, bw5, rb5, hpcb5, hmb5, hr5_val, hbwreg5, hkb5, hbw5⟩ :=
      step_sub8_lane (regions := regions) (s := b4) (idx := 1629) (src_addr := pa + 40)
        (r_src := .x11) (r_d := .x7) (imm := BitVec.ofNat 12 4072) (d := d5) (bw := bw4)
        (by decide) (by rw [hx11_b4]; exact hpa_neg_addr 24 (by decide) (by decide)) (by simpa [show 8 * 5 = 40 by decide] using hw_5) hpcb4
        dec_1629 dec_1630 dec_1631 dec_1632 dec_1633 dec_1634
        (by decide) (by decide) (((hkb4 .x7 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_b3 .x7 (by simp)).trans hd5))) (hbwreg4) (hbw4.1)
    have hx11_b5 : b5.getReg .x11 = BitVec.ofNat 64 (pa + 64) :=
      (hkb5 .x11 (by decide) (by decide) (by decide) (by decide)).trans (hx11_b4)
    have hw_6 := hpa.word (show 6 < 8 by decide)
    obtain ⟨b6, r6, bw6, rb6, hpcb6, hmb6, hr6_val, hbwreg6, hkb6, hbw6⟩ :=
      step_sub8_lane (regions := regions) (s := b5) (idx := 1635) (src_addr := pa + 48)
        (r_src := .x11) (r_d := .x14) (imm := BitVec.ofNat 12 4080) (d := d6) (bw := bw5)
        (by decide) (by rw [hx11_b5]; exact hpa_neg_addr 16 (by decide) (by decide)) (by simpa [show 8 * 6 = 48 by decide] using hw_6) hpcb5
        dec_1635 dec_1636 dec_1637 dec_1638 dec_1639 dec_1640
        (by decide) (by decide) (((hkb5 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hkb4 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep_b3 .x14 (by simp)).trans hd6)))) (hbwreg5) (hbw5.1)
    have hx11_b6 : b6.getReg .x11 = BitVec.ofNat 64 (pa + 64) :=
      (hkb6 .x11 (by decide) (by decide) (by decide) (by decide)).trans (hx11_b5)
    have hkeep_b6_hi : ∀ reg, (reg = .x1 ∨ IsCalleeSaved reg ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x12 ∨
        reg = .x2 ∨ reg = .x3 ∨ reg = .x4 ∨ reg = .x5 ∨ reg = .x15) → b6.getReg reg = b3.getReg reg := by
      intro reg hr
      have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hr with rfl|hcs|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
      exact (hkb6 reg hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.2.2.1).trans
        ((hkb5 reg hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.2.1).trans
        (hkb4 reg hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.1))
    have hw_7 := hpa.word (show 7 < 8 by decide)
    have hmb_all : b6.mem = s.mem :=
      (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))).trans hm4_s
    obtain ⟨e1, re1, hpce1, hme1, hx29_e1, hre1⟩ := step_ld_ex (regions := regions) (s := b6) (idx := 1641)
      (addr := pa + 56) (by omega) hpcb6 dec_1641
      (by rw [hx11_b6, show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl, bv64_add_sext12_neg (by omega) hpa_lt (by decide) (by decide), show pa + 64 - 8 = pa + 56 by omega])
      (by simpa using hw_7.1) (by simpa using hw_7.2.1) (by simpa using hw_7.2.2) (by decide)
    let x7 := rdW s (pa + 56)
    have hx29_x7 : e1.getReg .x29 = x7 := hx29_e1.trans (rdW_mem_eq hmb_all _)
    have hd7_b6 : b6.getReg .x15 = d7 := (hkeep_b6_hi .x15 (by simp)).trans ((hkeep_b3 .x15 (by simp)).trans hd7)
    obtain ⟨e2, re2, hpce2, hme2, hx15_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1642)
      (rd := .x15) (val := d7 - x7) (by omega) hpce1 dec_1642 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hre1 .x15 (by decide)).trans hd7_b6, hx29_x7]) (by decide)
    obtain ⟨e3, re3, hpce3, hme3, hx15_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1643)
      (rd := .x15) (val := d7 - x7 - bw6) (by omega) hpce2 dec_1643 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx15_e2, (hre2 .x31 (by decide)).trans ((hre1 .x31 (by decide)).trans hbwreg6)]) (by decide)
    have hrun := (((((r0s.thenDo rs1).thenDo rs2).thenDo rs3).thenDo rs4).thenDo
      (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6)).thenDo
      ((re1.thenDo re2).thenDo re3)
    simp only [instructionCycles] at hrun
    have hbx1 : rdW s4 (pa + 8) = rdW s (pa + 8) := rdW_mem_eq hm4_s _
    rw [hbx1] at hbw1
    have hbx2 : rdW b1 (pa + 16) = rdW s (pa + 16) := rdW_mem_eq (hmb1.trans hm4_s) _
    rw [hbx2] at hbw2
    have hbx3 : rdW b2 (pa + 24) = rdW s (pa + 24) := rdW_mem_eq (hmb2.trans (hmb1.trans hm4_s)) _
    rw [hbx3] at hbw3
    have hbx4 : rdW b3 (pa + 32) = rdW s (pa + 32) := rdW_mem_eq (hmb3.trans (hmb2.trans (hmb1.trans hm4_s))) _
    rw [hbx4] at hbw4
    have hbx5 : rdW b4 (pa + 40) = rdW s (pa + 40) := rdW_mem_eq (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm4_s)))) _
    rw [hbx5] at hbw5
    have hbx6 : rdW b5 (pa + 48) = rdW s (pa + 48) := rdW_mem_eq (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm4_s))))) _
    rw [hbx6] at hbw6
    have hre3_0 : e3.getReg .x2 = r0 := (hre3 .x2 (by decide)).trans ((hre2 .x2 (by decide)).trans ((hre1 .x2 (by decide)).trans (((hkeep_b6_hi .x2 (by simp)).trans ((hkb3 .x2 (by decide) (by decide) (by decide) (by decide)).trans ((hkb2 .x2 (by decide) (by decide) (by decide) (by decide)).trans ((hkb1 .x2 (by decide) (by decide) (by decide) (by decide)).trans hx2_4)))))))
    have hre3_1 : e3.getReg .x3 = r1 := (hre3 .x3 (by decide)).trans ((hre2 .x3 (by decide)).trans ((hre1 .x3 (by decide)).trans (((hkeep_b6_hi .x3 (by simp)).trans ((hkb3 .x3 (by decide) (by decide) (by decide) (by decide)).trans ((hkb2 .x3 (by decide) (by decide) (by decide) (by decide)).trans hr1_val))))))
    have hre3_2 : e3.getReg .x4 = r2 := (hre3 .x4 (by decide)).trans ((hre2 .x4 (by decide)).trans ((hre1 .x4 (by decide)).trans (((hkeep_b6_hi .x4 (by simp)).trans ((hkb3 .x4 (by decide) (by decide) (by decide) (by decide)).trans hr2_val)))))
    have hre3_3 : e3.getReg .x5 = r3 := (hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans ((hre1 .x5 (by decide)).trans (((hkeep_b6_hi .x5 (by simp)).trans hr3_val))))
    have hre3_4 : e3.getReg .x6 = r4 := (hre3 .x6 (by decide)).trans ((hre2 .x6 (by decide)).trans ((hre1 .x6 (by decide)).trans (((hkb6 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkb5 .x6 (by decide) (by decide) (by decide) (by decide)).trans hr4_val)))))
    have hre3_5 : e3.getReg .x7 = r5 := (hre3 .x7 (by decide)).trans ((hre2 .x7 (by decide)).trans ((hre1 .x7 (by decide)).trans (((hkb6 .x7 (by decide) (by decide) (by decide) (by decide)).trans hr5_val))))
    have hre3_6 : e3.getReg .x14 = r6 := (hre3 .x14 (by decide)).trans ((hre2 .x14 (by decide)).trans ((hre1 .x14 (by decide)).trans (hr6_val)))
    have hmod := sub8_mod512 d0 d1 d2 d3 d4 d5 d6 d7 (rdW s pa) (rdW s (pa + 8)) (rdW s (pa + 16))
      (rdW s (pa + 24)) (rdW s (pa + 32)) (rdW s (pa + 40)) (rdW s (pa + 48)) (rdW s (pa + 56))
      r0 r1 r2 r3 r4 r5 r6 (d7 - x7 - bw6)
      bw0 bw1 bw2 bw3 bw4 bw5 bw6 hbw0 hbw1 hbw2 hbw3 hbw4 hbw5 hbw6 (sub_word_top_mod d7 x7 bw6)
    rw [← getU_8_eq s pa] at hmod
    refine ⟨e3, r0, r1, r2, r3, r4, r5, r6, d7 - x7 - bw6,
      (GuardedRunsLe.of_exact hrun).mono (by decide) (by decide), hpce3,
      hme3.trans (hme2.trans (hme1.trans hmb_all)),
      hre3_0, hre3_1, hre3_2, hre3_3, hre3_4, hre3_5, hre3_6, hx15_e3,
      fun r hr => by
        have hne : r ≠ .x15 ∧ r ≠ .x29 := by
          rcases hr with rfl|hcs|rfl
          · decide
          · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          · decide
        exact (hre3 r hne.1).trans ((hre2 r hne.1).trans ((hre1 r hne.2).trans
          ((hkeep_b6_hi r (by rcases hr with h|h|h <;> simp [h])).trans
           (hkeep_b3 r (by rcases hr with h|h|h <;> simp [h]))))),
      by dsimp only [b7] at hb; rw [if_neg hb]; exact hmod⟩

-- =====================================================================
-- 7. Factored upper-8-limb store + RET (`1644..1652`) and `run_bi_mul_s8`
-- =====================================================================

private theorem mul8_store_ret {regions : MemoryRegions} {dst ret : Nat}
    (hdst : BufOk regions dst 16 true) (hret : 4096 + 4 * ret < 2 ^ 64)
    (sb : State) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64)
    (hpcb : sb.pc = BitVec.ofNat 64 (4096 + 4 * lbl_m10_store))
    (hra : sb.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10_sb : sb.getReg .x10 = BitVec.ofNat 64 (dst + 64))
    (hb_d0 : sb.getReg .x2 = b0) (hb_d1 : sb.getReg .x3 = b1) (hb_d2 : sb.getReg .x4 = b2) (hb_d3 : sb.getReg .x5 = b3) (hb_d4 : sb.getReg .x6 = b4) (hb_d5 : sb.getReg .x7 = b5) (hb_d6 : sb.getReg .x14 = b6) (hb_d7 : sb.getReg .x15 = b7) :
    ∃ sf : State, GuardedRuns regions image sb sf 9 9 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, sf.getReg r = sb.getReg r) ∧
      MemOnlyIn sb sf (dst + 64) (dst + 128) ∧
      rdW sf (dst + 64) = b0 ∧ rdW sf (dst + 72) = b1 ∧ rdW sf (dst + 80) = b2 ∧
      rdW sf (dst + 88) = b3 ∧ rdW sf (dst + 96) = b4 ∧ rdW sf (dst + 104) = b5 ∧
      rdW sf (dst + 112) = b6 ∧ rdW sf (dst + 120) = b7 := by
  have hdst_lt := hdst.lt_pow64
  have hwd8 := hdst.word (show 8 < 16 by decide)
  obtain ⟨e0, re0, hpce0, hwre0, hfre0, hre0⟩ := step_sd_ex (regions := regions) (s := sb) (idx := 1644)
    (addr := dst + 64) (by decide) hpcb dec_1644
    (by rw [hx10_sb, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 0 = dst + 64 by omega])
    (by simpa [show 8 * 8 = 64 by decide] using hwd8.1)
    (by simpa [show 8 * 8 = 64 by decide] using hwd8.2.1)
    (by simpa [show 8 * 8 = 64 by decide] using hwd8.2.2)
  have hx10_e0 : e0.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre0 .x10).trans hx10_sb
  have hwd9 := hdst.word (show 9 < 16 by decide)
  obtain ⟨e1, re1, hpce1, hwre1, hfre1, hre1⟩ := step_sd_ex (regions := regions) (s := e0) (idx := 1645)
    (addr := dst + 72) (by decide) hpce0 dec_1645
    (by rw [hx10_e0, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 8 = dst + 72 by omega])
    (by simpa [show 8 * 9 = 72 by decide] using hwd9.1)
    (by simpa [show 8 * 9 = 72 by decide] using hwd9.2.1)
    (by simpa [show 8 * 9 = 72 by decide] using hwd9.2.2)
  have hx10_e1 : e1.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre1 .x10).trans hx10_e0
  have hwd10 := hdst.word (show 10 < 16 by decide)
  obtain ⟨e2, re2, hpce2, hwre2, hfre2, hre2⟩ := step_sd_ex (regions := regions) (s := e1) (idx := 1646)
    (addr := dst + 80) (by decide) hpce1 dec_1646
    (by rw [hx10_e1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 16 = dst + 80 by omega])
    (by simpa [show 8 * 10 = 80 by decide] using hwd10.1)
    (by simpa [show 8 * 10 = 80 by decide] using hwd10.2.1)
    (by simpa [show 8 * 10 = 80 by decide] using hwd10.2.2)
  have hx10_e2 : e2.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre2 .x10).trans hx10_e1
  have hwd11 := hdst.word (show 11 < 16 by decide)
  obtain ⟨e3, re3, hpce3, hwre3, hfre3, hre3⟩ := step_sd_ex (regions := regions) (s := e2) (idx := 1647)
    (addr := dst + 88) (by decide) hpce2 dec_1647
    (by rw [hx10_e2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 24 = dst + 88 by omega])
    (by simpa [show 8 * 11 = 88 by decide] using hwd11.1)
    (by simpa [show 8 * 11 = 88 by decide] using hwd11.2.1)
    (by simpa [show 8 * 11 = 88 by decide] using hwd11.2.2)
  have hx10_e3 : e3.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre3 .x10).trans hx10_e2
  have hwd12 := hdst.word (show 12 < 16 by decide)
  obtain ⟨e4, re4, hpce4, hwre4, hfre4, hre4⟩ := step_sd_ex (regions := regions) (s := e3) (idx := 1648)
    (addr := dst + 96) (by decide) hpce3 dec_1648
    (by rw [hx10_e3, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 32 = dst + 96 by omega])
    (by simpa [show 8 * 12 = 96 by decide] using hwd12.1)
    (by simpa [show 8 * 12 = 96 by decide] using hwd12.2.1)
    (by simpa [show 8 * 12 = 96 by decide] using hwd12.2.2)
  have hx10_e4 : e4.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre4 .x10).trans hx10_e3
  have hwd13 := hdst.word (show 13 < 16 by decide)
  obtain ⟨e5, re5, hpce5, hwre5, hfre5, hre5⟩ := step_sd_ex (regions := regions) (s := e4) (idx := 1649)
    (addr := dst + 104) (by decide) hpce4 dec_1649
    (by rw [hx10_e4, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 40 = dst + 104 by omega])
    (by simpa [show 8 * 13 = 104 by decide] using hwd13.1)
    (by simpa [show 8 * 13 = 104 by decide] using hwd13.2.1)
    (by simpa [show 8 * 13 = 104 by decide] using hwd13.2.2)
  have hx10_e5 : e5.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre5 .x10).trans hx10_e4
  have hwd14 := hdst.word (show 14 < 16 by decide)
  obtain ⟨e6, re6, hpce6, hwre6, hfre6, hre6⟩ := step_sd_ex (regions := regions) (s := e5) (idx := 1650)
    (addr := dst + 112) (by decide) hpce5 dec_1650
    (by rw [hx10_e5, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 48 = dst + 112 by omega])
    (by simpa [show 8 * 14 = 112 by decide] using hwd14.1)
    (by simpa [show 8 * 14 = 112 by decide] using hwd14.2.1)
    (by simpa [show 8 * 14 = 112 by decide] using hwd14.2.2)
  have hx10_e6 : e6.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre6 .x10).trans hx10_e5
  have hwd15 := hdst.word (show 15 < 16 by decide)
  obtain ⟨e7, re7, hpce7, hwre7, hfre7, hre7⟩ := step_sd_ex (regions := regions) (s := e6) (idx := 1651)
    (addr := dst + 120) (by decide) hpce6 dec_1651
    (by rw [hx10_e6, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide), show dst + 64 + 56 = dst + 120 by omega])
    (by simpa [show 8 * 15 = 120 by decide] using hwd15.1)
    (by simpa [show 8 * 15 = 120 by decide] using hwd15.2.1)
    (by simpa [show 8 * 15 = 120 by decide] using hwd15.2.2)
  have hx10_e7 : e7.getReg .x10 = BitVec.ofNat 64 (dst + 64) := (hre7 .x10).trans hx10_e6
  have hre_all : ∀ r, e7.getReg r = sb.getReg r := fun r =>
    (hre7 r).trans ((hre6 r).trans ((hre5 r).trans ((hre4 r).trans
      ((hre3 r).trans ((hre2 r).trans ((hre1 r).trans (hre0 r)))))))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := e7) (idx := 1652) (target := ret)
    (by decide) hpce7 dec_1652 ((hre_all .x1).trans hra) hret
  have hdst_lt_off : ∀ off ≤ 120, dst + off < 2 ^ 64 := fun off hoff => by omega
  have hdst_ne_off : ∀ u v : Nat, u ≠ v → dst + u ≠ dst + v := fun u v h => by omega
  have hmem_hi : MemOnlyIn sb sf (dst + 64) (dst + 128) := fun a ha hdisj => by
    have hne : ∀ off, 64 ≤ off → off ≤ 120 → a ≠ dst + off := fun off h1 h2 => by omega
    rw [rdW_mem_eq hmf,
        hfre7 a ha (hne 120 (by decide) (by decide)), hfre6 a ha (hne 112 (by decide) (by decide)),
        hfre5 a ha (hne 104 (by decide) (by decide)), hfre4 a ha (hne 96 (by decide) (by decide)),
        hfre3 a ha (hne 88 (by decide) (by decide)), hfre2 a ha (hne 80 (by decide) (by decide)),
        hfre1 a ha (hne 72 (by decide) (by decide)), hfre0 a ha (hne 64 (by decide) (by decide))]
  have hfr_e7_4 : ∀ off, off ≤ 88 → rdW e7 (dst + off) = rdW e3 (dst + off) := fun off hoff => by
    have hlt := hdst_lt_off off (by omega)
    rw [hfre7 _ hlt (hdst_ne_off off 120 (by omega)), hfre6 _ hlt (hdst_ne_off off 112 (by omega)),
        hfre5 _ hlt (hdst_ne_off off 104 (by omega)), hfre4 _ hlt (hdst_ne_off off 96 (by omega))]
  have hsf_hi0 : rdW sf (dst + 64) = b0 := by
    rw [rdW_mem_eq hmf, hfr_e7_4 64 (by decide), hfre3 _ (hdst_lt_off 64 (by decide)) (hdst_ne_off 64 88 (by decide)), hfre2 _ (hdst_lt_off 64 (by decide)) (hdst_ne_off 64 80 (by decide)), hfre1 _ (hdst_lt_off 64 (by decide)) (hdst_ne_off 64 72 (by decide)), hwre0, hb_d0]
  have hsf_hi1 : rdW sf (dst + 72) = b1 := by
    rw [rdW_mem_eq hmf, hfr_e7_4 72 (by decide), hfre3 _ (hdst_lt_off 72 (by decide)) (hdst_ne_off 72 88 (by decide)), hfre2 _ (hdst_lt_off 72 (by decide)) (hdst_ne_off 72 80 (by decide)), hwre1, ((hre0 .x3).trans hb_d1)]
  have hsf_hi2 : rdW sf (dst + 80) = b2 := by
    rw [rdW_mem_eq hmf, hfr_e7_4 80 (by decide), hfre3 _ (hdst_lt_off 80 (by decide)) (hdst_ne_off 80 88 (by decide)), hwre2, ((hre1 .x4).trans ((hre0 .x4).trans hb_d2))]
  have hsf_hi3 : rdW sf (dst + 88) = b3 := by
    rw [rdW_mem_eq hmf, hfr_e7_4 88 (by decide), hwre3, ((hre2 .x5).trans ((hre1 .x5).trans ((hre0 .x5).trans hb_d3)))]
  have hsf_hi4 : rdW sf (dst + 96) = b4 := by
    rw [rdW_mem_eq hmf, hfre7 _ (hdst_lt_off 96 (by decide)) (hdst_ne_off 96 120 (by decide)), hfre6 _ (hdst_lt_off 96 (by decide)) (hdst_ne_off 96 112 (by decide)), hfre5 _ (hdst_lt_off 96 (by decide)) (hdst_ne_off 96 104 (by decide)), hwre4, ((hre3 .x6).trans ((hre2 .x6).trans ((hre1 .x6).trans ((hre0 .x6).trans hb_d4))))]
  have hsf_hi5 : rdW sf (dst + 104) = b5 := by
    rw [rdW_mem_eq hmf, hfre7 _ (hdst_lt_off 104 (by decide)) (hdst_ne_off 104 120 (by decide)), hfre6 _ (hdst_lt_off 104 (by decide)) (hdst_ne_off 104 112 (by decide)), hwre5, ((hre4 .x7).trans ((hre3 .x7).trans ((hre2 .x7).trans ((hre1 .x7).trans ((hre0 .x7).trans hb_d5)))))]
  have hsf_hi6 : rdW sf (dst + 112) = b6 := by
    rw [rdW_mem_eq hmf, hfre7 _ (hdst_lt_off 112 (by decide)) (hdst_ne_off 112 120 (by decide)), hwre6, ((hre5 .x14).trans ((hre4 .x14).trans ((hre3 .x14).trans ((hre2 .x14).trans ((hre1 .x14).trans ((hre0 .x14).trans hb_d6))))))]
  have hsf_hi7 : rdW sf (dst + 120) = b7 := by
    rw [rdW_mem_eq hmf, hwre7, ((hre6 .x15).trans ((hre5 .x15).trans ((hre4 .x15).trans ((hre3 .x15).trans ((hre2 .x15).trans ((hre1 .x15).trans ((hre0 .x15).trans hb_d7)))))))]
  have r_epi := (((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo rf
  exact ⟨sf, r_epi, hpcf, fun r => (hrf r).trans (hre_all r), hmem_hi,
    hsf_hi0, hsf_hi1, hsf_hi2, hsf_hi3, hsf_hi4, hsf_hi5, hsf_hi6, hsf_hi7⟩

theorem run_bi_mul_s8 {regions : MemoryRegions} {s : State} {dst pa pb ret : Nat}
    (hdst : BufOk regions dst 16 true) (hpa : BufOk regions pa 8 false) (hpb : BufOk regions pb 8 false)
    (hpa_lt : pa + 64 < 2 ^ 64)
    (hdisj_da : dst + 128 ≤ pa ∨ pa + 64 ≤ dst)
    (hdisj_db : dst + 128 ≤ pb ∨ pb + 64 ≤ dst)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_s))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb) :
    ∃ sf : State, GuardedRunsLe regions s sf cyBiMulS10 cyBiMulS10 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 128) ∧
      getS sf dst 16 = getS s pa 8 * getS s pb 8 := by
  have hdst_lt := hdst.lt_pow64
  -- 269: JAL x0 -> lbl_bi_mul_s10 (1473)
  obtain ⟨s0, r0, hpc0, hm0, hr0⟩ := step_j_ex (regions := regions) (s := s) (idx := 269) (target := 1473)
    (by decide) hpc dec_269 (pc_jal_fwd (idx := 269) (off := 4816) (target := 1473) (by decide) (by decide))
  obtain ⟨z0, rz0, hpcz0, hmz0, hz0, hrz0⟩ := step_addi_imm (regions := regions) (s := s0) (idx := 1473) (rd := .x2) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpc0 dec_1473 (getReg_x0 s0)
  obtain ⟨z1, rz1, hpcz1, hmz1, hz1, hrz1⟩ := step_addi_imm (regions := regions) (s := z0) (idx := 1474) (rd := .x3) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz0 dec_1474 (getReg_x0 z0)
  obtain ⟨z2, rz2, hpcz2, hmz2, hz2, hrz2⟩ := step_addi_imm (regions := regions) (s := z1) (idx := 1475) (rd := .x4) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz1 dec_1475 (getReg_x0 z1)
  obtain ⟨z3, rz3, hpcz3, hmz3, hz3, hrz3⟩ := step_addi_imm (regions := regions) (s := z2) (idx := 1476) (rd := .x5) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz2 dec_1476 (getReg_x0 z2)
  obtain ⟨z4, rz4, hpcz4, hmz4, hz4, hrz4⟩ := step_addi_imm (regions := regions) (s := z3) (idx := 1477) (rd := .x6) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz3 dec_1477 (getReg_x0 z3)
  obtain ⟨z5, rz5, hpcz5, hmz5, hz5, hrz5⟩ := step_addi_imm (regions := regions) (s := z4) (idx := 1478) (rd := .x7) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz4 dec_1478 (getReg_x0 z4)
  obtain ⟨z6, rz6, hpcz6, hmz6, hz6, hrz6⟩ := step_addi_imm (regions := regions) (s := z5) (idx := 1479) (rd := .x14) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz5 dec_1479 (getReg_x0 z5)
  obtain ⟨z7, rz7, hpcz7, hmz7, hz7, hrz7⟩ := step_addi_imm (regions := regions) (s := z6) (idx := 1480) (rd := .x15) (rs1 := .x0) (val := 0) (off := 0) (by decide) (by decide) (by decide) hpcz6 dec_1480 (getReg_x0 z6)
  have hkeep_z3 : ∀ r, (r = .x1 ∨ IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12) → z3.getReg r = s.getReg r := by
    intro r hr
    have hne : r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x4 ∧ r ≠ .x5 := by
      rcases hr with rfl|hcs|rfl|rfl|rfl
      · decide
      · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · decide
      · decide
      · decide
    exact (hrz3 r hne.2.2.2).trans ((hrz2 r hne.2.2.1).trans ((hrz1 r hne.2.1).trans ((hrz0 r hne.1).trans (hr0 r))))
  have hkeep_z7 : ∀ r, (r = .x1 ∨ IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨
      r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x5) → z7.getReg r = z3.getReg r := by
    intro r hr
    have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
      rcases hr with rfl|hcs|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
    exact (hrz7 r hne.2.2.2).trans ((hrz6 r hne.2.2.1).trans ((hrz5 r hne.2.1).trans (hrz4 r hne.1)))
  obtain ⟨z8, rz8, hpcz8, hmz8, hx13_z, hrz8⟩ := step_addi_imm (regions := regions) (s := z7) (idx := 1481) (rd := .x13) (rs1 := .x11) (val := pa) (off := 64)
    (by decide) (by decide) (by decide) hpcz7 dec_1481 ((hkeep_z7 .x11 (by simp)).trans ((hkeep_z3 .x11 (by simp)).trans hx11))
  have hmz_all : z8.mem = s.mem :=
    hmz8.trans (hmz7.trans (hmz6.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans (hmz0.trans hm0))))))))
  have hkeep_z : ∀ r, (r = .x1 ∨ IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12) → z8.getReg r = s.getReg r := by
    intro r hr
    have hne13 : r ≠ .x13 := by
      rcases hr with rfl|hcs|rfl|rfl|rfl
      · decide
      · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · decide
      · decide
      · decide
    exact (hrz8 r hne13).trans ((hkeep_z7 r (by rcases hr with h|h|h|h|h <;> simp [h])).trans (hkeep_z3 r hr))
  have hzd0 : z8.getReg .x2 = 0#64 := ((hrz8 .x2 (by decide)).trans ((hkeep_z7 .x2 (by simp)).trans ((hrz3 .x2 (by decide)).trans ((hrz2 .x2 (by decide)).trans ((hrz1 .x2 (by decide)).trans hz0)))))
  have hzd1 : z8.getReg .x3 = 0#64 := ((hrz8 .x3 (by decide)).trans ((hkeep_z7 .x3 (by simp)).trans ((hrz3 .x3 (by decide)).trans ((hrz2 .x3 (by decide)).trans hz1))))
  have hzd2 : z8.getReg .x4 = 0#64 := ((hrz8 .x4 (by decide)).trans ((hkeep_z7 .x4 (by simp)).trans ((hrz3 .x4 (by decide)).trans hz2)))
  have hzd3 : z8.getReg .x5 = 0#64 := ((hrz8 .x5 (by decide)).trans ((hkeep_z7 .x5 (by simp)).trans hz3))
  have hzd4 : z8.getReg .x6 = 0#64 := ((hrz8 .x6 (by decide)).trans ((hrz7 .x6 (by decide)).trans ((hrz6 .x6 (by decide)).trans ((hrz5 .x6 (by decide)).trans hz4))))
  have hzd5 : z8.getReg .x7 = 0#64 := ((hrz8 .x7 (by decide)).trans ((hrz7 .x7 (by decide)).trans ((hrz6 .x7 (by decide)).trans hz5)))
  have hzd6 : z8.getReg .x14 = 0#64 := ((hrz8 .x14 (by decide)).trans ((hrz7 .x14 (by decide)).trans hz6))
  have hzd7 : z8.getReg .x15 = 0#64 := ((hrz8 .x15 (by decide)).trans hz7)
  obtain ⟨sm, m0, m1, m2, m3, m4, m5, m6, m7, rm, hpcm, hx10m, hx11m, hx12m, hx28m,
      hm_d0, hm_d1, hm_d2, hm_d3, hm_d4, hm_d5, hm_d6, hm_d7, hcsm, hmemm, hinvm⟩ :=
    mul8_outer_loop hdst hpa hpb hpa_lt hdisj_da hdisj_db 8 0 s z8
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 (by decide) hpcz8
      (by simpa using (hkeep_z .x10 (by simp)).trans hx10)
      (by simpa using (hkeep_z .x11 (by simp)).trans hx11)
      ((hkeep_z .x12 (by simp)).trans hx12)
      hx13_z hzd0 hzd1 hzd2 hzd3 hzd4 hzd5 hzd6 hzd7 (fun h => by omega)
      (MemOnlyIn.of_mem_eq hmz_all _ _) (by simp [getU, u8])
  obtain ⟨sa, a0, a1, a2, a3, a4, a5, a6, a7, rsa, hpca, hma,
      ha_d0, ha_d1, ha_d2, ha_d3, ha_d4, ha_d5, ha_d6, ha_d7, hcsa, hmoda⟩ :=
    mul8_bw_sub_b hpb sm m0 m1 m2 m3 m4 m5 m6 m7 (rdW s (pa + 56))
      hpcm hx12m hx28m hm_d0 hm_d1 hm_d2 hm_d3 hm_d4 hm_d5 hm_d6 hm_d7
  obtain ⟨sb, b0, b1, b2, b3, b4, b5, b6, b7, rsb, hpcb, hmb,
      hb_d0, hb_d1, hb_d2, hb_d3, hb_d4, hb_d5, hb_d6, hb_d7, hcsb, hmodb⟩ :=
    mul8_bw_sub_a hpa hpb hpa_lt sa a0 a1 a2 a3 a4 a5 a6 a7
      hpca ((hcsa .x11 (by simp)).trans hx11m) ((hcsa .x12 (by simp)).trans hx12m)
      ha_d0 ha_d1 ha_d2 ha_d3 ha_d4 ha_d5 ha_d6 ha_d7
  have hkeep_sb : ∀ r, (r = .x1 ∨ IsCalleeSaved r) → sb.getReg r = s.getReg r := fun r hr =>
    (hcsb r (by rcases hr with h|h <;> simp [h])).trans
      ((hcsa r (by rcases hr with h|h <;> simp [h])).trans ((hcsm r hr).trans (hkeep_z r (by rcases hr with h|h <;> simp [h]))))
  have hx10_sb : sb.getReg .x10 = BitVec.ofNat 64 (dst + 64) :=
    (hcsb .x10 (by simp)).trans ((hcsa .x10 (by simp)).trans hx10m)
  obtain ⟨sf, r_epi, hpcf, hrf_sb, hmem_hi, hsf_hi0, hsf_hi1, hsf_hi2, hsf_hi3,
      hsf_hi4, hsf_hi5, hsf_hi6, hsf_hi7⟩ :=
    mul8_store_ret hdst hret sb b0 b1 b2 b3 b4 b5 b6 b7 hpcb
      ((hkeep_sb .x1 (Or.inl rfl)).trans hra) hx10_sb hb_d0 hb_d1 hb_d2 hb_d3 hb_d4 hb_d5 hb_d6 hb_d7
  have hmem_sb : MemOnlyIn s sb dst (dst + 64) :=
    hmemm.trans (MemOnlyIn.of_mem_eq (hmb.trans hma) _ _)
  have hmem_all : MemOnlyIn s sf dst (dst + 128) := fun a ha hdisj => by
    rw [hmem_hi a ha (by omega)]; exact hmem_sb a ha (by omega)
  have hgetU_lo : getU sf dst 8 = getU sm dst 8 := by
    refine getU_congr fun u hu => ?_
    rw [hmem_hi (dst + 8 * u) (by omega) (by omega)]
    exact rdW_mem_eq (hmb.trans hma) _
  have hgetU_16 : getU sf dst 16 = getU sm dst 8 + u8 b0 b1 b2 b3 b4 b5 b6 b7 * 2 ^ 512 := by
    rw [getU_16_split, hgetU_lo, hsf_hi0, hsf_hi1, hsf_hi2, hsf_hi3, hsf_hi4, hsf_hi5, hsf_hi6, hsf_hi7]
  -- Combine Baugh-Wooley mod 2^1024
  have hpb_sm : getU sm pb 8 = getU s pb 8 := hmemm.getU_eq hpb.lt_pow64 (by omega)
  have hpa_sa : getU sa pa 8 = getU s pa 8 :=
    (getU_mem_eq hma _ _).trans (hmemm.getU_eq hpa.lt_pow64 (by omega))
  have hpb56_sa : rdW sa (pb + 56) = rdW s (pb + 56) :=
    (rdW_mem_eq hma _).trans (hmemm.rdW_eq (by have := hpb.lt_pow64; omega) (by omega))
  rw [hpb_sm] at hmoda
  rw [hpa_sa, hpb56_sa] at hmodb
  obtain ⟨qa, hqa⟩ := Int.dvd_of_emod_eq_zero hmoda
  obtain ⟨qb, hqb⟩ := Int.dvd_of_emod_eq_zero hmodb
  have hbw := baugh_wooley_8_mod1024 s pa pb
  obtain ⟨qc, hqc⟩ := Int.dvd_of_emod_eq_zero hbw
  have hmod1024 : ((getU sf dst 16 : Int) - getS s pa 8 * getS s pb 8) % (2 ^ 1024 : Int) = 0 := by
    have h16I : (getU sf dst 16 : Int) = (getU sm dst 8 : Int) + (u8 b0 b1 b2 b3 b4 b5 b6 b7 : Int) * (2 ^ 512 : Int) := by
      exact_mod_cast hgetU_16
    have hmI : (getU sm dst 8 : Int) + (u8 m0 m1 m2 m3 m4 m5 m6 m7 : Int) * (2 ^ 512 : Int) =
        ((getU s pa 8 * getU s pb 8 : Nat) : Int) := by exact_mod_cast hinvm
    have heq : (getU sf dst 16 : Int) - getS s pa 8 * getS s pb 8 = (2 ^ 1024 : Int) * (qa + qb + qc) := by
      have h1024 : (2 ^ 1024 : Int) = (2 ^ 512 : Int) * (2 ^ 512 : Int) := by rw [← pow_add]
      rw [h1024] at hqc ⊢
      linear_combination h16I + hmI + (2 ^ 512 : Int) * (hqa + hqb) + hqc
    rw [heq]; exact Int.mul_emod_right _ _
  have hprod_bounds : -(2 ^ (64 * 16 - 1) : Int) ≤ getS s pa 8 * getS s pb 8 ∧
      getS s pa 8 * getS s pb 8 < 2 ^ (64 * 16 - 1) := by
    have hgetS_bounds : ∀ ptr : Nat, -(2 ^ (64 * 8 - 1) : Int) ≤ getS s ptr 8 ∧ getS s ptr 8 < 2 ^ (64 * 8 - 1) := by
      intro ptr
      unfold getS; dsimp only; have hlt := getU_lt s ptr 8
      have hpos : (0 : Int) < (2 : Int) ^ 511 := by positivity
      have hp : (2 : Int) ^ 512 = 2 * (2 : Int) ^ 511 := by
        rw [show (512 : Nat) = 511 + 1 by rfl, pow_succ]; ring
      split_ifs with h
      · exact ⟨by have : (0 : Int) ≤ (getU s ptr 8 : Int) := Int.natCast_nonneg _; omega, by exact_mod_cast h⟩
      · have h1 : (2 : Int) ^ 511 ≤ (getU s ptr 8 : Int) := by exact_mod_cast (show 2 ^ 511 ≤ getU s ptr 8 by omega)
        have h2 : (getU s ptr 8 : Int) < (2 : Int) ^ 512 := by exact_mod_cast hlt
        change -(2 : Int) ^ 511 ≤ (getU s ptr 8 : Int) - ((2 ^ 512 : Nat) : Int) ∧
          (getU s ptr 8 : Int) - ((2 ^ 512 : Nat) : Int) < (2 : Int) ^ 511
        rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [hp] at h2 ⊢
        omega
    have haB := hgetS_bounds pa
    have hbB := hgetS_bounds pb
    have hpow : (2 ^ (64 * 8 - 1) : Int) * (2 ^ (64 * 8 - 1) : Int) < (2 ^ (64 * 16 - 1) : Int) := by
      rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
    have habs : |getS s pa 8 * getS s pb 8| ≤ (2 ^ (64 * 8 - 1) : Int) * (2 ^ (64 * 8 - 1) : Int) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨haB.1, haB.2.le⟩) (abs_le.mpr ⟨hbB.1, hbB.2.le⟩) (abs_nonneg _) (by positivity)
    have hlt := lt_of_le_of_lt habs hpow
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
  have hS_eq : getS sf dst 16 = getS s pa 8 * getS s pb 8 :=
    getS_eq_val_of_getU (by decide) hprod_bounds.1 hprod_bounds.2 hmod1024
  have r_pre := ((((((((r0.thenDo rz0).thenDo rz1).thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5).thenDo rz6).thenDo rz7).thenDo rz8
  have hrun : GuardedRunsLe regions s sf cyBiMulS10 cyBiMulS10 :=
    ((((GuardedRunsLe.of_exact (r_pre.thenDo rm)).thenDo rsa).thenDo rsb).thenDo (GuardedRunsLe.of_exact r_epi)).mono
      (by unfold cyBiMulS10; omega) (by unfold cyBiMulS10; omega)
  exact ⟨sf, hrun, hpcf, fun r hr => (hrf_sb r).trans (hkeep_sb r (Or.inr hr)), hmem_all, hS_eq⟩

/-- Drop-in compatibility wrapper for all `L = 8` (`FP_L_W`) callers of `run_bi_mul_s` (`cyBiMulS10 = 835` cycles). -/
theorem run_bi_mul_s {regions : MemoryRegions} {s : State} {dst pa pb L sb tb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (_hsa : BufOk regions (tb + 9 * (8 * L)) L true)
    (_hsb : BufOk regions (tb + 10 * (8 * L)) L true)
    (_hhdr : HdrOk regions sb)
    (_hLpos : 0 < L) (_hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (_hsa_dst : dst + 16 * L ≤ tb + 9 * (8 * L) ∨ tb + 11 * (8 * L) ≤ dst)
    (_hsa_a : tb + 9 * (8 * L) + 8 * L ≤ pa ∨ pa + 8 * L ≤ tb + 9 * (8 * L))
    (_hsb_b : tb + 10 * (8 * L) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 10 * (8 * L))
    (_hsa_b : tb + 9 * (8 * L) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 9 * (8 * L))
    (_hsa_hdr : tb + 9 * (8 * L) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 9 * (8 * L))
    (_hsb_hdr : tb + 10 * (8 * L) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 10 * (8 * L))
    (_hdst_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (_hpa_hdr : pa + 8 * L ≤ sb ∨ sb + 256 ≤ pa)
    (_hpb_hdr : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_s))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (_hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (_hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (_hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (_hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hdisj_da : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_db : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hpa_lt : pa + 8 * L < 2 ^ 64)
    (hL8 : L = 8 := by decide) :
    ∃ s' : State, GuardedRunsLe regions s s' cyBiMulS10 cyBiMulS10 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) ∧
      getS s' dst (2 * L) = getS s pa L * getS s pb L := by
  subst hL8
  obtain ⟨sf, rf, hpcf, hcsf, hmemf, hSf⟩ :=
    run_bi_mul_s8 hdst hpa hpb hpa_lt hdisj_da hdisj_db hret hpc hra hx10 hx11 hx12
  exact ⟨sf, rf, hpcf, hcsf,
    MemExcept.of_memOnlyIn hmemf fun a h1 h2 => Or.inl ⟨h1, h2⟩, hSf⟩

end HermiteSVP.Gen
