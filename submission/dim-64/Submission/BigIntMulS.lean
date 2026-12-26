import Submission.BigIntMul

/-!
# Verified Register-Held Baugh–Wooley `5×5` Signed Multiplication (`bi_mul_s`)

`bi_mul_s` (`PC 269..323 → 224..268 → 324..329`): computes `getS s' dst 10 = getS s pa 5 * getS s pb 5`
in `≤ 329` cycles using ONLY caller-saved registers (`x2..x7, x10..x17, x28..x31`), zero header/temp
memory writes, and exact Baugh–Wooley two's-complement correction modulo `2^640` (valid for ALL
5-limb signed inputs, including `-2^319 * -2^319 = 2^638 < 2^639`).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem taddr_mul_eq {tb slot L : Nat} (htb : tb + slot * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 tb + BitVec.ofNat 64 slot * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (tb + slot * (8 * L)) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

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

/-- Header slots compatibility predicate (unused by register-held `bi_mul_s5`, kept for frame uniformity). -/
def MulsHdr (sb a : Nat) : Prop :=
  a = sb + 24 ∨ a = sb + 32 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208

/-- Worst-case cycle upper bound for register-held Baugh–Wooley `5×5` `bi_mul_s`. -/
def cyBiMulS5 : Nat := 329

-- =====================================================================
-- 1. Pure arithmetic lemmas for 5×5 schoolbook + Baugh–Wooley
-- =====================================================================

private def u5 (w0 w1 w2 w3 w4 : BitVec 64) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 + w4.toNat * 2 ^ 256

private theorem getU_5_eq (s : State) (ptr : Nat) :
    getU s ptr 5 = u5 (rdW s ptr) (rdW s (ptr + 8)) (rdW s (ptr + 16))
                      (rdW s (ptr + 24)) (rdW s (ptr + 32)) := by
  simp only [getU, u5, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring_nf

private theorem getU_10_split (s : State) (ptr : Nat) :
    getU s ptr 10 =
      getU s ptr 5 +
      u5 (rdW s (ptr + 40)) (rdW s (ptr + 48)) (rdW s (ptr + 56))
         (rdW s (ptr + 64)) (rdW s (ptr + 72)) * 2 ^ 320 := by
  simp only [getU, u5, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : (2 : Nat) ^ 384 = 2 ^ 64 * 2 ^ 320 := by rw [← pow_add]
  have h2 : (2 : Nat) ^ 448 = 2 ^ 128 * 2 ^ 320 := by rw [← pow_add]
  have h3 : (2 : Nat) ^ 512 = 2 ^ 192 * 2 ^ 320 := by rw [← pow_add]
  have h4 : (2 : Nat) ^ 576 = 2 ^ 256 * 2 ^ 320 := by rw [← pow_add]
  simp only [show 8 * 0 = 0 by decide, show 8 * 1 = 8 by decide, show 8 * 2 = 16 by decide,
    show 8 * 3 = 24 by decide, show 8 * 4 = 32 by decide, show 8 * 5 = 40 by decide,
    show 8 * 6 = 48 by decide, show 8 * 7 = 56 by decide, show 8 * 8 = 64 by decide,
    show 8 * 9 = 72 by decide, show 64 * 0 = 0 by decide, show 64 * 1 = 64 by decide,
    show 64 * 2 = 128 by decide, show 64 * 3 = 192 by decide, show 64 * 4 = 256 by decide,
    show 64 * 5 = 320 by decide, show 64 * 6 = 384 by decide, show 64 * 7 = 448 by decide,
    show 64 * 8 = 512 by decide, show 64 * 9 = 576 by decide, add_zero, h1, h2, h3, h4]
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

private theorem sub5_mod320 (d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 : BitVec 64)
    (r0 r1 r2 r3 r4 b0 b1 b2 b3 : BitVec 64)
    (h0 : b0.toNat ≤ 1 ∧ (r0.toNat : Int) + (x0.toNat : Int) = (d0.toNat : Int) + (b0.toNat : Int) * (2 ^ 64 : Int))
    (h1 : b1.toNat ≤ 1 ∧ (r1.toNat : Int) + (x1.toNat : Int) + (b0.toNat : Int) = (d1.toNat : Int) + (b1.toNat : Int) * (2 ^ 64 : Int))
    (h2 : b2.toNat ≤ 1 ∧ (r2.toNat : Int) + (x2.toNat : Int) + (b1.toNat : Int) = (d2.toNat : Int) + (b2.toNat : Int) * (2 ^ 64 : Int))
    (h3 : b3.toNat ≤ 1 ∧ (r3.toNat : Int) + (x3.toNat : Int) + (b2.toNat : Int) = (d3.toNat : Int) + (b3.toNat : Int) * (2 ^ 64 : Int))
    (h4 : ((r4.toNat : Int) - ((d4.toNat : Int) - (x4.toNat : Int) - (b3.toNat : Int))) % (2 ^ 64 : Int) = 0) :
    ((u5 r0 r1 r2 r3 r4 : Int) - ((u5 d0 d1 d2 d3 d4 : Int) - (u5 x0 x1 x2 x3 x4 : Int))) % (2 ^ 320 : Int) = 0 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h4
  have hr4 : (r4.toNat : Int) = (d4.toNat : Int) - (x4.toNat : Int) - (b3.toNat : Int) + (2 ^ 64 : Int) * q := by linarith
  have h320 : (2 ^ 64 : Int) * (2 ^ 256 : Int) = (2 ^ 320 : Int) := by rw [← pow_add]
  have heq : (u5 r0 r1 r2 r3 r4 : Int) - ((u5 d0 d1 d2 d3 d4 : Int) - (u5 x0 x1 x2 x3 x4 : Int)) =
      (2 ^ 320 : Int) * q := by
    simp only [u5]; push_cast
    rw [hr4]
    linear_combination h0.2 + (2 ^ 64 : Int) * h1.2 + (2 ^ 128 : Int) * h2.2 + (2 ^ 192 : Int) * h3.2 + q * h320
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

private theorem baugh_wooley_5_mod640 (s : State) (pa pb : Nat) :
    let uA := getU s pa 5
    let uB := getU s pb 5
    let corrA : Int := if (rdW s (pa + 32)).toNat < 2 ^ 63 then 0 else (uB : Int)
    let corrB : Int := if (rdW s (pb + 32)).toNat < 2 ^ 63 then 0 else (uA : Int)
    (((uA * uB : Nat) : Int) - (corrA + corrB) * (2 ^ 320 : Int) - getS s pa 5 * getS s pb 5) % (2 ^ 640 : Int) = 0 := by
  intro uA uB corrA corrB
  have hA_iff : (rdW s (pa + 32)).toNat < 2 ^ 63 ↔ 0 ≤ getS s pa 5 := by
    simpa using getS_msb_is_neg (s := s) (ptr := pa) (L := 5) (by decide)
  have hB_iff : (rdW s (pb + 32)).toNat < 2 ^ 63 ↔ 0 ≤ getS s pb 5 := by
    simpa using getS_msb_is_neg (s := s) (ptr := pb) (L := 5) (by decide)
  have hA_eq : getS s pa 5 = if (rdW s (pa + 32)).toNat < 2 ^ 63 then (uA : Int) else (uA : Int) - (2 ^ 320 : Int) := by
    unfold getS; dsimp only
    have hltA := getU_lt s pa 5
    by_cases hs : (rdW s (pa + 32)).toNat < 2 ^ 63
    · have hnn := hA_iff.mp hs
      unfold getS at hnn; dsimp only at hnn
      split_ifs at hnn with h
      · simp only [hs, h, ite_true, uA]
      · omega
    · have hneg : ¬(0 ≤ getS s pa 5) := fun h => hs (hA_iff.mpr h)
      unfold getS at hneg; dsimp only at hneg
      split_ifs at hneg with h
      · omega
      · simp only [hs, h, ite_false, uA]; push_cast; rfl
  have hB_eq : getS s pb 5 = if (rdW s (pb + 32)).toNat < 2 ^ 63 then (uB : Int) else (uB : Int) - (2 ^ 320 : Int) := by
    unfold getS; dsimp only
    have hltB := getU_lt s pb 5
    by_cases hs : (rdW s (pb + 32)).toNat < 2 ^ 63
    · have hnn := hB_iff.mp hs
      unfold getS at hnn; dsimp only at hnn
      split_ifs at hnn with h
      · simp only [hs, h, ite_true, uB]
      · omega
    · have hneg : ¬(0 ≤ getS s pb 5) := fun h => hs (hB_iff.mpr h)
      unfold getS at hneg; dsimp only at hneg
      split_ifs at hneg with h
      · omega
      · simp only [hs, h, ite_false, uB]; push_cast; rfl
  rw [hA_eq, hB_eq]
  dsimp only [corrA, corrB]
  by_cases ha : (rdW s (pa + 32)).toNat < 2 ^ 63 <;> by_cases hb : (rdW s (pb + 32)).toNat < 2 ^ 63
  · simp only [ha, hb, ite_true]; push_cast; ring_nf; simp
  · simp only [ha, hb, ite_true, ite_false]; push_cast; ring_nf; simp
  · simp only [ha, hb, ite_true, ite_false]; push_cast; ring_nf; simp
  · simp only [ha, hb, ite_false]; push_cast
    have heq : (uA : Int) * (uB : Int) - ((uB : Int) + (uA : Int)) * 2 ^ 320 -
        ((uA : Int) - 2 ^ 320) * ((uB : Int) - 2 ^ 320) = (2 ^ 640 : Int) * (-1) := by ring
    rw [heq]; exact Int.mul_emod_right _ _

-- =====================================================================
-- 2. Reusable 8-instruction multiply-accumulate lane (j = 1, 2, 3, 4)
-- =====================================================================

private theorem step_mul5_lane {regions : MemoryRegions} {s : State} {idx : Nat}
    {r_b r_in r_out r_cy_out : Reg} {ai b d c : BitVec 64}
    (hidx : idx + 20 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 r_b)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MULHU .x30 .x28 r_b)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD r_out r_in .x29)))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SLTU r_in r_out .x29)))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 r_in)))
    (hdec5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.ADD r_out r_out .x31)))
    (hdec6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.SLTU r_in r_out .x31)))
    (hdec7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.ADD r_cy_out .x30 r_in)))
    (hr_out0 : r_out ≠ .x0) (hr_in0 : r_in ≠ .x0) (hr_cy0 : r_cy_out ≠ .x0)
    (hdisj1 : r_b ≠ .x29 ∧ r_in ≠ .x29 ∧ r_in ≠ .x30 ∧ r_out ≠ .x29 ∧ r_out ≠ .x30 ∧ r_out ≠ .x31 ∧ r_out ≠ r_in ∧ r_in ≠ .x31 ∧ r_out ≠ r_cy_out)
    (hx28 : s.getReg .x28 = ai) (hrb : s.getReg r_b = b) (hrin : s.getReg r_in = d) (hx31 : s.getReg .x31 = c) :
    ∃ (s' : State) (r cy : BitVec 64),
      GuardedRuns regions image s s' 8 10 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 8)) ∧
      s'.mem = s.mem ∧
      s'.getReg r_out = r ∧
      s'.getReg r_cy_out = cy ∧
      (∀ reg, reg ≠ .x29 → reg ≠ .x30 → reg ≠ r_in → reg ≠ r_out → reg ≠ r_cy_out → s'.getReg reg = s.getReg reg) ∧
      r.toNat + cy.toNat * 2 ^ 64 = d.toNat + ai.toNat * b.toNat + c.toNat := by
  let p : BitVec 64 := ai * b
  let hi : BitVec 64 := rv64_mulhu ai b
  let w1 : BitVec 64 := d + p
  let c1 : BitVec 64 := if w1.toNat < p.toNat then 1#64 else 0#64
  let hi1 : BitVec 64 := hi + c1
  let r : BitVec 64 := w1 + c
  let c2 : BitVec 64 := if r.toNat < c.toNat then 1#64 else 0#64
  let cy : BitVec 64 := hi1 + c2
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := .x29) (val := p) (by omega) hpc hdec0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx28, hrb]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := idx + 1)
    (rd := .x30) (val := hi) (by omega) hpc1 hdec1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 .x28 (by decide)).trans hx28, (hr1 r_b hdisj1.1).trans hrb]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hro_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := idx + 2)
    (rd := r_out) (val := w1) (by omega) hpc2 hdec2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr2 r_in hdisj1.2.2.1).trans ((hr1 r_in hdisj1.2.1).trans hrin),
        (hr2 .x29 (by decide)).trans hx29_1]) hr_out0
  obtain ⟨s4, r4, hpc4, hm4, hri_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := idx + 3)
    (rd := r_in) (val := c1) (by omega) hpc3 hdec3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hro_3, (hr3 .x29 (Ne.symm hdisj1.2.2.2.1)).trans ((hr2 .x29 (by decide)).trans hx29_1)]
        dsimp only [c1]; by_cases h : w1.toNat < p.toNat <;> simp [BitVec.ult, h]) hr_in0
  obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := idx + 4)
    (rd := .x30) (val := hi1) (by omega) hpc4 hdec4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr4 .x30 (Ne.symm hdisj1.2.2.1)).trans ((hr3 .x30 (Ne.symm hdisj1.2.2.2.2.1)).trans hx30_2), hri_4]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hro_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := idx + 5)
    (rd := r_out) (val := r) (by omega) hpc5 hdec5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr5 r_out hdisj1.2.2.2.2.1).trans ((hr4 r_out hdisj1.2.2.2.2.2.2.1).trans hro_3),
            (hr5 .x31 (by decide)).trans ((hr4 .x31 (Ne.symm hdisj1.2.2.2.2.2.2.2.1)).trans ((hr3 .x31 (Ne.symm hdisj1.2.2.2.2.2.1)).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31))))]) hr_out0
  obtain ⟨s7, r7, hpc7, hm7, hri_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := idx + 6)
    (rd := r_in) (val := c2) (by omega) hpc6 hdec6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [hro_6, (hr6 .x31 (Ne.symm hdisj1.2.2.2.2.2.1)).trans ((hr5 .x31 (by decide)).trans ((hr4 .x31 (Ne.symm hdisj1.2.2.2.2.2.2.2.1)).trans ((hr3 .x31 (Ne.symm hdisj1.2.2.2.2.2.1)).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31)))))]
        dsimp only [c2]; by_cases h : r.toNat < c.toNat <;> simp [BitVec.ult, h]) hr_in0
  obtain ⟨s8, r8, hpc8, hm8, hcy_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := idx + 7)
    (rd := r_cy_out) (val := cy) (by omega) hpc7 hdec7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr7 .x30 (Ne.symm hdisj1.2.2.1)).trans ((hr6 .x30 (Ne.symm hdisj1.2.2.2.2.1)).trans hx30_5), hri_7]) hr_cy0
  have hro_8 : s8.getReg r_out = r :=
    (hr8 r_out hdisj1.2.2.2.2.2.2.2.2).trans ((hr7 r_out hdisj1.2.2.2.2.2.2.1).trans hro_6)
  have hrun := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  simp only [instructionCycles] at hrun
  exact ⟨s8, r, cy, hrun, hpc8, hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))),
    hro_8, hcy_8,
    fun reg h29 h30 hri hro hcy =>
      (hr8 reg hcy).trans ((hr7 reg hri).trans ((hr6 reg hro).trans ((hr5 reg h30).trans
        ((hr4 reg hri).trans ((hr3 reg hro).trans ((hr2 reg h30).trans (hr1 reg h29))))))),
    mul_acc_eq d ai b c⟩

-- =====================================================================
-- 3. Outer schoolbook loop (280..322 -> 323)
-- =====================================================================

private theorem mul5_outer_loop {regions : MemoryRegions} {dst pa pb : Nat}
    {b0 b1 b2 b3 b4 : BitVec 64}
    (hdst : BufOk regions dst 10 true) (hpa : BufOk regions pa 5 false)
    (hpa_lt : pa + 40 < 2 ^ 64)
    (hdisj_da : dst + 80 ≤ pa ∨ pa + 40 ≤ dst) :
    ∀ (rem i : Nat) (d0 d1 d2 d3 d4 lastA : BitVec 64) (s0 s : State),
      i + rem = 5 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 280) →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * i) →
      s.getReg .x11 = BitVec.ofNat 64 (pa + 8 * i) →
      s.getReg .x13 = BitVec.ofNat 64 (pa + 40) →
      s.getReg .x2 = b0 → s.getReg .x3 = b1 → s.getReg .x4 = b2 → s.getReg .x14 = b3 → s.getReg .x15 = b4 →
      s.getReg .x5 = d0 → s.getReg .x6 = d1 → s.getReg .x7 = d2 → s.getReg .x16 = d3 → s.getReg .x17 = d4 →
      s.getReg .x28 = lastA →
      (i = 0 ∨ lastA = rdW s0 (pa + 8 * (i - 1))) →
      (∀ t < 5, rdW s (pa + 8 * t) = rdW s0 (pa + 8 * t)) →
      u5 b0 b1 b2 b3 b4 = getU s0 pb 5 →
      getU s dst i + u5 d0 d1 d2 d3 d4 * 2 ^ (64 * i) = getU s0 pa i * getU s0 pb 5 →
      ∃ (sf : State) (f0 f1 f2 f3 f4 : BitVec 64),
        GuardedRuns regions image s sf (1 + 43 * rem) (1 + 53 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 323) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x10 = BitVec.ofNat 64 (dst + 40) ∧
        sf.getReg .x11 = BitVec.ofNat 64 (pa + 40) ∧
        sf.getReg .x2 = b0 ∧ sf.getReg .x3 = b1 ∧ sf.getReg .x4 = b2 ∧ sf.getReg .x14 = b3 ∧ sf.getReg .x15 = b4 ∧
        sf.getReg .x5 = f0 ∧ sf.getReg .x6 = f1 ∧ sf.getReg .x7 = f2 ∧ sf.getReg .x16 = f3 ∧ sf.getReg .x17 = f4 ∧
        sf.getReg .x28 = rdW s0 (pa + 32) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 40) ∧
        getU sf dst 5 + u5 f0 f1 f2 f3 f4 * 2 ^ 320 = getU s0 pa 5 * getU s0 pb 5 := by
  have hdst_lt := hdst.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro i d0 d1 d2 d3 d4 lastA s0 s hsum hpc hx10 hx11 hx13 hb0 hb1 hb2 hb3 hb4 hd0 hd1 hd2 hd3 hd4 h28 hlast _ _ hinv
    have hi : i = 5 := by omega
    subst hi
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 280) (target := 323)
      (by omega) hpc dec_280 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx11, hx13, hpc]
        have hult : (BitVec.ofNat 64 (pa + 40)).ult (BitVec.ofNat 64 (pa + 40)) = false := by
          rw [BitVec.ult]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [show pa + 8 * 5 = pa + 40 by omega, hult]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (172 : BitVec 13) = BitVec.ofNat 13 172 from rfl]
        exact congrArg s.setPC (pc_branch_fwd (idx := 280) (target := 323) (off := 172) (by decide) (by omega)))
    have hlast4 : lastA = rdW s0 (pa + 32) := by
      rcases hlast with h0 | hval
      · omega
      · exact hval
    exact ⟨s1, d0, d1, d2, d3, d4, r1, hpc1, fun r _ => hr1 r,
      (hr1 .x10).trans (by simpa using hx10), (hr1 .x11).trans (by simpa using hx11),
      (hr1 .x2).trans hb0, (hr1 .x3).trans hb1, (hr1 .x4).trans hb2, (hr1 .x14).trans hb3, (hr1 .x15).trans hb4,
      (hr1 .x5).trans hd0, (hr1 .x6).trans hd1, (hr1 .x7).trans hd2, (hr1 .x16).trans hd3, (hr1 .x17).trans hd4,
      (hr1 .x28).trans (h28.trans hlast4), MemOnlyIn.of_mem_eq hm1 _ _,
      by rw [show getU s1 dst 5 = getU s dst 5 from getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv⟩
  | succ rem ih =>
    intro i d0 d1 d2 d3 d4 lastA s0 s hsum hpc hx10 hx11 hx13 hb0 hb1 hb2 hb3 hb4 hd0 hd1 hd2 hd3 hd4 _ _ hpa_eq hb_eq hinv
    have hi : i < 5 := by omega
    have hwa := hpa.word hi
    have hwd := hdst.word (show i < 10 by omega)
    let ai : BitVec 64 := rdW s0 (pa + 8 * i)
    -- 280: BGEU x11, x13, 172 (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 280) (target := 281)
      (by omega) hpc dec_280 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx11, hx13, hpc]
        have hult : (BitVec.ofNat 64 (pa + 8 * i)).ult (BitVec.ofNat 64 (pa + 40)) = true := by
          rw [BitVec.ult, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact decide_eq_true (by omega)
        rw [hult]; simp)
    -- 281: LD x28, 0(x11)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 281)
      (addr := pa + 8 * i) (by omega) hpc1 dec_281 (by rw [(hr1 .x11).trans hx11, sext12_zero, BitVec.add_zero])
      hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx28_ai : s2.getReg .x28 = ai := by
      rw [hx28_2, show rdW s1 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm1]]
      exact hpa_eq i hi
    -- 282..287: j = 0
    let p0 : BitVec 64 := ai * b0
    let hi0 : BitVec 64 := rv64_mulhu ai b0
    let r0 : BitVec 64 := d0 + p0
    let c0 : BitVec 64 := if r0.toNat < p0.toNat then 1#64 else 0#64
    let cy0 : BitVec 64 := hi0 + c0
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 282)
      (rd := .x29) (val := p0) (by omega) hpc2 dec_282 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_ai, (hr2 .x2 (by decide)).trans ((hr1 .x2).trans hb0)]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 283)
      (rd := .x31) (val := hi0) (by omega) hpc3 dec_283 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x28 (by decide)).trans hx28_ai, (hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2).trans hb0))]) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 284)
      (rd := .x5) (val := r0) (by omega) hpc4 dec_284 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hd0))),
          (hr4 .x29 (by decide)).trans hx29_3]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 285)
      (rd := .x30) (val := c0) (by omega) hpc5 dec_285 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_5, (hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3)]
          dsimp only [c0]; by_cases h : r0.toNat < p0.toNat <;> simp [BitVec.ult, h]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 286)
      (rd := .x31) (val := cy0) (by omega) hpc6 dec_286 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr6 .x31 (by decide)).trans ((hr5 .x31 (by decide)).trans hx31_4), hx30_6]) (by decide)
    have hkeep7 : ∀ reg, reg ≠ .x5 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s7.getReg reg = s.getReg reg :=
      fun reg h5 h28 h29 h30 h31 =>
        (hr7 reg h31).trans ((hr6 reg h30).trans ((hr5 reg h5).trans ((hr4 reg h31).trans
          ((hr3 reg h29).trans ((hr2 reg h28).trans (hr1 reg))))))
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 287)
      (addr := dst + 8 * i) (by omega) hpc7 dec_287
      (by rw [(hkeep7 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10, sext12_zero, BitVec.add_zero])
      hwd.1 hwd.2.1 hwd.2.2
    have hwr8_val : rdW s8 (dst + 8 * i) = r0 :=
      hwr8.trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5))
    have hmem_s8 : MemOnlyIn s s8 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [hfr8 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hx28_8 : s8.getReg .x28 = ai :=
      (hr8 .x28).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans
        ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans hx28_ai)))))
    have hkeep8 : ∀ reg, reg ≠ .x5 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s8.getReg reg = s.getReg reg :=
      fun reg h5 h28 h29 h30 h31 => (hr8 reg).trans (hkeep7 reg h5 h28 h29 h30 h31)
    -- 288..295 (j = 1), 296..303 (j = 2), 304..311 (j = 3), 312..319 (j = 4)
    obtain ⟨l1, d0', cy1, rl1, hpcl1, hml1, hd0'_1, hcy1_1, hkl1, hmath1⟩ :=
      step_mul5_lane (regions := regions) (s := s8) (idx := 288) (r_b := .x3) (r_in := .x6) (r_out := .x5) (r_cy_out := .x31)
        (by omega) hpc8 dec_288 dec_289 dec_290 dec_291 dec_292 dec_293 dec_294 dec_295
        (by decide) (by decide) (by decide) (by decide)
        hx28_8 ((hkeep8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb1)
        ((hkeep8 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd1)
        ((hr8 .x31).trans hx31_7)
    obtain ⟨l2, d1', cy2, rl2, hpcl2, hml2, hd1'_2, hcy2_2, hkl2, hmath2⟩ :=
      step_mul5_lane (regions := regions) (s := l1) (idx := 296) (r_b := .x4) (r_in := .x7) (r_out := .x6) (r_cy_out := .x31)
        (by omega) hpcl1 dec_296 dec_297 dec_298 dec_299 dec_300 dec_301 dec_302 dec_303
        (by decide) (by decide) (by decide) (by decide)
        ((hkl1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_8)
        ((hkl1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb2))
        ((hkl1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep8 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd2))
        hcy1_1
    obtain ⟨l3, d2', cy3, rl3, hpcl3, hml3, hd2'_3, hcy3_3, hkl3, hmath3⟩ :=
      step_mul5_lane (regions := regions) (s := l2) (idx := 304) (r_b := .x14) (r_in := .x16) (r_out := .x7) (r_cy_out := .x31)
        (by omega) hpcl2 dec_304 dec_305 dec_306 dec_307 dec_308 dec_309 dec_310 dec_311
        (by decide) (by decide) (by decide) (by decide)
        ((hkl2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_8))
        ((hkl2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep8 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb3)))
        ((hkl2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep8 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd3)))
        hcy2_2
    obtain ⟨l4, d3', d4', rl4, hpcl4, hml4, hd3'_4, hd4'_4, hkl4, hmath4⟩ :=
      step_mul5_lane (regions := regions) (s := l3) (idx := 312) (r_b := .x15) (r_in := .x17) (r_out := .x16) (r_cy_out := .x17)
        (by omega) hpcl3 dec_312 dec_313 dec_314 dec_315 dec_316 dec_317 dec_318 dec_319
        (by decide) (by decide) (by decide) (by decide)
        ((hkl3 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_8)))
        ((hkl3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep8 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb4))))
        ((hkl3 .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep8 .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd4))))
        hcy3_3
    have hkl_all : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → l4.getReg reg = s.getReg reg :=
      fun reg h5 h6 h7 h16 h17 h28 h29 h30 h31 =>
        (hkl4 reg h29 h30 h17 h16 h17).trans ((hkl3 reg h29 h30 h16 h7 h31).trans
          ((hkl2 reg h29 h30 h7 h6 h31).trans ((hkl1 reg h29 h30 h6 h5 h31).trans
            (hkeep8 reg h5 h28 h29 h30 h31))))
    -- 320..322: ADDI x10, x10, 8; ADDI x11, x11, 8; J 280
    obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := l4) (idx := 320)
      (rd := .x10) (val := BitVec.ofNat 64 (dst + 8 * (i + 1))) (by omega) hpcl4 dec_320 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hkl_all .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10,
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide),
              show dst + 8 * i + 8 = dst + 8 * (i + 1) by omega]) (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 321)
      (rd := .x11) (val := BitVec.ofNat 64 (pa + 8 * (i + 1))) (by omega) hpct1 dec_321 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hrt1 .x11 (by decide)).trans ((hkl_all .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11),
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide),
              show pa + 8 * i + 8 = pa + 8 * (i + 1) by omega]) (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ := step_j_ex (regions := regions) (s := t2) (idx := 322) (target := 280)
      (by omega) hpct2 dec_322 (pc_jal_bwd (idx := 322) (off := 2096984) (target := 280) (by decide) (by decide) (by omega) (by omega))
    have hmt3_8 : t3.mem = s8.mem := hmt3.trans (hmt2.trans (hmt1.trans (hml4.trans (hml3.trans (hml2.trans hml1)))))
    have hmem_step : MemOnlyIn s t3 (dst + 8 * i) (dst + 8 * (i + 1)) :=
      hmem_s8.trans (MemOnlyIn.of_mem_eq hmt3_8 _ _)
    have hmath0 := mul_acc0_eq d0 ai b0
    have hinv' : getU t3 dst (i + 1) + u5 d0' d1' d2' d3' d4' * 2 ^ (64 * (i + 1)) =
        getU s0 pa (i + 1) * getU s0 pb 5 := by
      rw [getU_succ, hmem_step.getU_eq (by omega) (by omega),
          show rdW t3 (dst + 8 * i) = r0 by rw [show rdW t3 (dst + 8 * i) = rdW s8 (dst + 8 * i) by simp [rdW, MachineState.getMem, hmt3_8]]; exact hwr8_val,
          mul_outer_eq s0 pa pb i 5, ← hb_eq]
      have hp1 : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
        rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
      have hrow : r0.toNat + u5 d0' d1' d2' d3' d4' * 2 ^ 64 =
          u5 d0 d1 d2 d3 d4 + ai.toNat * u5 b0 b1 b2 b3 b4 := by
        dsimp only [u5]
        have h0 : r0.toNat + cy0.toNat * 2 ^ 64 = d0.toNat + ai.toNat * b0.toNat := hmath0
        zify at h0 hmath1 hmath2 hmath3 hmath4 ⊢
        linear_combination h0 + (2 ^ 64 : Int) * hmath1 + (2 ^ 128 : Int) * hmath2 +
          (2 ^ 192 : Int) * hmath3 + (2 ^ 256 : Int) * hmath4
      rw [hp1]
      dsimp only [ai] at hrow
      have hsc : r0.toNat * 2 ^ (64 * i) + u5 d0' d1' d2' d3' d4' * (2 ^ 64 * 2 ^ (64 * i)) =
          u5 d0 d1 d2 d3 d4 * 2 ^ (64 * i) + (rdW s0 (pa + 8 * i)).toNat * u5 b0 b1 b2 b3 b4 * 2 ^ (64 * i) := by
        have hmul_s := congrArg (· * 2 ^ (64 * i)) hrow
        zify at hmul_s ⊢
        linear_combination hmul_s
      rw [← hb_eq] at hinv
      linarith
    have hkt3 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x16 →
        reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → t3.getReg reg = s.getReg reg :=
      fun reg h5 h6 h7 h10 h11 h16 h17 h28 h29 h30 h31 =>
        (hrt3 reg).trans ((hrt2 reg h11).trans ((hrt1 reg h10).trans (hkl_all reg h5 h6 h7 h16 h17 h28 h29 h30 h31)))
    have hbody := (((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo rl1).thenDo rl2).thenDo rl3).thenDo rl4).thenDo ((rt1.thenDo rt2).thenDo rt3)
    simp only [instructionCycles] at hbody
    obtain ⟨sf, f0, f1, f2, f3, f4, rf, hpcf, hcsf, hx10f, hx11f, hbf0, hbf1, hbf2, hbf3, hbf4,
            hdf0, hdf1, hdf2, hdf3, hdf4, h28f, hmemf, hinvf⟩ :=
      ih (i + 1) d0' d1' d2' d3' d4' ai s0 t3 (by omega) hpct3
        ((hrt3 .x10).trans ((hrt2 .x10 (by decide)).trans hx10_t1))
        ((hrt3 .x11).trans hx11_t2)
        ((hkt3 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hkt3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb0)
        ((hkt3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb1)
        ((hkt3 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb2)
        ((hkt3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb3)
        ((hkt3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb4)
        ((hrt3 .x5).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5 (by decide)).trans ((hkl4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl3 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd0'_1))))))
        ((hrt3 .x6).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6 (by decide)).trans ((hkl4 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl3 .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd1'_2)))))
        ((hrt3 .x7).trans ((hrt2 .x7 (by decide)).trans ((hrt1 .x7 (by decide)).trans ((hkl4 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd2'_3))))
        ((hrt3 .x16).trans ((hrt2 .x16 (by decide)).trans ((hrt1 .x16 (by decide)).trans hd3'_4)))
        ((hrt3 .x17).trans ((hrt2 .x17 (by decide)).trans ((hrt1 .x17 (by decide)).trans hd4'_4)))
        ((hrt3 .x28).trans ((hrt2 .x28 (by decide)).trans ((hrt1 .x28 (by decide)).trans ((hkl4 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl3 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_8)))))))
        (Or.inr (by simp [ai]))
        (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_da with h | h <;> omega)]; exact hpa_eq t ht)
        hb_eq hinv'
    have hrun := hbody.thenDo rf
    have hst : 43 + (1 + 43 * rem) = 1 + 43 * (rem + 1) := by omega
    have hcy : 53 + (1 + 53 * rem) = 1 + 53 * (rem + 1) := by omega
    rw [hst, hcy] at hrun
    exact ⟨sf, f0, f1, f2, f3, f4, hrun, hpcf,
      fun r hr => (hcsf r hr).trans (by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact hkt3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      hx10f, hx11f, hbf0, hbf1, hbf2, hbf3, hbf4, hdf0, hdf1, hdf2, hdf3, hdf4, h28f,
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hinvf⟩

-- =====================================================================
-- 4. Reusable 5-instruction middle borrow lane & Baugh–Wooley correction
-- =====================================================================

private theorem step_sub5_mid {regions : MemoryRegions} {s : State} {idx : Nat}
    {r_d r_x : Reg} {d x bw : BitVec 64}
    (hidx : idx + 20 < 2 ^ 40) (hbw : bw.toNat ≤ 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SLTU .x29 r_d r_x)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SUB r_d r_d r_x)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SLTU .x30 r_d .x31)))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SUB r_d r_d .x31)))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x30)))
    (hrd0 : r_d ≠ .x0)
    (hdisj : r_d ≠ .x29 ∧ r_d ≠ .x30 ∧ r_d ≠ .x31 ∧ r_x ≠ .x29 ∧ r_x ≠ r_d)
    (hrd : s.getReg r_d = d) (hrx : s.getReg r_x = x) (hx31 : s.getReg .x31 = bw) :
    ∃ (s' : State) (r bw' : BitVec 64),
      GuardedRuns regions image s s' 5 5 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 5)) ∧
      s'.mem = s.mem ∧
      s'.getReg r_d = r ∧
      s'.getReg .x31 = bw' ∧
      (∀ reg, reg ≠ r_d → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s'.getReg reg = s.getReg reg) ∧
      bw'.toNat ≤ 1 ∧
      (r.toNat : Int) + (x.toNat : Int) + (bw.toNat : Int) = (d.toNat : Int) + (bw'.toNat : Int) * (2 ^ 64 : Int) := by
  let b1 : BitVec 64 := if d.toNat < x.toNat then 1#64 else 0#64
  let w1 : BitVec 64 := d - x
  let b2 : BitVec 64 := if w1.toNat < bw.toNat then 1#64 else 0#64
  let r : BitVec 64 := w1 - bw
  let bw' : BitVec 64 := b1 + b2
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := .x29) (val := b1) (by omega) hpc hdec0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrd, hrx]; dsimp only [b1]; by_cases h : d.toNat < x.toNat <;> simp [BitVec.ult, h]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hrd_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := idx + 1)
    (rd := r_d) (val := w1) (by omega) hpc1 hdec1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 r_d hdisj.1).trans hrd, (hr1 r_x hdisj.2.2.2.1).trans hrx]) hrd0
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := idx + 2)
    (rd := .x30) (val := b2) (by omega) hpc2 hdec2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrd_2, (hr2 .x31 (Ne.symm hdisj.2.2.1)).trans ((hr1 .x31 (by decide)).trans hx31)]
        dsimp only [b2]; by_cases h : w1.toNat < bw.toNat <;> simp [BitVec.ult, h]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hrd_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := idx + 3)
    (rd := r_d) (val := r) (by omega) hpc3 hdec3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr3 r_d hdisj.2.1).trans hrd_2,
        (hr3 .x31 (by decide)).trans ((hr2 .x31 (Ne.symm hdisj.2.2.1)).trans ((hr1 .x31 (by decide)).trans hx31))]) hrd0
  obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := idx + 4)
    (rd := .x31) (val := bw') (by omega) hpc4 hdec4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr4 .x29 (Ne.symm hdisj.1)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (Ne.symm hdisj.1)).trans hx29_1)),
        (hr4 .x30 (Ne.symm hdisj.2.1)).trans hx30_3]) (by decide)
  have hrun := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  simp only [instructionCycles] at hrun
  exact ⟨s5, r, bw', hrun, hpc5, hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))),
    (hr5 r_d hdisj.2.2.1).trans hrd_4, hx31_5,
    fun reg hd' h29 h30 h31 => (hr5 reg h31).trans ((hr4 reg hd').trans ((hr3 reg h30).trans ((hr2 reg hd').trans (hr1 reg h29)))),
    sub_word_mid_eq d x bw hbw⟩

private theorem step_sub5_chain {regions : MemoryRegions} {s : State} {idx : Nat}
    {r_x4 : Reg} {d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 : BitVec 64}
    (hidx : idx + 40 < 2 ^ 40)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SLTU .x31 .x5 .x2)))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SUB .x5 .x5 .x2)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SLTU .x29 .x6 .x3)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x3)))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SLTU .x30 .x6 .x31)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x31)))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x30)))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.SLTU .x29 .x7 .x4)))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x4)))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.SLTU .x30 .x7 .x31)))
    (hd10 : (image.code[idx + 10]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x31)))
    (hd11 : (image.code[idx + 11]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x30)))
    (hd12 : (image.code[idx + 12]?).bind decodeInstruction = some (.base (.SLTU .x29 .x16 .x14)))
    (hd13 : (image.code[idx + 13]?).bind decodeInstruction = some (.base (.SUB .x16 .x16 .x14)))
    (hd14 : (image.code[idx + 14]?).bind decodeInstruction = some (.base (.SLTU .x30 .x16 .x31)))
    (hd15 : (image.code[idx + 15]?).bind decodeInstruction = some (.base (.SUB .x16 .x16 .x31)))
    (hd16 : (image.code[idx + 16]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x30)))
    (hd17 : (image.code[idx + 17]?).bind decodeInstruction = some (.base (.SUB .x17 .x17 r_x4)))
    (hd18 : (image.code[idx + 18]?).bind decodeInstruction = some (.base (.SUB .x17 .x17 .x31)))
    (hrx4_disj : r_x4 ≠ .x5 ∧ r_x4 ≠ .x6 ∧ r_x4 ≠ .x7 ∧ r_x4 ≠ .x16 ∧ r_x4 ≠ .x17 ∧ r_x4 ≠ .x29 ∧ r_x4 ≠ .x30 ∧ r_x4 ≠ .x31)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (h5 : s.getReg .x5 = d0) (h6 : s.getReg .x6 = d1) (h7 : s.getReg .x7 = d2) (h16 : s.getReg .x16 = d3) (h17 : s.getReg .x17 = d4)
    (hx0 : s.getReg .x2 = x0) (hx1 : s.getReg .x3 = x1) (hx2 : s.getReg .x4 = x2) (hx3 : s.getReg .x14 = x3) (hx4 : s.getReg r_x4 = x4) :
    ∃ (sf : State) (r0 r1 r2 r3 r4 : BitVec 64),
      GuardedRuns regions image s sf 19 19 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 19)) ∧
      sf.mem = s.mem ∧
      sf.getReg .x5 = r0 ∧ sf.getReg .x6 = r1 ∧ sf.getReg .x7 = r2 ∧ sf.getReg .x16 = r3 ∧ sf.getReg .x17 = r4 ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        sf.getReg reg = s.getReg reg) ∧
      ((u5 r0 r1 r2 r3 r4 : Int) - ((u5 d0 d1 d2 d3 d4 : Int) - (u5 x0 x1 x2 x3 x4 : Int))) % (2 ^ 320 : Int) = 0 := by
  let b0 : BitVec 64 := if d0.toNat < x0.toNat then 1#64 else 0#64
  let r0 : BitVec 64 := d0 - x0
  obtain ⟨s1, sr1, hpc1, hm1, hx31_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := .x31) (val := b0) (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h5, hx0]; dsimp only [b0]; by_cases h : d0.toNat < x0.toNat <;> simp [BitVec.ult, h]) (by decide)
  obtain ⟨s2, sr2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := idx + 1)
    (rd := .x5) (val := r0) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 .x5 (by decide)).trans h5, (hr1 .x2 (by decide)).trans hx0]) (by decide)
  have h0_math := sub_word0_eq d0 x0
  obtain ⟨m1, r1, b1, rm1, hpcm1, hmm1, hr1_v, hb1_v, hkm1, h1_math⟩ :=
    step_sub5_mid (regions := regions) (s := s2) (idx := idx + 2) (r_d := .x6) (r_x := .x3) (by omega) h0_math.1 hpc2
      hd2 hd3 hd4 hd5 hd6 (by decide) (by decide)
      ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans h6))
      ((hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans hx1))
      ((hr2 .x31 (by decide)).trans hx31_1)
  obtain ⟨m2, r2, b2, rm2, hpcm2, hmm2, hr2_v, hb2_v, hkm2, h2_math⟩ :=
    step_sub5_mid (regions := regions) (s := m1) (idx := idx + 7) (r_d := .x7) (r_x := .x4) (by omega) h1_math.1 hpcm1
      hd7 hd8 hd9 hd10 hd11 (by decide) (by decide)
      ((hkm1 .x7 (by decide) (by decide) (by decide) (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans h7)))
      ((hkm1 .x4 (by decide) (by decide) (by decide) (by decide)).trans ((hr2 .x4 (by decide)).trans ((hr1 .x4 (by decide)).trans hx2)))
      hb1_v
  obtain ⟨m3, r3, b3, rm3, hpcm3, hmm3, hr3_v, hb3_v, hkm3, h3_math⟩ :=
    step_sub5_mid (regions := regions) (s := m2) (idx := idx + 12) (r_d := .x16) (r_x := .x14) (by omega) h2_math.1 hpcm2
      hd12 hd13 hd14 hd15 hd16 (by decide) (by decide)
      ((hkm2 .x16 (by decide) (by decide) (by decide) (by decide)).trans ((hkm1 .x16 (by decide) (by decide) (by decide) (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans h16))))
      ((hkm2 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hkm1 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx3))))
      hb2_v
  have hk_m3 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x16 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → m3.getReg reg = s.getReg reg :=
    fun reg h5' h6' h7' h16' h29 h30 h31 =>
      (hkm3 reg h16' h29 h30 h31).trans ((hkm2 reg h7' h29 h30 h31).trans ((hkm1 reg h6' h29 h30 h31).trans ((hr2 reg h5').trans (hr1 reg h31))))
  obtain ⟨e1, re1, hpce1, hme1, hx17_1, hre1⟩ := step_alu_ex (regions := regions) (s := m3) (idx := idx + 17)
    (rd := .x17) (val := d4 - x4) (by omega) hpcm3 hd17 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hk_m3 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h17,
            (hk_m3 r_x4 hrx4_disj.1 hrx4_disj.2.1 hrx4_disj.2.2.1 hrx4_disj.2.2.2.1 hrx4_disj.2.2.2.2.2.1 hrx4_disj.2.2.2.2.2.2.1 hrx4_disj.2.2.2.2.2.2.2).trans hx4]) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx17_2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := idx + 18)
    (rd := .x17) (val := d4 - x4 - b3) (by omega) hpce1 hd18 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx17_1, (hre1 .x31 (by decide)).trans hb3_v]) (by decide)
  have hrun := (((((sr1.thenDo sr2).thenDo rm1).thenDo rm2).thenDo rm3).thenDo re1).thenDo re2
  simp only [instructionCycles] at hrun
  exact ⟨e2, r0, r1, r2, r3, d4 - x4 - b3, hrun, hpce2,
    hme2.trans (hme1.trans (hmm3.trans (hmm2.trans (hmm1.trans (hm2.trans hm1))))),
    (hre2 .x5 (by decide)).trans ((hre1 .x5 (by decide)).trans ((hkm3 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkm2 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkm1 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5_2)))),
    (hre2 .x6 (by decide)).trans ((hre1 .x6 (by decide)).trans ((hkm3 .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hkm2 .x6 (by decide) (by decide) (by decide) (by decide)).trans hr1_v))),
    (hre2 .x7 (by decide)).trans ((hre1 .x7 (by decide)).trans ((hkm3 .x7 (by decide) (by decide) (by decide) (by decide)).trans hr2_v)),
    (hre2 .x16 (by decide)).trans ((hre1 .x16 (by decide)).trans hr3_v),
    hx17_2,
    fun reg h5' h6' h7' h16' h17' h29 h30 h31 =>
      (hre2 reg h17').trans ((hre1 reg h17').trans (hk_m3 reg h5' h6' h7' h16' h29 h30 h31)),
    sub5_mod320 d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 r0 r1 r2 r3 (d4 - x4 - b3) b0 b1 b2 b3
      h0_math h1_math h2_math h3_math (sub_word_top_mod d4 x4 b3)⟩

-- =====================================================================
-- 5. Full verified `run_bi_mul_s5` and `run_bi_mul_s` wrapper
-- =====================================================================

/-- Register-held Baugh–Wooley `5×5 → 10` signed multiply (`PC 269..323 → 224..268 → 324..329`),
exact for ALL signed 5-limb inputs in `≤ 329` cycles, touching ONLY `[dst, dst + 80)`. -/
theorem run_bi_mul_s5 {regions : MemoryRegions} {s : State} {dst pa pb ret : Nat}
    (hdst : BufOk regions dst 10 true) (hpa : BufOk regions pa 5 false) (hpb : BufOk regions pb 5 false)
    (hpa_lt : pa + 40 < 2 ^ 64)
    (hdisj_da : dst + 80 ≤ pa ∨ pa + 40 ≤ dst)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_s))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb) :
    ∃ sf : State, GuardedRunsLe regions s sf cyBiMulS5 cyBiMulS5 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 80) ∧
      getS sf dst 10 = getS s pa 5 * getS s pb 5 := by
  have hdst_lt := hdst.lt_pow64
  have hpb_lt := hpb.lt_pow64
  have hwb0 := hpb.word (show 0 < 5 by decide)
  have hwb1 := hpb.word (show 1 < 5 by decide)
  have hwb2 := hpb.word (show 2 < 5 by decide)
  have hwb3 := hpb.word (show 3 < 5 by decide)
  have hwb4 := hpb.word (show 4 < 5 by decide)
  -- 269..273: LD b0..b4 into x2, x3, x4, x14, x15
  obtain ⟨s1, r1, hpc1, hm1, hx2_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 269) (addr := pb)
    (by omega) hpc dec_269 (by rw [hx12, sext12_zero, BitVec.add_zero]) (by simpa using hwb0.1) (by simpa using hwb0.2.1) (by simpa using hwb0.2.2) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx3_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 270) (addr := pb + 8)
    (by omega) hpc1 dec_270 (by rw [(hr1 .x12 (by decide)).trans hx12, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwb1.1) (by simpa using hwb1.2.1) (by simpa using hwb1.2.2) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx4_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 271) (addr := pb + 16)
    (by omega) hpc2 dec_271 (by rw [(hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwb2.1) (by simpa using hwb2.2.1) (by simpa using hwb2.2.2) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx14_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 272) (addr := pb + 24)
    (by omega) hpc3 dec_272 (by rw [(hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwb3.1) (by simpa using hwb3.2.1) (by simpa using hwb3.2.2) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 273) (addr := pb + 32)
    (by omega) hpc4 dec_273 (by rw [(hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwb4.1) (by simpa using hwb4.2.1) (by simpa using hwb4.2.2) (by decide)
  -- 274..279: d0..d4 = 0, x13 = pa + 40
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 274)
    (rd := .x5) (val := 0#64) (by omega) hpc5 dec_274 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 275)
    (rd := .x6) (val := 0#64) (by omega) hpc6 dec_275 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 276)
    (rd := .x7) (val := 0#64) (by omega) hpc7 dec_276 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx16_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 277)
    (rd := .x16) (val := 0#64) (by omega) hpc8 dec_277 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx17_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 278)
    (rd := .x17) (val := 0#64) (by omega) hpc9 dec_278 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hkeep10 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 →
      reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → s10.getReg reg = s.getReg reg :=
    fun reg h2 h3 h4 h5 h6 h7 h14 h15 h16 h17 =>
      (hr10 reg h17).trans ((hr9 reg h16).trans ((hr8 reg h7).trans ((hr7 reg h6).trans
        ((hr6 reg h5).trans ((hr5 reg h15).trans ((hr4 reg h14).trans ((hr3 reg h4).trans
          ((hr2 reg h3).trans (hr1 reg h2)))))))))
  obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 279)
    (rd := .x13) (val := BitVec.ofNat 64 (pa + 40)) (by omega) hpc10 dec_279 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hkeep10 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11,
            show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) (by decide)
  have hm11_s : s11.mem = s.mem :=
    hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))
  have hkeep11 : ∀ r, IsCalleeSaved r → s11.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hr11 _ (by decide)).trans (hkeep10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let b0 := rdW s pb; let b1 := rdW s (pb + 8); let b2 := rdW s (pb + 16); let b3 := rdW s (pb + 24); let b4 := rdW s (pb + 32)
  -- 280..322 -> 323: unsigned 5×5 schoolbook product
  obtain ⟨m, f0, f1, f2, f3, f4, rm, hpcm, hcsm, hx10m, hx11m, hb0m, hb1m, hb2m, hb3m, hb4m,
          hd0m, hd1m, hd2m, hd3m, hd4m, h28m, hmemm, hinvm⟩ :=
    mul5_outer_loop (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) hdst hpa hpa_lt hdisj_da
      5 0 0#64 0#64 0#64 0#64 0#64 (s11.getReg .x28) s s11 (by omega) hpc11
      (by simpa using (hr11 .x10 (by decide)).trans ((hkeep10 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10))
      (by simpa using (hr11 .x11 (by decide)).trans ((hkeep10 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11))
      hx13_11
      ((hr11 .x2 (by decide)).trans ((hr10 .x2 (by decide)).trans ((hr9 .x2 (by decide)).trans ((hr8 .x2 (by decide)).trans ((hr7 .x2 (by decide)).trans ((hr6 .x2 (by decide)).trans ((hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide)).trans ((hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans hx2_1))))))))))
      ((hr11 .x3 (by decide)).trans ((hr10 .x3 (by decide)).trans ((hr9 .x3 (by decide)).trans ((hr8 .x3 (by decide)).trans ((hr7 .x3 (by decide)).trans ((hr6 .x3 (by decide)).trans ((hr5 .x3 (by decide)).trans ((hr4 .x3 (by decide)).trans ((hr3 .x3 (by decide)).trans (hx3_2.trans (by simp [b1, rdW, MachineState.getMem, hm1])))))))))))
      ((hr11 .x4 (by decide)).trans ((hr10 .x4 (by decide)).trans ((hr9 .x4 (by decide)).trans ((hr8 .x4 (by decide)).trans ((hr7 .x4 (by decide)).trans ((hr6 .x4 (by decide)).trans ((hr5 .x4 (by decide)).trans ((hr4 .x4 (by decide)).trans (hx4_3.trans (by simp [b2, rdW, MachineState.getMem, hm2, hm1]))))))))))
      ((hr11 .x14 (by decide)).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans (hx14_4.trans (by simp [b3, rdW, MachineState.getMem, hm3, hm2, hm1])))))))))
      ((hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans ((hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans (hx15_5.trans (by simp [b4, rdW, MachineState.getMem, hm4, hm3, hm2, hm1]))))))))
      ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6)))))
      ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans hx6_7))))
      ((hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)))
      ((hr11 .x16 (by decide)).trans ((hr10 .x16 (by decide)).trans hx16_9))
      ((hr11 .x17 (by decide)).trans hx17_10)
      rfl (Or.inl rfl)
      (fun t _ => by simp [rdW, MachineState.getMem, hm11_s])
      (getU_5_eq s pb).symm (by simp [getU, u5])
  -- 323: J 224
  obtain ⟨bw0, rbw0, hpcbw0, hmbw0, hrbw0⟩ := step_j_ex (regions := regions) (s := m) (idx := 323) (target := 224)
    (by omega) hpcm dec_323 (pc_jal_bwd (idx := 323) (off := 2096756) (target := 224) (by decide) (by decide) (by omega) (by omega))
  -- 224..243 -> 244: Baugh–Wooley correction A (if a4 < 0, subtract B from (f0..f4))
  let a4 := rdW s (pa + 32)
  have hstepA : ∃ (sa : State) (g0 g1 g2 g3 g4 : BitVec 64),
      GuardedRunsLe regions bw0 sa 20 20 ∧
      sa.pc = BitVec.ofNat 64 (4096 + 4 * 244) ∧
      sa.mem = bw0.mem ∧
      (∀ r, IsCalleeSaved r → sa.getReg r = bw0.getReg r) ∧
      sa.getReg .x10 = BitVec.ofNat 64 (dst + 40) ∧
      sa.getReg .x11 = BitVec.ofNat 64 (pa + 40) ∧
      sa.getReg .x15 = b4 ∧ sa.getReg .x28 = a4 ∧
      sa.getReg .x5 = g0 ∧ sa.getReg .x6 = g1 ∧ sa.getReg .x7 = g2 ∧ sa.getReg .x16 = g3 ∧ sa.getReg .x17 = g4 ∧
      ((u5 g0 g1 g2 g3 g4 : Int) - ((u5 f0 f1 f2 f3 f4 : Int) -
        (if a4.toNat < 2 ^ 63 then 0 else (getU s pb 5 : Int)))) % (2 ^ 320 : Int) = 0 := by
    by_cases ha : a4.toNat < 2 ^ 63
    · have hslt : a4.slt 0#64 = false := by
        cases h : a4.slt 0#64
        · rfl
        · exact ((bv64_slt_zero_iff a4).mp h ha).elim
      obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := bw0) (idx := 224) (target := 244)
        (by omega) hpcbw0 dec_224 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hrbw0 .x28).trans h28m, getReg_x0, hslt, hpcbw0]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            rw [show (80 : BitVec 13) = BitVec.ofNat 13 80 from rfl]
            exact congrArg bw0.setPC (pc_branch_fwd (idx := 224) (target := 244) (off := 80) (by decide) (by omega)))
      exact ⟨j1, f0, f1, f2, f3, f4, (GuardedRunsLe.of_exact rj1).mono (by omega) (by omega), hpcj1, hmj1,
        fun r _ => hrj1 r, (hrj1 .x10).trans ((hrbw0 .x10).trans hx10m), (hrj1 .x11).trans ((hrbw0 .x11).trans hx11m),
        (hrj1 .x15).trans ((hrbw0 .x15).trans hb4m), (hrj1 .x28).trans ((hrbw0 .x28).trans h28m),
        (hrj1 .x5).trans ((hrbw0 .x5).trans hd0m), (hrj1 .x6).trans ((hrbw0 .x6).trans hd1m),
        (hrj1 .x7).trans ((hrbw0 .x7).trans hd2m), (hrj1 .x16).trans ((hrbw0 .x16).trans hd3m),
        (hrj1 .x17).trans ((hrbw0 .x17).trans hd4m), by simp only [ha, ite_true, sub_zero, sub_self, Int.zero_emod]⟩
    · have hslt : a4.slt 0#64 = true := (bv64_slt_zero_iff a4).mpr ha
      obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := bw0) (idx := 224) (target := 225)
        (by omega) hpcbw0 dec_224 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hrbw0 .x28).trans h28m, getReg_x0, hslt, hpcbw0]
            simp only [not_true_eq_false, ite_false, pc_add4])
      obtain ⟨j2, g0, g1, g2, g3, g4, rj2, hpcj2, hmj2, hg0, hg1, hg2, hg3, hg4, hkj2, hmodA⟩ :=
        step_sub5_chain (regions := regions) (s := j1) (idx := 225) (r_x4 := .x15) (by omega)
          dec_225 dec_226 dec_227 dec_228 dec_229 dec_230 dec_231 dec_232 dec_233 dec_234
          dec_235 dec_236 dec_237 dec_238 dec_239 dec_240 dec_241 dec_242 dec_243
          (by decide) hpcj1
          ((hrj1 .x5).trans ((hrbw0 .x5).trans hd0m)) ((hrj1 .x6).trans ((hrbw0 .x6).trans hd1m))
          ((hrj1 .x7).trans ((hrbw0 .x7).trans hd2m)) ((hrj1 .x16).trans ((hrbw0 .x16).trans hd3m))
          ((hrj1 .x17).trans ((hrbw0 .x17).trans hd4m))
          ((hrj1 .x2).trans ((hrbw0 .x2).trans hb0m)) ((hrj1 .x3).trans ((hrbw0 .x3).trans hb1m))
          ((hrj1 .x4).trans ((hrbw0 .x4).trans hb2m)) ((hrj1 .x14).trans ((hrbw0 .x14).trans hb3m))
          ((hrj1 .x15).trans ((hrbw0 .x15).trans hb4m))
      rw [getU_5_eq s pb]
      exact ⟨j2, g0, g1, g2, g3, g4, GuardedRunsLe.of_exact (rj1.thenDo rj2), hpcj2, hmj2.trans hmj1,
        fun r hr => (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (hkj2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hrj1 _)),
        (hkj2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hrj1 .x10).trans ((hrbw0 .x10).trans hx10m)),
        (hkj2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hrj1 .x11).trans ((hrbw0 .x11).trans hx11m)),
        (hkj2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hrj1 .x15).trans ((hrbw0 .x15).trans hb4m)),
        (hkj2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hrj1 .x28).trans ((hrbw0 .x28).trans h28m)),
        hg0, hg1, hg2, hg3, hg4, by simp only [ha, ite_false]; exact hmodA⟩
  obtain ⟨sa, g0, g1, g2, g3, g4, rsa, hpcsa, hmsa, hcssa, hx10sa, hx11sa, hb4sa, ha4sa, hg0, hg1, hg2, hg3, hg4, hmodA⟩ := hstepA
  -- 244..267 -> 268: Baugh–Wooley correction B (if b4 < 0, reload a0..a3 & subtract A from (g0..g4))
  have hpa_sa : ∀ t < 5, rdW sa (pa + 8 * t) = rdW s (pa + 8 * t) := fun t ht => by
    rw [show rdW sa (pa + 8 * t) = rdW m (pa + 8 * t) by simp [rdW, MachineState.getMem, hmsa, hmbw0]]
    rw [hmemm.rdW_eq (by omega) (by rcases hdisj_da with h | h <;> omega)]
    simp [rdW, MachineState.getMem, hm11_s]
  have hstepB : ∃ (sb : State) (h0 h1 h2 h3 h4 : BitVec 64),
      GuardedRunsLe regions sa sb 24 24 ∧
      sb.pc = BitVec.ofNat 64 (4096 + 4 * 268) ∧
      sb.mem = sa.mem ∧
      (∀ r, IsCalleeSaved r → sb.getReg r = sa.getReg r) ∧
      sb.getReg .x10 = BitVec.ofNat 64 (dst + 40) ∧
      sb.getReg .x5 = h0 ∧ sb.getReg .x6 = h1 ∧ sb.getReg .x7 = h2 ∧ sb.getReg .x16 = h3 ∧ sb.getReg .x17 = h4 ∧
      ((u5 h0 h1 h2 h3 h4 : Int) - ((u5 g0 g1 g2 g3 g4 : Int) -
        (if b4.toNat < 2 ^ 63 then 0 else (getU s pa 5 : Int)))) % (2 ^ 320 : Int) = 0 := by
    by_cases hb : b4.toNat < 2 ^ 63
    · have hslt : b4.slt 0#64 = false := by
        cases h : b4.slt 0#64
        · rfl
        · exact ((bv64_slt_zero_iff b4).mp h hb).elim
      obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := sa) (idx := 244) (target := 268)
        (by omega) hpcsa dec_244 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hb4sa, getReg_x0, hslt, hpcsa]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            rw [show (96 : BitVec 13) = BitVec.ofNat 13 96 from rfl]
            exact congrArg sa.setPC (pc_branch_fwd (idx := 244) (target := 268) (off := 96) (by decide) (by omega)))
      exact ⟨j1, g0, g1, g2, g3, g4, (GuardedRunsLe.of_exact rj1).mono (by omega) (by omega), hpcj1, hmj1,
        fun r _ => hrj1 r, (hrj1 .x10).trans hx10sa,
        (hrj1 .x5).trans hg0, (hrj1 .x6).trans hg1, (hrj1 .x7).trans hg2, (hrj1 .x16).trans hg3, (hrj1 .x17).trans hg4,
        by simp only [hb, ite_true, sub_zero, sub_self, Int.zero_emod]⟩
    · have hslt : b4.slt 0#64 = true := (bv64_slt_zero_iff b4).mpr hb
      have hwa0 := hpa.word (show 0 < 5 by decide)
      have hwa1 := hpa.word (show 1 < 5 by decide)
      have hwa2 := hpa.word (show 2 < 5 by decide)
      have hwa3 := hpa.word (show 3 < 5 by decide)
      obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := sa) (idx := 244) (target := 245)
        (by omega) hpcsa dec_244 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hb4sa, getReg_x0, hslt, hpcsa]
            simp only [not_true_eq_false, ite_false, pc_add4])
      obtain ⟨l1, rl1, hpcl1, hml1, hx2_l1, hrl1⟩ := step_ld_ex (regions := regions) (s := j1) (idx := 245) (addr := pa)
        (by omega) hpcj1 dec_245
        (by rw [(hrj1 .x11).trans hx11sa, show (4056 : BitVec 12) = BitVec.ofNat 12 (4096 - 40) from rfl,
                bv64_add_sext12_neg (by omega) (by omega) (by decide) (by decide)]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by simpa using hwa0.1) (by simpa using hwa0.2.1) (by simpa using hwa0.2.2) (by decide)
      obtain ⟨l2, rl2, hpcl2, hml2, hx3_l2, hrl2⟩ := step_ld_ex (regions := regions) (s := l1) (idx := 246) (addr := pa + 8)
        (by omega) hpcl1 dec_246
        (by rw [(hrl1 .x11 (by decide)).trans ((hrj1 .x11).trans hx11sa), show (4064 : BitVec 12) = BitVec.ofNat 12 (4096 - 32) from rfl,
                bv64_add_sext12_neg (by omega) (by omega) (by decide) (by decide)]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by simpa using hwa1.1) (by simpa using hwa1.2.1) (by simpa using hwa1.2.2) (by decide)
      obtain ⟨l3, rl3, hpcl3, hml3, hx4_l3, hrl3⟩ := step_ld_ex (regions := regions) (s := l2) (idx := 247) (addr := pa + 16)
        (by omega) hpcl2 dec_247
        (by rw [(hrl2 .x11 (by decide)).trans ((hrl1 .x11 (by decide)).trans ((hrj1 .x11).trans hx11sa)), show (4072 : BitVec 12) = BitVec.ofNat 12 (4096 - 24) from rfl,
                bv64_add_sext12_neg (by omega) (by omega) (by decide) (by decide)]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by simpa using hwa2.1) (by simpa using hwa2.2.1) (by simpa using hwa2.2.2) (by decide)
      obtain ⟨l4, rl4, hpcl4, hml4, hx14_l4, hrl4⟩ := step_ld_ex (regions := regions) (s := l3) (idx := 248) (addr := pa + 24)
        (by omega) hpcl3 dec_248
        (by rw [(hrl3 .x11 (by decide)).trans ((hrl2 .x11 (by decide)).trans ((hrl1 .x11 (by decide)).trans ((hrj1 .x11).trans hx11sa))), show (4080 : BitVec 12) = BitVec.ofNat 12 (4096 - 16) from rfl,
                bv64_add_sext12_neg (by omega) (by omega) (by decide) (by decide)]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by simpa using hwa3.1) (by simpa using hwa3.2.1) (by simpa using hwa3.2.2) (by decide)
      have hkl4 : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x14 → l4.getReg reg = sa.getReg reg :=
        fun reg h2 h3 h4 h14 => (hrl4 reg h14).trans ((hrl3 reg h4).trans ((hrl2 reg h3).trans ((hrl1 reg h2).trans (hrj1 reg))))
      obtain ⟨j2, h0, h1, h2, h3, h4, rj2, hpcj2, hmj2, hh0, hh1, hh2, hh3, hh4, hkj2, hmodB⟩ :=
        step_sub5_chain (regions := regions) (s := l4) (idx := 249) (r_x4 := .x28) (by omega)
          dec_249 dec_250 dec_251 dec_252 dec_253 dec_254 dec_255 dec_256 dec_257 dec_258
          dec_259 dec_260 dec_261 dec_262 dec_263 dec_264 dec_265 dec_266 dec_267
          (by decide) hpcl4
          ((hkl4 .x5 (by decide) (by decide) (by decide) (by decide)).trans hg0)
          ((hkl4 .x6 (by decide) (by decide) (by decide) (by decide)).trans hg1)
          ((hkl4 .x7 (by decide) (by decide) (by decide) (by decide)).trans hg2)
          ((hkl4 .x16 (by decide) (by decide) (by decide) (by decide)).trans hg3)
          ((hkl4 .x17 (by decide) (by decide) (by decide) (by decide)).trans hg4)
          ((hrl4 .x2 (by decide)).trans ((hrl3 .x2 (by decide)).trans ((hrl2 .x2 (by decide)).trans (hx2_l1.trans (by have h0 := hpa_sa 0 (by decide); simp only [rdW, MachineState.getMem, hmj1, Nat.mul_zero, Nat.add_zero] at h0 ⊢; exact h0)))))
          ((hrl4 .x3 (by decide)).trans ((hrl3 .x3 (by decide)).trans (hx3_l2.trans (by have h1 := hpa_sa 1 (by decide); simp only [rdW, MachineState.getMem, hml1, hmj1, Nat.mul_one] at h1 ⊢; exact h1))))
          ((hrl4 .x4 (by decide)).trans (hx4_l3.trans (by have h2 := hpa_sa 2 (by decide); simp only [rdW, MachineState.getMem, hml2, hml1, hmj1] at h2 ⊢; exact h2)))
          (hx14_l4.trans (by have h3 := hpa_sa 3 (by decide); simp only [rdW, MachineState.getMem, hml3, hml2, hml1, hmj1] at h3 ⊢; exact h3))
          ((hkl4 .x28 (by decide) (by decide) (by decide) (by decide)).trans ha4sa)
      rw [getU_5_eq s pa]
      exact ⟨j2, h0, h1, h2, h3, h4, GuardedRunsLe.of_exact (((((rj1.thenDo rl1).thenDo rl2).thenDo rl3).thenDo rl4).thenDo rj2),
        hpcj2, hmj2.trans (hml4.trans (hml3.trans (hml2.trans (hml1.trans hmj1)))),
        fun r hr => (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (hkj2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hkl4 _ (by decide) (by decide) (by decide) (by decide))),
        (hkj2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkl4 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10sa),
        hh0, hh1, hh2, hh3, hh4, by simp only [hb, ite_false]; exact hmodB⟩
  obtain ⟨sb, h0, h1, h2, h3, h4, rsb, hpcsb, hmsb, hcssb, hx10sb, hh0, hh1, hh2, hh3, hh4, hmodB⟩ := hstepB
  -- 268: J 324; 324..328: SD dst[5..9]; 329: RET
  obtain ⟨e0, re0, hpce0, hme0, hre0⟩ := step_j_ex (regions := regions) (s := sb) (idx := 268) (target := 324)
    (by omega) hpcsb dec_268 (pc_jal_fwd (idx := 268) (off := 224) (target := 324) (by decide) (by omega))
  have hwd5 := hdst.word (show 5 < 10 by decide)
  have hwd6 := hdst.word (show 6 < 10 by decide)
  have hwd7 := hdst.word (show 7 < 10 by decide)
  have hwd8 := hdst.word (show 8 < 10 by decide)
  have hwd9 := hdst.word (show 9 < 10 by decide)
  obtain ⟨e1, re1, hpce1, hwr1, hfr1, hre1⟩ := step_sd_ex (regions := regions) (s := e0) (idx := 324) (addr := dst + 40)
    (by omega) hpce0 dec_324 (by rw [(hre0 .x10).trans hx10sb, sext12_zero, BitVec.add_zero])
    (by simpa using hwd5.1) (by simpa using hwd5.2.1) (by simpa using hwd5.2.2)
  obtain ⟨e2, re2, hpce2, hwr2, hfr2, hre2⟩ := step_sd_ex (regions := regions) (s := e1) (idx := 325) (addr := dst + 48)
    (by omega) hpce1 dec_325 (by rw [(hre1 .x10).trans ((hre0 .x10).trans hx10sb), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwd6.1) (by simpa using hwd6.2.1) (by simpa using hwd6.2.2)
  obtain ⟨e3, re3, hpce3, hwr3, hfr3, hre3⟩ := step_sd_ex (regions := regions) (s := e2) (idx := 326) (addr := dst + 56)
    (by omega) hpce2 dec_326 (by rw [(hre2 .x10).trans ((hre1 .x10).trans ((hre0 .x10).trans hx10sb)), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwd7.1) (by simpa using hwd7.2.1) (by simpa using hwd7.2.2)
  obtain ⟨e4, re4, hpce4, hwr4, hfr4, hre4⟩ := step_sd_ex (regions := regions) (s := e3) (idx := 327) (addr := dst + 64)
    (by omega) hpce3 dec_327 (by rw [(hre3 .x10).trans ((hre2 .x10).trans ((hre1 .x10).trans ((hre0 .x10).trans hx10sb))), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwd8.1) (by simpa using hwd8.2.1) (by simpa using hwd8.2.2)
  obtain ⟨e5, re5, hpce5, hwr5, hfr5, hre5⟩ := step_sd_ex (regions := regions) (s := e4) (idx := 328) (addr := dst + 72)
    (by omega) hpce4 dec_328 (by rw [(hre4 .x10).trans ((hre3 .x10).trans ((hre2 .x10).trans ((hre1 .x10).trans ((hre0 .x10).trans hx10sb)))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hwd9.1) (by simpa using hwd9.2.1) (by simpa using hwd9.2.2)
  have hkeep_e5 : ∀ r, IsCalleeSaved r → e5.getReg r = s.getReg r := fun r hr =>
    (hre5 r).trans ((hre4 r).trans ((hre3 r).trans ((hre2 r).trans ((hre1 r).trans ((hre0 r).trans
      ((hcssb r hr).trans ((hcssa r hr).trans ((hrbw0 r).trans ((hcsm r hr).trans (hkeep11 r hr))))))))))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := e5) (idx := 329) (target := ret)
    (by omega) hpce5 dec_329 ((hkeep_e5 .x1 (by simp [IsCalleeSaved])).trans hra) hret
  have hmem_hi : MemOnlyIn m sf (dst + 40) (dst + 80) := fun a ha hd => by
    rw [show rdW sf a = rdW e5 a by simp [rdW, MachineState.getMem, hmf]]
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
    simp [rdW, MachineState.getMem, hme0, hmsb, hmsa, hmbw0]
  have hmem_all : MemOnlyIn s sf dst (dst + 80) :=
    ((MemOnlyIn.of_mem_eq hm11_s _ _).trans (hmemm.mono (by omega) (by omega))).trans (hmem_hi.mono (by omega) le_rfl)
  -- Final exact signed product proof via Baugh–Wooley mod 2^640!
  have hlo5 : getU sf dst 5 = getU m dst 5 := hmem_hi.getU_eq (by omega) (Or.inl (by omega))
  have hhi5 : u5 (rdW sf (dst + 40)) (rdW sf (dst + 48)) (rdW sf (dst + 56))
                 (rdW sf (dst + 64)) (rdW sf (dst + 72)) = u5 h0 h1 h2 h3 h4 := by
    have w5 : rdW sf (dst + 40) = h0 := by
      rw [show rdW sf (dst + 40) = rdW e5 (dst + 40) by simp [rdW, MachineState.getMem, hmf],
          hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
          hfr2 _ (by omega) (by omega), hwr1, hre0 .x5, hh0]
    have w6 : rdW sf (dst + 48) = h1 := by
      rw [show rdW sf (dst + 48) = rdW e5 (dst + 48) by simp [rdW, MachineState.getMem, hmf],
          hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
          hwr2, hre1 .x6, hre0 .x6, hh1]
    have w7 : rdW sf (dst + 56) = h2 := by
      rw [show rdW sf (dst + 56) = rdW e5 (dst + 56) by simp [rdW, MachineState.getMem, hmf],
          hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
          hwr3, hre2 .x7, hre1 .x7, hre0 .x7, hh2]
    have w8 : rdW sf (dst + 64) = h3 := by
      rw [show rdW sf (dst + 64) = rdW e5 (dst + 64) by simp [rdW, MachineState.getMem, hmf],
          hfr5 _ (by omega) (by omega), hwr4, hre3 .x16, hre2 .x16, hre1 .x16, hre0 .x16, hh3]
    have w9 : rdW sf (dst + 72) = h4 := by
      rw [show rdW sf (dst + 72) = rdW e5 (dst + 72) by simp [rdW, MachineState.getMem, hmf],
          hwr5, hre4 .x17, hre3 .x17, hre2 .x17, hre1 .x17, hre0 .x17, hh4]
    rw [w5, w6, w7, w8, w9]
  have hmod640 : ((getU sf dst 10 : Int) - getS s pa 5 * getS s pb 5) % (2 ^ 640 : Int) = 0 := by
    rw [getU_10_split sf dst, hlo5, hhi5]
    obtain ⟨qA, hqA⟩ := Int.dvd_of_emod_eq_zero hmodA
    obtain ⟨qB, hqB⟩ := Int.dvd_of_emod_eq_zero hmodB
    obtain ⟨qW, hqW⟩ := Int.dvd_of_emod_eq_zero (baugh_wooley_5_mod640 s pa pb)
    have hinvI : (getU m dst 5 : Int) + (u5 f0 f1 f2 f3 f4 : Int) * (2 ^ 320 : Int) =
        ((getU s pa 5 * getU s pb 5 : Nat) : Int) := by exact_mod_cast hinvm
    have heq : ((getU m dst 5 + u5 h0 h1 h2 h3 h4 * 2 ^ 320 : Nat) : Int) - getS s pa 5 * getS s pb 5 =
        (2 ^ 640 : Int) * (qA + qB + qW) := by
      push_cast
      have h640 : (2 ^ 320 : Int) * (2 ^ 320 : Int) = (2 ^ 640 : Int) := by rw [← pow_add]
      linear_combination hinvI + (2 ^ 320 : Int) * hqA + (2 ^ 320 : Int) * hqB + hqW + (qA + qB) * h640
    rw [heq]; exact Int.mul_emod_right _ _
  have hprod_bounds : -(2 ^ (64 * 10 - 1) : Int) ≤ getS s pa 5 * getS s pb 5 ∧
      getS s pa 5 * getS s pb 5 < 2 ^ (64 * 10 - 1) := by
    have habs : ∀ p : Nat, |getS s p 5| ≤ (2 ^ 319 : Int) := fun p => by
      have hlt := getU_lt s p 5
      unfold getS; dsimp only; split_ifs with h
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h.le
      · rw [abs_of_neg (by omega)]; omega
    have hmul : |getS s pa 5 * getS s pb 5| ≤ (2 ^ 319 : Int) * 2 ^ 319 := by
      rw [abs_mul]; exact mul_le_mul (habs pa) (habs pb) (abs_nonneg _) (by positivity)
    have hlt2 : (2 ^ 319 : Int) * 2 ^ 319 < 2 ^ (64 * 10 - 1) := by
      rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
    have hlt := lt_of_le_of_lt hmul hlt2
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
  have hS_eq : getS sf dst 10 = getS s pa 5 * getS s pb 5 :=
    getS_eq_val_of_getU (by decide) hprod_bounds.1 hprod_bounds.2 hmod640
  have r_pre := (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11
  have r_epi := (((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo rf
  simp only [instructionCycles] at r_pre r_epi
  have hrun : GuardedRunsLe regions s sf cyBiMulS5 cyBiMulS5 :=
    ((((GuardedRunsLe.of_exact ((r_pre.thenDo rm).thenDo rbw0)).thenDo rsa).thenDo rsb).thenDo (GuardedRunsLe.of_exact r_epi)).mono
      (by unfold cyBiMulS5; omega) (by unfold cyBiMulS5; omega)
  exact ⟨sf, hrun, hpcf, fun r hr => (hrf r).trans (hkeep_e5 r hr), hmem_all, hS_eq⟩

/-- Drop-in compatibility wrapper for all `L = 5` (`FP_L_W`) callers of `run_bi_mul_s` (`cyBiMulS5 = 329` cycles). -/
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
    (hpa_lt : pa + 8 * L < 2 ^ 64)
    (hL5 : L = 5 := by decide) :
    ∃ s' : State, GuardedRunsLe regions s s' cyBiMulS5 cyBiMulS5 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) ∧
      getS s' dst (2 * L) = getS s pa L * getS s pb L := by
  subst hL5
  obtain ⟨sf, rf, hpcf, hcsf, hmemf, hSf⟩ :=
    run_bi_mul_s5 hdst hpa hpb hpa_lt hdisj_da hret hpc hra hx10 hx11 hx12
  exact ⟨sf, rf, hpcf, hcsf,
    MemExcept.of_memOnlyIn hmemf fun a h1 h2 => Or.inl ⟨h1, h2⟩, hSf⟩

end HermiteSVP.Gen
