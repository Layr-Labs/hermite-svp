import Submission.Riscv.BigIntLeaf

/-!
# 10-Limb BigInt Division Subroutines (`bi_udiv`, `bi_sdiv_exact`, `bi_round_div`)

Verifies exact functional correctness, memory framing, register preservation, and
cycle bounds for:
- `bi_udiv(q, rem, num, den)` (PC 344..383, ret in `gp`, `≤ 252,000` cycles)
- `bi_sdiv_exact(q, num, den)` (PC 278..300, ret in `tp`, `≤ 253,000` cycles)
- `bi_round_div(q, num, den)` (PC 301..343, ret in `tp`, `≤ 253,000` cycles)
-/

namespace HermiteSVP.LLL.BigInt

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore HermiteSVP.LLL.Math

/-! ## Multi-Slot Memory Framing Helper -/

/-- Two states agree on all memory addresses outside a list of 80-byte slots. -/
def MemEqOutsideSlots (slots : List Nat) (s1 s2 : State) : Prop :=
  ∀ a : Word, (∀ b ∈ slots, ¬ (b ≤ a.toNat ∧ a.toNat < b + 80)) → s2.getMem a = s1.getMem a

lemma MemEqOutsideSlots.refl (slots : List Nat) (s : State) : MemEqOutsideSlots slots s s :=
  fun _ _ => rfl

lemma MemEqOutsideSlots.trans {slots : List Nat} {s1 s2 s3 : State}
    (h1 : MemEqOutsideSlots slots s1 s2) (h2 : MemEqOutsideSlots slots s2 s3) :
    MemEqOutsideSlots slots s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

lemma MemEqOutsideSlots.setPC_right {slots : List Nat} {s1 s2 : State} {pc : Word}
    (h : MemEqOutsideSlots slots s1 s2) : MemEqOutsideSlots slots s1 (s2.setPC pc) := h

lemma MemEqOutsideSlots.ofSingle {b : Nat} {slots : List Nat} {s1 s2 : State}
    (hb : b ∈ slots) (h : MemEqOutside b (b + 80) s1 s2) : MemEqOutsideSlots slots s1 s2 :=
  fun a ha => h a (ha b hb)

lemma MemEqOutsideSlots.ofMemEq {slots : List Nat} {s1 s2 : State} (h : MemEq s1 s2) :
    MemEqOutsideSlots slots s1 s2 :=
  fun a _ => h a

lemma MemEqOutsideSlots.mono {l1 l2 : List Nat} {s1 s2 : State}
    (hsub : ∀ b ∈ l1, b ∈ l2) (h : MemEqOutsideSlots l1 s1 s2) :
    MemEqOutsideSlots l2 s1 s2 :=
  fun a ha => h a (fun b hb => ha b (hsub b hb))

lemma readBigU_frame_slots {s1 s2 : State} {slots : List Nat} {base : Nat}
    (hbound : base + 80 < 2 ^ 64)
    (hdisj : ∀ b ∈ slots, SlotDisj base b)
    (hmem : MemEqOutsideSlots slots s1 s2) :
    readBigU s2 base = readBigU s1 base := by
  apply readBigU_eq_of_limbs
  intro i hi
  unfold slotLimb
  apply hmem
  intro b hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hdisj b hb with h1 | h1 <;> omega

lemma readBigS_frame_slots {s1 s2 : State} {slots : List Nat} {base : Nat}
    (hbound : base + 80 < 2 ^ 64)
    (hdisj : ∀ b ∈ slots, SlotDisj base b)
    (hmem : MemEqOutsideSlots slots s1 s2) :
    readBigS s2 base = readBigS s1 base := by
  unfold readBigS; rw [readBigU_frame_slots hbound hdisj hmem]

lemma slotLimb_frame_slots {s1 s2 : State} {slots : List Nat} {base i : Nat}
    (hbound : base + 80 < 2 ^ 64) (hi : i < 10)
    (hdisj : ∀ b ∈ slots, SlotDisj base b)
    (hmem : MemEqOutsideSlots slots s1 s2) :
    slotLimb s2 base i = slotLimb s1 base i := by
  unfold slotLimb
  apply hmem
  intro b hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hdisj b hb with h1 | h1 <;> omega

/-! ## Helper Arithmetic Lemmas for Binary Long Division -/

private lemma even_or_one_eq_add_one (w : Word) (heven : w.toNat % 2 = 0) :
    (w ||| signExtend12 1).toNat = w.toNat + 1 := by
  have h1 : signExtend12 1 = (1#64 : Word) := by decide
  rw [h1]
  have hw := w.isLt
  have hnat_or : (w ||| 1#64).toNat = w.toNat ||| 1 := by rw [BitVec.toNat_or]; rfl
  rw [hnat_or]
  have hn : w.toNat = 2 * (w.toNat / 2) := by omega
  rw [hn]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_or, Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or]
    have h1j : Nat.testBit 1 (j + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 2 ≤ 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := j); omega
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [h1j, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (2 * (w.toNat / 2) + 1) / 2 = (2 * (w.toNat / 2)) / 2 := by omega
    rw [hdiv]

private lemma readBigU_or_one_low {s : State} {q : Nat} (hq_bound : q + 80 < 2 ^ 64)
    (heven : readBigU s q % 2 = 0) :
    let s' := s.setMem (BitVec.ofNat 64 q) (s.getMem (BitVec.ofNat 64 q) ||| signExtend12 1)
    readBigU s' q = readBigU s q + 1 := by
  dsimp only
  have h0_even : (slotLimb s q 0).toNat % 2 = 0 := by
    have hsum : readBigU s q = (slotLimb s q 0).toNat +
        2 ^ 64 * ∑ i ∈ Finset.range 9, (slotLimb s q (i + 1)).toNat * (2 ^ 64) ^ i := by
      unfold readBigU readBigNat
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.add_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ' (2 ^ 64) i]; ring
    rw [hsum] at heven
    have h2 : 2 ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
    omega
  have hmem0 : slotLimb (s.setMem (BitVec.ofNat 64 q) (s.getMem (BitVec.ofNat 64 q) ||| signExtend12 1)) q 0 =
      slotLimb s q 0 ||| signExtend12 1 := by
    simp only [slotLimb, Nat.mul_zero, Nat.add_zero, getMem_setMem_self]
  have hmem_hi : ∀ i < 9,
      slotLimb (s.setMem (BitVec.ofNat 64 q) (s.getMem (BitVec.ofNat 64 q) ||| signExtend12 1)) q (i + 1) =
      slotLimb s q (i + 1) := by
    intro i hi
    unfold slotLimb
    apply getMem_setMem_ne
    apply word_ne_of_toNat_ne
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold readBigU readBigNat
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hhi : ∑ i ∈ Finset.range 9,
      (slotLimb (s.setMem (BitVec.ofNat 64 q) (s.getMem (BitVec.ofNat 64 q) ||| signExtend12 1)) q (i + 1)).toNat * (2 ^ 64) ^ (i + 1) =
      ∑ i ∈ Finset.range 9, (slotLimb s q (i + 1)).toNat * (2 ^ 64) ^ (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hmem_hi i (Finset.mem_range.mp hi)]
  rw [hhi, hmem0, even_or_one_eq_add_one (slotLimb s q 0) h0_even]
  omega

private lemma prefix_bit_step (s : State) (num li bi : Nat) (hli : li < 10) (hbi : bi < 64) :
    readBigU s num / 2 ^ (64 * li + bi) =
      2 * (readBigU s num / 2 ^ (64 * li + (bi + 1))) +
      ((slotLimb s num li).toNat % 2 ^ (bi + 1)) / 2 ^ bi := by
  have hdiv2 : readBigU s num / 2 ^ (64 * li + bi) =
      2 * (readBigU s num / 2 ^ (64 * li + (bi + 1))) +
      (readBigU s num / 2 ^ (64 * li + bi)) % 2 := by
    have hp : 2 ^ (64 * li + (bi + 1)) = 2 ^ (64 * li + bi) * 2 := by
      rw [show 64 * li + (bi + 1) = (64 * li + bi) + 1 by omega, pow_succ]
    rw [hp, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (readBigU s num / 2 ^ (64 * li + bi)) 2
    omega
  rw [hdiv2]
  congr 1
  -- Show (readBigU s num / 2 ^ (64 * li + bi)) % 2 = ((slotLimb s num li).toNat % 2 ^ (bi + 1)) / 2 ^ bi
  have hsplit : readBigU s num = readBigNat s num li +
      (slotLimb s num li).toNat * (2 ^ 64) ^ li +
      (2 ^ 64) ^ (li + 1) * ∑ j ∈ Finset.range (9 - li), (slotLimb s num (li + 1 + j)).toNat * (2 ^ 64) ^ j := by
    unfold readBigU readBigNat
    rw [← Finset.sum_range_add_sum_Ico _ (show li + 1 ≤ 10 by omega)]
    rw [Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hsub : 10 - (li + 1) = 9 - li := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  set T := ∑ j ∈ Finset.range (9 - li), (slotLimb s num (li + 1 + j)).toNat * (2 ^ 64) ^ j
  have hpow_li : (2 ^ 64 : Nat) ^ li = 2 ^ (64 * li) := by rw [← pow_mul]
  have hpow_li1 : (2 ^ 64 : Nat) ^ (li + 1) = 2 ^ (64 * li + bi) * (2 * 2 ^ (63 - bi)) := by
    rw [← pow_mul, ← pow_succ', ← pow_add]
    congr 1; omega
  have hlo : readBigNat s num li < 2 ^ (64 * li) := by
    rw [← hpow_li]; exact readBigNat_lt s num li
  have hpow_split : 2 ^ (64 * li + bi) = 2 ^ (64 * li) * 2 ^ bi := pow_add 2 (64 * li) bi
  have hdiv_all : readBigU s num / 2 ^ (64 * li + bi) =
      (slotLimb s num li).toNat / 2 ^ bi + 2 * (2 ^ (63 - bi) * T) := by
    rw [hsplit, hpow_li, hpow_li1]
    have hrearr : readBigNat s num li + (slotLimb s num li).toNat * 2 ^ (64 * li) +
        2 ^ (64 * li + bi) * (2 * 2 ^ (63 - bi)) * T =
        (readBigNat s num li + (slotLimb s num li).toNat * 2 ^ (64 * li)) +
        2 ^ (64 * li + bi) * (2 * (2 ^ (63 - bi) * T)) := by ring
    rw [hrearr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    congr 1
    rw [hpow_split, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [hdiv_all, Nat.add_mul_mod_self_left]
  -- Now (w / 2^bi) % 2 = (w % 2^(bi+1)) / 2^bi
  set w := (slotLimb s num li).toNat
  have hp1 : 2 ^ (bi + 1) = 2 ^ bi * 2 := pow_succ 2 bi
  have hq : w = (w / 2 ^ (bi + 1)) * 2 ^ (bi + 1) + w % 2 ^ (bi + 1) := by
    rw [mul_comm, Nat.div_add_mod]
  have hdiv_w : w / 2 ^ bi = 2 * (w / 2 ^ (bi + 1)) + (w % 2 ^ (bi + 1)) / 2 ^ bi := by
    conv_lhs => rw [hq, hp1]
    have hrearr : w / (2 ^ bi * 2) * (2 ^ bi * 2) + w % (2 ^ bi * 2) =
        w % (2 ^ bi * 2) + 2 ^ bi * (2 * (w / (2 ^ bi * 2))) := by ring
    rw [hrearr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_comm, ← hp1]
  rw [hdiv_w, Nat.mul_add_mod]
  have hlt2 : (w % 2 ^ (bi + 1)) / 2 ^ bi < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← pow_succ]
    exact Nat.mod_lt w (Nat.two_pow_pos _)
  exact Nat.mod_eq_of_lt hlt2

private lemma two_mul_lt_two_pow_succ {a n : Nat} (h : a < 2 ^ n) : 2 * a < 2 ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left h (by decide)

private lemma lt_two_pow_succ {a n : Nat} (h : a < 2 ^ n) : a < 2 ^ (n + 1) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

/-! ## 1. `bi_udiv(q, rem, num, den)` (PC 344..383): ≤ 252,000 cycles -/

private lemma udiv_bit_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {q rem num den : Nat}
    (hq : ValidSlot regions q) (hrem : ValidSlot regions rem)
    (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqr : SlotDisj q rem) (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    {N D : Nat} (hDpos : 0 < D) (hDlt : D < 2 ^ 639)
    {li bi : Nat} (hli : li < 10) (hbi : bi < 64)
    (s : State) (retIdx : Nat)
    (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr 360)
    (hgp : s.getReg .x3 = pcAddr retIdx)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 q)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 rem)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 num)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 den)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 li)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (((slotLimb s num li).toNat % 2 ^ (bi + 1)) * 2 ^ (63 - bi)))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (bi + 1))
    (hN : readBigU s num = N)
    (hD : readBigU s den = D)
    (hinv_eq : readBigU s q * D + readBigU s rem = N / 2 ^ (64 * li + (bi + 1)))
    (hinv_rem : readBigU s rem < D)
    (hinv_q : readBigU s q < 2 ^ (640 - (64 * li + (bi + 1)))) :
    ∃ t : State,
      RunsLe regions s t 392 ∧
      t.pc = pcAddr 360 ∧
      RegsEqOutside ClobUdiv s t ∧
      MemEqOutsideSlots [q, rem] s t ∧
      t.getReg .x3 = pcAddr retIdx ∧
      t.getReg .x14 = BitVec.ofNat 64 q ∧
      t.getReg .x15 = BitVec.ofNat 64 rem ∧
      t.getReg .x16 = BitVec.ofNat 64 num ∧
      t.getReg .x17 = BitVec.ofNat 64 den ∧
      t.getReg .x29 = BitVec.ofNat 64 li ∧
      t.getReg .x30 = BitVec.ofNat 64 (((slotLimb t num li).toNat % 2 ^ bi) * 2 ^ (64 - bi)) ∧
      t.getReg .x31 = BitVec.ofNat 64 bi ∧
      readBigU t num = N ∧
      readBigU t den = D ∧
      readBigU t q * D + readBigU t rem = N / 2 ^ (64 * li + bi) ∧
      readBigU t rem < D ∧
      readBigU t q < 2 ^ (640 - (64 * li + bi)) := by
  have hltQ := hq.base_lt env
  have hltR := hrem.base_lt env
  have hltN := hnum.base_lt env
  have hltD := hden.base_lt env
  -- PC 360: BEQ x31, x0, 84 (not taken since bi + 1 ≠ 0)
  have hne0 : s.getReg .x31 ≠ s.getReg .x0 := by
    rw [hx31, getReg_x0]; apply word_ne_of_toNat_ne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_ne_zero bi
  have h0 := step_BEQ_notTaken (regions := regions) (s := s) (by decide) hpc decode_360 hne0
  set s1 := s.setPC (pcAddr 361)
  -- PC 361: SRLI x11, x30, 63
  have h1 := step_SRLI (regions := regions) (s := s1) (by decide) rfl decode_361
  set s2 := (s1.setReg .x11 (s1.getReg .x30 >>> 63)).setPC (pcAddr 362)
  -- PC 362: SLLI x30, x30, 1
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_362
  set s3 := (s2.setReg .x30 (s2.getReg .x30 <<< 1)).setPC (pcAddr 363)
  -- PC 363: ADDI x10, x15, 0
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_363
  set s4 := (s3.setReg .x10 (s3.getReg .x15 + signExtend12 0)).setPC (pcAddr 364)
  -- PC 364: JAL x1, 284 (-> PC 435 = bi_shl1, ra = PC 365)
  have h4 := step_JAL (regions := regions) (s := s4) (target := PC_bi_shl1) (by decide) (by decide) rfl decode_364 (by decide)
  set s5 := (s4.setReg .x1 (pcAddr 365)).setPC (pcAddr PC_bi_shl1)
  have hpre1 := (((h0.trans h1).trans h2).trans h3).trans h4
  -- Evaluate bit and shifted x30
  set w := (slotLimb s num li).toNat
  set bit := (w % 2 ^ (bi + 1)) / 2 ^ bi
  have hbit_le : bit ≤ 1 := by
    have hlt : w % 2 ^ (bi + 1) < 2 * 2 ^ bi := by rw [mul_comm, ← pow_succ]; exact Nat.mod_lt w (Nat.two_pow_pos _)
    have : bit < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt
    omega
  have hx30_lt : (w % 2 ^ (bi + 1)) * 2 ^ (63 - bi) < 2 ^ 64 := by
    have h1' : w % 2 ^ (bi + 1) < 2 ^ (bi + 1) := Nat.mod_lt w (Nat.two_pow_pos _)
    calc (w % 2 ^ (bi + 1)) * 2 ^ (63 - bi)
        < 2 ^ (bi + 1) * 2 ^ (63 - bi) := Nat.mul_lt_mul_of_pos_right h1' (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← pow_add, show bi + 1 + (63 - bi) = 64 by omega]
  have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 bit := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx30]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx30_lt, Nat.mod_eq_of_lt (lt_of_le_of_lt hbit_le (by decide)), Nat.shiftRight_eq_div_pow]
    have hp63 : 2 ^ 63 = 2 ^ (63 - bi) * 2 ^ bi := by rw [← pow_add, show (63 - bi) + bi = 63 by omega]
    rw [hp63, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hs5_x30 : s5.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi)) := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx30]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx30_lt,
        Nat.shiftLeft_eq]
    have hlt_next : (w % 2 ^ bi) * 2 ^ (64 - bi) < 2 ^ 64 := by
      calc (w % 2 ^ bi) * 2 ^ (64 - bi)
          < 2 ^ bi * 2 ^ (64 - bi) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt w (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
        _ = 2 ^ 64 := by rw [← pow_add, show bi + (64 - bi) = 64 by omega]
    rw [Nat.mod_eq_of_lt hlt_next]
    have hdecomp : w % 2 ^ (bi + 1) = bit * 2 ^ bi + w % 2 ^ bi := by
      have h1' := Nat.div_add_mod (w % 2 ^ (bi + 1)) (2 ^ bi)
      have hmod : (w % 2 ^ (bi + 1)) % 2 ^ bi = w % 2 ^ bi :=
        Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 (by omega))
      rw [hmod] at h1'; dsimp only [bit]; rw [mul_comm]; exact h1'.symm
    have hp1 : 2 ^ (63 - bi) * 2 ^ 1 = 2 ^ (64 - bi) := by
      rw [← pow_add, show 63 - bi + 1 = 64 - bi by omega]
    have hp2 : 2 ^ bi * 2 ^ (64 - bi) = 2 ^ 64 := by
      rw [← pow_add, show bi + (64 - bi) = 64 by omega]
    rw [hdecomp, mul_assoc, hp1, add_mul, mul_assoc, hp2, Nat.mul_add_mod_of_lt hlt_next]
  have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 rem := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx15]
    exact addr_add_zero rem (by omega)
  have hs5_ra : s5.getReg .x1 = pcAddr 365 := by
    simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hreg_s5 : RegsEqOutside ClobUdiv s s5 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h30 : r ≠ .x30 := fun h => hr (by subst h; decide)
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h1,
      getReg_setReg_ne _ _ h10, getReg_setReg_ne _ _ h30, getReg_setReg_ne _ _ h11]
  have hmem_s5 : MemEq s s5 := fun _ => by simp only [s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  -- Call bi_shl1(rem, bit)
  obtain ⟨s6, hshl_rem, hpc6, hreg6, hmem6, hrem6⟩ :=
    bi_shl1_spec env hrem hbit_le (by decide) rfl hs5_ra hs5_x10 hs5_x11
  have hrem6_eq : readBigU s6 rem = 2 * readBigU s rem + bit := by
    have hlt_rem : 2 * readBigU s rem + bit < 2 ^ 640 := by
      have h1' : 2 * readBigU s rem + bit < 2 * D := by
        have h1a : readBigU s rem + 1 ≤ D := hinv_rem
        have h1b : 2 * (readBigU s rem + 1) ≤ 2 * D := Nat.mul_le_mul_left 2 h1a
        have h1c : 2 * readBigU s rem + bit < 2 * (readBigU s rem + 1) := by
          have := hbit_le; clear hDlt hinv_q hinv_eq hrem6; omega
        exact lt_of_lt_of_le h1c h1b
      exact lt_trans h1' (two_mul_lt_two_pow_succ hDlt)
    have h5eq : readBigU s5 rem = readBigU s rem := readBigU_eq_of_limbs fun _ _ => hmem_s5 _
    rw [hrem6, h5eq, Nat.mod_eq_of_lt hlt_rem]
  have hmem_s6 : MemEqOutsideSlots [q, rem] s s6 :=
    (MemEqOutsideSlots.ofMemEq hmem_s5).trans (MemEqOutsideSlots.ofSingle (by simp) hmem6)
  have hreg_s6 : RegsEqOutside ClobUdiv s s6 :=
    hreg_s5.trans (hreg6.mono ClobLeaf_sub_Udiv)
  -- Preserved regs in s6 (a4..a7, t4..t6, gp)
  have hs6_x14 : s6.getReg .x14 = BitVec.ofNat 64 q := by
    rw [hreg6 .x14 (by decide)]; simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx14]
  have hs6_x15 : s6.getReg .x15 = BitVec.ofNat 64 rem := by
    rw [hreg6 .x15 (by decide)]; simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx15]
  have hs6_x16 : s6.getReg .x16 = BitVec.ofNat 64 num := by
    rw [hreg6 .x16 (by decide)]; simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16]
  have hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 den := by
    rw [hreg6 .x17 (by decide)]; simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx17]
  have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 li := by
    rw [hreg6 .x29 (by decide)]; simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx29]
  have hs6_x30 : s6.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi)) := by
    rw [hreg6 .x30 (by decide), hs5_x30]
  have hs6_x31 : s6.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
    rw [hreg6 .x31 (by decide)]; simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx31]
  -- PC 365..367: bi_shl1(q, 0)
  have h5 := step_ADDI (regions := regions) (s := s6) (by decide) hpc6 decode_365
  set s7 := (s6.setReg .x10 (s6.getReg .x14 + signExtend12 0)).setPC (pcAddr 366)
  have h6 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_366
  set s8 := (s7.setReg .x11 (s7.getReg .x0 + signExtend12 0)).setPC (pcAddr 367)
  have h7 := step_JAL (regions := regions) (s := s8) (target := PC_bi_shl1) (by decide) (by decide) rfl decode_367 (by decide)
  set s9 := (s8.setReg .x1 (pcAddr 368)).setPC (pcAddr PC_bi_shl1)
  have hpre2 := (h5.trans h6).trans h7
  have hs9_ra : s9.getReg .x1 = pcAddr 368 := by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs9_x10 : s9.getReg .x10 = BitVec.ofNat 64 q := by
    simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_x14]
    exact addr_add_zero q (by omega)
  have hs9_x11 : s9.getReg .x11 = BitVec.ofNat 64 0 := by
    simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hreg_s69 : RegsEqOutside ClobUdiv s6 s9 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s9, s8, s7, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
  have hmem_s69 : MemEq s6 s9 := fun _ => by simp only [s9, s8, s7, getMem_setPC, getMem_setReg]
  obtain ⟨s10, hshl_q, hpc10, hreg10, hmem10, hq10⟩ :=
    bi_shl1_spec env hq (by decide) (by decide) rfl hs9_ra hs9_x10 hs9_x11
  have hq_before : readBigU s9 q = readBigU s q := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem_s69 _]
    exact readBigU_frame (by omega) (by rcases hqr with h' | h' <;> omega) hmem6 |>.trans
      (readBigU_eq_of_limbs fun _ _ => hmem_s5 _)
  have hq10_lt : 2 * readBigU s q < 2 ^ (640 - (64 * li + bi)) := by
    have heq_exp : 640 - (64 * li + bi) = (640 - (64 * li + (bi + 1))) + 1 := by omega
    rw [heq_exp, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hinv_q (by decide)
  have hq10_lt640 : 2 * readBigU s q < 2 ^ 640 := by
    have hle : 2 ^ (640 - (64 * li + bi)) ≤ 2 ^ 640 := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hq10_lt hle
  have hq10_eq : readBigU s10 q = 2 * readBigU s q := by
    rw [hq10, hq_before, Nat.add_zero, Nat.mod_eq_of_lt hq10_lt640]
  have hrem10_eq : readBigU s10 rem = 2 * readBigU s rem + bit := by
    rw [readBigU_frame (by omega) (by rcases hqr.symm with h' | h' <;> omega) hmem10,
        readBigU_eq_of_limbs fun _ _ => hmem_s69 _, hrem6_eq]
  have hmem_s10 : MemEqOutsideSlots [q, rem] s s10 :=
    (hmem_s6.trans (MemEqOutsideSlots.ofMemEq hmem_s69)).trans (MemEqOutsideSlots.ofSingle (by simp) hmem10)
  have hreg_s10 : RegsEqOutside ClobUdiv s s10 :=
    (hreg_s6.trans hreg_s69).trans (hreg10.mono ClobLeaf_sub_Udiv)
  have hs10_x14 : s10.getReg .x14 = BitVec.ofNat 64 q := by
    rw [hreg10 .x14 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x14]
  have hs10_x15 : s10.getReg .x15 = BitVec.ofNat 64 rem := by
    rw [hreg10 .x15 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x15]
  have hs10_x16 : s10.getReg .x16 = BitVec.ofNat 64 num := by
    rw [hreg10 .x16 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x16]
  have hs10_x17 : s10.getReg .x17 = BitVec.ofNat 64 den := by
    rw [hreg10 .x17 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x17]
  have hs10_x29 : s10.getReg .x29 = BitVec.ofNat 64 li := by
    rw [hreg10 .x29 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x29]
  have hs10_x30 : s10.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi)) := by
    rw [hreg10 .x30 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x30]
  have hs10_x31 : s10.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
    rw [hreg10 .x31 (by decide)]; simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x31]
  -- PC 368..370: bi_ult(rem, den)
  have h8 := step_ADDI (regions := regions) (s := s10) (by decide) hpc10 decode_368
  set s11 := (s10.setReg .x10 (s10.getReg .x15 + signExtend12 0)).setPC (pcAddr 369)
  have h9 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_369
  set s12 := (s11.setReg .x11 (s11.getReg .x17 + signExtend12 0)).setPC (pcAddr 370)
  have h10 := step_JAL (regions := regions) (s := s12) (target := PC_bi_ult) (by decide) (by decide) rfl decode_370 (by decide)
  set s13 := (s12.setReg .x1 (pcAddr 371)).setPC (pcAddr PC_bi_ult)
  have hpre3 := (h8.trans h9).trans h10
  have hs13_ra : s13.getReg .x1 = pcAddr 371 := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs13_x10 : s13.getReg .x10 = BitVec.ofNat 64 rem := by
    simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs10_x15]
    exact addr_add_zero rem (by omega)
  have hs13_x11 : s13.getReg .x11 = BitVec.ofNat 64 den := by
    simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs10_x17]
    exact addr_add_zero den (by omega)
  have hreg_s1013 : RegsEqOutside ClobUdiv s10 s13 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s13, s12, s11, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
  have hmem_s1013 : MemEq s10 s13 := fun _ => by simp only [s13, s12, s11, getMem_setPC, getMem_setReg]
  obtain ⟨s14, hult, hpc14, hreg14, hmem14, hcmp14⟩ :=
    bi_ult_spec env hrem hden (by decide) rfl hs13_ra hs13_x10 hs13_x11
  have hmem_s14 : MemEqOutsideSlots [q, rem] s s14 :=
    (hmem_s10.trans (MemEqOutsideSlots.ofMemEq hmem_s1013)).trans (MemEqOutsideSlots.ofMemEq hmem14)
  have hreg_s14 : RegsEqOutside ClobUdiv s s14 :=
    (hreg_s10.trans hreg_s1013).trans (hreg14.mono ClobLeaf_sub_Udiv)
  have hs14_x14 : s14.getReg .x14 = BitVec.ofNat 64 q := by
    rw [hreg14 .x14 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x14]
  have hs14_x15 : s14.getReg .x15 = BitVec.ofNat 64 rem := by
    rw [hreg14 .x15 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x15]
  have hs14_x16 : s14.getReg .x16 = BitVec.ofNat 64 num := by
    rw [hreg14 .x16 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x16]
  have hs14_x17 : s14.getReg .x17 = BitVec.ofNat 64 den := by
    rw [hreg14 .x17 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x17]
  have hs14_x29 : s14.getReg .x29 = BitVec.ofNat 64 li := by
    rw [hreg14 .x29 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x29]
  have hs14_x30 : s14.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi)) := by
    rw [hreg14 .x30 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x30]
  have hs14_x31 : s14.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
    rw [hreg14 .x31 (by decide)]; simp only [s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x31]
  have hD13 : readBigU s13 den = D := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem_s1013 _,
        readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqd.symm; exact hrd.symm) hmem_s10, hD]
  have hrem13 : readBigU s13 rem = 2 * readBigU s rem + bit := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem_s1013 _, hrem10_eq]
  have hq14 : readBigU s14 q = 2 * readBigU s q := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem14 _, readBigU_eq_of_limbs fun _ _ => hmem_s1013 _, hq10_eq]
  have hrem14 : readBigU s14 rem = 2 * readBigU s rem + bit := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem14 _, hrem13]
  have hD14 : readBigU s14 den = D := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem14 _, hD13]
  have hrun_to14 := ((((hpre1.trans hshl_rem).trans hpre2).trans hshl_q).trans hpre3).trans hult
  have hpref_step := prefix_bit_step s num li bi hli hbi
  rw [hN] at hpref_step
  -- Branch at PC 371: BNE x10, x0, 32 (-> PC 379 = udiv_skip_sub)
  by_cases hlt_rem : 2 * readBigU s rem + bit < D
  · -- Branch taken: skip sub!
    have hcmp1 : s14.getReg .x10 = 1 := by rw [hcmp14, hrem13, hD13, if_pos hlt_rem]
    have hbr := step_BNE_taken (regions := regions) (s := s14) (target := 379) (by decide) (by decide) hpc14 decode_371 (by decide)
      (by rw [hcmp1, getReg_x0]; decide)
    set s15 := s14.setPC (pcAddr 379)
    have h11 := step_ADDI (regions := regions) (s := s15) (by decide) rfl decode_379
    set s16 := (s15.setReg .x31 (s15.getReg .x31 + signExtend12 (-1))).setPC (pcAddr 380)
    have h12 := step_JAL (regions := regions) (s := s16) (target := 360) (by decide) (by decide) rfl decode_380 (by decide)
    set t := (s16.setReg .x0 (pcAddr 381)).setPC (pcAddr 360)
    have ht_eq : t = s16.setPC (pcAddr 360) := rfl
    have ht_x31 : t.getReg .x31 = BitVec.ofNat 64 bi := by
      simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_x31]
      have hneg1 : signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
      rw [hneg1]; apply BitVec.eq_of_toNat_eq
      have h1' : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1',
          Nat.mod_eq_of_lt (show bi + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show bi < 2 ^ 64 by omega)]
      omega
    have hreg_t : RegsEqOutside ClobUdiv s t := by
      intro r hr
      have h31 : r ≠ .x31 := fun h => hr (by subst h; decide)
      simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_ne _ _ h31]
      exact hreg_s14 r hr
    have hmem_t : MemEqOutsideSlots [q, rem] s t := by
      have hm14t : MemEq s14 t := fun _ => by simp only [ht_eq, s16, s15, getMem_setPC, getMem_setReg]
      exact hmem_s14.trans (MemEqOutsideSlots.ofMemEq hm14t)
    have hlimb_t : slotLimb t num li = slotLimb s num li :=
      slotLimb_frame_slots (by omega) hli (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqn.symm; exact hrn.symm) hmem_t
    have hN_t : readBigU t num = N := by
      rw [readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqn.symm; exact hrn.symm) hmem_t, hN]
    have hD_t : readBigU t den = D := by
      rw [readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqd.symm; exact hrd.symm) hmem_t, hD]
    have hq_t : readBigU t q = 2 * readBigU s q := by
      rw [show readBigU t q = readBigU s14 q from rfl, hq14]
    have hrem_t : readBigU t rem = 2 * readBigU s rem + bit := by
      rw [show readBigU t rem = readBigU s14 rem from rfl, hrem14]
    refine ⟨t, (((hrun_to14.trans hbr).trans h11).trans h12).weaken (by omega), rfl, hreg_t, hmem_t,
      by rw [hreg_t .x3 (by decide), hgp],
      by simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x14],
      by simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x15],
      by simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x16],
      by simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x17],
      by simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x29],
      by dsimp only [w] at hs14_x30; rw [hlimb_t]; simp only [ht_eq, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x30],
      ht_x31, hN_t, hD_t, ?_, ?_, ?_⟩
    · rw [hq_t, hrem_t, hpref_step, ← hinv_eq]; dsimp only [bit, w]; ring
    · rw [hrem_t]; exact hlt_rem
    · rw [hq_t]; exact hq10_lt
  · -- Branch not taken: rem := rem - den, q[0] |= 1
    have hge_rem : D ≤ 2 * readBigU s rem + bit := Nat.le_of_not_lt hlt_rem
    have hcmp0 : s14.getReg .x10 = 0 := by rw [hcmp14, hrem13, hD13, if_neg hlt_rem]
    have hbr := step_BNE_notTaken (regions := regions) (s := s14) (by decide) hpc14 decode_371 (by rw [hcmp0, getReg_x0])
    set s15 := s14.setPC (pcAddr 372)
    have h11 := step_ADDI (regions := regions) (s := s15) (by decide) rfl decode_372
    set s16 := (s15.setReg .x10 (s15.getReg .x15 + signExtend12 0)).setPC (pcAddr 373)
    have h12 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_373
    set s17 := (s16.setReg .x11 (s16.getReg .x15 + signExtend12 0)).setPC (pcAddr 374)
    have h13 := step_ADDI (regions := regions) (s := s17) (by decide) rfl decode_374
    set s18 := (s17.setReg .x12 (s17.getReg .x17 + signExtend12 0)).setPC (pcAddr 375)
    have h14 := step_JAL (regions := regions) (s := s18) (target := PC_bi_sub) (by decide) (by decide) rfl decode_375 (by decide)
    set s19 := (s18.setReg .x1 (pcAddr 376)).setPC (pcAddr PC_bi_sub)
    have hpre4 := (((hbr.trans h11).trans h12).trans h13).trans h14
    have hs19_ra : s19.getReg .x1 = pcAddr 376 := by simp only [s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs19_x10 : s19.getReg .x10 = BitVec.ofNat 64 rem := by
      simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_x15]
      exact addr_add_zero rem (by omega)
    have hs19_x11 : s19.getReg .x11 = BitVec.ofNat 64 rem := by
      simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_x15]
      exact addr_add_zero rem (by omega)
    have hs19_x12 : s19.getReg .x12 = BitVec.ofNat 64 den := by
      simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_x17]
      exact addr_add_zero den (by omega)
    have hreg_s1419 : RegsEqOutside ClobUdiv s14 s19 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s1419 : MemEq s14 s19 := fun _ => by simp only [s19, s18, s17, s16, s15, getMem_setPC, getMem_setReg]
    obtain ⟨s20, hsub, hpc20, hreg20, hmem20, hrem20⟩ :=
      bi_sub_spec env hrem hrem hden (SlotAliasOrDisj.refl rem) (SlotAliasOrDisj.ofDisj hrd) (by decide)
        rfl hs19_ra hs19_x10 hs19_x11 hs19_x12
    have hrem20_eq : readBigU s20 rem = 2 * readBigU s rem + bit - D := by
      have hrem19 : readBigU s19 rem = 2 * readBigU s rem + bit := by
        rw [readBigU_eq_of_limbs fun _ _ => hmem_s1419 _, hrem14]
      have hD19 : readBigU s19 den = D := by
        rw [readBigU_eq_of_limbs fun _ _ => hmem_s1419 _, hD14]
      rw [hrem20, hrem19, hD19]
      have hlt_sub : 2 * readBigU s rem + bit - D < D := by
        have h1a : 2 * readBigU s rem + bit < 2 * D := by
          have := hinv_rem; have := hbit_le; clear hDlt hinv_q hinv_eq hrem20 hrem6; omega
        clear hDlt hinv_q hinv_eq hrem20 hrem6; omega
      have hlt_640 : 2 * readBigU s rem + bit - D < 2 ^ 640 :=
        lt_two_pow_succ (lt_trans hlt_sub hDlt)
      have hadd_sub : 2 ^ 640 + (2 * readBigU s rem + bit) - D = 2 ^ 640 + (2 * readBigU s rem + bit - D) := by
        exact Nat.add_sub_assoc hge_rem (2 ^ 640)
      rw [hadd_sub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_640]
    have hmem_s20 : MemEqOutsideSlots [q, rem] s s20 :=
      (hmem_s14.trans (MemEqOutsideSlots.ofMemEq hmem_s1419)).trans (MemEqOutsideSlots.ofSingle (by simp) hmem20)
    have hreg_s20 : RegsEqOutside ClobUdiv s s20 :=
      (hreg_s14.trans hreg_s1419).trans (hreg20.mono ClobLeaf_sub_Udiv)
    have hs20_x14 : s20.getReg .x14 = BitVec.ofNat 64 q := by
      rw [hreg20 .x14 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x14]
    have hs20_x15 : s20.getReg .x15 = BitVec.ofNat 64 rem := by
      rw [hreg20 .x15 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x15]
    have hs20_x16 : s20.getReg .x16 = BitVec.ofNat 64 num := by
      rw [hreg20 .x16 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x16]
    have hs20_x17 : s20.getReg .x17 = BitVec.ofNat 64 den := by
      rw [hreg20 .x17 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x17]
    have hs20_x29 : s20.getReg .x29 = BitVec.ofNat 64 li := by
      rw [hreg20 .x29 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x29]
    have hs20_x30 : s20.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi)) := by
      rw [hreg20 .x30 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x30]
    have hs20_x31 : s20.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
      rw [hreg20 .x31 (by decide)]; simp only [s19, s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x31]
    -- PC 376..380: LD x5, x14, 0; ORI x5, x5, 1; SD x14, x5, 0; ADDI x31, x31, -1; JAL x0, -80
    have haccQ_r := hq.limb_access env (i := 0) (by decide) false
    have haccQ_w := hq.limb_access env (i := 0) (by decide) true
    have haddrQ : s20.getReg .x14 + signExtend12 0 = BitVec.ofNat 64 q := by
      rw [hs20_x14]; exact addr_add_zero q (by omega)
    have h15 := step_LD (regions := regions) (s := s20) (by decide) hpc20 decode_376
      (by rw [haddrQ]; simpa using haccQ_r.2.1) (by rw [haddrQ]; simpa using haccQ_r.2.2.1) (by rw [haddrQ]; simpa using haccQ_r.2.2.2)
    set s21 := (s20.setReg .x5 (s20.getMem (s20.getReg .x14 + signExtend12 0))).setPC (pcAddr 377)
    have h16 := step_ORI (regions := regions) (s := s21) (by decide) rfl decode_377
    set s22 := (s21.setReg .x5 (s21.getReg .x5 ||| signExtend12 1)).setPC (pcAddr 378)
    have hs22_addrQ : s22.getReg .x14 + signExtend12 0 = BitVec.ofNat 64 q := by
      simp only [s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; exact haddrQ
    have h17 := step_SD (regions := regions) (s := s22) (by decide) rfl decode_378
      (by rw [hs22_addrQ]; simpa using haccQ_w.2.1) (by rw [hs22_addrQ]; simpa using haccQ_w.2.2.1) (by rw [hs22_addrQ]; simpa using haccQ_w.2.2.2)
    set s23 := (s22.setMem (s22.getReg .x14 + signExtend12 0) (s22.getReg .x5)).setPC (pcAddr 379)
    have h18 := step_ADDI (regions := regions) (s := s23) (by decide) rfl decode_379
    set s24 := (s23.setReg .x31 (s23.getReg .x31 + signExtend12 (-1))).setPC (pcAddr 380)
    have h19 := step_JAL (regions := regions) (s := s24) (target := 360) (by decide) (by decide) rfl decode_380 (by decide)
    set t := (s24.setReg .x0 (pcAddr 381)).setPC (pcAddr 360)
    have ht_eq : t = s24.setPC (pcAddr 360) := rfl
    have hpost := (((h15.trans h16).trans h17).trans h18).trans h19
    have hs22_x5 : s22.getReg .x5 = s20.getMem (BitVec.ofNat 64 q) ||| signExtend12 1 := by
      simp only [s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrQ]
    have hq20 : readBigU s20 q = 2 * readBigU s q := by
      rw [readBigU_frame (by omega) (by rcases hqr with h' | h' <;> omega) hmem20,
          readBigU_eq_of_limbs fun _ _ => hmem_s1419 _, hq14]
    have hmem_s20t : MemEqOutside q (q + 80) s20 t := by
      intro addr ha_out
      simp only [ht_eq, s24, s23, getMem_setPC, getMem_setReg, hs22_addrQ]
      rw [getMem_setMem_ne _ _ (by
        apply word_ne_of_toNat_ne; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [s22, s21, getMem_setPC, getMem_setReg]
    have hmem_t : MemEqOutsideSlots [q, rem] s t :=
      hmem_s20.trans (MemEqOutsideSlots.ofSingle (by simp) hmem_s20t)
    have hreg_t : RegsEqOutside ClobUdiv s t := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h31 : r ≠ .x31 := fun h => hr (by subst h; decide)
      simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ h31, getReg_setReg_ne _ _ h5]
      exact hreg_s20 r hr
    have ht_x31 : t.getReg .x31 = BitVec.ofNat 64 bi := by
      simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_x31]
      have hneg1 : signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
      rw [hneg1]; apply BitVec.eq_of_toNat_eq
      have h1' : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1',
          Nat.mod_eq_of_lt (show bi + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show bi < 2 ^ 64 by omega)]
      omega
    have hq_t : readBigU t q = 2 * readBigU s q + 1 := by
      have heq_mem : ∀ a, t.getMem a = (s20.setMem (BitVec.ofNat 64 q) (s20.getMem (BitVec.ofNat 64 q) ||| signExtend12 1)).getMem a := by
        intro a
        simp only [ht_eq, s24, s23, getMem_setPC, getMem_setReg, hs22_addrQ, hs22_x5, getMem_setMem_eq]
        split <;> simp [s22, s21]
      rw [readBigU_eq_of_limbs (s2 := s20.setMem (BitVec.ofNat 64 q) (s20.getMem (BitVec.ofNat 64 q) ||| signExtend12 1))
            (fun i _ => heq_mem _)]
      rw [readBigU_or_one_low (by omega) (by rw [hq20]; omega), hq20]
    have hrem_t : readBigU t rem = 2 * readBigU s rem + bit - D := by
      rw [readBigU_frame (by omega) (by rcases hqr.symm with h' | h' <;> omega) hmem_s20t, hrem20_eq]
    have hlimb_t : slotLimb t num li = slotLimb s num li :=
      slotLimb_frame_slots (by omega) hli (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqn.symm; exact hrn.symm) hmem_t
    have hN_t : readBigU t num = N := by
      rw [readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqn.symm; exact hrn.symm) hmem_t, hN]
    have hD_t : readBigU t den = D := by
      rw [readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqd.symm; exact hrd.symm) hmem_t, hD]
    have hq_t_lt : 2 * readBigU s q + 1 < 2 ^ (640 - (64 * li + bi)) := by
      have heq_exp : 640 - (64 * li + bi) = (640 - (64 * li + (bi + 1))) + 1 := by omega
      rw [heq_exp, pow_succ']
      have hle : readBigU s q + 1 ≤ 2 ^ (640 - (64 * li + (bi + 1))) := hinv_q
      have hmul := Nat.mul_le_mul_left 2 hle
      omega
    refine ⟨t, (((hrun_to14.trans hpre4).trans hsub).trans hpost).weaken (by omega), rfl, hreg_t, hmem_t,
      by rw [hreg_t .x3 (by decide), hgp],
      by simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x14],
      by simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x15],
      by simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x16],
      by simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x17],
      by simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x29],
      by dsimp only [w] at hs20_x30; rw [hlimb_t]; simp only [ht_eq, s24, s23, s22, s21, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x30],
      ht_x31, hN_t, hD_t, ?_, ?_, ?_⟩
    · rw [hq_t, hrem_t, hpref_step, ← hinv_eq]; dsimp only [bit, w]
      have h1' : (2 * readBigU s q + 1) * D + (2 * readBigU s rem + (w % 2 ^ (bi + 1)) / 2 ^ bi - D) =
          2 * (readBigU s q * D) + D + (2 * readBigU s rem + (w % 2 ^ (bi + 1)) / 2 ^ bi - D) := by ring
      rw [h1', Nat.add_assoc, Nat.add_sub_of_le hge_rem]; ring
    · rw [hrem_t]; omega
    · rw [hq_t]; exact hq_t_lt

private lemma udiv_bit_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {q rem num den : Nat}
    (hq : ValidSlot regions q) (hrem : ValidSlot regions rem)
    (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqr : SlotDisj q rem) (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    {N D : Nat} (hDpos : 0 < D) (hDlt : D < 2 ^ 639)
    {li : Nat} (hli : li < 10) :
    ∀ (bi : Nat), bi ≤ 64 → ∀ (s : State) (retIdx : Nat),
      retIdx < 2 ^ 40 →
      s.pc = pcAddr 360 →
      s.getReg .x3 = pcAddr retIdx →
      s.getReg .x14 = BitVec.ofNat 64 q →
      s.getReg .x15 = BitVec.ofNat 64 rem →
      s.getReg .x16 = BitVec.ofNat 64 num →
      s.getReg .x17 = BitVec.ofNat 64 den →
      s.getReg .x29 = BitVec.ofNat 64 li →
      s.getReg .x30 = BitVec.ofNat 64 (((slotLimb s num li).toNat % 2 ^ bi) * 2 ^ (64 - bi)) →
      s.getReg .x31 = BitVec.ofNat 64 bi →
      readBigU s num = N →
      readBigU s den = D →
      readBigU s q * D + readBigU s rem = N / 2 ^ (64 * li + bi) →
      readBigU s rem < D →
      readBigU s q < 2 ^ (640 - (64 * li + bi)) →
      ∃ t : State,
        RunsLe regions s t (392 * bi + 1) ∧
        t.pc = pcAddr 381 ∧
        RegsEqOutside ClobUdiv s t ∧
        MemEqOutsideSlots [q, rem] s t ∧
        t.getReg .x3 = pcAddr retIdx ∧
        t.getReg .x14 = BitVec.ofNat 64 q ∧
        t.getReg .x15 = BitVec.ofNat 64 rem ∧
        t.getReg .x16 = BitVec.ofNat 64 num ∧
        t.getReg .x17 = BitVec.ofNat 64 den ∧
        t.getReg .x29 = BitVec.ofNat 64 li ∧
        readBigU t num = N ∧
        readBigU t den = D ∧
        readBigU t q * D + readBigU t rem = N / 2 ^ (64 * li) ∧
        readBigU t rem < D ∧
        readBigU t q < 2 ^ (640 - 64 * li)
  | 0, _, s, retIdx, hret, hpc, hgp, hx14, hx15, hx16, hx17, hx29, _, hx31, hN, hD, hinv_eq, hinv_rem, hinv_q => by
    have h0 := step_BEQ_taken (regions := regions) (s := s) (target := 381) (by decide) (by decide) hpc decode_360 (by decide)
      (by rw [hx31, getReg_x0]; rfl)
    set t := s.setPC (pcAddr 381)
    have hread : ∀ b, readBigU t b = readBigU s b := fun _ => rfl
    exact ⟨t, h0, rfl, (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideSlots.refl _ _).setPC_right,
      by simp only [t, getReg_setPC, hgp], by simp only [t, getReg_setPC, hx14],
      by simp only [t, getReg_setPC, hx15], by simp only [t, getReg_setPC, hx16],
      by simp only [t, getReg_setPC, hx17], by simp only [t, getReg_setPC, hx29],
      (hread num).trans hN, (hread den).trans hD,
      by rw [hread q, hread rem]; simpa using hinv_eq,
      (hread rem).trans_lt hinv_rem,
      by rw [hread q]; simpa using hinv_q⟩
  | bi + 1, hbi, s, retIdx, hret, hpc, hgp, hx14, hx15, hx16, hx17, hx29, hx30, hx31, hN, hD, hinv_eq, hinv_rem, hinv_q => by
    have hstep_x30 : s.getReg .x30 = BitVec.ofNat 64 (((slotLimb s num li).toNat % 2 ^ (bi + 1)) * 2 ^ (63 - bi)) := by
      have : 64 - (bi + 1) = 63 - bi := by omega
      rwa [← this]
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hgp1, hx14_1, hx15_1, hx16_1, hx17_1, hx29_1, hx30_1, hx31_1,
            hN1, hD1, hinv_eq1, hinv_rem1, hinv_q1⟩ :=
      udiv_bit_step env hq hrem hnum hden hqr hqn hqd hrn hrd hDpos hDlt hli (by omega)
        s retIdx hret hpc hgp hx14 hx15 hx16 hx17 hx29 hstep_x30 hx31 hN hD hinv_eq hinv_rem hinv_q
    obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hgp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
            hN_t, hD_t, hinv_eq_t, hinv_rem_t, hinv_q_t⟩ :=
      udiv_bit_loop env hq hrem hnum hden hqr hqn hqd hrn hrd hDpos hDlt hli bi (by omega)
        s1 retIdx hret hpc1 hgp1 hx14_1 hx15_1 hx16_1 hx17_1 hx29_1 hx30_1 hx31_1 hN1 hD1 hinv_eq1 hinv_rem1 hinv_q1
    exact ⟨t, (hstep.trans hrec).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmem1.trans hmem_t,
      hgp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t, hN_t, hD_t, hinv_eq_t, hinv_rem_t, hinv_q_t⟩

private lemma udiv_limb_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {q rem num den : Nat}
    (hq : ValidSlot regions q) (hrem : ValidSlot regions rem)
    (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqr : SlotDisj q rem) (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    {N D : Nat} (hDpos : 0 < D) (hDlt : D < 2 ^ 639) :
    ∀ (cnt : Nat), cnt ≤ 10 → ∀ (s : State) (retIdx : Nat),
      retIdx < 2 ^ 40 →
      s.pc = pcAddr 355 →
      s.getReg .x3 = pcAddr retIdx →
      s.getReg .x14 = BitVec.ofNat 64 q →
      s.getReg .x15 = BitVec.ofNat 64 rem →
      s.getReg .x16 = BitVec.ofNat 64 num →
      s.getReg .x17 = BitVec.ofNat 64 den →
      s.getReg .x29 = (if cnt = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (cnt - 1)) →
      readBigU s num = N →
      readBigU s den = D →
      readBigU s q * D + readBigU s rem = N / 2 ^ (64 * cnt) →
      readBigU s rem < D →
      readBigU s q < 2 ^ (640 - 64 * cnt) →
      ∃ t : State,
        RunsLe regions s t (25100 * cnt + 2) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobUdiv s t ∧
        MemEqOutsideSlots [q, rem] s t ∧
        readBigU t q * D + readBigU t rem = N ∧
        readBigU t rem < D
  | 0, _, s, retIdx, hret, hpc, hgp, _, _, _, _, hx29, _, _, hinv_eq, hinv_rem, _ => by
    have hslt : BitVec.slt (s.getReg .x29) (s.getReg .x0) = true := by
      rw [hx29, if_pos rfl, getReg_x0]; decide
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 383) (by decide) (by decide) hpc decode_355 (by decide) hslt
    set s1 := s.setPC (pcAddr 383)
    have h1 := step_JALR_ret (regions := regions) (s := s1) (by decide) hret rfl decode_383 hgp
    set t := s1.setPC (pcAddr retIdx)
    have hread : ∀ b, readBigU t b = readBigU s b := fun _ => rfl
    refine ⟨t, (h0.trans h1).weaken (by omega), rfl,
      ((RegsEqOutside.refl _ _).setPC_right).setPC_right,
      ((MemEqOutsideSlots.refl _ _).setPC_right).setPC_right, ?_, (hread rem).trans_lt hinv_rem⟩
    rw [hread q, hread rem]; simpa using hinv_eq
  | li + 1, hle, s, retIdx, hret, hpc, hgp, hx14, hx15, hx16, hx17, hx29, hN, hD, hinv_eq, hinv_rem, hinv_q => by
    have hltN := hnum.base_lt env
    have hli : li < 10 := by omega
    have hx29' : s.getReg .x29 = BitVec.ofNat 64 li := by simpa using hx29
    have hslt : BitVec.slt (s.getReg .x29) (s.getReg .x0) = false := by
      rw [hx29', getReg_x0, BitVec.slt_eq_decide]
      have h0 : (0 : Word).toInt = 0 := rfl
      rw [h0, decide_eq_false_iff_not, not_lt, BitVec.toInt_eq_toNat_cond,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show li < 2 ^ 64 by omega), if_pos (by omega)]
      exact Int.natCast_nonneg _
    have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_355 hslt
    set s1 := s.setPC (pcAddr 356)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_356
    set s2 := (s1.setReg .x5 (s1.getReg .x29 <<< 3)).setPC (pcAddr 357)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_357
    set s3 := (s2.setReg .x5 (s2.getReg .x16 + s2.getReg .x5)).setPC (pcAddr 358)
    have haccN := hnum.limb_access env hli false
    have hs3_addrN : s3.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (num + 8 * li) := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx16, hx29']
      have hsh : BitVec.ofNat 64 li <<< 3 = BitVec.ofNat 64 (8 * li) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsh, addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_358
      (by rw [hs3_addrN]; exact haccN.2.1) (by rw [hs3_addrN]; exact haccN.2.2.1) (by rw [hs3_addrN]; exact haccN.2.2.2)
    set s4 := (s3.setReg .x30 (s3.getMem (s3.getReg .x5 + signExtend12 0))).setPC (pcAddr 359)
    have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_359
    set s5 := (s4.setReg .x31 (s4.getReg .x0 + signExtend12 64)).setPC (pcAddr 360)
    have hpre := (((h0.trans h1).trans h2).trans h3).trans h4
    have hreg_s5 : RegsEqOutside ClobUdiv s s5 := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      have h31 : r ≠ .x31 := fun h => hr (by subst h; decide)
      simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h31, getReg_setReg_ne _ _ h30, getReg_setReg_ne _ _ h5]
    have hmem_s5 : MemEq s s5 := fun _ => by simp only [s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hs5_x30 : s5.getReg .x30 = BitVec.ofNat 64 (((slotLimb s5 num li).toNat % 2 ^ 64) * 2 ^ (64 - 64)) := by
      have hlimb5 : s5.getReg .x30 = slotLimb s5 num li := by
        have h4_30 : s4.getReg .x30 = s3.getMem (s3.getReg .x5 + signExtend12 0) := by
          simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
        have h5_30 : s5.getReg .x30 = s4.getReg .x30 := by
          simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
        rw [h5_30, h4_30, hs3_addrN]
        have hm : s3.getMem (BitVec.ofNat 64 (num + 8 * li)) = s5.getMem (BitVec.ofNat 64 (num + 8 * li)) := by
          simp only [s5, s4, getMem_setPC, getMem_setReg]
        rw [hm]; rfl
      rw [hlimb5, Nat.mod_eq_of_lt (slotLimb s5 num li).isLt, Nat.sub_self, pow_zero, mul_one,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hs5_x31 : s5.getReg .x31 = BitVec.ofNat 64 64 := by
      simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hs5_gp : s5.getReg .x3 = pcAddr retIdx := by rw [hreg_s5 .x3 (by decide), hgp]
    have hs5_x14 : s5.getReg .x14 = BitVec.ofNat 64 q := by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx14]
    have hs5_x15 : s5.getReg .x15 = BitVec.ofNat 64 rem := by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx15]
    have hs5_x16 : s5.getReg .x16 = BitVec.ofNat 64 num := by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16]
    have hs5_x17 : s5.getReg .x17 = BitVec.ofNat 64 den := by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx17]
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 li := by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx29']
    have heq64 : 64 * li + 64 = 64 * (li + 1) := by omega
    obtain ⟨s6, hbits, hpc6, hreg6, hmem6, hgp6, hx14_6, hx15_6, hx16_6, hx17_6, hx29_6,
            hN6, hD6, hinv_eq6, hinv_rem6, hinv_q6⟩ :=
      udiv_bit_loop env hq hrem hnum hden hqr hqn hqd hrn hrd hDpos hDlt hli 64 le_rfl s5 retIdx hret rfl
        hs5_gp hs5_x14 hs5_x15 hs5_x16 hs5_x17 hs5_x29 hs5_x30 hs5_x31
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s5 _, hN])
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s5 _, hD])
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s5 _, readBigU_eq_of_limbs fun _ _ => hmem_s5 _, heq64]; exact hinv_eq)
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s5 _]; exact hinv_rem)
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s5 _, heq64]; exact hinv_q)
    -- PC 381..382: ADDI x29, x29, -1; JAL x0, -108 (-> PC 355)
    have h5 := step_ADDI (regions := regions) (s := s6) (by decide) hpc6 decode_381
    set s7 := (s6.setReg .x29 (s6.getReg .x29 + signExtend12 (-1))).setPC (pcAddr 382)
    have h6 := step_JAL (regions := regions) (s := s7) (target := 355) (by decide) (by decide) rfl decode_382 (by decide)
    set s8 := (s7.setReg .x0 (pcAddr 383)).setPC (pcAddr 355)
    have hs8_eq : s8 = s7.setPC (pcAddr 355) := rfl
    have hs8_x29 : s8.getReg .x29 = (if li = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (li - 1)) := by
      simp only [hs8_eq, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx29_6]
      have hneg1 : signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
      rw [hneg1]
      by_cases hli0 : li = 0
      · subst hli0; rw [if_pos rfl]; decide
      · rw [if_neg hli0]
        apply BitVec.eq_of_toNat_eq
        have h1' : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1',
            Nat.mod_eq_of_lt (show li < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show li - 1 < 2 ^ 64 by omega)]
        omega
    have hreg_s68 : RegsEqOutside ClobUdiv s6 s8 := by
      intro r hr
      have h29 : r ≠ .x29 := fun h => hr (by subst h; decide)
      simp only [hs8_eq, s7, getReg_setPC, getReg_setReg_ne _ _ h29]
    have hmem_s68 : MemEq s6 s8 := fun _ => by simp only [hs8_eq, s7, getMem_setPC, getMem_setReg]
    obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hinv_t, hrem_t⟩ :=
      udiv_limb_loop env hq hrem hnum hden hqr hqn hqd hrn hrd hDpos hDlt li (by omega) s8 retIdx hret rfl
        (by rw [hreg_s68 .x3 (by decide), hgp6])
        (by simp only [hs8_eq, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx14_6])
        (by simp only [hs8_eq, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx15_6])
        (by simp only [hs8_eq, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16_6])
        (by simp only [hs8_eq, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx17_6])
        hs8_x29
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s68 _, hN6])
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s68 _, hD6])
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s68 _, readBigU_eq_of_limbs fun _ _ => hmem_s68 _]; exact hinv_eq6)
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s68 _]; exact hinv_rem6)
        (by rw [readBigU_eq_of_limbs fun _ _ => hmem_s68 _]; exact hinv_q6)
    exact ⟨t, ((((hpre.trans hbits).trans h5).trans h6).trans hrec).weaken (by omega), hpc_t,
      ((hreg_s5.trans hreg6).trans hreg_s68).trans hreg_t,
      (((MemEqOutsideSlots.ofMemEq hmem_s5).trans hmem6).trans (MemEqOutsideSlots.ofMemEq hmem_s68)).trans hmem_t,
      hinv_t, hrem_t⟩

/-- Full specification of `bi_udiv(q, rem, num, den)` (`PC = 344`, returns via `gp = x3`):
    computes `q = num / den` and `rem = num % den` for any `0 < den < 2^639` in `≤ 252,000` cycles. -/
theorem bi_udiv_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {q rem num den retIdx : Nat}
    (hq : ValidSlot regions q) (hrem : ValidSlot regions rem)
    (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqr : SlotDisj q rem) (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    (hret : retIdx < 2 ^ 40)
    (hDpos : 0 < readBigU s den) (hDlt : readBigU s den < 2 ^ 639)
    (hpc : s.pc = pcAddr PC_bi_udiv)
    (hgp : s.getReg .x3 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 q)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 num)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 den) :
    ∃ t : State,
      RunsLe regions s t 252000 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobUdiv s t ∧
      MemEqOutsideSlots [q, rem] s t ∧
      readBigU t q = readBigU s num / readBigU s den ∧
      readBigU t rem = readBigU s num % readBigU s den := by
  have hltQ := hq.base_lt env
  have hltR := hrem.base_lt env
  have hltN := hnum.base_lt env
  have hltD := hden.base_lt env
  -- PC 344..350: save args to x14..x17, zero q via bi_from_s64(q, 0)
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_344
  set s1 := (s.setReg .x14 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 345)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_345
  set s2 := (s1.setReg .x15 (s1.getReg .x11 + signExtend12 0)).setPC (pcAddr 346)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_346
  set s3 := (s2.setReg .x16 (s2.getReg .x12 + signExtend12 0)).setPC (pcAddr 347)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_347
  set s4 := (s3.setReg .x17 (s3.getReg .x13 + signExtend12 0)).setPC (pcAddr 348)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_348
  set s5 := (s4.setReg .x10 (s4.getReg .x14 + signExtend12 0)).setPC (pcAddr 349)
  have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_349
  set s6 := (s5.setReg .x11 (s5.getReg .x0 + signExtend12 0)).setPC (pcAddr 350)
  have h6 := step_JAL (regions := regions) (s := s6) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_350 (by decide)
  set s7 := (s6.setReg .x1 (pcAddr 351)).setPC (pcAddr PC_bi_from_s64)
  have hpre1 := (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6
  have hs7_x14 : s7.getReg .x14 = BitVec.ofNat 64 q := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
    exact addr_add_zero q (by omega)
  have hs7_x15 : s7.getReg .x15 = BitVec.ofNat 64 rem := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]
    exact addr_add_zero rem (by omega)
  have hs7_x16 : s7.getReg .x16 = BitVec.ofNat 64 num := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]
    exact addr_add_zero num (by omega)
  have hs7_x17 : s7.getReg .x17 = BitVec.ofNat 64 den := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha3]
    exact addr_add_zero den (by omega)
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 q := by
    simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h4_14 : s4.getReg .x14 = BitVec.ofNat 64 q := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
      exact addr_add_zero q (by omega)
    rw [h4_14]; exact addr_add_zero q (by omega)
  have hs7_x11 : s7.getReg .x11 = 0 := by
    simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs7_ra : s7.getReg .x1 = pcAddr 351 := by
    simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hreg_s7 : RegsEqOutside ClobUdiv s s7 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h14 : r ≠ .x14 := fun h => hr (by subst h; decide)
    have h15 : r ≠ .x15 := fun h => hr (by subst h; decide)
    have h16 : r ≠ .x16 := fun h => hr (by subst h; decide)
    have h17 : r ≠ .x17 := fun h => hr (by subst h; decide)
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h1,
      getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10, getReg_setReg_ne _ _ h17,
      getReg_setReg_ne _ _ h16, getReg_setReg_ne _ _ h15, getReg_setReg_ne _ _ h14]
  have hmem_s7 : MemEq s s7 := fun _ => by simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  obtain ⟨s8, hzq, hpc8, hreg8, hmem8, hq8⟩ :=
    bi_from_s64_spec env hq (by decide) rfl hs7_ra hs7_x10 hs7_x11
  have hq8_u : readBigU s8 q = 0 := by
    have h0 : readBigS s8 q = 0 := by simpa using hq8
    have hm := readBigS_emod s8 q; rw [h0, Int.zero_emod] at hm; exact Int.ofNat.inj hm.symm
  -- PC 351..353: zero rem via bi_from_s64(rem, 0)
  have h7 := step_ADDI (regions := regions) (s := s8) (by decide) hpc8 decode_351
  set s9 := (s8.setReg .x10 (s8.getReg .x15 + signExtend12 0)).setPC (pcAddr 352)
  have h8 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_352
  set s10 := (s9.setReg .x11 (s9.getReg .x0 + signExtend12 0)).setPC (pcAddr 353)
  have h9 := step_JAL (regions := regions) (s := s10) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_353 (by decide)
  set s11 := (s10.setReg .x1 (pcAddr 354)).setPC (pcAddr PC_bi_from_s64)
  have hpre2 := (h7.trans h8).trans h9
  have hs11_ra : s11.getReg .x1 = pcAddr 354 := by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs11_x10 : s11.getReg .x10 = BitVec.ofNat 64 rem := by
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg8 .x15 (by decide), hs7_x15]; exact addr_add_zero rem (by omega)
  have hs11_x11 : s11.getReg .x11 = 0 := by
    simp only [s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hreg_s811 : RegsEqOutside ClobUdiv s8 s11 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
  have hmem_s811 : MemEq s8 s11 := fun _ => by simp only [s11, s10, s9, getMem_setPC, getMem_setReg]
  obtain ⟨s12, hzr, hpc12, hreg12, hmem12, hrem12⟩ :=
    bi_from_s64_spec env hrem (by decide) rfl hs11_ra hs11_x10 hs11_x11
  have hrem12_u : readBigU s12 rem = 0 := by
    have h0 : readBigS s12 rem = 0 := by simpa using hrem12
    have hm := readBigS_emod s12 rem; rw [h0, Int.zero_emod] at hm; exact Int.ofNat.inj hm.symm
  -- PC 354: ADDI x29, x0, 9
  have h10 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_354
  set s13 := (s12.setReg .x29 (s12.getReg .x0 + signExtend12 9)).setPC (pcAddr 355)
  have hmem_s13 : MemEqOutsideSlots [q, rem] s s13 := by
    have h1' : MemEqOutsideSlots [q, rem] s s8 :=
      (MemEqOutsideSlots.ofMemEq hmem_s7).trans (MemEqOutsideSlots.ofSingle (by simp) hmem8)
    have h2' : MemEqOutsideSlots [q, rem] s s12 :=
      (h1'.trans (MemEqOutsideSlots.ofMemEq hmem_s811)).trans (MemEqOutsideSlots.ofSingle (by simp) hmem12)
    exact h2'.trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [s13, getMem_setPC, getMem_setReg])
  have hreg_s13 : RegsEqOutside ClobUdiv s s13 := by
    have h1' := (hreg_s7.trans (hreg8.mono ClobLeaf_sub_Udiv)).trans hreg_s811
    have h2' := h1'.trans (hreg12.mono ClobLeaf_sub_Udiv)
    intro r hr
    have h29 : r ≠ .x29 := fun h => hr (by subst h; decide)
    simp only [s13, getReg_setPC, getReg_setReg_ne _ _ h29]; exact h2' r hr
  have hs13_x14 : s13.getReg .x14 = BitVec.ofNat 64 q := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg12 .x14 (by decide)]
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg8 .x14 (by decide), hs7_x14]
  have hs13_x15 : s13.getReg .x15 = BitVec.ofNat 64 rem := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg12 .x15 (by decide)]
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg8 .x15 (by decide), hs7_x15]
  have hs13_x16 : s13.getReg .x16 = BitVec.ofNat 64 num := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg12 .x16 (by decide)]
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg8 .x16 (by decide), hs7_x16]
  have hs13_x17 : s13.getReg .x17 = BitVec.ofNat 64 den := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg12 .x17 (by decide)]
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg8 .x17 (by decide), hs7_x17]
  have hs13_x29 : s13.getReg .x29 = (if 10 = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (10 - 1)) := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hq13 : readBigU s13 q = 0 := by
    rw [show readBigU s13 q = readBigU s12 q from rfl,
        readBigU_frame (by omega) (by rcases hqr with h' | h' <;> omega) hmem12,
        readBigU_eq_of_limbs fun _ _ => hmem_s811 _, hq8_u]
  have hrem13 : readBigU s13 rem = 0 := by
    rw [show readBigU s13 rem = readBigU s12 rem from rfl, hrem12_u]
  have hN13 : readBigU s13 num = readBigU s num :=
    readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqn.symm; exact hrn.symm) hmem_s13
  have hD13 : readBigU s13 den = readBigU s den :=
    readBigU_frame_slots (by omega) (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hqd.symm; exact hrd.symm) hmem_s13
  have hdiv0 : readBigU s num / 2 ^ (64 * 10) = 0 := Nat.div_eq_of_lt (readBigU_lt s num)
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, heq_t, hrem_t⟩ :=
    udiv_limb_loop env hq hrem hnum hden hqr hqn hqd hrn hrd hDpos hDlt 10 le_rfl s13 retIdx hret rfl
      (by rw [hreg_s13 .x3 (by decide), hgp]) hs13_x14 hs13_x15 hs13_x16 hs13_x17 hs13_x29
      hN13 hD13 (by rw [hq13, hrem13, hdiv0]; simp) (by rw [hrem13]; exact hDpos) (by rw [hq13]; simp)
  have hq_div : readBigU t q = readBigU s num / readBigU s den := by
    rw [← heq_t, Nat.mul_comm (readBigU t q), Nat.mul_add_div hDpos, Nat.div_eq_of_lt hrem_t, Nat.add_zero]
  have hr_mod : readBigU t rem = readBigU s num % readBigU s den := by
    rw [← heq_t, Nat.mul_comm (readBigU t q), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_t]
  exact ⟨t, (((((hpre1.trans hzq).trans hpre2).trans hzr).trans h10).trans hloop).weaken (by omega),
    hpc_t, hreg_s13.trans hreg_t, hmem_s13.trans hmem_t, hq_div, hr_mod⟩

/-! ## Helper Lemmas for Signed `Fits10` Without Unfolding `2^639` / `2^640` -/

private lemma readBigU_lt_639_of_nonneg {s : State} {b : Nat} (h : 0 ≤ readBigS s b) :
    readBigU s b < 2 ^ 639 := by
  by_contra hge
  unfold readBigS at h; dsimp only at h; rw [if_neg hge] at h
  have hlt640 : (readBigU s b : Int) < (2 : Int) ^ 640 := by
    have h1 := Int.ofNat_lt.mpr (readBigU_lt s b); rw [Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1
  have hneg : (readBigU s b : Int) - (2 : Int) ^ 640 < 0 := sub_neg.mpr hlt640
  exact absurd (lt_of_le_of_lt h hneg) (lt_irrefl 0)

private lemma readBigU_eq_readBigS_of_nonneg {s : State} {b : Nat} (h : 0 ≤ readBigS s b) :
    (readBigU s b : Int) = readBigS s b := by
  have hlt := readBigU_lt_639_of_nonneg h
  unfold readBigS; dsimp only; rw [if_pos hlt]

private lemma fits10_neg_of_nat_lt {n : Nat} (h : n < 2 ^ 639) : Fits10 (-(n : Int)) := by
  have hlt : (n : Int) < (2 : Int) ^ 639 := by
    have h1 := Int.ofNat_lt.mpr h; rw [Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1
  have hnn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have hp : (0 : Int) < (2 : Int) ^ 639 := pow_pos (by norm_num) _
  exact ⟨neg_le_neg hlt.le, lt_of_le_of_lt (neg_nonpos.mpr hnn) hp⟩

private lemma fits10_two_mul_of_add_pos {a d : Int} (ha : 0 ≤ a) (hd : 0 < d)
    (h : Fits10 (2 * a + d)) : Fits10 (2 * a) := by
  have hp : (0 : Int) ≤ (2 : Int) ^ 639 := pow_nonneg (by norm_num) _
  have h2a : 0 ≤ 2 * a := by omega
  have hlt : 2 * a < 2 * a + d := lt_add_of_pos_right (2 * a) hd
  exact ⟨le_trans (neg_nonpos.mpr hp) h2a, lt_trans hlt h.2⟩

private lemma nat_lt_639_of_int_lt {n : Nat} (h : (n : Int) < (2 : Int) ^ 639) : n < 2 ^ 639 := by
  have h1 : (n : Int) < ((2 ^ 639 : Nat) : Int) := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact h
  exact Int.ofNat_lt.mp h1

/-! ## 2. `bi_sdiv_exact(q, num, den)` (PC 278..300): ≤ 253,000 cycles -/

/-- Full specification of `bi_sdiv_exact(q, num, den)` (`PC = 278`, returns via `tp = x4`):
    computes exact signed quotient `q = num / den` when `0 < den < 2^639`, `|num| < 2^639`, and `den ∣ num`,
    using `T5 = s0 + 400` and `T6 = s0 + 480` as scratch, in `≤ 253,000` cycles. -/
theorem bi_sdiv_exact_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {q num den retIdx : Nat}
    (hq : ValidSlot regions q) (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hq5 : SlotDisj q (regions.scratch.1 + 400)) (hq6 : SlotDisj q (regions.scratch.1 + 480))
    (hn5 : SlotDisj num (regions.scratch.1 + 400)) (hn6 : SlotDisj num (regions.scratch.1 + 480))
    (hd5 : SlotDisj den (regions.scratch.1 + 400)) (hd6 : SlotDisj den (regions.scratch.1 + 480))
    (hret : retIdx < 2 ^ 40)
    (hDpos : 0 < readBigS s den)
    (hNfit : Fits10 (-readBigS s num))
    (hdvd : readBigS s den ∣ readBigS s num)
    (hpc : s.pc = pcAddr PC_bi_sdiv_exact)
    (htp : s.getReg .x4 = pcAddr retIdx)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 q)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 num)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 den) :
    ∃ t : State,
      RunsLe regions s t 253000 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobSdiv s t ∧
      MemEqOutsideSlots [q, regions.scratch.1 + 400, regions.scratch.1 + 480] s t ∧
      readBigS t q = readBigS s num / readBigS s den := by
  set sb := regions.scratch.1
  set t5 := sb + 400
  set t6 := sb + 480
  have hsb_lt := env.scratch_end_lt
  have hsb_al := env.scratch_base_align
  have ht5 : ValidSlot regions t5 := ⟨by omega, by unfold SCRATCH_BYTES; omega, by omega⟩
  have ht6 : ValidSlot regions t6 := ⟨by omega, by unfold SCRATCH_BYTES; omega, by omega⟩
  have h56 : SlotDisj t5 t6 := Or.inl (by omega)
  have hltQ := hq.base_lt env
  have hltN := hnum.base_lt env
  have hltD := hden.base_lt env
  have hDu_eq : (readBigU s den : Int) = readBigS s den :=
    readBigU_eq_readBigS_of_nonneg (le_of_lt hDpos)
  have hDu_pos : 0 < readBigU s den := Int.ofNat_lt.mp (by simpa [hDu_eq] using hDpos)
  have hDu_lt : readBigU s den < 2 ^ 639 := readBigU_lt_639_of_nonneg (le_of_lt hDpos)
  -- PC 278..281: save args in x24..x26, load sign limb of num
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_278
  set s1 := (s.setReg .x24 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 279)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_279
  set s2 := (s1.setReg .x25 (s1.getReg .x11 + signExtend12 0)).setPC (pcAddr 280)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_280
  set s3 := (s2.setReg .x26 (s2.getReg .x12 + signExtend12 0)).setPC (pcAddr 281)
  have haccN9 := hnum.limb_access env (i := 9) (by decide) false
  have hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 q := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; exact addr_add_zero q (by omega)
  have hs3_x25 : s3.getReg .x25 = BitVec.ofNat 64 num := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; exact addr_add_zero num (by omega)
  have hs3_x26 : s3.getReg .x26 = BitVec.ofNat 64 den := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; exact addr_add_zero den (by omega)
  have hs3_addrN9 : s3.getReg .x25 + signExtend12 72 = BitVec.ofNat 64 (num + 8 * 9) := by
    rw [hs3_x25]; exact addr_add72 (by omega)
  have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_281
    (by rw [hs3_addrN9]; exact haccN9.2.1) (by rw [hs3_addrN9]; exact haccN9.2.2.1) (by rw [hs3_addrN9]; exact haccN9.2.2.2)
  set s4 := (s3.setReg .x5 (s3.getMem (s3.getReg .x25 + signExtend12 72))).setPC (pcAddr 282)
  have hpre := ((h0.trans h1).trans h2).trans h3
  have hs4_x5 : s4.getReg .x5 = slotLimb s num 9 := by
    have h4_5 : s4.getReg .x5 = s3.getMem (s3.getReg .x25 + signExtend12 72) := by
      simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [h4_5, hs3_addrN9]; simp only [s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
  have hreg_s4 : RegsEqOutside ClobSdiv s s4 := by
    intro r hr
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h24 : r ≠ .x24 := fun h => hr (by subst h; decide)
    have h25 : r ≠ .x25 := fun h => hr (by subst h; decide)
    have h26 : r ≠ .x26 := fun h => hr (by subst h; decide)
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h5,
      getReg_setReg_ne _ _ h26, getReg_setReg_ne _ _ h25, getReg_setReg_ne _ _ h24]
  have hmem_s4 : MemEq s s4 := fun _ => by simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg_s4 .x8 (by decide), hs0]
  have hs4_tp : s4.getReg .x4 = pcAddr retIdx := by rw [hreg_s4 .x4 (by decide), htp]
  have hs4_x24 : s4.getReg .x24 = BitVec.ofNat 64 q := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x24]
  have hs4_x25 : s4.getReg .x25 = BitVec.ofNat 64 num := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x25]
  have hs4_x26 : s4.getReg .x26 = BitVec.ofNat 64 den := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x26]
  -- Branch at PC 282: BLT x5, x0, 28 (-> PC 289 = sdiv_neg)
  by_cases hneg : readBigS s num < 0
  · -- Negative branch: PC 289..300
    have hslt : BitVec.slt (s4.getReg .x5) (s4.getReg .x0) = true := by
      rw [hs4_x5, getReg_x0]; exact (slotLimb_top_slt_zero s num).mpr hneg
    have h4 := step_BLT_taken (regions := regions) (s := s4) (target := 289) (by decide) (by decide) rfl decode_282 (by decide) hslt
    set s5 := s4.setPC (pcAddr 289)
    have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_289
    set s6 := (s5.setReg .x10 (s5.getReg .x8 + signExtend12 400)).setPC (pcAddr 290)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_290
    set s7 := (s6.setReg .x11 (s6.getReg .x25 + signExtend12 0)).setPC (pcAddr 291)
    have h7 := step_JAL (regions := regions) (s := s7) (target := PC_bi_neg) (by decide) (by decide) rfl decode_291 (by decide)
    set s8 := (s7.setReg .x1 (pcAddr 292)).setPC (pcAddr PC_bi_neg)
    have hpre_n1 := ((h4.trans h5).trans h6).trans h7
    have hs8_ra : s8.getReg .x1 = pcAddr 292 := by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs8_x10 : s8.getReg .x10 = BitVec.ofNat 64 t5 := by
      simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_s0]
      exact addr_add_imm (base := sb) (off := 400) (by omega) (by decide)
    have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 num := by
      simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x25]
      exact addr_add_zero num (by omega)
    have hreg_s48 : RegsEqOutside ClobSdiv s4 s8 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s48 : MemEq s4 s8 := fun _ => by simp only [s8, s7, s6, s5, getMem_setPC, getMem_setReg]
    obtain ⟨s9, hneg1, hpc9, hreg9, hmem9, ht5_u⟩ :=
      bi_neg_spec env ht5 hnum (SlotAliasOrDisj.ofDisj hn5.symm) (by decide) rfl hs8_ra hs8_x10 hs8_x11
    have ht5_s : readBigS s9 t5 = -readBigS s num := by
      have h8n : readBigS s8 num = readBigS s num := readBigS_eq_of_limbs fun _ _ => (hmem_s48 _).trans (hmem_s4 _)
      have h8u : readBigU s8 num = readBigU s num := readBigU_eq_of_limbs fun _ _ => (hmem_s48 _).trans (hmem_s4 _)
      exact bi_neg_signed (s := s8) (t := s9) ht5_u (by rwa [h8n]) |>.trans (by rw [h8n])
    have ht5_u_eq : (readBigU s9 t5 : Int) = -readBigS s num := by
      have hnn : 0 ≤ readBigS s9 t5 := by rw [ht5_s]; exact neg_nonneg.mpr (le_of_lt hneg)
      rw [readBigU_eq_readBigS_of_nonneg hnn, ht5_s]
    -- PC 292..296: bi_udiv(q, t6, t5, den)
    have h8 := step_ADDI (regions := regions) (s := s9) (by decide) hpc9 decode_292
    set s10 := (s9.setReg .x10 (s9.getReg .x24 + signExtend12 0)).setPC (pcAddr 293)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_293
    set s11 := (s10.setReg .x11 (s10.getReg .x8 + signExtend12 480)).setPC (pcAddr 294)
    have h10 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_294
    set s12 := (s11.setReg .x12 (s11.getReg .x8 + signExtend12 400)).setPC (pcAddr 295)
    have h11 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_295
    set s13 := (s12.setReg .x13 (s12.getReg .x26 + signExtend12 0)).setPC (pcAddr 296)
    have h12 := step_JAL (regions := regions) (s := s13) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_296 (by decide)
    set s14 := (s13.setReg .x3 (pcAddr 297)).setPC (pcAddr PC_bi_udiv)
    have hpre_n2 := (((h8.trans h9).trans h10).trans h11).trans h12
    have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg9 .x8 (by decide)]; simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s0]
    have hs9_x24 : s9.getReg .x24 = BitVec.ofNat 64 q := by rw [hreg9 .x24 (by decide)]; simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x24]
    have hs9_x26 : s9.getReg .x26 = BitVec.ofNat 64 den := by rw [hreg9 .x26 (by decide)]; simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x26]
    have hs14_gp : s14.getReg .x3 = pcAddr 297 := by simp only [s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs14_x10 : s14.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_x24]; exact addr_add_zero q (by omega)
    have hs14_x11 : s14.getReg .x11 = BitVec.ofNat 64 t6 := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 480) (by omega) (by decide)
    have hs14_x12 : s14.getReg .x12 = BitVec.ofNat 64 t5 := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 400) (by omega) (by decide)
    have hs14_x13 : s14.getReg .x13 = BitVec.ofNat 64 den := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_x26]; exact addr_add_zero den (by omega)
    have hreg_s914 : RegsEqOutside ClobSdiv s9 s14 := by
      intro r hr
      have h3 : r ≠ .x3 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_ne _ _ h3,
        getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s914 : MemEq s9 s14 := fun _ => by simp only [s14, s13, s12, s11, s10, getMem_setPC, getMem_setReg]
    have hD14 : readBigU s14 den = readBigU s den := by
      rw [readBigU_eq_of_limbs fun _ _ => hmem_s914 _,
          readBigU_frame (by omega) (by rcases hd5 with h' | h' <;> omega) hmem9,
          readBigU_eq_of_limbs fun _ _ => (hmem_s48 _).trans (hmem_s4 _)]
    have ht5_14 : readBigU s14 t5 = readBigU s9 t5 := readBigU_eq_of_limbs fun _ _ => hmem_s914 _
    obtain ⟨s15, hudiv, hpc15, hreg15, hmem15, hq15_u, _⟩ :=
      bi_udiv_spec env hq ht6 ht5 hden hq6 hq5 hqd h56.symm hd6.symm (by decide)
        (hD14 ▸ hDu_pos) (hD14 ▸ hDu_lt) rfl hs14_gp hs14_x10 hs14_x11 hs14_x12 hs14_x13
    -- PC 297..300: bi_neg(q, q), JALR x0, x4, 0
    have h13 := step_ADDI (regions := regions) (s := s15) (by decide) hpc15 decode_297
    set s16 := (s15.setReg .x10 (s15.getReg .x24 + signExtend12 0)).setPC (pcAddr 298)
    have h14 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_298
    set s17 := (s16.setReg .x11 (s16.getReg .x24 + signExtend12 0)).setPC (pcAddr 299)
    have h15 := step_JAL (regions := regions) (s := s17) (target := PC_bi_neg) (by decide) (by decide) rfl decode_299 (by decide)
    set s18 := (s17.setReg .x1 (pcAddr 300)).setPC (pcAddr PC_bi_neg)
    have hpre_n3 := (h13.trans h14).trans h15
    have hs15_x24 : s15.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg15 .x24 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x24]
    have hs18_ra : s18.getReg .x1 = pcAddr 300 := by simp only [s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs18_x10 : s18.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x24]; exact addr_add_zero q (by omega)
    have hs18_x11 : s18.getReg .x11 = BitVec.ofNat 64 q := by
      simp only [s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x24]; exact addr_add_zero q (by omega)
    have hreg_s1518 : RegsEqOutside ClobSdiv s15 s18 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      simp only [s18, s17, s16, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s1518 : MemEq s15 s18 := fun _ => by simp only [s18, s17, s16, getMem_setPC, getMem_setReg]
    obtain ⟨s19, hneg2, hpc19, hreg19, hmem19, hq19_u⟩ :=
      bi_neg_spec env hq hq (SlotAliasOrDisj.refl q) (by decide) rfl hs18_ra hs18_x10 hs18_x11
    have hreg_s19 : RegsEqOutside ClobSdiv s s19 :=
      ((((((hreg_s4.trans hreg_s48).trans (hreg9.mono ClobLeaf_sub_Sdiv)).trans hreg_s914).trans
        (hreg15.mono ClobUdiv_sub_Sdiv)).trans hreg_s1518).trans (hreg19.mono ClobLeaf_sub_Sdiv))
    have hret_step := step_JALR_ret (regions := regions) (s := s19) (by decide) hret hpc19 decode_300
      (by rw [hreg_s19 .x4 (by decide), htp])
    set t := s19.setPC (pcAddr retIdx)
    have hmem_t : MemEqOutsideSlots [q, t5, t6] s t := by
      have hm1 : MemEqOutsideSlots [q, t5, t6] s s9 :=
        (MemEqOutsideSlots.ofMemEq (fun a => (hmem_s48 a).trans (hmem_s4 a))).trans
          (MemEqOutsideSlots.ofSingle (by simp) hmem9)
      have hm2 : MemEqOutsideSlots [q, t5, t6] s9 s15 :=
        (MemEqOutsideSlots.ofMemEq hmem_s914).trans
          (hmem15.mono (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)))
      have hm3 : MemEqOutsideSlots [q, t5, t6] s15 s19 :=
        (MemEqOutsideSlots.ofMemEq hmem_s1518).trans (MemEqOutsideSlots.ofSingle (by simp) hmem19)
      exact ((hm1.trans hm2).trans hm3).setPC_right
    -- Final exact quotient equality: -((-num) / den) = num / den when den ∣ num
    have hq_val : readBigS t q = readBigS s num / readBigS s den := by
      have hq18_u : readBigU s18 q = readBigU s9 t5 / readBigU s den := by
        rw [readBigU_eq_of_limbs fun _ _ => hmem_s1518 _, hq15_u, ht5_14, hD14]
      have hq18_lt : readBigU s18 q < 2 ^ 639 := by
        rw [hq18_u]
        have hlt_t5 : readBigU s9 t5 < 2 ^ 639 := nat_lt_639_of_int_lt (ht5_u_eq ▸ hNfit.2)
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt_t5
      have hq18_s : readBigS s18 q = (readBigU s18 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq18_lt]
      have hq18_fit : Fits10 (-readBigS s18 q) := by
        rw [hq18_s]; exact fits10_neg_of_nat_lt hq18_lt
      have hq19_s : readBigS s19 q = -readBigS s18 q := bi_neg_signed hq19_u hq18_fit
      have hquot_nat : ((readBigU s9 t5 / readBigU s den : Nat) : Int) = (-readBigS s num) / readBigS s den := by
        rw [Int.natCast_ediv, ht5_u_eq, hDu_eq]
      have hneg_div : -((-readBigS s num) / readBigS s den) = readBigS s num / readBigS s den := by
        rcases hdvd with ⟨k, hk⟩
        have hne : readBigS s den ≠ 0 := ne_of_gt hDpos
        have h1' : -readBigS s num = readBigS s den * (-k) := by rw [hk]; ring
        rw [h1', hk, Int.mul_ediv_cancel_left _ hne, Int.mul_ediv_cancel_left _ hne, neg_neg]
      rw [show readBigS t q = readBigS s19 q from rfl, hq19_s, hq18_s, hq18_u, hquot_nat, hneg_div]
    exact ⟨t, (((((((hpre.trans hpre_n1).trans hneg1).trans hpre_n2).trans hudiv).trans hpre_n3).trans hneg2).trans hret_step).weaken (by decide),
      rfl, hreg_s19.setPC_right, hmem_t, hq_val⟩
  · -- Non-negative branch: PC 283..288
    have hnn : 0 ≤ readBigS s num := not_lt.mp hneg
    have hslt : BitVec.slt (s4.getReg .x5) (s4.getReg .x0) = false := by
      rw [hs4_x5, getReg_x0]; exact Bool.eq_false_iff.mpr fun hc => hneg ((slotLimb_top_slt_zero s num).mp hc)
    have h4 := step_BLT_notTaken (regions := regions) (s := s4) (by decide) rfl decode_282 hslt
    set s5 := s4.setPC (pcAddr 283)
    have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_283
    set s6 := (s5.setReg .x10 (s5.getReg .x24 + signExtend12 0)).setPC (pcAddr 284)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_284
    set s7 := (s6.setReg .x11 (s6.getReg .x8 + signExtend12 480)).setPC (pcAddr 285)
    have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_285
    set s8 := (s7.setReg .x12 (s7.getReg .x25 + signExtend12 0)).setPC (pcAddr 286)
    have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_286
    set s9 := (s8.setReg .x13 (s8.getReg .x26 + signExtend12 0)).setPC (pcAddr 287)
    have h9 := step_JAL (regions := regions) (s := s9) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_287 (by decide)
    set s10 := (s9.setReg .x3 (pcAddr 288)).setPC (pcAddr PC_bi_udiv)
    have hpre_p := ((((h4.trans h5).trans h6).trans h7).trans h8).trans h9
    have hs10_gp : s10.getReg .x3 = pcAddr 288 := by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs10_x10 : s10.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x24]; exact addr_add_zero q (by omega)
    have hs10_x11 : s10.getReg .x11 = BitVec.ofNat 64 t6 := by
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_s0]
      exact addr_add_imm (base := sb) (off := 480) (by omega) (by decide)
    have hs10_x12 : s10.getReg .x12 = BitVec.ofNat 64 num := by
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x25]; exact addr_add_zero num (by omega)
    have hs10_x13 : s10.getReg .x13 = BitVec.ofNat 64 den := by
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x26]; exact addr_add_zero den (by omega)
    have hreg_s410 : RegsEqOutside ClobSdiv s4 s10 := by
      intro r hr
      have h3 : r ≠ .x3 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h3,
        getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s410 : MemEq s4 s10 := fun _ => by simp only [s10, s9, s8, s7, s6, s5, getMem_setPC, getMem_setReg]
    have hD10 : readBigU s10 den = readBigU s den := readBigU_eq_of_limbs fun _ _ => (hmem_s410 _).trans (hmem_s4 _)
    have hN10 : readBigU s10 num = readBigU s num := readBigU_eq_of_limbs fun _ _ => (hmem_s410 _).trans (hmem_s4 _)
    obtain ⟨s11, hudiv, hpc11, hreg11, hmem11, hq11_u, _⟩ :=
      bi_udiv_spec env hq ht6 hnum hden hq6 hqn hqd hn6.symm hd6.symm (by decide)
        (hD10 ▸ hDu_pos) (hD10 ▸ hDu_lt) rfl hs10_gp hs10_x10 hs10_x11 hs10_x12 hs10_x13
    have hreg_s11 : RegsEqOutside ClobSdiv s s11 :=
      (hreg_s4.trans hreg_s410).trans (hreg11.mono ClobUdiv_sub_Sdiv)
    have hret_step := step_JALR_ret (regions := regions) (s := s11) (by decide) hret hpc11 decode_288
      (by rw [hreg_s11 .x4 (by decide), htp])
    set t := s11.setPC (pcAddr retIdx)
    have hmem_t : MemEqOutsideSlots [q, t5, t6] s t :=
      ((MemEqOutsideSlots.ofMemEq (fun a => (hmem_s410 a).trans (hmem_s4 a))).trans
        (hmem11.mono (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)))).setPC_right
    have hNu_lt : readBigU s num < 2 ^ 639 := readBigU_lt_639_of_nonneg hnn
    have hNu_eq : (readBigU s num : Int) = readBigS s num := readBigU_eq_readBigS_of_nonneg hnn
    have hq_val : readBigS t q = readBigS s num / readBigS s den := by
      have hq_lt : readBigU s11 q < 2 ^ 639 := by
        rw [hq11_u, hN10, hD10]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hNu_lt
      rw [show readBigS t q = readBigS s11 q from rfl]
      have hq11_s : readBigS s11 q = (readBigU s11 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq_lt]
      rw [hq11_s, hq11_u, hN10, hD10, Int.natCast_ediv, hNu_eq, hDu_eq]
    exact ⟨t, (((hpre.trans hpre_p).trans hudiv).trans hret_step).weaken (by decide),
      rfl, hreg_s11.setPC_right, hmem_t, hq_val⟩

/-! ## 3. `bi_round_div(q, num, den)` (PC 301..343): ≤ 253,000 cycles -/

/-- Full specification of `bi_round_div(q, num, den)` (`PC = 301`, returns via `tp = x4`):
    computes `q = roundDiv num den` using `T2 = s0 + 160`, `T3 = s0 + 240`, `T5 = s0 + 400`,
    in `≤ 253,000` cycles. -/
theorem bi_round_div_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {q num den retIdx : Nat}
    (hq : ValidSlot regions q) (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hq2 : SlotDisj q (regions.scratch.1 + 160)) (hq3 : SlotDisj q (regions.scratch.1 + 240))
    (hq5 : SlotDisj q (regions.scratch.1 + 400))
    (hn2 : SlotDisj num (regions.scratch.1 + 160)) (hn3 : SlotDisj num (regions.scratch.1 + 240))
    (hn5 : SlotDisj num (regions.scratch.1 + 400))
    (hd2 : SlotDisj den (regions.scratch.1 + 160)) (hd3 : SlotDisj den (regions.scratch.1 + 240))
    (hd5 : SlotDisj den (regions.scratch.1 + 400))
    (hret : retIdx < 2 ^ 40)
    (hDpos : 0 < readBigS s den)
    (h2Dfit : Fits10 (2 * readBigS s den))
    (hNumFit : Fits10 (2 * |readBigS s num| + readBigS s den))
    (hNnegFit : Fits10 (-readBigS s num))
    (hpc : s.pc = pcAddr PC_bi_round_div)
    (htp : s.getReg .x4 = pcAddr retIdx)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 q)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 num)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 den) :
    ∃ t : State,
      RunsLe regions s t 253000 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobSdiv s t ∧
      MemEqOutsideSlots [q, regions.scratch.1 + 160, regions.scratch.1 + 240, regions.scratch.1 + 400] s t ∧
      readBigS t q = roundDiv (readBigS s num) (readBigS s den) := by
  set sb := regions.scratch.1
  set t2 := sb + 160
  set t3 := sb + 240
  set t5 := sb + 400
  have hsb_lt := env.scratch_end_lt
  have hsb_al := env.scratch_base_align
  have ht2 : ValidSlot regions t2 := ⟨by omega, by unfold SCRATCH_BYTES; omega, by omega⟩
  have ht3 : ValidSlot regions t3 := ⟨by omega, by unfold SCRATCH_BYTES; omega, by omega⟩
  have ht5 : ValidSlot regions t5 := ⟨by omega, by unfold SCRATCH_BYTES; omega, by omega⟩
  have hd23 : SlotDisj t2 t3 := Or.inl (by omega)
  have hd25 : SlotDisj t2 t5 := Or.inl (by omega)
  have hd35 : SlotDisj t3 t5 := Or.inl (by omega)
  have hltQ := hq.base_lt env
  have hltN := hnum.base_lt env
  have hltD := hden.base_lt env
  -- PC 301..307: save args in x24..x26, T3 := den + den
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_301
  set s1 := (s.setReg .x24 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 302)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_302
  set s2 := (s1.setReg .x25 (s1.getReg .x11 + signExtend12 0)).setPC (pcAddr 303)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_303
  set s3 := (s2.setReg .x26 (s2.getReg .x12 + signExtend12 0)).setPC (pcAddr 304)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_304
  set s4 := (s3.setReg .x10 (s3.getReg .x8 + signExtend12 240)).setPC (pcAddr 305)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_305
  set s5 := (s4.setReg .x11 (s4.getReg .x26 + signExtend12 0)).setPC (pcAddr 306)
  have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_306
  set s6 := (s5.setReg .x12 (s5.getReg .x26 + signExtend12 0)).setPC (pcAddr 307)
  have h6 := step_JAL (regions := regions) (s := s6) (target := PC_bi_add) (by decide) (by decide) rfl decode_307 (by decide)
  set s7 := (s6.setReg .x1 (pcAddr 308)).setPC (pcAddr PC_bi_add)
  have hpre1 := (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6
  have hs7_x24 : s7.getReg .x24 = BitVec.ofNat 64 q := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; exact addr_add_zero q (by omega)
  have hs7_x25 : s7.getReg .x25 = BitVec.ofNat 64 num := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; exact addr_add_zero num (by omega)
  have hs7_x26 : s7.getReg .x26 = BitVec.ofNat 64 den := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; exact addr_add_zero den (by omega)
  have hs7_ra : s7.getReg .x1 = pcAddr 308 := by simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 t3 := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    exact addr_add_imm (base := sb) (off := 240) (by omega) (by decide)
  have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 den := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]
    rw [addr_add_zero den (by omega)]; exact addr_add_zero den (by omega)
  have hs7_x12 : s7.getReg .x12 = BitVec.ofNat 64 den := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]
    rw [addr_add_zero den (by omega)]; exact addr_add_zero den (by omega)
  have hreg_s7 : RegsEqOutside ClobSdiv s s7 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
    have h24 : r ≠ .x24 := fun h => hr (by subst h; decide)
    have h25 : r ≠ .x25 := fun h => hr (by subst h; decide)
    have h26 : r ≠ .x26 := fun h => hr (by subst h; decide)
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h1,
      getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10,
      getReg_setReg_ne _ _ h26, getReg_setReg_ne _ _ h25, getReg_setReg_ne _ _ h24]
  have hmem_s7 : MemEq s s7 := fun _ => by simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  obtain ⟨s8, hadd3, hpc8, hreg8, hmem8, ht3_u⟩ :=
    bi_add_spec env ht3 hden hden (SlotAliasOrDisj.ofDisj hd3.symm) (SlotAliasOrDisj.ofDisj hd3.symm) (by decide)
      rfl hs7_ra hs7_x10 hs7_x11 hs7_x12
  have ht3_s : readBigS s8 t3 = 2 * readBigS s den := by
    have h7d : readBigS s7 den = readBigS s den := readBigS_eq_of_limbs fun _ _ => hmem_s7 _
    have hfit : Fits10 (readBigS s7 den + readBigS s7 den) := by rw [h7d, ← two_mul]; exact h2Dfit
    rw [bi_add_signed ht3_u hfit, h7d, two_mul]
  have ht3_u_eq : (readBigU s8 t3 : Int) = 2 * readBigS s den := by
    have hnn : 0 ≤ readBigS s8 t3 := by rw [ht3_s]; exact mul_nonneg (by norm_num) (le_of_lt hDpos)
    rw [readBigU_eq_readBigS_of_nonneg hnn, ht3_s]
  have ht3_pos : 0 < readBigU s8 t3 := Int.ofNat_lt.mp (by rw [ht3_u_eq]; exact mul_pos (by norm_num) hDpos)
  have ht3_lt : readBigU s8 t3 < 2 ^ 639 := nat_lt_639_of_int_lt (ht3_u_eq ▸ h2Dfit.2)
  -- PC 308: LD x5, x25, 72
  have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg8 .x8 (by decide), hreg_s7 .x8 (by decide), hs0]
  have hs8_tp : s8.getReg .x4 = pcAddr retIdx := by rw [hreg8 .x4 (by decide), hreg_s7 .x4 (by decide), htp]
  have hs8_x24 : s8.getReg .x24 = BitVec.ofNat 64 q := by rw [hreg8 .x24 (by decide), hs7_x24]
  have hs8_x25 : s8.getReg .x25 = BitVec.ofNat 64 num := by rw [hreg8 .x25 (by decide), hs7_x25]
  have hs8_x26 : s8.getReg .x26 = BitVec.ofNat 64 den := by rw [hreg8 .x26 (by decide), hs7_x26]
  have haccN9 := hnum.limb_access env (i := 9) (by decide) false
  have hs8_addrN9 : s8.getReg .x25 + signExtend12 72 = BitVec.ofNat 64 (num + 8 * 9) := by
    rw [hs8_x25]; exact addr_add72 (by omega)
  have h7 := step_LD (regions := regions) (s := s8) (by decide) hpc8 decode_308
    (by rw [hs8_addrN9]; exact haccN9.2.1) (by rw [hs8_addrN9]; exact haccN9.2.2.1) (by rw [hs8_addrN9]; exact haccN9.2.2.2)
  set s9 := (s8.setReg .x5 (s8.getMem (s8.getReg .x25 + signExtend12 72))).setPC (pcAddr 309)
  have hmem_s9 : MemEqOutsideSlots [q, t2, t3, t5] s s9 :=
    ((MemEqOutsideSlots.ofMemEq hmem_s7).trans (MemEqOutsideSlots.ofSingle (by simp) hmem8)).trans
      (MemEqOutsideSlots.ofMemEq fun _ => by simp only [s9, getMem_setPC, getMem_setReg])
  have hreg_s9 : RegsEqOutside ClobSdiv s s9 := by
    have h1' := hreg_s7.trans (hreg8.mono ClobLeaf_sub_Sdiv)
    intro r hr; have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    simp only [s9, getReg_setPC, getReg_setReg_ne _ _ h5]; exact h1' r hr
  have hs9_x5 : s9.getReg .x5 = slotLimb s num 9 := by
    have h9_5 : s9.getReg .x5 = s8.getMem (s8.getReg .x25 + signExtend12 72) := by
      simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [h9_5, hs8_addrN9]
    have hm := hmem8 (BitVec.ofNat 64 (num + 8 * 9)) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hn3 with h' | h' <;> omega)
    rw [hm, hmem_s7]; rfl
  have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_s0]
  have hs9_x24 : s9.getReg .x24 = BitVec.ofNat 64 q := by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x24]
  have hs9_x25 : s9.getReg .x25 = BitVec.ofNat 64 num := by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x25]
  have hs9_x26 : s9.getReg .x26 = BitVec.ofNat 64 den := by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x26]
  have hN9 : readBigS s9 num = readBigS s num :=
    readBigS_frame_slots (by omega)
      (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl
          · exact hqn.symm
          · exact hn2
          · exact hn3
          · exact hn5) hmem_s9
  have hD9 : readBigS s9 den = readBigS s den :=
    readBigS_frame_slots (by omega)
      (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl
          · exact hqd.symm
          · exact hd2
          · exact hd3
          · exact hd5) hmem_s9
  have ht3_9 : readBigU s9 t3 = readBigU s8 t3 := by
    apply readBigU_eq_of_limbs; intro i _; simp only [s9, slotLimb, getMem_setPC, getMem_setReg]
  -- Branch at PC 309: BLT x5, x0, 60 (-> PC 324 = rdiv_neg)
  by_cases hneg : readBigS s num < 0
  · -- Negative branch: PC 324..343
    have hslt : BitVec.slt (s9.getReg .x5) (s9.getReg .x0) = true := by
      rw [hs9_x5, getReg_x0]; exact (slotLimb_top_slt_zero s num).mpr hneg
    have h8 := step_BLT_taken (regions := regions) (s := s9) (target := 324) (by decide) (by decide) rfl decode_309 (by decide) hslt
    set s10 := s9.setPC (pcAddr 324)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_324
    set s11 := (s10.setReg .x10 (s10.getReg .x8 + signExtend12 160)).setPC (pcAddr 325)
    have h10 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_325
    set s12 := (s11.setReg .x11 (s11.getReg .x25 + signExtend12 0)).setPC (pcAddr 326)
    have h11 := step_JAL (regions := regions) (s := s12) (target := PC_bi_neg) (by decide) (by decide) rfl decode_326 (by decide)
    set s13 := (s12.setReg .x1 (pcAddr 327)).setPC (pcAddr PC_bi_neg)
    have hpre_n1 := ((h8.trans h9).trans h10).trans h11
    have hs13_ra : s13.getReg .x1 = pcAddr 327 := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs13_x10 : s13.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs13_x11 : s13.getReg .x11 = BitVec.ofNat 64 num := by
      simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_x25]
      exact addr_add_zero num (by omega)
    have hreg_s913 : RegsEqOutside ClobSdiv s9 s13 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s913 : MemEq s9 s13 := fun _ => by simp only [s13, s12, s11, s10, getMem_setPC, getMem_setReg]
    obtain ⟨s14, hneg1, hpc14, hreg14, hmem14, ht2_14_u⟩ :=
      bi_neg_spec env ht2 hnum (SlotAliasOrDisj.ofDisj hn2.symm) (by decide) rfl hs13_ra hs13_x10 hs13_x11
    have ht2_14_s : readBigS s14 t2 = -readBigS s num := by
      have h13n : readBigS s13 num = readBigS s num :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s913 _).trans hN9
      exact (bi_neg_signed ht2_14_u (by rwa [h13n])).trans (by rw [h13n])
    -- PC 327..330: bi_add(t2, t2, t2)
    have h12 := step_ADDI (regions := regions) (s := s14) (by decide) hpc14 decode_327
    set s15 := (s14.setReg .x10 (s14.getReg .x8 + signExtend12 160)).setPC (pcAddr 328)
    have h13 := step_ADDI (regions := regions) (s := s15) (by decide) rfl decode_328
    set s16 := (s15.setReg .x11 (s15.getReg .x10 + signExtend12 0)).setPC (pcAddr 329)
    have h14 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_329
    set s17 := (s16.setReg .x12 (s16.getReg .x10 + signExtend12 0)).setPC (pcAddr 330)
    have h15 := step_JAL (regions := regions) (s := s17) (target := PC_bi_add) (by decide) (by decide) rfl decode_330 (by decide)
    set s18 := (s17.setReg .x1 (pcAddr 331)).setPC (pcAddr PC_bi_add)
    have hpre_n2 := ((h12.trans h13).trans h14).trans h15
    have hs14_s0 : s14.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg14 .x8 (by decide)]; simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0]
    have hs14_x24 : s14.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg14 .x24 (by decide)]; simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x24]
    have hs14_x26 : s14.getReg .x26 = BitVec.ofNat 64 den := by
      rw [hreg14 .x26 (by decide)]; simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x26]
    have hs18_ra : s18.getReg .x1 = pcAddr 331 := by simp only [s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs15_x10 : s15.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs18_x10 : s18.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x10]
    have hs18_x11 : s18.getReg .x11 = BitVec.ofNat 64 t2 := by
      simp only [s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x10]
      exact addr_add_zero t2 (by omega)
    have hs18_x12 : s18.getReg .x12 = BitVec.ofNat 64 t2 := by
      simp only [s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x10]
      exact addr_add_zero t2 (by omega)
    have hreg_s1418 : RegsEqOutside ClobSdiv s14 s18 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s1418 : MemEq s14 s18 := fun _ => by simp only [s18, s17, s16, s15, getMem_setPC, getMem_setReg]
    obtain ⟨s19, hadd1, hpc19, hreg19, hmem19, ht2_19_u⟩ :=
      bi_add_spec env ht2 ht2 ht2 (SlotAliasOrDisj.refl t2) (SlotAliasOrDisj.refl t2) (by decide)
        rfl hs18_ra hs18_x10 hs18_x11 hs18_x12
    have habs_neg : |readBigS s num| = -readBigS s num := abs_of_neg hneg
    have hfit_2n : Fits10 (2 * (-readBigS s num)) := by
      rw [habs_neg] at hNumFit
      exact fits10_two_mul_of_add_pos (neg_nonneg.mpr (le_of_lt hneg)) hDpos hNumFit
    have ht2_19_s : readBigS s19 t2 = 2 * (-readBigS s num) := by
      have h18t2 : readBigS s18 t2 = -readBigS s num :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s1418 _).trans ht2_14_s
      have hfit : Fits10 (readBigS s18 t2 + readBigS s18 t2) := by rw [h18t2, ← two_mul]; exact hfit_2n
      rw [bi_add_signed ht2_19_u hfit, h18t2, two_mul]
    -- PC 331..334: bi_add(t2, t2, den)
    have h16 := step_ADDI (regions := regions) (s := s19) (by decide) hpc19 decode_331
    set s20 := (s19.setReg .x10 (s19.getReg .x8 + signExtend12 160)).setPC (pcAddr 332)
    have h17 := step_ADDI (regions := regions) (s := s20) (by decide) rfl decode_332
    set s21 := (s20.setReg .x11 (s20.getReg .x10 + signExtend12 0)).setPC (pcAddr 333)
    have h18 := step_ADDI (regions := regions) (s := s21) (by decide) rfl decode_333
    set s22 := (s21.setReg .x12 (s21.getReg .x26 + signExtend12 0)).setPC (pcAddr 334)
    have h19 := step_JAL (regions := regions) (s := s22) (target := PC_bi_add) (by decide) (by decide) rfl decode_334 (by decide)
    set s23 := (s22.setReg .x1 (pcAddr 335)).setPC (pcAddr PC_bi_add)
    have hpre_n3 := ((h16.trans h17).trans h18).trans h19
    have hs19_s0 : s19.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg19 .x8 (by decide)]; simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_s0]
    have hs19_x24 : s19.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg19 .x24 (by decide)]; simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x24]
    have hs19_x26 : s19.getReg .x26 = BitVec.ofNat 64 den := by
      rw [hreg19 .x26 (by decide)]; simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x26]
    have hs20_x10 : s20.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs19_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs23_ra : s23.getReg .x1 = pcAddr 335 := by simp only [s23, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs23_x10 : s23.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_x10]
    have hs23_x11 : s23.getReg .x11 = BitVec.ofNat 64 t2 := by
      simp only [s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_x10]
      exact addr_add_zero t2 (by omega)
    have hs23_x12 : s23.getReg .x12 = BitVec.ofNat 64 den := by
      simp only [s23, s22, s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs19_x26]
      exact addr_add_zero den (by omega)
    have hreg_s1923 : RegsEqOutside ClobSdiv s19 s23 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      simp only [s23, s22, s21, s20, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s1923 : MemEq s19 s23 := fun _ => by simp only [s23, s22, s21, s20, getMem_setPC, getMem_setReg]
    obtain ⟨s24, hadd2, hpc24, hreg24, hmem24, ht2_24_u⟩ :=
      bi_add_spec env ht2 ht2 hden (SlotAliasOrDisj.refl t2) (SlotAliasOrDisj.ofDisj hd2.symm) (by decide)
        rfl hs23_ra hs23_x10 hs23_x11 hs23_x12
    have hmem_s924 : MemEqOutsideSlots [q, t2, t3, t5] s9 s24 := by
      have hm1 : MemEqOutsideSlots [q, t2, t3, t5] s9 s14 :=
        (MemEqOutsideSlots.ofMemEq hmem_s913).trans (MemEqOutsideSlots.ofSingle (by simp) hmem14)
      have hm2 : MemEqOutsideSlots [q, t2, t3, t5] s14 s19 :=
        (MemEqOutsideSlots.ofMemEq hmem_s1418).trans (MemEqOutsideSlots.ofSingle (by simp) hmem19)
      have hm3 : MemEqOutsideSlots [q, t2, t3, t5] s19 s24 :=
        (MemEqOutsideSlots.ofMemEq hmem_s1923).trans (MemEqOutsideSlots.ofSingle (by simp) hmem24)
      exact (hm1.trans hm2).trans hm3
    have hD23 : readBigS s23 den = readBigS s den := by
      have hm : MemEqOutsideSlots [q, t2, t3, t5] s9 s23 := by
        have hm1 : MemEqOutsideSlots [q, t2, t3, t5] s9 s14 :=
          (MemEqOutsideSlots.ofMemEq hmem_s913).trans (MemEqOutsideSlots.ofSingle (by simp) hmem14)
        have hm2 : MemEqOutsideSlots [q, t2, t3, t5] s14 s19 :=
          (MemEqOutsideSlots.ofMemEq hmem_s1418).trans (MemEqOutsideSlots.ofSingle (by simp) hmem19)
        exact (hm1.trans hm2).trans (MemEqOutsideSlots.ofMemEq hmem_s1923)
      rw [readBigS_frame_slots (by omega)
        (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl
            · exact hqd.symm
            · exact hd2
            · exact hd3
            · exact hd5) hm, hD9]
    have ht2_24_s : readBigS s24 t2 = 2 * (-readBigS s num) + readBigS s den := by
      have h23t2 : readBigS s23 t2 = 2 * (-readBigS s num) :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s1923 _).trans ht2_19_s
      have hfit : Fits10 (readBigS s23 t2 + readBigS s23 den) := by
        rw [h23t2, hD23]; rwa [habs_neg] at hNumFit
      rw [bi_add_signed ht2_24_u hfit, h23t2, hD23]
    have ht2_24_nn : 0 ≤ readBigS s24 t2 := by
      rw [ht2_24_s]; exact add_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr (le_of_lt hneg))) (le_of_lt hDpos)
    have ht2_24_lt : readBigU s24 t2 < 2 ^ 639 := readBigU_lt_639_of_nonneg ht2_24_nn
    have ht2_24_u_eq : (readBigU s24 t2 : Int) = 2 * (-readBigS s num) + readBigS s den := by
      rw [readBigU_eq_readBigS_of_nonneg ht2_24_nn, ht2_24_s]
    -- PC 335..339: bi_udiv(q, t5, t2, t3)
    have h20 := step_ADDI (regions := regions) (s := s24) (by decide) hpc24 decode_335
    set s25 := (s24.setReg .x10 (s24.getReg .x24 + signExtend12 0)).setPC (pcAddr 336)
    have h21 := step_ADDI (regions := regions) (s := s25) (by decide) rfl decode_336
    set s26 := (s25.setReg .x11 (s25.getReg .x8 + signExtend12 400)).setPC (pcAddr 337)
    have h22 := step_ADDI (regions := regions) (s := s26) (by decide) rfl decode_337
    set s27 := (s26.setReg .x12 (s26.getReg .x8 + signExtend12 160)).setPC (pcAddr 338)
    have h23 := step_ADDI (regions := regions) (s := s27) (by decide) rfl decode_338
    set s28 := (s27.setReg .x13 (s27.getReg .x8 + signExtend12 240)).setPC (pcAddr 339)
    have h24 := step_JAL (regions := regions) (s := s28) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_339 (by decide)
    set s29 := (s28.setReg .x3 (pcAddr 340)).setPC (pcAddr PC_bi_udiv)
    have hpre_n4 := (((h20.trans h21).trans h22).trans h23).trans h24
    have hs24_s0 : s24.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg24 .x8 (by decide)]; simp only [s23, s22, s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_s0]
    have hs24_x24 : s24.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg24 .x24 (by decide)]; simp only [s23, s22, s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_x24]
    have hs29_gp : s29.getReg .x3 = pcAddr 340 := by simp only [s29, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs29_x10 : s29.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_x24]
      exact addr_add_zero q (by omega)
    have hs29_x11 : s29.getReg .x11 = BitVec.ofNat 64 t5 := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_s0]
      exact addr_add_imm (base := sb) (off := 400) (by omega) (by decide)
    have hs29_x12 : s29.getReg .x12 = BitVec.ofNat 64 t2 := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs29_x13 : s29.getReg .x13 = BitVec.ofNat 64 t3 := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_s0]
      exact addr_add_imm (base := sb) (off := 240) (by omega) (by decide)
    have hreg_s2429 : RegsEqOutside ClobSdiv s24 s29 := by
      intro r hr
      have h3 : r ≠ .x3 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_ne _ _ h3,
        getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s2429 : MemEq s24 s29 := fun _ => by simp only [s29, s28, s27, s26, s25, getMem_setPC, getMem_setReg]
    have ht3_29 : readBigU s29 t3 = readBigU s8 t3 := by
      have hm3 : MemEqOutsideSlots [t2] s9 s24 := by
        have hm1 : MemEqOutsideSlots [t2] s9 s14 :=
          (MemEqOutsideSlots.ofMemEq hmem_s913).trans (MemEqOutsideSlots.ofSingle (by simp) hmem14)
        have hm2 : MemEqOutsideSlots [t2] s14 s19 :=
          (MemEqOutsideSlots.ofMemEq hmem_s1418).trans (MemEqOutsideSlots.ofSingle (by simp) hmem19)
        have hm3' : MemEqOutsideSlots [t2] s19 s24 :=
          (MemEqOutsideSlots.ofMemEq hmem_s1923).trans (MemEqOutsideSlots.ofSingle (by simp) hmem24)
        exact (hm1.trans hm2).trans hm3'
      rw [readBigU_eq_of_limbs fun _ _ => hmem_s2429 _,
          readBigU_frame_slots (by omega) (by intro b hb; simp at hb; subst hb; exact hd23.symm) hm3,
          ht3_9]
    have ht2_29 : readBigU s29 t2 = readBigU s24 t2 := readBigU_eq_of_limbs fun _ _ => hmem_s2429 _
    obtain ⟨s30, hudiv, hpc30, hreg30, hmem30, hq30_u, _⟩ :=
      bi_udiv_spec env hq ht5 ht2 ht3 hq5 hq2 hq3 hd25.symm hd35.symm (by decide)
        (ht3_29 ▸ ht3_pos) (ht3_29 ▸ ht3_lt) rfl hs29_gp hs29_x10 hs29_x11 hs29_x12 hs29_x13
    -- PC 340..343: bi_neg(q, q), JALR x0, x4, 0
    have h25 := step_ADDI (regions := regions) (s := s30) (by decide) hpc30 decode_340
    set s31 := (s30.setReg .x10 (s30.getReg .x24 + signExtend12 0)).setPC (pcAddr 341)
    have h26 := step_ADDI (regions := regions) (s := s31) (by decide) rfl decode_341
    set s32 := (s31.setReg .x11 (s31.getReg .x24 + signExtend12 0)).setPC (pcAddr 342)
    have h27 := step_JAL (regions := regions) (s := s32) (target := PC_bi_neg) (by decide) (by decide) rfl decode_342 (by decide)
    set s33 := (s32.setReg .x1 (pcAddr 343)).setPC (pcAddr PC_bi_neg)
    have hpre_n5 := (h25.trans h26).trans h27
    have hs30_x24 : s30.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg30 .x24 (by decide)]; simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs24_x24]
    have hs33_ra : s33.getReg .x1 = pcAddr 343 := by simp only [s33, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs33_x10 : s33.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs30_x24]
      exact addr_add_zero q (by omega)
    have hs33_x11 : s33.getReg .x11 = BitVec.ofNat 64 q := by
      simp only [s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs30_x24]
      exact addr_add_zero q (by omega)
    have hreg_s3033 : RegsEqOutside ClobSdiv s30 s33 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      simp only [s33, s32, s31, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s3033 : MemEq s30 s33 := fun _ => by simp only [s33, s32, s31, getMem_setPC, getMem_setReg]
    obtain ⟨s34, hneg2, hpc34, hreg34, hmem34, hq34_u⟩ :=
      bi_neg_spec env hq hq (SlotAliasOrDisj.refl q) (by decide) rfl hs33_ra hs33_x10 hs33_x11
    have hreg_all : RegsEqOutside ClobSdiv s s34 :=
      ((((((((((hreg_s9.trans hreg_s913).trans (hreg14.mono ClobLeaf_sub_Sdiv)).trans hreg_s1418).trans
        (hreg19.mono ClobLeaf_sub_Sdiv)).trans hreg_s1923).trans (hreg24.mono ClobLeaf_sub_Sdiv)).trans
        hreg_s2429).trans (hreg30.mono ClobUdiv_sub_Sdiv)).trans hreg_s3033).trans (hreg34.mono ClobLeaf_sub_Sdiv))
    have hret_step := step_JALR_ret (regions := regions) (s := s34) (by decide) hret hpc34 decode_343
      (by rw [hreg_all .x4 (by decide), htp])
    set t := s34.setPC (pcAddr retIdx)
    have hmem_t : MemEqOutsideSlots [q, t2, t3, t5] s t := by
      have hm4 : MemEqOutsideSlots [q, t2, t3, t5] s24 s30 :=
        (MemEqOutsideSlots.ofMemEq hmem_s2429).trans
          (hmem30.mono (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))))
      have hm5 : MemEqOutsideSlots [q, t2, t3, t5] s30 s34 :=
        (MemEqOutsideSlots.ofMemEq hmem_s3033).trans (MemEqOutsideSlots.ofSingle (by simp) hmem34)
      exact (((hmem_s9.trans hmem_s924).trans hm4).trans hm5).setPC_right
    have hq_val : readBigS t q = roundDiv (readBigS s num) (readBigS s den) := by
      have hq33_u : readBigU s33 q = readBigU s24 t2 / readBigU s8 t3 := by
        rw [readBigU_eq_of_limbs fun _ _ => hmem_s3033 _, hq30_u, ht2_29, ht3_29]
      have hq33_lt : readBigU s33 q < 2 ^ 639 := by
        rw [hq33_u]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht2_24_lt
      have hq33_s : readBigS s33 q = (readBigU s33 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq33_lt]
      have hq33_fit : Fits10 (-readBigS s33 q) := by
        rw [hq33_s]; exact fits10_neg_of_nat_lt hq33_lt
      have hq34_s : readBigS s34 q = -readBigS s33 q := bi_neg_signed hq34_u hq33_fit
      have hquot : ((readBigU s24 t2 / readBigU s8 t3 : Nat) : Int) =
          (2 * (-readBigS s num) + readBigS s den) / (2 * readBigS s den) := by
        rw [Int.natCast_ediv, ht2_24_u_eq, ht3_u_eq]
      rw [show readBigS t q = readBigS s34 q from rfl, hq34_s, hq33_s, hq33_u, hquot]
      unfold roundDiv; rw [if_neg (not_le.mpr hneg)]
    have hruns := ((((((((((((hpre1.trans hadd3).trans h7).trans hpre_n1).trans hneg1).trans hpre_n2).trans
      hadd1).trans hpre_n3).trans hadd2).trans hpre_n4).trans hudiv).trans hpre_n5).trans hneg2).trans hret_step
    exact ⟨t, hruns.weaken (by decide), rfl, hreg_all.setPC_right, hmem_t, hq_val⟩
  · -- Non-negative branch: PC 310..323
    have hnn : 0 ≤ readBigS s num := not_lt.mp hneg
    have hslt : BitVec.slt (s9.getReg .x5) (s9.getReg .x0) = false := by
      rw [hs9_x5, getReg_x0]; exact Bool.eq_false_iff.mpr fun hc => hneg ((slotLimb_top_slt_zero s num).mp hc)
    have h8 := step_BLT_notTaken (regions := regions) (s := s9) (by decide) rfl decode_309 hslt
    set s10 := s9.setPC (pcAddr 310)
    -- PC 310..313: bi_add(t2, num, num)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_310
    set s11 := (s10.setReg .x10 (s10.getReg .x8 + signExtend12 160)).setPC (pcAddr 311)
    have h10 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_311
    set s12 := (s11.setReg .x11 (s11.getReg .x25 + signExtend12 0)).setPC (pcAddr 312)
    have h11 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_312
    set s13 := (s12.setReg .x12 (s12.getReg .x25 + signExtend12 0)).setPC (pcAddr 313)
    have h12 := step_JAL (regions := regions) (s := s13) (target := PC_bi_add) (by decide) (by decide) rfl decode_313 (by decide)
    set s14 := (s13.setReg .x1 (pcAddr 314)).setPC (pcAddr PC_bi_add)
    have hpre_p1 := (((h8.trans h9).trans h10).trans h11).trans h12
    have hs14_ra : s14.getReg .x1 = pcAddr 314 := by simp only [s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs14_x10 : s14.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs14_x11 : s14.getReg .x11 = BitVec.ofNat 64 num := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_x25]
      exact addr_add_zero num (by omega)
    have hs14_x12 : s14.getReg .x12 = BitVec.ofNat 64 num := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_x25]
      exact addr_add_zero num (by omega)
    have hreg_s914 : RegsEqOutside ClobSdiv s9 s14 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s914 : MemEq s9 s14 := fun _ => by simp only [s14, s13, s12, s11, s10, getMem_setPC, getMem_setReg]
    obtain ⟨s15, hadd1, hpc15, hreg15, hmem15, ht2_15_u⟩ :=
      bi_add_spec env ht2 hnum hnum (SlotAliasOrDisj.ofDisj hn2.symm) (SlotAliasOrDisj.ofDisj hn2.symm) (by decide)
        rfl hs14_ra hs14_x10 hs14_x11 hs14_x12
    have habs_nn : |readBigS s num| = readBigS s num := abs_of_nonneg hnn
    have hfit_2n : Fits10 (2 * readBigS s num) := by
      rw [habs_nn] at hNumFit
      exact fits10_two_mul_of_add_pos hnn hDpos hNumFit
    have ht2_15_s : readBigS s15 t2 = 2 * readBigS s num := by
      have h14n : readBigS s14 num = readBigS s num :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s914 _).trans hN9
      have hfit : Fits10 (readBigS s14 num + readBigS s14 num) := by rw [h14n, ← two_mul]; exact hfit_2n
      rw [bi_add_signed ht2_15_u hfit, h14n, two_mul]
    -- PC 314..317: bi_add(t2, t2, den)
    have h13 := step_ADDI (regions := regions) (s := s15) (by decide) hpc15 decode_314
    set s16 := (s15.setReg .x10 (s15.getReg .x8 + signExtend12 160)).setPC (pcAddr 315)
    have h14 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_315
    set s17 := (s16.setReg .x11 (s16.getReg .x10 + signExtend12 0)).setPC (pcAddr 316)
    have h15 := step_ADDI (regions := regions) (s := s17) (by decide) rfl decode_316
    set s18 := (s17.setReg .x12 (s17.getReg .x26 + signExtend12 0)).setPC (pcAddr 317)
    have h16 := step_JAL (regions := regions) (s := s18) (target := PC_bi_add) (by decide) (by decide) rfl decode_317 (by decide)
    set s19 := (s18.setReg .x1 (pcAddr 318)).setPC (pcAddr PC_bi_add)
    have hpre_p2 := ((h13.trans h14).trans h15).trans h16
    have hs15_s0 : s15.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg15 .x8 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0]
    have hs15_x24 : s15.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg15 .x24 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x24]
    have hs15_x26 : s15.getReg .x26 = BitVec.ofNat 64 den := by
      rw [hreg15 .x26 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x26]
    have hs16_x10 : s16.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs19_ra : s19.getReg .x1 = pcAddr 318 := by simp only [s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs19_x10 : s19.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s19, s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs16_x10]
    have hs19_x11 : s19.getReg .x11 = BitVec.ofNat 64 t2 := by
      simp only [s19, s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs16_x10]
      exact addr_add_zero t2 (by omega)
    have hs19_x12 : s19.getReg .x12 = BitVec.ofNat 64 den := by
      simp only [s19, s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x26]
      exact addr_add_zero den (by omega)
    have hreg_s1519 : RegsEqOutside ClobSdiv s15 s19 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      simp only [s19, s18, s17, s16, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s1519 : MemEq s15 s19 := fun _ => by simp only [s19, s18, s17, s16, getMem_setPC, getMem_setReg]
    obtain ⟨s20, hadd2, hpc20, hreg20, hmem20, ht2_20_u⟩ :=
      bi_add_spec env ht2 ht2 hden (SlotAliasOrDisj.refl t2) (SlotAliasOrDisj.ofDisj hd2.symm) (by decide)
        rfl hs19_ra hs19_x10 hs19_x11 hs19_x12
    have hmem_t2_only : MemEqOutsideSlots [t2] s9 s20 := by
      have hm1 : MemEqOutsideSlots [t2] s9 s15 :=
        (MemEqOutsideSlots.ofMemEq hmem_s914).trans (MemEqOutsideSlots.ofSingle (by simp) hmem15)
      have hm2 : MemEqOutsideSlots [t2] s15 s20 :=
        (MemEqOutsideSlots.ofMemEq hmem_s1519).trans (MemEqOutsideSlots.ofSingle (by simp) hmem20)
      exact hm1.trans hm2
    have hD19 : readBigS s19 den = readBigS s den := by
      have hm : MemEqOutsideSlots [t2] s9 s19 :=
        ((MemEqOutsideSlots.ofMemEq hmem_s914).trans (MemEqOutsideSlots.ofSingle (by simp) hmem15)).trans
          (MemEqOutsideSlots.ofMemEq hmem_s1519)
      rw [readBigS_frame_slots (by omega) (by intro b hb; simp at hb; subst hb; exact hd2) hm, hD9]
    have ht2_20_s : readBigS s20 t2 = 2 * readBigS s num + readBigS s den := by
      have h19t2 : readBigS s19 t2 = 2 * readBigS s num :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s1519 _).trans ht2_15_s
      have hfit : Fits10 (readBigS s19 t2 + readBigS s19 den) := by
        rw [h19t2, hD19]; rwa [habs_nn] at hNumFit
      rw [bi_add_signed ht2_20_u hfit, h19t2, hD19]
    have ht2_20_nn : 0 ≤ readBigS s20 t2 := by
      rw [ht2_20_s]; exact add_nonneg (mul_nonneg (by norm_num) hnn) (le_of_lt hDpos)
    have ht2_20_lt : readBigU s20 t2 < 2 ^ 639 := readBigU_lt_639_of_nonneg ht2_20_nn
    have ht2_20_u_eq : (readBigU s20 t2 : Int) = 2 * readBigS s num + readBigS s den := by
      rw [readBigU_eq_readBigS_of_nonneg ht2_20_nn, ht2_20_s]
    -- PC 318..323: bi_udiv(q, t5, t2, t3), JALR x0, x4, 0
    have h17 := step_ADDI (regions := regions) (s := s20) (by decide) hpc20 decode_318
    set s21 := (s20.setReg .x10 (s20.getReg .x24 + signExtend12 0)).setPC (pcAddr 319)
    have h18 := step_ADDI (regions := regions) (s := s21) (by decide) rfl decode_319
    set s22 := (s21.setReg .x11 (s21.getReg .x8 + signExtend12 400)).setPC (pcAddr 320)
    have h19 := step_ADDI (regions := regions) (s := s22) (by decide) rfl decode_320
    set s23 := (s22.setReg .x12 (s22.getReg .x8 + signExtend12 160)).setPC (pcAddr 321)
    have h20 := step_ADDI (regions := regions) (s := s23) (by decide) rfl decode_321
    set s24 := (s23.setReg .x13 (s23.getReg .x8 + signExtend12 240)).setPC (pcAddr 322)
    have h21 := step_JAL (regions := regions) (s := s24) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_322 (by decide)
    set s25 := (s24.setReg .x3 (pcAddr 323)).setPC (pcAddr PC_bi_udiv)
    have hpre_p3 := (((h17.trans h18).trans h19).trans h20).trans h21
    have hs20_s0 : s20.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg20 .x8 (by decide)]; simp only [s19, s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs15_s0]
    have hs20_x24 : s20.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg20 .x24 (by decide)]; simp only [s19, s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs15_x24]
    have hs25_gp : s25.getReg .x3 = pcAddr 323 := by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs25_x10 : s25.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_x24]
      exact addr_add_zero q (by omega)
    have hs25_x11 : s25.getReg .x11 = BitVec.ofNat 64 t5 := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
      exact addr_add_imm (base := sb) (off := 400) (by omega) (by decide)
    have hs25_x12 : s25.getReg .x12 = BitVec.ofNat 64 t2 := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
      exact addr_add_imm (base := sb) (off := 160) (by omega) (by decide)
    have hs25_x13 : s25.getReg .x13 = BitVec.ofNat 64 t3 := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
      exact addr_add_imm (base := sb) (off := 240) (by omega) (by decide)
    have hreg_s2025 : RegsEqOutside ClobSdiv s20 s25 := by
      intro r hr
      have h3 : r ≠ .x3 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_ne _ _ h3,
        getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s2025 : MemEq s20 s25 := fun _ => by simp only [s25, s24, s23, s22, s21, getMem_setPC, getMem_setReg]
    have ht3_25 : readBigU s25 t3 = readBigU s8 t3 := by
      rw [readBigU_eq_of_limbs fun _ _ => hmem_s2025 _,
          readBigU_frame_slots (by omega) (by intro b hb; simp at hb; subst hb; exact hd23.symm) hmem_t2_only,
          ht3_9]
    have ht2_25 : readBigU s25 t2 = readBigU s20 t2 := readBigU_eq_of_limbs fun _ _ => hmem_s2025 _
    obtain ⟨s26, hudiv, hpc26, hreg26, hmem26, hq26_u, _⟩ :=
      bi_udiv_spec env hq ht5 ht2 ht3 hq5 hq2 hq3 hd25.symm hd35.symm (by decide)
        (ht3_25 ▸ ht3_pos) (ht3_25 ▸ ht3_lt) rfl hs25_gp hs25_x10 hs25_x11 hs25_x12 hs25_x13
    have hreg_all : RegsEqOutside ClobSdiv s s26 :=
      ((((((hreg_s9.trans hreg_s914).trans (hreg15.mono ClobLeaf_sub_Sdiv)).trans hreg_s1519).trans
        (hreg20.mono ClobLeaf_sub_Sdiv)).trans hreg_s2025).trans (hreg26.mono ClobUdiv_sub_Sdiv))
    have hret_step := step_JALR_ret (regions := regions) (s := s26) (by decide) hret hpc26 decode_323
      (by rw [hreg_all .x4 (by decide), htp])
    set t := s26.setPC (pcAddr retIdx)
    have hmem_t : MemEqOutsideSlots [q, t2, t3, t5] s t := by
      have hm1 : MemEqOutsideSlots [q, t2, t3, t5] s9 s20 :=
        hmem_t2_only.mono (by intro b hb; simp at hb ⊢; right; left; exact hb)
      have hm2 : MemEqOutsideSlots [q, t2, t3, t5] s20 s26 :=
        (MemEqOutsideSlots.ofMemEq hmem_s2025).trans
          (hmem26.mono (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))))
      exact ((hmem_s9.trans hm1).trans hm2).setPC_right
    have hq_val : readBigS t q = roundDiv (readBigS s num) (readBigS s den) := by
      have hq26_lt : readBigU s26 q < 2 ^ 639 := by
        rw [hq26_u, ht2_25]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht2_20_lt
      rw [show readBigS t q = readBigS s26 q from rfl]
      have hq26_s : readBigS s26 q = (readBigU s26 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq26_lt]
      rw [hq26_s, hq26_u, ht2_25, ht3_25, Int.natCast_ediv, ht2_20_u_eq, ht3_u_eq]
      unfold roundDiv; rw [if_pos hnn]
    have hruns := ((((((((hpre1.trans hadd3).trans h7).trans hpre_p1).trans hadd1).trans hpre_p2).trans
      hadd2).trans hpre_p3).trans hudiv).trans hret_step
    exact ⟨t, hruns.weaken (by decide), rfl, hreg_all.setPC_right, hmem_t, hq_val⟩

end HermiteSVP.LLL.BigInt
