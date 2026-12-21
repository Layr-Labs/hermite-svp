import Submission.Riscv.BigIntLeaf

/-!
# 9-Limb Variable-Width BigInt Division Subroutines (`bi_udiv`, `bi_sdiv_exact`, `bi_round_div`)

Verifies exact functional correctness, memory framing, register preservation, and
parametric `(al, bl)` cycle bounds for:
- `bi_udiv(q, rem, num, den)` (PC 405..463, ret in `gp`, `≤ udivCycles al bl`)
- `bi_sdiv_exact(q, num, den)` (PC 339..361, ret in `tp`, `≤ sdivCycles al bl`)
- `bi_round_div(q, num, den)` (PC 362..404, ret in `tp`, `≤ rdivCycles al bl`)
-/

namespace HermiteSVP.LLL.BigInt

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore HermiteSVP.LLL.Math

/-! ## Parametric Cycle Bounds -/

def udivCycles (al bl : Nat) : Nat :=
  205 + al * (64 * (28 * bl + 28) + 11)

def sdivCycles (al bl : Nat) : Nat :=
  udivCycles al bl + 240

def rdivCycles (al bl : Nat) : Nat :=
  udivCycles al bl + 620

lemma udivCycles_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    udivCycles a1 b1 ≤ udivCycles a2 b2 := by
  unfold udivCycles
  have h1 : 64 * (28 * b1 + 28) + 11 ≤ 64 * (28 * b2 + 28) + 11 := by omega
  have h2 := Nat.mul_le_mul ha h1
  omega

/-! ## Multi-Slot Memory Framing Helper -/

/-- Two states agree on all memory addresses outside a list of 72-byte slots. -/
def MemEqOutsideSlots (slots : List Nat) (s1 s2 : State) : Prop :=
  ∀ a : Word, (∀ b ∈ slots, ¬ (b ≤ a.toNat ∧ a.toNat < b + 72)) → s2.getMem a = s1.getMem a

lemma MemEqOutsideSlots.refl (slots : List Nat) (s : State) : MemEqOutsideSlots slots s s :=
  fun _ _ => rfl

lemma MemEqOutsideSlots.trans {slots : List Nat} {s1 s2 s3 : State}
    (h1 : MemEqOutsideSlots slots s1 s2) (h2 : MemEqOutsideSlots slots s2 s3) :
    MemEqOutsideSlots slots s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

lemma MemEqOutsideSlots.setPC_right {slots : List Nat} {s1 s2 : State} {pc : Word}
    (h : MemEqOutsideSlots slots s1 s2) : MemEqOutsideSlots slots s1 (s2.setPC pc) := h

lemma MemEqOutsideSlots.ofSingle {b : Nat} {slots : List Nat} {s1 s2 : State}
    (hb : b ∈ slots) (h : MemEqOutside b (b + 72) s1 s2) : MemEqOutsideSlots slots s1 s2 :=
  fun a ha => h a (ha b hb)

lemma MemEqOutsideSlots.ofSubRange {b len : Nat} {slots : List Nat} {s1 s2 : State}
    (hb : b ∈ slots) (hlen : len ≤ 72) (h : MemEqOutside b (b + len) s1 s2) :
    MemEqOutsideSlots slots s1 s2 :=
  fun a ha => h a (by have := ha b hb; omega)

lemma MemEqOutsideSlots.ofMemEq {slots : List Nat} {s1 s2 : State} (h : MemEq s1 s2) :
    MemEqOutsideSlots slots s1 s2 :=
  fun a _ => h a

lemma MemEqOutsideSlots.mono {l1 l2 : List Nat} {s1 s2 : State}
    (hsub : ∀ b ∈ l1, b ∈ l2) (h : MemEqOutsideSlots l1 s1 s2) :
    MemEqOutsideSlots l2 s1 s2 :=
  fun a ha => h a (fun b hb => ha b (hsub b hb))

lemma readBigU_frame_slots {s1 s2 : State} {slots : List Nat} {base : Nat}
    (hbound : base + 72 < 2 ^ 64)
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
    (hbound : base + 72 < 2 ^ 64)
    (hdisj : ∀ b ∈ slots, SlotDisj base b)
    (hmem : MemEqOutsideSlots slots s1 s2) :
    readBigS s2 base = readBigS s1 base := by
  unfold readBigS; rw [readBigU_frame_slots hbound hdisj hmem]

lemma slotLimb_frame_slots {s1 s2 : State} {slots : List Nat} {base i : Nat}
    (hbound : base + 72 < 2 ^ 64) (hi : i < 9)
    (hdisj : ∀ b ∈ slots, SlotDisj base b)
    (hmem : MemEqOutsideSlots slots s1 s2) :
    slotLimb s2 base i = slotLimb s1 base i := by
  unfold slotLimb
  apply hmem
  intro b hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hdisj b hb with h1 | h1 <;> omega

/-! ## Helper Arithmetic Lemmas for Variable-Limb Binary Long Division -/

private lemma even_or_one_eq_add_one (w : Word) (heven : w.toNat % 2 = 0) :
    (w ||| signExtend12 1).toNat = w.toNat + 1 := by
  have h1 : signExtend12 1 = (1#64 : Word) := by decide
  rw [h1]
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

private lemma addr_sub1 {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + signExtend12 (-1) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (signExtend12 (-1)).toNat = 2 ^ 64 - 1 := by decide
  have hn' : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn']
  omega

private lemma readBigNat_eq_readBigU_of_hi_zero {s : State} {base m : Nat}
    (hm : m ≤ 9) (hzero : ∀ i, m ≤ i → i < 9 → slotLimb s base i = 0) :
    readBigNat s base m = readBigU s base := by
  unfold readBigU readBigNat
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  have htail : ∑ i ∈ Finset.Ico m 9, (slotLimb s base i).toNat * (2 ^ 64) ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
    have h0n : (0 : Word).toNat = 0 := rfl
    rw [hzero i h1 h2, h0n, Nat.zero_mul]
  rw [htail, Nat.add_zero]

private lemma slotLimb_zero_of_readBigU_lt {s : State} {base n i : Nat}
    (hi : i < 9) (hni : n ≤ i) (hlt : readBigU s base < (2 ^ 64) ^ n) :
    slotLimb s base i = 0 := by
  by_contra hne
  have hpos : 1 ≤ (slotLimb s base i).toNat := by
    by_contra h0
    apply hne
    apply BitVec.eq_of_toNat_eq
    have h0n : (0 : Word).toNat = 0 := rfl
    rw [h0n]
    omega
  have hmem : i ∈ Finset.range 9 := Finset.mem_range.mpr hi
  have hterm : (slotLimb s base i).toNat * (2 ^ 64) ^ i ≤ readBigU s base :=
    Finset.single_le_sum (f := fun j => (slotLimb s base j).toNat * (2 ^ 64) ^ j)
      (fun _ _ => Nat.zero_le _) hmem
  have hpow : (2 ^ 64) ^ n ≤ (2 ^ 64) ^ i := Nat.pow_le_pow_right (by decide) hni
  have hge : (2 ^ 64) ^ n ≤ (slotLimb s base i).toNat * (2 ^ 64) ^ i := by
    calc (2 ^ 64) ^ n ≤ (2 ^ 64) ^ i := hpow
      _ = 1 * (2 ^ 64) ^ i := (Nat.one_mul _).symm
      _ ≤ (slotLimb s base i).toNat * (2 ^ 64) ^ i := Nat.mul_le_mul_right _ hpos
  omega

private lemma prefix_bit_step (s : State) (num li bi : Nat) (hli : li < 9) (hbi : bi < 64) :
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
  have hsplit : readBigU s num = readBigNat s num li +
      (slotLimb s num li).toNat * (2 ^ 64) ^ li +
      (2 ^ 64) ^ (li + 1) * ∑ j ∈ Finset.range (8 - li), (slotLimb s num (li + 1 + j)).toNat * (2 ^ 64) ^ j := by
    unfold readBigU readBigNat
    rw [← Finset.sum_range_add_sum_Ico _ (show li + 1 ≤ 9 by omega)]
    rw [Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hsub : 9 - (li + 1) = 8 - li := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  set T := ∑ j ∈ Finset.range (8 - li), (slotLimb s num (li + 1 + j)).toNat * (2 ^ 64) ^ j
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

/-! ## 1. `bi_udiv(q, rem, num, den)` (PC 405..463): `≤ udivCycles al bl` cycles -/

/-- Active-limb scan for `den` (`PC 416..423`): finds the highest nonzero limb `bl' - 1`
    (or `0` if all limbs above 0 are zero), returning at `PC 423` with `x5 = bl' - 1`. -/
private lemma udiv_bl_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {den : Nat} (hden : ValidSlot regions den) :
    ∀ (idx : Nat), idx < 9 → ∀ (s : State),
      s.pc = pcAddr 416 →
      s.getReg .x17 = BitVec.ofNat 64 den →
      s.getReg .x5 = BitVec.ofNat 64 idx →
      (∀ i, idx < i → i < 9 → slotLimb s den i = 0) →
      ∃ (t : State) (bl : Nat),
        RunsLe regions s t (7 * idx + 5) ∧
        t.pc = pcAddr 423 ∧
        1 ≤ bl ∧ bl ≤ idx + 1 ∧
        RegsEqOutside [.x5, .x6] s t ∧
        MemEq s t ∧
        t.getReg .x5 = BitVec.ofNat 64 (bl - 1) ∧
        (∀ i, bl ≤ i → i < 9 → slotLimb t den i = 0) ∧
        (bl = 1 ∨ slotLimb t den (bl - 1) ≠ 0)
  | 0, _, s, hpc, _, hx5, hhi => by
    have heq : s.getReg .x5 = s.getReg .x0 := by rw [hx5, getReg_x0]; rfl
    have h0 := step_BEQ_taken (regions := regions) (s := s) (target := 423) (by decide) (by decide) hpc decode_416 (by decide) heq
    set t := s.setPC (pcAddr 423)
    exact ⟨t, 1, h0.weaken (by decide), rfl, le_rfl, le_rfl,
      RegsEqOutside.refl _ _, fun _ => rfl, hx5, fun i hi1 hi2 => hhi i (by omega) hi2, Or.inl rfl⟩
  | idx + 1, hidx, s, hpc, hx17, hx5, hhi => by
    have hltD := hden.base_lt env
    have hacc := hden.limb_access env hidx false
    have hne0 : s.getReg .x5 ≠ s.getReg .x0 := by
      rw [hx5, getReg_x0]; apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_ne_zero idx
    have h0 := step_BEQ_notTaken (regions := regions) (s := s) (by decide) hpc decode_416 hne0
    set s1 := s.setPC (pcAddr 417)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_417
    set s2 := (s1.setReg .x6 (s1.getReg .x5 <<< 3)).setPC (pcAddr 418)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_418
    set s3 := (s2.setReg .x6 (s2.getReg .x17 + s2.getReg .x6)).setPC (pcAddr 419)
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * (idx + 1)) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    have hs3_addr : s3.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (den + 8 * (idx + 1)) := by
      simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs2_x6]
      have hx17_2 : s2.getReg .x17 = BitVec.ofNat 64 den := by
        simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx17]
      rw [hx17_2, addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_419
      (by rw [hs3_addr]; exact hacc.2.1) (by rw [hs3_addr]; exact hacc.2.2.1) (by rw [hs3_addr]; exact hacc.2.2.2)
    set s4 := (s3.setReg .x6 (s3.getMem (s3.getReg .x6 + signExtend12 0))).setPC (pcAddr 420)
    have hpre := ((h0.trans h1).trans h2).trans h3
    have hs4_x6 : s4.getReg .x6 = slotLimb s den (idx + 1) := by
      have h4_6 : s4.getReg .x6 = s3.getMem (s3.getReg .x6 + signExtend12 0) := by
        simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [h4_6, hs3_addr]; simp only [s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
    have hreg_s4 : RegsEqOutside [.x5, .x6] s s4 := by
      intro r hr
      have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h6]
    have hmem_s4 : MemEq s s4 := fun _ => by simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    by_cases hnz : slotLimb s den (idx + 1) ≠ 0
    · have hne : s4.getReg .x6 ≠ s4.getReg .x0 := by rw [hs4_x6, getReg_x0]; exact hnz
      have h4 := step_BNE_taken (regions := regions) (s := s4) (target := 423) (by decide) (by decide) rfl decode_420 (by decide) hne
      set t := s4.setPC (pcAddr 423)
      refine ⟨t, idx + 2, (hpre.trans h4).weaken (by omega), rfl, by omega, le_rfl,
        hreg_s4.setPC_right, hmem_s4, ?_, ?_, ?_⟩
      · simp only [t, getReg_setPC, show idx + 2 - 1 = idx + 1 by omega]
        simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx5]
      · intro i hi1 hi2
        have hm : slotLimb t den i = slotLimb s den i := hmem_s4 _
        rw [hm]; exact hhi i (by omega) hi2
      · right
        have hm : slotLimb t den (idx + 2 - 1) = slotLimb s den (idx + 1) := hmem_s4 _
        rw [hm]; exact hnz
    · push Not at hnz
      have heq : s4.getReg .x6 = s4.getReg .x0 := by rw [hs4_x6, getReg_x0, hnz]
      have h4 := step_BNE_notTaken (regions := regions) (s := s4) (by decide) rfl decode_420 heq
      set s5 := s4.setPC (pcAddr 421)
      have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_421
      set s6 := (s5.setReg .x5 (s5.getReg .x5 + signExtend12 (-1))).setPC (pcAddr 422)
      have h6 := step_JAL (regions := regions) (s := s6) (target := 416) (by decide) (by decide) rfl decode_422 (by decide)
      set s7 := (s6.setReg .x0 (pcAddr 423)).setPC (pcAddr 416)
      have hs7_eq : s7 = s6.setPC (pcAddr 416) := rfl
      have hreg_s7 : RegsEqOutside [.x5, .x6] s s7 := by
        intro r hr
        have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
        simp only [hs7_eq, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h5r]; exact hreg_s4 r hr
      have hs7_x17 : s7.getReg .x17 = BitVec.ofNat 64 den := by rw [hreg_s7 .x17 (by decide), hx17]
      have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 idx := by
        simp only [hs7_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
        have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (idx + 1) := by
          simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx5]
        rw [hx5_4]; exact addr_sub1 (by omega)
      have hhi7 : ∀ i, idx < i → i < 9 → slotLimb s7 den i = 0 := by
        intro i hi1 hi2
        have hm : slotLimb s7 den i = slotLimb s den i := hmem_s4 _
        rw [hm]
        by_cases hcur : i = idx + 1
        · subst hcur; exact hnz
        · exact hhi i (by omega) hi2
      obtain ⟨t, bl, hrec, hpc_t, hbl1, hbl2, hreg_t, hmem_t, hx5_t, hhi_t, hnz_t⟩ :=
        udiv_bl_loop_spec env hden idx (by omega) s7 rfl hs7_x17 hs7_x5 hhi7
      exact ⟨t, bl, ((((hpre.trans h4).trans h5).trans h6).trans hrec).weaken (by omega),
        hpc_t, hbl1, by omega, hreg_s7.trans hreg_t, fun a => (hmem_t a).trans (hmem_s4 a), hx5_t, hhi_t, hnz_t⟩

/-- Active-limb scan for `num` (`PC 426..433`): finds the highest nonzero limb `al' - 1`
    (or `0` if all limbs above 0 are zero), returning at `PC 433` with `x29 = al' - 1`. -/
private lemma udiv_al_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {num : Nat} (hnum : ValidSlot regions num) :
    ∀ (idx : Nat), idx < 9 → ∀ (s : State),
      s.pc = pcAddr 426 →
      s.getReg .x16 = BitVec.ofNat 64 num →
      s.getReg .x29 = BitVec.ofNat 64 idx →
      (∀ i, idx < i → i < 9 → slotLimb s num i = 0) →
      ∃ (t : State) (al : Nat),
        RunsLe regions s t (7 * idx + 5) ∧
        t.pc = pcAddr 433 ∧
        1 ≤ al ∧ al ≤ idx + 1 ∧
        RegsEqOutside [.x6, .x29] s t ∧
        MemEq s t ∧
        t.getReg .x29 = BitVec.ofNat 64 (al - 1) ∧
        (∀ i, al ≤ i → i < 9 → slotLimb t num i = 0) ∧
        (al = 1 ∨ slotLimb t num (al - 1) ≠ 0)
  | 0, _, s, hpc, _, hx29, hhi => by
    have heq : s.getReg .x29 = s.getReg .x0 := by rw [hx29, getReg_x0]; rfl
    have h0 := step_BEQ_taken (regions := regions) (s := s) (target := 433) (by decide) (by decide) hpc decode_426 (by decide) heq
    set t := s.setPC (pcAddr 433)
    exact ⟨t, 1, h0.weaken (by decide), rfl, le_rfl, le_rfl,
      RegsEqOutside.refl _ _, fun _ => rfl, hx29, fun i hi1 hi2 => hhi i (by omega) hi2, Or.inl rfl⟩
  | idx + 1, hidx, s, hpc, hx16, hx29, hhi => by
    have hltN := hnum.base_lt env
    have hacc := hnum.limb_access env hidx false
    have hne0 : s.getReg .x29 ≠ s.getReg .x0 := by
      rw [hx29, getReg_x0]; apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_ne_zero idx
    have h0 := step_BEQ_notTaken (regions := regions) (s := s) (by decide) hpc decode_426 hne0
    set s1 := s.setPC (pcAddr 427)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_427
    set s2 := (s1.setReg .x6 (s1.getReg .x29 <<< 3)).setPC (pcAddr 428)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_428
    set s3 := (s2.setReg .x6 (s2.getReg .x16 + s2.getReg .x6)).setPC (pcAddr 429)
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * (idx + 1)) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx29]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    have hs3_addr : s3.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (num + 8 * (idx + 1)) := by
      simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs2_x6]
      have hx16_2 : s2.getReg .x16 = BitVec.ofNat 64 num := by
        simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16]
      rw [hx16_2, addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_429
      (by rw [hs3_addr]; exact hacc.2.1) (by rw [hs3_addr]; exact hacc.2.2.1) (by rw [hs3_addr]; exact hacc.2.2.2)
    set s4 := (s3.setReg .x6 (s3.getMem (s3.getReg .x6 + signExtend12 0))).setPC (pcAddr 430)
    have hpre := ((h0.trans h1).trans h2).trans h3
    have hs4_x6 : s4.getReg .x6 = slotLimb s num (idx + 1) := by
      have h4_6 : s4.getReg .x6 = s3.getMem (s3.getReg .x6 + signExtend12 0) := by
        simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [h4_6, hs3_addr]; simp only [s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
    have hreg_s4 : RegsEqOutside [.x6, .x29] s s4 := by
      intro r hr
      have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h6]
    have hmem_s4 : MemEq s s4 := fun _ => by simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    by_cases hnz : slotLimb s num (idx + 1) ≠ 0
    · have hne : s4.getReg .x6 ≠ s4.getReg .x0 := by rw [hs4_x6, getReg_x0]; exact hnz
      have h4 := step_BNE_taken (regions := regions) (s := s4) (target := 433) (by decide) (by decide) rfl decode_430 (by decide) hne
      set t := s4.setPC (pcAddr 433)
      refine ⟨t, idx + 2, (hpre.trans h4).weaken (by omega), rfl, by omega, le_rfl,
        hreg_s4.setPC_right, hmem_s4, ?_, ?_, ?_⟩
      · simp only [t, getReg_setPC, show idx + 2 - 1 = idx + 1 by omega]
        simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx29]
      · intro i hi1 hi2
        have hm : slotLimb t num i = slotLimb s num i := hmem_s4 _
        rw [hm]; exact hhi i (by omega) hi2
      · right
        have hm : slotLimb t num (idx + 2 - 1) = slotLimb s num (idx + 1) := hmem_s4 _
        rw [hm]; exact hnz
    · push Not at hnz
      have heq : s4.getReg .x6 = s4.getReg .x0 := by rw [hs4_x6, getReg_x0, hnz]
      have h4 := step_BNE_notTaken (regions := regions) (s := s4) (by decide) rfl decode_430 heq
      set s5 := s4.setPC (pcAddr 431)
      have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_431
      set s6 := (s5.setReg .x29 (s5.getReg .x29 + signExtend12 (-1))).setPC (pcAddr 432)
      have h6 := step_JAL (regions := regions) (s := s6) (target := 426) (by decide) (by decide) rfl decode_432 (by decide)
      set s7 := (s6.setReg .x0 (pcAddr 433)).setPC (pcAddr 426)
      have hs7_eq : s7 = s6.setPC (pcAddr 426) := rfl
      have hreg_s7 : RegsEqOutside [.x6, .x29] s s7 := by
        intro r hr
        have h29r : r ≠ .x29 := fun h => hr (by subst h; decide)
        simp only [hs7_eq, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h29r]; exact hreg_s4 r hr
      have hs7_x16 : s7.getReg .x16 = BitVec.ofNat 64 num := by rw [hreg_s7 .x16 (by decide), hx16]
      have hs7_x29 : s7.getReg .x29 = BitVec.ofNat 64 idx := by
        simp only [hs7_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
        have hx29_4 : s4.getReg .x29 = BitVec.ofNat 64 (idx + 1) := by
          simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx29]
        rw [hx29_4]; exact addr_sub1 (by omega)
      have hhi7 : ∀ i, idx < i → i < 9 → slotLimb s7 num i = 0 := by
        intro i hi1 hi2
        have hm : slotLimb s7 num i = slotLimb s num i := hmem_s4 _
        rw [hm]
        by_cases hcur : i = idx + 1
        · subst hcur; exact hnz
        · exact hhi i (by omega) hi2
      obtain ⟨t, al, hrec, hpc_t, hal1, hal2, hreg_t, hmem_t, hx29_t, hhi_t, hnz_t⟩ :=
        udiv_al_loop_spec env hnum idx (by omega) s7 rfl hs7_x16 hs7_x29 hhi7
      exact ⟨t, al, ((((hpre.trans h4).trans h5).trans h6).trans hrec).weaken (by omega),
        hpc_t, hal1, by omega, hreg_s7.trans hreg_t, fun a => (hmem_t a).trans (hmem_s4 a), hx29_t, hhi_t, hnz_t⟩

/-- Single bit step of variable-limb `bi_udiv` (`PC 438..457 -> PC 438`),
    taking `≤ 28 * bl + 28` cycles. -/
private lemma udiv_bit_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {q rem num den bl : Nat}
    (hrem : ValidSlot regions rem) (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    (hbl1 : 1 ≤ bl) (hbl9 : bl ≤ 9)
    {N D Q_hi q_acc : Nat} (hDpos : 0 < D) (hDlt : D < (2 ^ 64) ^ bl)
    {li bi : Nat} (hli : li < 9) (hbi : bi < 64) (hqacc_lt : q_acc < 2 ^ (63 - bi))
    (s : State) (retIdx : Nat)
    (hpc : s.pc = pcAddr 438)
    (hgp : s.getReg .x3 = pcAddr retIdx)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (8 * bl))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 q)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 rem)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 num)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 den)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 li)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (((slotLimb s num li).toNat % 2 ^ (bi + 1)) * 2 ^ (63 - bi) + q_acc))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (bi + 1))
    (hN : readBigU s num = N)
    (hD : readBigNat s den bl = D)
    (hinv_eq : (Q_hi * 2 ^ (63 - bi) + q_acc) * D + readBigNat s rem bl = N / 2 ^ (64 * li + (bi + 1)))
    (hinv_rem : readBigNat s rem bl < D) :
    ∃ (t : State) (q_acc' : Nat),
      RunsLe regions s t (28 * bl + 28) ∧
      t.pc = pcAddr 438 ∧
      q_acc' < 2 ^ (64 - bi) ∧
      RegsEqOutside ClobUdiv s t ∧
      MemEqOutside rem (rem + 8 * bl) s t ∧
      t.getReg .x3 = pcAddr retIdx ∧
      t.getReg .x2 = BitVec.ofNat 64 (8 * bl) ∧
      t.getReg .x14 = BitVec.ofNat 64 q ∧
      t.getReg .x15 = BitVec.ofNat 64 rem ∧
      t.getReg .x16 = BitVec.ofNat 64 num ∧
      t.getReg .x17 = BitVec.ofNat 64 den ∧
      t.getReg .x29 = BitVec.ofNat 64 li ∧
      t.getReg .x30 = BitVec.ofNat 64 (((slotLimb t num li).toNat % 2 ^ bi) * 2 ^ (64 - bi) + q_acc') ∧
      t.getReg .x31 = BitVec.ofNat 64 bi ∧
      readBigU t num = N ∧
      readBigNat t den bl = D ∧
      (Q_hi * 2 ^ (64 - bi) + q_acc') * D + readBigNat t rem bl = N / 2 ^ (64 * li + bi) ∧
      readBigNat t rem bl < D := by
  have hltR := hrem.base_lt env
  have hltN := hnum.base_lt env
  have hltD := hden.base_lt env
  -- PC 438..443: extract MSB of x30, shift x30 left 1, call bi_shl1_n(rem, bit, 8*bl)
  have hne0 : s.getReg .x31 ≠ s.getReg .x0 := by
    rw [hx31, getReg_x0]; apply word_ne_of_toNat_ne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_ne_zero bi
  have h0 := step_BEQ_notTaken (regions := regions) (s := s) (by decide) hpc decode_438 hne0
  set s1 := s.setPC (pcAddr 439)
  have h1 := step_SRLI (regions := regions) (s := s1) (by decide) rfl decode_439
  set s2 := (s1.setReg .x11 (s1.getReg .x30 >>> 63)).setPC (pcAddr 440)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_440
  set s3 := (s2.setReg .x30 (s2.getReg .x30 <<< 1)).setPC (pcAddr 441)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_441
  set s4 := (s3.setReg .x10 (s3.getReg .x15 + signExtend12 0)).setPC (pcAddr 442)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_442
  set s5 := (s4.setReg .x12 (s4.getReg .x2 + signExtend12 0)).setPC (pcAddr 443)
  have h5 := step_JAL (regions := regions) (s := s5) (target := PC_bi_shl1_n) (by decide) (by decide) rfl decode_443 (by decide)
  set s6 := (s5.setReg .x1 (pcAddr 444)).setPC (pcAddr PC_bi_shl1_n)
  have hpre1 := ((((h0.trans h1).trans h2).trans h3).trans h4).trans h5
  set w := (slotLimb s num li).toNat
  set bit := (w % 2 ^ (bi + 1)) / 2 ^ bi
  have hbit_le : bit ≤ 1 := by
    have hlt : w % 2 ^ (bi + 1) < 2 * 2 ^ bi := by rw [mul_comm, ← pow_succ]; exact Nat.mod_lt w (Nat.two_pow_pos _)
    have : bit < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt
    omega
  have hdecomp_w : w % 2 ^ (bi + 1) = bit * 2 ^ bi + w % 2 ^ bi := by
    have h1' := Nat.div_add_mod (w % 2 ^ (bi + 1)) (2 ^ bi)
    have hmod : (w % 2 ^ (bi + 1)) % 2 ^ bi = w % 2 ^ bi :=
      Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 (by omega))
    rw [hmod] at h1'; dsimp only [bit]; rw [mul_comm]; exact h1'.symm
  have hlo_lt63 : (w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc < 2 ^ 63 := by
    have h1' : w % 2 ^ bi + 1 ≤ 2 ^ bi := Nat.mod_lt w (Nat.two_pow_pos _)
    have h2' : (w % 2 ^ bi + 1) * 2 ^ (63 - bi) ≤ 2 ^ bi * 2 ^ (63 - bi) :=
      Nat.mul_le_mul_right _ h1'
    have hp : 2 ^ bi * 2 ^ (63 - bi) = 2 ^ 63 := by rw [← pow_add, show bi + (63 - bi) = 63 by omega]
    rw [add_mul, one_mul, hp] at h2'
    omega
  have hx30_decomp : (w % 2 ^ (bi + 1)) * 2 ^ (63 - bi) + q_acc =
      bit * 2 ^ 63 + ((w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc) := by
    have hp63 : 2 ^ bi * 2 ^ (63 - bi) = 2 ^ 63 := by rw [← pow_add, show bi + (63 - bi) = 63 by omega]
    rw [hdecomp_w, add_mul, mul_assoc, hp63, add_assoc]
  have hx30_lt : (w % 2 ^ (bi + 1)) * 2 ^ (63 - bi) + q_acc < 2 ^ 64 := by
    rw [hx30_decomp]
    have : bit * 2 ^ 63 ≤ 2 ^ 63 := by
      calc bit * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ hbit_le
        _ = 2 ^ 63 := Nat.one_mul _
    have hp64 : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by decide
    omega
  have hlo_shift_lt : (w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc < 2 ^ 64 := by
    have hp : 2 ^ (64 - bi) = 2 * 2 ^ (63 - bi) := by
      rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']
    rw [hp]
    have hrearr : (w % 2 ^ bi) * (2 * 2 ^ (63 - bi)) + 2 * q_acc =
        2 * ((w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc) := by ring
    rw [hrearr]
    have hp64 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 bit := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx30]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx30_lt, Nat.mod_eq_of_lt (lt_of_le_of_lt hbit_le (by decide)),
        Nat.shiftRight_eq_div_pow, hx30_decomp, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt63, Nat.zero_add]
  have hs6_x30 : s6.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc) := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx30]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx30_lt, Nat.mod_eq_of_lt hlo_shift_lt, Nat.shiftLeft_eq, hx30_decomp]
    have hp1 : 2 ^ (63 - bi) * 2 ^ 1 = 2 ^ (64 - bi) := by
      rw [← pow_add, show 63 - bi + 1 = 64 - bi by omega]
    have hp64 : 2 ^ 63 * 2 ^ 1 = 2 ^ 64 := by decide
    have hrearr : (bit * 2 ^ 63 + ((w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc)) * 2 ^ 1 =
        ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc) + 2 ^ 64 * bit := by
      calc (bit * 2 ^ 63 + ((w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc)) * 2 ^ 1
          = bit * (2 ^ 63 * 2 ^ 1) + (w % 2 ^ bi) * (2 ^ (63 - bi) * 2 ^ 1) + q_acc * 2 := by ring
        _ = bit * 2 ^ 64 + (w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc := by rw [hp64, hp1]; ring
        _ = ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc) + 2 ^ 64 * bit := by ring
    rw [hrearr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_shift_lt]
  have hs6_x10 : s6.getReg .x10 = BitVec.ofNat 64 rem := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx15]
    exact addr_add_zero rem (by omega)
  have hs6_x12 : s6.getReg .x12 = BitVec.ofNat 64 (8 * bl) := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hsp]
    exact addr_add_zero (8 * bl) (by omega)
  have hs6_ra : s6.getReg .x1 = pcAddr 444 := by
    simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hreg_s6 : RegsEqOutside ClobUdiv s s6 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
    have h30 : r ≠ .x30 := fun h => hr (by subst h; decide)
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h1,
      getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h10, getReg_setReg_ne _ _ h30, getReg_setReg_ne _ _ h11]
  have hmem_s6 : MemEq s s6 := fun _ => by simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  -- Call bi_shl1_n(rem, bit, 8*bl)
  obtain ⟨s7, cout, hshl, hpc7, hcout_le, hs7_x11, hreg7, hmem7, hrem7_eq⟩ :=
    bi_shl1_n_spec env hrem hbit_le hbl1 hbl9 (by decide) rfl hs6_ra hs6_x10 hs6_x11 hs6_x12
  have hrem6_eq : readBigNat s6 rem bl = readBigNat s rem bl := by
    unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_s6]
  rw [hrem6_eq] at hrem7_eq
  have hreg_s7 : RegsEqOutside ClobUdiv s s7 := hreg_s6.trans (hreg7.mono ClobLeaf_sub_Udiv)
  have hmem_s7 : MemEqOutside rem (rem + 8 * bl) s s7 :=
    fun a ha => (hmem7 a ha).trans (hmem_s6 a)
  have hs7_sp : s7.getReg .x2 = BitVec.ofNat 64 (8 * bl) := by
    rw [hreg7 .x2 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hsp]
  have hs7_gp : s7.getReg .x3 = pcAddr retIdx := by rw [hreg_s7 .x3 (by decide), hgp]
  have hs7_x14 : s7.getReg .x14 = BitVec.ofNat 64 q := by
    rw [hreg7 .x14 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx14]
  have hs7_x15 : s7.getReg .x15 = BitVec.ofNat 64 rem := by
    rw [hreg7 .x15 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx15]
  have hs7_x16 : s7.getReg .x16 = BitVec.ofNat 64 num := by
    rw [hreg7 .x16 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16]
  have hs7_x17 : s7.getReg .x17 = BitVec.ofNat 64 den := by
    rw [hreg7 .x17 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx17]
  have hs7_x29 : s7.getReg .x29 = BitVec.ofNat 64 li := by
    rw [hreg7 .x29 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx29]
  have hs7_x30 : s7.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc) := by
    rw [hreg7 .x30 (by decide), hs6_x30]
  have hs7_x31 : s7.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
    rw [hreg7 .x31 (by decide)]; simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx31]
  have hN7 : readBigU s7 num = N := by
    rw [← hN]; apply readBigU_frame (by omega) (by rcases hrn with h' | h' <;> omega) hmem_s7
  have hD7 : readBigNat s7 den bl = D := by
    rw [← hD]; unfold readBigNat
    apply Finset.sum_congr rfl; intro i hi
    have hi' : i < bl := Finset.mem_range.mp hi
    unfold slotLimb; rw [hmem_s7 _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rcases hrd with h' | h' <;> omega)]
  have hstep_div : N / 2 ^ (64 * li + bi) = 2 * (N / 2 ^ (64 * li + (bi + 1))) + bit := by
    rw [← hN]; exact prefix_bit_step s num li bi hli hbi
  have hdouble_eq : (Q_hi * 2 ^ (64 - bi) + 2 * q_acc) * D + (2 * readBigNat s rem bl + bit) =
      N / 2 ^ (64 * li + bi) := by
    have hp : 2 ^ (64 - bi) = 2 * 2 ^ (63 - bi) := by
      rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']
    rw [hstep_div, ← hinv_eq, hp]; ring
  have h2R_lt_2D : 2 * readBigNat s rem bl + bit < 2 * D := by omega
  -- Helper closure for the `udiv_do_sub` block (PC 450..457 -> PC 438) when 2*R + bit ≥ D
  have do_sub_block : ∀ (sa : State) (ha_pc : sa.pc = pcAddr 450)
      (ha_reg : RegsEqOutside ClobUdiv s sa)
      (ha_mem : MemEqOutside rem (rem + 8 * bl) s sa)
      (ha_sp : sa.getReg .x2 = BitVec.ofNat 64 (8 * bl))
      (ha_gp : sa.getReg .x3 = pcAddr retIdx)
      (ha_x14 : sa.getReg .x14 = BitVec.ofNat 64 q)
      (ha_x15 : sa.getReg .x15 = BitVec.ofNat 64 rem)
      (ha_x16 : sa.getReg .x16 = BitVec.ofNat 64 num)
      (ha_x17 : sa.getReg .x17 = BitVec.ofNat 64 den)
      (ha_x29 : sa.getReg .x29 = BitVec.ofNat 64 li)
      (ha_x30 : sa.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc))
      (ha_x31 : sa.getReg .x31 = BitVec.ofNat 64 (bi + 1))
      (ha_rem : readBigNat sa rem bl + cout * (2 ^ 64) ^ bl = 2 * readBigNat s rem bl + bit)
      (ha_ge : D ≤ 2 * readBigNat s rem bl + bit),
      ∃ t : State,
        RunsLe regions sa t (12 * bl + 11) ∧
        t.pc = pcAddr 438 ∧
        RegsEqOutside ClobUdiv s t ∧
        MemEqOutside rem (rem + 8 * bl) s t ∧
        t.getReg .x3 = pcAddr retIdx ∧
        t.getReg .x2 = BitVec.ofNat 64 (8 * bl) ∧
        t.getReg .x14 = BitVec.ofNat 64 q ∧
        t.getReg .x15 = BitVec.ofNat 64 rem ∧
        t.getReg .x16 = BitVec.ofNat 64 num ∧
        t.getReg .x17 = BitVec.ofNat 64 den ∧
        t.getReg .x29 = BitVec.ofNat 64 li ∧
        t.getReg .x30 = BitVec.ofNat 64 (((slotLimb t num li).toNat % 2 ^ bi) * 2 ^ (64 - bi) + (2 * q_acc + 1)) ∧
        t.getReg .x31 = BitVec.ofNat 64 bi ∧
        readBigU t num = N ∧
        readBigNat t den bl = D ∧
        (Q_hi * 2 ^ (64 - bi) + (2 * q_acc + 1)) * D + readBigNat t rem bl = N / 2 ^ (64 * li + bi) ∧
        readBigNat t rem bl < D := by
    intro sa ha_pc ha_reg ha_mem ha_sp ha_gp ha_x14 ha_x15 ha_x16 ha_x17 ha_x29 ha_x30 ha_x31 ha_rem ha_ge
    have hb0 := step_ADDI (regions := regions) (s := sa) (by decide) ha_pc decode_450
    set sb1 := (sa.setReg .x10 (sa.getReg .x15 + signExtend12 0)).setPC (pcAddr 451)
    have hb1 := step_ADDI (regions := regions) (s := sb1) (by decide) rfl decode_451
    set sb2 := (sb1.setReg .x11 (sb1.getReg .x15 + signExtend12 0)).setPC (pcAddr 452)
    have hb2 := step_ADDI (regions := regions) (s := sb2) (by decide) rfl decode_452
    set sb3 := (sb2.setReg .x12 (sb2.getReg .x17 + signExtend12 0)).setPC (pcAddr 453)
    have hb3 := step_ADDI (regions := regions) (s := sb3) (by decide) rfl decode_453
    set sb4 := (sb3.setReg .x13 (sb3.getReg .x2 + signExtend12 0)).setPC (pcAddr 454)
    have hb4 := step_JAL (regions := regions) (s := sb4) (target := PC_bi_sub_n) (by decide) (by decide) rfl decode_454 (by decide)
    set sb5 := (sb4.setReg .x1 (pcAddr 455)).setPC (pcAddr PC_bi_sub_n)
    have hpre_sub := (((hb0.trans hb1).trans hb2).trans hb3).trans hb4
    have hsb5_ra : sb5.getReg .x1 = pcAddr 455 := by simp only [sb5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hsb5_x10 : sb5.getReg .x10 = BitVec.ofNat 64 rem := by
      simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha_x15]; exact addr_add_zero rem (by omega)
    have hsb5_x11 : sb5.getReg .x11 = BitVec.ofNat 64 rem := by
      simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha_x15]; exact addr_add_zero rem (by omega)
    have hsb5_x12 : sb5.getReg .x12 = BitVec.ofNat 64 den := by
      simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha_x17]; exact addr_add_zero den (by omega)
    have hsb5_x13 : sb5.getReg .x13 = BitVec.ofNat 64 (8 * bl) := by
      simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha_sp]; exact addr_add_zero (8 * bl) (by omega)
    have hreg_sb5 : RegsEqOutside ClobUdiv sa sb5 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
      simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_sb5 : MemEq sa sb5 := fun _ => by simp only [sb5, sb4, sb3, sb2, sb1, getMem_setPC, getMem_setReg]
    obtain ⟨sb6, hsub, hpc_sb6, hreg_sb6, hmem_sb6, hsub_val⟩ :=
      bi_sub_n_spec env hrem hrem hden (SlotAliasOrDisj.refl rem) (SlotAliasOrDisj.ofDisj hrd)
        hbl1 hbl9 (by decide) rfl hsb5_ra hsb5_x10 hsb5_x11 hsb5_x12 hsb5_x13
    have hb5 := step_ORI (regions := regions) (s := sb6) (by decide) hpc_sb6 decode_455
    set sb7 := (sb6.setReg .x30 (sb6.getReg .x30 ||| signExtend12 1)).setPC (pcAddr 456)
    have hb6 := step_ADDI (regions := regions) (s := sb7) (by decide) rfl decode_456
    set sb8 := (sb7.setReg .x31 (sb7.getReg .x31 + signExtend12 (-1))).setPC (pcAddr 457)
    have hb7 := step_JAL (regions := regions) (s := sb8) (target := 438) (by decide) (by decide) rfl decode_457 (by decide)
    set t := (sb8.setReg .x0 (pcAddr 458)).setPC (pcAddr 438)
    have ht_eq : t = sb8.setPC (pcAddr 438) := rfl
    have hreg_t : RegsEqOutside ClobUdiv s t := by
      have h1' := (ha_reg.trans hreg_sb5).trans (hreg_sb6.mono ClobLeaf_sub_Udiv)
      intro r hr
      have h30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      have h31 : r ≠ .x31 := fun h => hr (by subst h; decide)
      simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_ne _ _ h31, getReg_setReg_ne _ _ h30]
      exact h1' r hr
    have hmem_t : MemEqOutside rem (rem + 8 * bl) s t := by
      intro a ha
      have h6a : sb6.getMem a = s.getMem a := (hmem_sb6 a ha).trans ((hmem_sb5 a).trans (ha_mem a ha))
      simpa only [ht_eq, sb8, sb7, getMem_setPC, getMem_setReg] using h6a
    have hNt : readBigU t num = N := by
      rw [← hN]; apply readBigU_frame (by omega) (by rcases hrn with h' | h' <;> omega) hmem_t
    have hDt : readBigNat t den bl = D := by
      rw [← hD]; unfold readBigNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < bl := Finset.mem_range.mp hi
      unfold slotLimb; rw [hmem_t _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hrd with h' | h' <;> omega)]
    have hlimb_t : slotLimb t num li = slotLimb s num li := by
      unfold slotLimb; rw [hmem_t _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hrn with h' | h' <;> omega)]
    have hrem_t_val : readBigNat t rem bl = 2 * readBigNat s rem bl + bit - D := by
      have h1' : readBigNat t rem bl = readBigNat sb6 rem bl := rfl
      have h5r : readBigNat sb5 rem bl = readBigNat sa rem bl := by
        unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_sb5]
      have h5d : readBigNat sb5 den bl = D := by
        rw [← hD]; unfold readBigNat
        apply Finset.sum_congr rfl; intro i hi
        have hi' : i < bl := Finset.mem_range.mp hi
        unfold slotLimb; rw [hmem_sb5, ha_mem _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rcases hrd with h' | h' <;> omega)]
      rw [h1', hsub_val, h5r, h5d]
      have hdiff_lt : 2 * readBigNat s rem bl + bit - D < (2 ^ 64) ^ bl := by omega
      rcases (show cout = 0 ∨ cout = 1 by omega) with hc0 | hc1
      · rw [hc0, Nat.zero_mul, Nat.add_zero] at ha_rem
        rw [ha_rem]
        have hrearr : (2 ^ 64) ^ bl + (2 * readBigNat s rem bl + bit) - D =
            (2 * readBigNat s rem bl + bit - D) + (2 ^ 64) ^ bl := by omega
        rw [hrearr, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_lt]
      · rw [hc1, Nat.one_mul] at ha_rem
        have heq_sub : (2 ^ 64) ^ bl + readBigNat sa rem bl - D = 2 * readBigNat s rem bl + bit - D := by omega
        rw [heq_sub, Nat.mod_eq_of_lt hdiff_lt]
    have ht_x30 : t.getReg .x30 = BitVec.ofNat 64 (((slotLimb t num li).toNat % 2 ^ bi) * 2 ^ (64 - bi) + (2 * q_acc + 1)) := by
      have h6_30 : sb6.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc) := by
        rw [hreg_sb6 .x30 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x30]
      rw [hlimb_t]
      simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, h6_30]
      apply BitVec.eq_of_toNat_eq
      have heven : (BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc)).toNat % 2 = 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_shift_lt]
        have hp : 2 ^ (64 - bi) = 2 * 2 ^ (63 - bi) := by
          rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']
        rw [hp]
        have h2f : (w % 2 ^ bi) * (2 * 2 ^ (63 - bi)) + 2 * q_acc =
            2 * ((w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc) := by ring
        rw [h2f]; omega
      have hlo_shift1_lt : (w % 2 ^ bi) * 2 ^ (64 - bi) + (2 * q_acc + 1) < 2 ^ 64 := by
        have hp : 2 ^ (64 - bi) = 2 * 2 ^ (63 - bi) := by
          rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']
        rw [hp]
        have h2f : (w % 2 ^ bi) * (2 * 2 ^ (63 - bi)) + (2 * q_acc + 1) =
            2 * ((w % 2 ^ bi) * 2 ^ (63 - bi) + q_acc) + 1 := by ring
        rw [h2f]
        have hp64 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
        omega
      rw [even_or_one_eq_add_one _ heven, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlo_shift_lt]
      dsimp only [w] at hlo_shift1_lt ⊢
      rw [Nat.mod_eq_of_lt hlo_shift1_lt]; omega
    have ht_x31 : t.getReg .x31 = BitVec.ofNat 64 bi := by
      have h6_31 : sb6.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
        rw [hreg_sb6 .x31 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x31]
      simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, h6_31]
      exact addr_sub1 (by omega)
    have hinv_t : (Q_hi * 2 ^ (64 - bi) + (2 * q_acc + 1)) * D + readBigNat t rem bl = N / 2 ^ (64 * li + bi) := by
      rw [hrem_t_val]
      have hrearr : (Q_hi * 2 ^ (64 - bi) + (2 * q_acc + 1)) * D =
          (Q_hi * 2 ^ (64 - bi) + 2 * q_acc) * D + D := by ring
      rw [hrearr]; omega
    refine ⟨t, ((((hpre_sub.trans hsub).trans hb5).trans hb6).trans hb7).weaken (by omega),
      rfl, hreg_t, hmem_t, by rw [hreg_t .x3 (by decide), hgp],
      ?_, ?_, ?_, ?_, ?_, ?_, ht_x30, ht_x31, hNt, hDt, hinv_t, by rw [hrem_t_val]; omega⟩
    · simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg_sb6 .x2 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_sp]
    · simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg_sb6 .x14 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x14]
    · simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg_sb6 .x15 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x15]
    · simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg_sb6 .x16 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x16]
    · simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg_sb6 .x17 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x17]
    · simp only [ht_eq, sb8, sb7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg_sb6 .x29 (by decide)]; simp only [sb5, sb4, sb3, sb2, sb1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ha_x29]
  -- Case split on cout = 1 vs cout = 0 at PC 444: BNE x11, x0, 24 (-> PC 450)
  by_cases hcout1 : cout = 1
  · have hne : s7.getReg .x11 ≠ s7.getReg .x0 := by
      rw [hs7_x11, hcout1, getReg_x0]; decide
    have h6 := step_BNE_taken (regions := regions) (s := s7) (target := 450) (by decide) (by decide) hpc7 decode_444 (by decide) hne
    set s8 := s7.setPC (pcAddr 450)
    have hgeD : D ≤ 2 * readBigNat s rem bl + bit := by
      rw [← hrem7_eq, hcout1, Nat.one_mul]; omega
    obtain ⟨t, hsub, hpc_t, hreg_t, hmem_t, hgp_t, hsp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
            hx30_t, hx31_t, hNt, hDt, hinv_t, hrem_t⟩ :=
      do_sub_block s8 rfl hreg_s7.setPC_right hmem_s7.setPC_right hs7_sp hs7_gp hs7_x14 hs7_x15
        hs7_x16 hs7_x17 hs7_x29 hs7_x30 hs7_x31 hrem7_eq hgeD
    have hq_lt : 2 * q_acc + 1 < 2 ^ (64 - bi) := by
      rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']; omega
    exact ⟨t, 2 * q_acc + 1, (((hpre1.trans hshl).trans h6).trans hsub).weaken (by omega),
      hpc_t, hq_lt, hreg_t, hmem_t, hgp_t, hsp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
      hx30_t, hx31_t, hNt, hDt, hinv_t, hrem_t⟩
  · have hcout0 : cout = 0 := by omega
    have heq : s7.getReg .x11 = s7.getReg .x0 := by
      rw [hs7_x11, hcout0, getReg_x0]; rfl
    have h6 := step_BNE_notTaken (regions := regions) (s := s7) (by decide) hpc7 decode_444 heq
    set s8 := s7.setPC (pcAddr 445)
    -- PC 445..448: bi_ult_n(rem, den, 8*bl)
    have h7 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_445
    set s9 := (s8.setReg .x10 (s8.getReg .x15 + signExtend12 0)).setPC (pcAddr 446)
    have h8 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_446
    set s10 := (s9.setReg .x11 (s9.getReg .x17 + signExtend12 0)).setPC (pcAddr 447)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_447
    set s11 := (s10.setReg .x12 (s10.getReg .x2 + signExtend12 0)).setPC (pcAddr 448)
    have h10 := step_JAL (regions := regions) (s := s11) (target := PC_bi_ult_n) (by decide) (by decide) rfl decode_448 (by decide)
    set s12 := (s11.setReg .x1 (pcAddr 449)).setPC (pcAddr PC_bi_ult_n)
    have hpre2 := ((((h6.trans h7).trans h8).trans h9).trans h10)
    have hs12_ra : s12.getReg .x1 = pcAddr 449 := by simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs12_x10 : s12.getReg .x10 = BitVec.ofNat 64 rem := by
      simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_x15]; exact addr_add_zero rem (by omega)
    have hs12_x11 : s12.getReg .x11 = BitVec.ofNat 64 den := by
      simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_x17]; exact addr_add_zero den (by omega)
    have hs12_x12 : s12.getReg .x12 = BitVec.ofNat 64 (8 * bl) := by
      simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_sp]; exact addr_add_zero (8 * bl) (by omega)
    have hreg_s712 : RegsEqOutside ClobUdiv s7 s12 := by
      intro r hr
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
      simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_ne _ _ h1,
        getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
    have hmem_s712 : MemEq s7 s12 := fun _ => by simp only [s12, s11, s10, s9, s8, getMem_setPC, getMem_setReg]
    obtain ⟨s13, hult, hpc13, hreg13, hmem13, hult_res⟩ :=
      bi_ult_n_spec env hrem hden hbl1 hbl9 (by decide) rfl hs12_ra hs12_x10 hs12_x11 hs12_x12
    have hrem12 : readBigNat s12 rem bl = 2 * readBigNat s rem bl + bit := by
      have h1' : readBigNat s12 rem bl = readBigNat s7 rem bl := by
        unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_s712]
      rw [h1']; rw [hcout0, Nat.zero_mul, Nat.add_zero] at hrem7_eq; exact hrem7_eq
    have hD12 : readBigNat s12 den bl = D := by
      rw [← hD7]; unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_s712]
    rw [hrem12, hD12] at hult_res
    have hreg_s13 : RegsEqOutside ClobUdiv s s13 :=
      (hreg_s7.trans hreg_s712).trans (hreg13.mono ClobLeaf_sub_Udiv)
    have hmem_s13 : MemEqOutside rem (rem + 8 * bl) s s13 :=
      fun a ha => (hmem13 a).trans ((hmem_s712 a).trans (hmem_s7 a ha))
    have hs13_sp : s13.getReg .x2 = BitVec.ofNat 64 (8 * bl) := by
      rw [hreg13 .x2 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_sp]
    have hs13_gp : s13.getReg .x3 = pcAddr retIdx := by rw [hreg_s13 .x3 (by decide), hgp]
    have hs13_x14 : s13.getReg .x14 = BitVec.ofNat 64 q := by
      rw [hreg13 .x14 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x14]
    have hs13_x15 : s13.getReg .x15 = BitVec.ofNat 64 rem := by
      rw [hreg13 .x15 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x15]
    have hs13_x16 : s13.getReg .x16 = BitVec.ofNat 64 num := by
      rw [hreg13 .x16 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x16]
    have hs13_x17 : s13.getReg .x17 = BitVec.ofNat 64 den := by
      rw [hreg13 .x17 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x17]
    have hs13_x29 : s13.getReg .x29 = BitVec.ofNat 64 li := by
      rw [hreg13 .x29 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x29]
    have hs13_x30 : s13.getReg .x30 = BitVec.ofNat 64 ((w % 2 ^ bi) * 2 ^ (64 - bi) + 2 * q_acc) := by
      rw [hreg13 .x30 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x30]
    have hs13_x31 : s13.getReg .x31 = BitVec.ofNat 64 (bi + 1) := by
      rw [hreg13 .x31 (by decide)]; simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x31]
    by_cases hltD : 2 * readBigNat s rem bl + bit < D
    · -- Skip sub: PC 449 -> PC 456..457 -> PC 438
      have hne : s13.getReg .x10 ≠ s13.getReg .x0 := by
        rw [hult_res, if_pos hltD, getReg_x0]; decide
      have h11 := step_BNE_taken (regions := regions) (s := s13) (target := 456) (by decide) (by decide) hpc13 decode_449 (by decide) hne
      set s14 := s13.setPC (pcAddr 456)
      have h12 := step_ADDI (regions := regions) (s := s14) (by decide) rfl decode_456
      set s15 := (s14.setReg .x31 (s14.getReg .x31 + signExtend12 (-1))).setPC (pcAddr 457)
      have h13 := step_JAL (regions := regions) (s := s15) (target := 438) (by decide) (by decide) rfl decode_457 (by decide)
      set t := (s15.setReg .x0 (pcAddr 458)).setPC (pcAddr 438)
      have ht_eq : t = s15.setPC (pcAddr 438) := rfl
      have hreg_t : RegsEqOutside ClobUdiv s t := by
        intro r hr
        have h31 : r ≠ .x31 := fun h => hr (by subst h; decide)
        simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_ne _ _ h31]; exact hreg_s13 r hr
      have hmem_t : MemEqOutside rem (rem + 8 * bl) s t :=
        fun a ha => by simpa only [ht_eq, s15, s14, getMem_setPC, getMem_setReg] using hmem_s13 a ha
      have hlimb_t : slotLimb t num li = slotLimb s num li := by
        unfold slotLimb; rw [hmem_t _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rcases hrn with h' | h' <;> omega)]
      have hrem_t : readBigNat t rem bl = 2 * readBigNat s rem bl + bit := by
        have h1' : readBigNat t rem bl = readBigNat s12 rem bl := by
          unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by
            unfold slotLimb; simp only [ht_eq, s15, s14, getMem_setPC, getMem_setReg]; rw [hmem13 _]
        rw [h1', hrem12]
      have hNt : readBigU t num = N := by
        rw [← hN]; apply readBigU_frame (by omega) (by rcases hrn with h' | h' <;> omega) hmem_t
      have hDt : readBigNat t den bl = D := by
        rw [← hD]; unfold readBigNat; apply Finset.sum_congr rfl; intro i hi
        have hi' : i < bl := Finset.mem_range.mp hi
        unfold slotLimb; rw [hmem_t _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rcases hrd with h' | h' <;> omega)]
      have hq_lt : 2 * q_acc < 2 ^ (64 - bi) := by
        rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']; omega
      refine ⟨t, 2 * q_acc, ((((((hpre1.trans hshl).trans hpre2).trans hult).trans h11).trans h12).trans h13).weaken (by omega),
        rfl, hq_lt, hreg_t, hmem_t, by rw [hreg_t .x3 (by decide), hgp],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_sp],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x14],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x15],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x16],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x17],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x29],
        by rw [hlimb_t]; simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x30]; dsimp only [w],
        by simp only [ht_eq, s15, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs13_x31]; exact addr_sub1 (by omega),
        hNt, hDt, by rw [hrem_t]; exact hdouble_eq, by rw [hrem_t]; exact hltD⟩
    · -- Do sub: PC 449 not taken -> PC 450..457 -> PC 438
      have heq0 : s13.getReg .x10 = s13.getReg .x0 := by
        rw [hult_res, if_neg hltD, getReg_x0]
      have h11 := step_BNE_notTaken (regions := regions) (s := s13) (by decide) hpc13 decode_449 heq0
      set s14 := s13.setPC (pcAddr 450)
      have hrem14 : readBigNat s14 rem bl + cout * (2 ^ 64) ^ bl = 2 * readBigNat s rem bl + bit := by
        have h1' : readBigNat s14 rem bl = readBigNat s12 rem bl := by
          unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by
            unfold slotLimb; simp only [s14, getMem_setPC]; rw [hmem13 _]
        rw [h1', hrem12, hcout0, Nat.zero_mul, Nat.add_zero]
      obtain ⟨t, hsub, hpc_t, hreg_t, hmem_t, hgp_t, hsp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
              hx30_t, hx31_t, hNt, hDt, hinv_t, hrem_t⟩ :=
        do_sub_block s14 rfl hreg_s13.setPC_right hmem_s13.setPC_right hs13_sp hs13_gp hs13_x14 hs13_x15
          hs13_x16 hs13_x17 hs13_x29 hs13_x30 hs13_x31 hrem14 (Nat.le_of_not_lt hltD)
      have hq_lt : 2 * q_acc + 1 < 2 ^ (64 - bi) := by
        rw [show 64 - bi = (63 - bi) + 1 by omega, pow_succ']; omega
      exact ⟨t, 2 * q_acc + 1, (((((hpre1.trans hshl).trans hpre2).trans hult).trans h11).trans hsub).weaken (by omega),
        hpc_t, hq_lt, hreg_t, hmem_t, hgp_t, hsp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
        hx30_t, hx31_t, hNt, hDt, hinv_t, hrem_t⟩

/-- Bit loop of variable-limb `bi_udiv` (`PC 438 -> PC 458`), taking `≤ bi * (28 * bl + 28) + 1` cycles. -/
private lemma udiv_bit_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {q rem num den bl : Nat}
    (hrem : ValidSlot regions rem) (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    (hbl1 : 1 ≤ bl) (hbl9 : bl ≤ 9)
    {N D Q_hi : Nat} (hDpos : 0 < D) (hDlt : D < (2 ^ 64) ^ bl)
    {li : Nat} (hli : li < 9) :
    ∀ (bi : Nat), bi ≤ 64 → ∀ (s : State) (retIdx q_acc : Nat),
      q_acc < 2 ^ (64 - bi) →
      s.pc = pcAddr 438 →
      s.getReg .x3 = pcAddr retIdx →
      s.getReg .x2 = BitVec.ofNat 64 (8 * bl) →
      s.getReg .x14 = BitVec.ofNat 64 q →
      s.getReg .x15 = BitVec.ofNat 64 rem →
      s.getReg .x16 = BitVec.ofNat 64 num →
      s.getReg .x17 = BitVec.ofNat 64 den →
      s.getReg .x29 = BitVec.ofNat 64 li →
      s.getReg .x30 = BitVec.ofNat 64 (((slotLimb s num li).toNat % 2 ^ bi) * 2 ^ (64 - bi) + q_acc) →
      s.getReg .x31 = BitVec.ofNat 64 bi →
      readBigU s num = N →
      readBigNat s den bl = D →
      (Q_hi * 2 ^ (64 - bi) + q_acc) * D + readBigNat s rem bl = N / 2 ^ (64 * li + bi) →
      readBigNat s rem bl < D →
      ∃ (t : State) (q_limb : Nat),
        RunsLe regions s t (bi * (28 * bl + 28) + 1) ∧
        t.pc = pcAddr 458 ∧
        q_limb < 2 ^ 64 ∧
        RegsEqOutside ClobUdiv s t ∧
        MemEqOutside rem (rem + 8 * bl) s t ∧
        t.getReg .x3 = pcAddr retIdx ∧
        t.getReg .x2 = BitVec.ofNat 64 (8 * bl) ∧
        t.getReg .x14 = BitVec.ofNat 64 q ∧
        t.getReg .x15 = BitVec.ofNat 64 rem ∧
        t.getReg .x16 = BitVec.ofNat 64 num ∧
        t.getReg .x17 = BitVec.ofNat 64 den ∧
        t.getReg .x29 = BitVec.ofNat 64 li ∧
        t.getReg .x30 = BitVec.ofNat 64 q_limb ∧
        readBigU t num = N ∧
        readBigNat t den bl = D ∧
        (Q_hi * 2 ^ 64 + q_limb) * D + readBigNat t rem bl = N / 2 ^ (64 * li) ∧
        readBigNat t rem bl < D
  | 0, _, s, retIdx, q_acc, hq_lt, hpc, hgp, hsp, hx14, hx15, hx16, hx17, hx29, hx30, hx31, hN, hD, hinv_eq, hinv_rem => by
    have heq : s.getReg .x31 = s.getReg .x0 := by rw [hx31, getReg_x0]; rfl
    have h0 := step_BEQ_taken (regions := regions) (s := s) (target := 458) (by decide) (by decide) hpc decode_438 (by decide) heq
    set t := s.setPC (pcAddr 458)
    have ht_x30 : t.getReg .x30 = BitVec.ofNat 64 q_acc := by
      simpa only [t, getReg_setPC, pow_zero, Nat.mod_one, Nat.zero_mul, Nat.zero_add] using hx30
    exact ⟨t, q_acc, h0.weaken (by omega), rfl, hq_lt, RegsEqOutside.refl _ _, MemEqOutside.refl _ _ _,
      hgp, hsp, hx14, hx15, hx16, hx17, hx29, ht_x30, hN, hD,
      by simpa only [t, readBigNat, slotLimb, getMem_setPC, Nat.sub_zero, Nat.add_zero] using hinv_eq,
      by simpa only [t, readBigNat, slotLimb, getMem_setPC] using hinv_rem⟩
  | bi + 1, hbi, s, retIdx, q_acc, hq_lt, hpc, hgp, hsp, hx14, hx15, hx16, hx17, hx29, hx30, hx31, hN, hD, hinv_eq, hinv_rem => by
    have h63 : 64 - (bi + 1) = 63 - bi := by omega
    rw [h63] at hq_lt hx30 hinv_eq
    obtain ⟨s1, q_acc', hstep, hpc1, hq_lt', hreg1, hmem1, hgp1, hsp1, hx14_1, hx15_1, hx16_1, hx17_1, hx29_1,
            hx30_1, hx31_1, hN1, hD1, hinv1, hrem1⟩ :=
      udiv_bit_step env hrem hnum hden hrn hrd hbl1 hbl9 hDpos hDlt hli (by omega) hq_lt
        s retIdx hpc hgp hsp hx14 hx15 hx16 hx17 hx29 hx30 hx31 hN hD hinv_eq hinv_rem
    obtain ⟨t, q_limb, hrec, hpc_t, hql_lt, hreg_t, hmem_t, hgp_t, hsp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
            hx30_t, hNt, hDt, hinv_t, hrem_t⟩ :=
      udiv_bit_loop env hrem hnum hden hrn hrd hbl1 hbl9 hDpos hDlt hli bi (by omega) s1 retIdx q_acc' hq_lt'
        hpc1 hgp1 hsp1 hx14_1 hx15_1 hx16_1 hx17_1 hx29_1 hx30_1 hx31_1 hN1 hD1 hinv1 hrem1
    have hcyc : 28 * bl + 28 + (bi * (28 * bl + 28) + 1) ≤ (bi + 1) * (28 * bl + 28) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨t, q_limb, (hstep.trans hrec).weaken hcyc, hpc_t, hql_lt,
      hreg1.trans hreg_t, hmem1.trans hmem_t, hgp_t, hsp_t, hx14_t, hx15_t, hx16_t, hx17_t, hx29_t,
      hx30_t, hNt, hDt, hinv_t, hrem_t⟩

/-- Outer limb loop of variable-limb `bi_udiv` (`PC 433 -> PC 463 -> retIdx`),
    processing `rem_limbs` limbs (`rem_limbs - 1` down to `0`) in
    `≤ rem_limbs * (64 * (28 * bl + 28) + 11) + 2` cycles. -/
private lemma udiv_limb_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {q rem num den bl : Nat}
    (hq : ValidSlot regions q) (hrem : ValidSlot regions rem)
    (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqr : SlotDisj q rem) (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    (hbl1 : 1 ≤ bl) (hbl9 : bl ≤ 9)
    {N D : Nat} (hDpos : 0 < D) (hDlt : D < (2 ^ 64) ^ bl) :
    ∀ (rem_limbs : Nat), rem_limbs ≤ 9 → ∀ (s : State) (retIdx Q_hi : Nat),
      retIdx < 2 ^ 40 →
      s.pc = pcAddr 433 →
      s.getReg .x3 = pcAddr retIdx →
      s.getReg .x2 = BitVec.ofNat 64 (8 * bl) →
      s.getReg .x14 = BitVec.ofNat 64 q →
      s.getReg .x15 = BitVec.ofNat 64 rem →
      s.getReg .x16 = BitVec.ofNat 64 num →
      s.getReg .x17 = BitVec.ofNat 64 den →
      s.getReg .x29 = (if rem_limbs = 0 then BitVec.allOnes 64 else BitVec.ofNat 64 (rem_limbs - 1)) →
      readBigU s num = N →
      readBigNat s den bl = D →
      (∀ i < rem_limbs, slotLimb s q i = 0) →
      readBigU s q = Q_hi * (2 ^ 64) ^ rem_limbs →
      Q_hi * D + readBigNat s rem bl = N / 2 ^ (64 * rem_limbs) →
      readBigNat s rem bl < D →
      ∃ t : State,
        RunsLe regions s t (rem_limbs * (64 * (28 * bl + 28) + 11) + 2) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobUdiv s t ∧
        MemEqOutsideSlots [q, rem] s t ∧
        (∀ i, bl ≤ i → i < 9 → slotLimb t rem i = slotLimb s rem i) ∧
        readBigU t q * D + readBigNat t rem bl = N ∧
        readBigNat t rem bl < D
  | 0, _, s, retIdx, Q_hi, hret, hpc, hgp, _, _, _, _, _, hx29, _, _, _, hq_eq, hinv_eq, hinv_rem => by
    have hslt : BitVec.slt (s.getReg .x29) (s.getReg .x0) = true := by
      rw [hx29, if_pos rfl, getReg_x0]; decide
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 463) (by decide) (by decide) hpc decode_433 (by decide) hslt
    set s1 := s.setPC (pcAddr 463)
    have h1 := step_JALR_ret (regions := regions) (s := s1) (by decide) hret rfl decode_463 hgp
    set t := s1.setPC (pcAddr retIdx)
    have hqt : readBigU t q = Q_hi := by
      simpa only [t, s1, readBigU, readBigNat, slotLimb, getMem_setPC, pow_zero, mul_one] using hq_eq
    refine ⟨t, (h0.trans h1).weaken (by omega), rfl, RegsEqOutside.refl _ _, MemEqOutsideSlots.refl _ _,
      fun _ _ _ => rfl, ?_, by simpa only [t, s1, readBigNat, slotLimb, getMem_setPC] using hinv_rem⟩
    rw [hqt]; simpa only [t, s1, readBigNat, slotLimb, getMem_setPC, Nat.mul_zero, pow_zero, Nat.div_one] using hinv_eq
  | li + 1, hle, s, retIdx, Q_hi, hret, hpc, hgp, hsp, hx14, hx15, hx16, hx17, hx29, hN, hD, hq_zero, hq_eq, hinv_eq, hinv_rem => by
    have hltQ := hq.base_lt env
    have hltN := hnum.base_lt env
    have hltR := hrem.base_lt env
    have hli : li < 9 := by omega
    have hx29' : s.getReg .x29 = BitVec.ofNat 64 li := by simpa using hx29
    have hslt : BitVec.slt (s.getReg .x29) (s.getReg .x0) = false := by
      rw [hx29', getReg_x0, BitVec.slt_eq_decide]
      simp only [decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show li < 2 ^ 64 by omega)]
      rw [if_pos (by omega)]; change ¬ (li : Int) < 0; omega
    have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_433 hslt
    set s1 := s.setPC (pcAddr 434)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_434
    set s2 := (s1.setReg .x5 (s1.getReg .x29 <<< 3)).setPC (pcAddr 435)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_435
    set s3 := (s2.setReg .x5 (s2.getReg .x16 + s2.getReg .x5)).setPC (pcAddr 436)
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (8 * li) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx29']
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    have hs3_addrN : s3.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (num + 8 * li) := by
      simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs2_x5]
      have hx16_2 : s2.getReg .x16 = BitVec.ofNat 64 num := by
        simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16]
      rw [hx16_2, addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have haccN := hnum.limb_access env hli false
    have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_436
      (by rw [hs3_addrN]; exact haccN.2.1) (by rw [hs3_addrN]; exact haccN.2.2.1) (by rw [hs3_addrN]; exact haccN.2.2.2)
    set s4 := (s3.setReg .x30 (s3.getMem (s3.getReg .x5 + signExtend12 0))).setPC (pcAddr 437)
    have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_437
    set s5 := (s4.setReg .x31 (s4.getReg .x0 + signExtend12 64)).setPC (pcAddr 438)
    have hpre := (((h0.trans h1).trans h2).trans h3).trans h4
    have hreg_s5 : RegsEqOutside ClobUdiv s s5 := by
      intro r hr
      have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h30r : r ≠ .x30 := fun h => hr (by subst h; decide)
      have h31r : r ≠ .x31 := fun h => hr (by subst h; decide)
      simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h31r,
        getReg_setReg_ne _ _ h30r, getReg_setReg_ne _ _ h5r]
    have hmem_s5 : MemEq s s5 := fun _ => by simp only [s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hs5_x30 : s5.getReg .x30 = BitVec.ofNat 64 (((slotLimb s5 num li).toNat % 2 ^ 64) * 2 ^ (64 - 64) + 0) := by
      have hw : s5.getReg .x30 = slotLimb s num li := by
        have h4_30 : s4.getReg .x30 = s3.getMem (s3.getReg .x5 + signExtend12 0) := by
          simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
        simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, h4_30, hs3_addrN]
        simp only [s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
      have hs5_l : slotLimb s5 num li = slotLimb s num li := hmem_s5 _
      rw [hw, hs5_l, Nat.sub_self, pow_zero, mul_one, Nat.add_zero,
          Nat.mod_eq_of_lt (slotLimb s num li).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hs5_x31 : s5.getReg .x31 = BitVec.ofNat 64 64 := by
      simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hinv5 : (Q_hi * 2 ^ (64 - 64) + 0) * D + readBigNat s5 rem bl = N / 2 ^ (64 * li + 64) := by
      have h5r : readBigNat s5 rem bl = readBigNat s rem bl := by
        unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_s5]
      rw [h5r, Nat.sub_self, pow_zero, mul_one, Nat.add_zero, show 64 * li + 64 = 64 * (li + 1) by omega]
      exact hinv_eq
    have hN5 : readBigU s5 num = N := (readBigU_eq_of_limbs fun _ _ => hmem_s5 _).trans hN
    have hD5 : readBigNat s5 den bl = D := by
      rw [← hD]; unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_s5]
    have hrem5_lt : readBigNat s5 rem bl < D := by
      have h5r : readBigNat s5 rem bl = readBigNat s rem bl := by
        unfold readBigNat; exact Finset.sum_congr rfl fun _ _ => by rw [slotLimb, slotLimb, hmem_s5]
      rw [h5r]; exact hinv_rem
    -- Run 64 bit steps
    obtain ⟨s6, q_limb, hbits, hpc6, hql_lt, hreg6, hmem6, hgp6, hsp6, hx14_6, hx15_6, hx16_6, hx17_6, hx29_6,
            hx30_6, hN6, hD6, hinv6, hrem6⟩ :=
      udiv_bit_loop (q := q) env hrem hnum hden hrn hrd hbl1 hbl9 hDpos hDlt hli 64 le_rfl s5 retIdx 0 (by decide)
        rfl (by rw [hreg_s5 .x3 (by decide), hgp])
        (by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hsp])
        (by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx14])
        (by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx15])
        (by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx16])
        (by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx17])
        (by simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx29'])
        hs5_x30 hs5_x31 hN5 hD5 hinv5 hrem5_lt
    -- PC 458..462: store q_limb into Q[li], decrement x29, jump back to PC 433
    have h5 := step_SLLI (regions := regions) (s := s6) (by decide) hpc6 decode_458
    set s7 := (s6.setReg .x5 (s6.getReg .x29 <<< 3)).setPC (pcAddr 459)
    have h6 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_459
    set s8 := (s7.setReg .x5 (s7.getReg .x14 + s7.getReg .x5)).setPC (pcAddr 460)
    have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 (8 * li) := by
      simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx29_6]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    have hs8_addrQ : s8.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (q + 8 * li) := by
      simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_x5]
      have hx14_7 : s7.getReg .x14 = BitVec.ofNat 64 q := by
        simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx14_6]
      rw [hx14_7, addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have haccQ := hq.limb_access env hli true
    have h7 := step_SD (regions := regions) (s := s8) (by decide) rfl decode_460
      (by rw [hs8_addrQ]; exact haccQ.2.1) (by rw [hs8_addrQ]; exact haccQ.2.2.1) (by rw [hs8_addrQ]; exact haccQ.2.2.2)
    set s9 := (s8.setMem (s8.getReg .x5 + signExtend12 0) (s8.getReg .x30)).setPC (pcAddr 461)
    have h8 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_461
    set s10 := (s9.setReg .x29 (s9.getReg .x29 + signExtend12 (-1))).setPC (pcAddr 462)
    have h9 := step_JAL (regions := regions) (s := s10) (target := 433) (by decide) (by decide) rfl decode_462 (by decide)
    set s11 := (s10.setReg .x0 (pcAddr 463)).setPC (pcAddr 433)
    have hs11_eq : s11 = s10.setPC (pcAddr 433) := rfl
    have hpost := (((h5.trans h6).trans h7).trans h8).trans h9
    have hreg_s611 : RegsEqOutside ClobUdiv s6 s11 := by
      intro r hr
      have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h29r : r ≠ .x29 := fun h => hr (by subst h; decide)
      simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ h29r, getReg_setReg_ne _ _ h5r]
    have hmem_s611 : MemEqOutside q (q + 72) s6 s11 := by
      have hm := mem_write_in_slot (s := s8) (dst := q) (i := li) (by omega) hli (s8.getReg .x30)
      intro a ha
      simp only [hs11_eq, s10, s9, getMem_setPC, getMem_setReg, hs8_addrQ]
      rw [hm a ha]; simp only [s8, s7, getMem_setPC, getMem_setReg]
    have hmem_s11 : MemEqOutsideSlots [q, rem] s s11 :=
      ((MemEqOutsideSlots.ofMemEq hmem_s5).trans
        (MemEqOutsideSlots.ofSubRange (by simp) (by omega) hmem6)).trans
        (MemEqOutsideSlots.ofSingle (by simp) hmem_s611)
    have hrem_hi11 : ∀ i, bl ≤ i → i < 9 → slotLimb s11 rem i = slotLimb s rem i := by
      intro i hi1 hi2
      have h6_eq : slotLimb s6 rem i = slotLimb s rem i := by
        unfold slotLimb; rw [hmem6 _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hmem_s5]
      rw [← h6_eq]; unfold slotLimb; apply hmem_s611
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rcases hqr with h' | h' <;> omega
    have hN11 : readBigU s11 num = N := by
      rw [← hN6]; exact readBigU_frame (by omega) (by rcases hqn with h' | h' <;> omega) hmem_s611
    have hD11 : readBigNat s11 den bl = D := by
      have hltD := hden.base_lt env
      rw [← hD6]; unfold readBigNat; apply Finset.sum_congr rfl; intro i hi
      have hi' : i < bl := Finset.mem_range.mp hi
      unfold slotLimb; rw [hmem_s611 _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hqd with h' | h' <;> omega)]
    have hrem11_eq : readBigNat s11 rem bl = readBigNat s6 rem bl := by
      unfold readBigNat; apply Finset.sum_congr rfl; intro i hi
      have hi' : i < bl := Finset.mem_range.mp hi
      unfold slotLimb; rw [hmem_s611 _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hqr with h' | h' <;> omega)]
    have hq_limb_s6 : ∀ i < 9, slotLimb s6 q i = slotLimb s q i := by
      intro i hi; unfold slotLimb
      rw [hmem6 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hqr with h' | h' <;> omega), hmem_s5]
    have hq11_at_li : slotLimb s11 q li = BitVec.ofNat 64 q_limb := by
      simp only [slotLimb, hs11_eq, s10, s9, getMem_setPC, getMem_setReg, hs8_addrQ, getMem_setMem_self]
      simp only [s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx30_6]
    have hq11_ne_li : ∀ i < 9, i ≠ li → slotLimb s11 q i = slotLimb s q i := by
      intro i hi hne
      rw [← hq_limb_s6 i hi]
      simp only [slotLimb, hs11_eq, s10, s9, getMem_setPC, getMem_setReg, hs8_addrQ]
      rw [getMem_setMem_ne _ _ (by
        apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [s8, s7, getMem_setPC, getMem_setReg]
    have hq11_zero : ∀ i < li, slotLimb s11 q i = 0 := by
      intro i hi; rw [hq11_ne_li i (by omega) (by omega)]; exact hq_zero i (by omega)
    have hq11_eq : readBigU s11 q = (Q_hi * 2 ^ 64 + q_limb) * (2 ^ 64) ^ li := by
      have hmem_li : li ∈ Finset.range 9 := Finset.mem_range.mpr hli
      have hdelta : readBigU s11 q = readBigU s q + q_limb * (2 ^ 64) ^ li := by
        unfold readBigU readBigNat
        rw [← Finset.add_sum_erase _ _ hmem_li, ← Finset.add_sum_erase _ _ hmem_li]
        have hsum_eq : ∑ i ∈ (Finset.range 9).erase li, (slotLimb s11 q i).toNat * (2 ^ 64) ^ i =
            ∑ i ∈ (Finset.range 9).erase li, (slotLimb s q i).toNat * (2 ^ 64) ^ i := by
          apply Finset.sum_congr rfl; intro i hi
          rw [hq11_ne_li i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1]
        rw [hsum_eq, hq11_at_li, hq_zero li (by omega)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hql_lt]
        simp [Nat.add_comm]
      rw [hdelta, hq_eq, pow_succ]; ring
    have hs11_x29 : s11.getReg .x29 = (if li = 0 then BitVec.allOnes 64 else BitVec.ofNat 64 (li - 1)) := by
      simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx29_6]
      cases li with
      | zero => simp; decide
      | succ li' => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact addr_sub1 (by omega)
    obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hrem_hi_t, hinv_t, hrem_t⟩ :=
      udiv_limb_loop env hq hrem hnum hden hqr hqn hqd hrn hrd hbl1 hbl9 hDpos hDlt
        li (by omega) s11 retIdx (Q_hi * 2 ^ 64 + q_limb) hret rfl
        (by simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hgp6])
        (by simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hsp6])
        (by simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx14_6])
        (by simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx15_6])
        (by simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx16_6])
        (by simp only [hs11_eq, s10, s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx17_6])
        hs11_x29 hN11 hD11 hq11_zero hq11_eq (by rw [hrem11_eq]; exact hinv6) (by rw [hrem11_eq]; exact hrem6)
    have hcyc : 5 + (64 * (28 * bl + 28) + 1) + 5 + (li * (64 * (28 * bl + 28) + 11) + 2) ≤
        (li + 1) * (64 * (28 * bl + 28) + 11) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨t, (((hpre.trans hbits).trans hpost).trans hrec).weaken hcyc,
      hpc_t, ((hreg_s5.trans hreg6).trans hreg_s611).trans hreg_t,
      hmem_s11.trans hmem_t,
      fun i hi1 hi2 => (hrem_hi_t i hi1 hi2).trans (hrem_hi11 i hi1 hi2),
      hinv_t, hrem_t⟩

/-- Full specification of variable-limb `bi_udiv(q, rem, num, den)` (`PC = 405`, returns via `gp = x3`):
    given `1 ≤ al, bl ≤ 9`, `readBigU s num < (2^64)^al`, `0 < readBigU s den < (2^64)^bl`,
    computes `q = num / den` and `rem = num % den` in `≤ udivCycles al bl` cycles. -/
theorem bi_udiv_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {q rem num den al bl retIdx : Nat}
    (hq : ValidSlot regions q) (hrem : ValidSlot regions rem)
    (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqr : SlotDisj q rem) (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hrn : SlotDisj rem num) (hrd : SlotDisj rem den)
    (hal1 : 1 ≤ al) (hal9 : al ≤ 9) (hbl1 : 1 ≤ bl) (hbl9 : bl ≤ 9)
    (hret : retIdx < 2 ^ 40)
    (hNlt : readBigU s num < (2 ^ 64) ^ al)
    (hDpos : 0 < readBigU s den) (hDlt : readBigU s den < (2 ^ 64) ^ bl)
    (hpc : s.pc = pcAddr PC_bi_udiv)
    (hgp : s.getReg .x3 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 q)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 num)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 den) :
    ∃ t : State,
      RunsLe regions s t (udivCycles al bl) ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobUdiv s t ∧
      MemEqOutsideSlots [q, rem] s t ∧
      readBigU t q = readBigU s num / readBigU s den ∧
      readBigU t rem = readBigU s num % readBigU s den := by
  have hltQ := hq.base_lt env
  have hltR := hrem.base_lt env
  have hltN := hnum.base_lt env
  have hltD := hden.base_lt env
  set N := readBigU s num
  set D := readBigU s den
  -- PC 405..411: save args to x14..x17, zero Q via bi_from_s64(q, 0)
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_405
  set s1 := (s.setReg .x14 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 406)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_406
  set s2 := (s1.setReg .x15 (s1.getReg .x11 + signExtend12 0)).setPC (pcAddr 407)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_407
  set s3 := (s2.setReg .x16 (s2.getReg .x12 + signExtend12 0)).setPC (pcAddr 408)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_408
  set s4 := (s3.setReg .x17 (s3.getReg .x13 + signExtend12 0)).setPC (pcAddr 409)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_409
  set s5 := (s4.setReg .x10 (s4.getReg .x14 + signExtend12 0)).setPC (pcAddr 410)
  have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_410
  set s6 := (s5.setReg .x11 (s5.getReg .x0 + signExtend12 0)).setPC (pcAddr 411)
  have h6 := step_JAL (regions := regions) (s := s6) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_411 (by decide)
  set s7 := (s6.setReg .x1 (pcAddr 412)).setPC (pcAddr PC_bi_from_s64)
  have hpre1 := (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6
  have hs4_x14 : s4.getReg .x14 = BitVec.ofNat 64 q := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; exact addr_add_zero q (by omega)
  have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 rem := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; exact addr_add_zero rem (by omega)
  have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 num := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; exact addr_add_zero num (by omega)
  have hs4_x17 : s4.getReg .x17 = BitVec.ofNat 64 den := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha3]; exact addr_add_zero den (by omega)
  have hs7_ra : s7.getReg .x1 = pcAddr 412 := by simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 q := by
    simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x14]; exact addr_add_zero q (by omega)
  have hs7_x11 : s7.getReg .x11 = 0#64 := by
    simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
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
  obtain ⟨s8, hzQ, hpc8, hreg8, hmem8, hQ8_s⟩ :=
    bi_from_s64_spec env hq (by decide) rfl hs7_ra hs7_x10 hs7_x11
  have hQ8_u : readBigU s8 q = 0 := by
    have h0' : readBigS s8 q = 0 := hQ8_s
    have hmod := readBigS_emod s8 q
    rw [h0', Int.zero_emod] at hmod; omega
  -- PC 412..414: zero rem via bi_from_s64(rem, 0)
  have h7 := step_ADDI (regions := regions) (s := s8) (by decide) hpc8 decode_412
  set s9 := (s8.setReg .x10 (s8.getReg .x15 + signExtend12 0)).setPC (pcAddr 413)
  have h8 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_413
  set s10 := (s9.setReg .x11 (s9.getReg .x0 + signExtend12 0)).setPC (pcAddr 414)
  have h9 := step_JAL (regions := regions) (s := s10) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_414 (by decide)
  set s11 := (s10.setReg .x1 (pcAddr 415)).setPC (pcAddr PC_bi_from_s64)
  have hpre2 := (h7.trans h8).trans h9
  have hs8_x14 : s8.getReg .x14 = BitVec.ofNat 64 q := by rw [hreg8 .x14 (by decide)]; simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x14]
  have hs8_x15 : s8.getReg .x15 = BitVec.ofNat 64 rem := by rw [hreg8 .x15 (by decide)]; simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x15]
  have hs8_x16 : s8.getReg .x16 = BitVec.ofNat 64 num := by rw [hreg8 .x16 (by decide)]; simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x16]
  have hs8_x17 : s8.getReg .x17 = BitVec.ofNat 64 den := by rw [hreg8 .x17 (by decide)]; simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x17]
  have hs11_ra : s11.getReg .x1 = pcAddr 415 := by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs11_x10 : s11.getReg .x10 = BitVec.ofNat 64 rem := by
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs8_x15]; exact addr_add_zero rem (by omega)
  have hs11_x11 : s11.getReg .x11 = 0#64 := by
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hreg_s811 : RegsEqOutside ClobUdiv s8 s11 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s11, s10, s9, getReg_setPC, getReg_setReg_ne _ _ h1, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10]
  have hmem_s811 : MemEq s8 s11 := fun _ => by simp only [s11, s10, s9, getMem_setPC, getMem_setReg]
  obtain ⟨s12, hzR, hpc12, hreg12, hmem12, hR12_s⟩ :=
    bi_from_s64_spec env hrem (by decide) rfl hs11_ra hs11_x10 hs11_x11
  have hR12_u : readBigU s12 rem = 0 := by
    have h0' : readBigS s12 rem = 0 := hR12_s
    have hmod := readBigS_emod s12 rem
    rw [h0', Int.zero_emod] at hmod; omega
  have hmem_s12 : MemEqOutsideSlots [q, rem] s s12 :=
    ((MemEqOutsideSlots.ofMemEq hmem_s7).trans (MemEqOutsideSlots.ofSingle (by simp) hmem8)).trans
      ((MemEqOutsideSlots.ofMemEq hmem_s811).trans (MemEqOutsideSlots.ofSingle (by simp) hmem12))
  have hreg_s12 : RegsEqOutside ClobUdiv s s12 :=
    ((hreg_s7.trans (hreg8.mono ClobLeaf_sub_Udiv)).trans hreg_s811).trans (hreg12.mono ClobLeaf_sub_Udiv)
  have hs12_x14 : s12.getReg .x14 = BitVec.ofNat 64 q := by rw [hreg12 .x14 (by decide)]; simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x14]
  have hs12_x15 : s12.getReg .x15 = BitVec.ofNat 64 rem := by rw [hreg12 .x15 (by decide)]; simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x15]
  have hs12_x16 : s12.getReg .x16 = BitVec.ofNat 64 num := by rw [hreg12 .x16 (by decide)]; simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x16]
  have hs12_x17 : s12.getReg .x17 = BitVec.ofNat 64 den := by rw [hreg12 .x17 (by decide)]; simp only [s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x17]
  -- PC 415..424: find active limb count bl' of den -> sp = 8 * bl'
  have h10 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_415
  set s13 := (s12.setReg .x5 (s12.getReg .x0 + signExtend12 8)).setPC (pcAddr 416)
  have hs13_x5 : s13.getReg .x5 = BitVec.ofNat 64 8 := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs13_x17 : s13.getReg .x17 = BitVec.ofNat 64 den := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x17]
  obtain ⟨s14, bl', hbl_loop, hpc14, hbl'1, hbl'9, hreg14, hmem14, hs14_x5, hD_hi_zero, hD_top_nz⟩ :=
    udiv_bl_loop_spec env hden 8 (by decide) s13 rfl hs13_x17 hs13_x5 (fun i hi1 hi2 => by omega)
  have h11 := step_ADDI (regions := regions) (s := s14) (by decide) hpc14 decode_423
  set s15 := (s14.setReg .x5 (s14.getReg .x5 + signExtend12 1)).setPC (pcAddr 424)
  have h12 := step_SLLI (regions := regions) (s := s15) (by decide) rfl decode_424
  set s16 := (s15.setReg .x2 (s15.getReg .x5 <<< 3)).setPC (pcAddr 425)
  have h13 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_425
  set s17 := (s16.setReg .x29 (s16.getReg .x0 + signExtend12 8)).setPC (pcAddr 426)
  have hmid1 := ((h11.trans h12).trans h13)
  have hs15_x5 : s15.getReg .x5 = BitVec.ofNat 64 bl' := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_x5]
    have h1' := addr_add_imm (base := bl' - 1) (off := 1) (by omega) (by decide)
    simpa [show bl' - 1 + 1 = bl' by omega] using h1'
  have hs16_sp : s16.getReg .x2 = BitVec.ofNat 64 (8 * bl') := by
    simp only [s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_x5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; ring
  have hs17_x16 : s17.getReg .x16 = BitVec.ofNat 64 num := by
    simp only [s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x16 (by decide)]; simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x16]
  have hs17_x29 : s17.getReg .x29 = BitVec.ofNat 64 8 := by
    simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  -- PC 426..433: find active limb count al' of num -> x29 = al' - 1
  obtain ⟨s18, al', hal_loop, hpc18, hal'1, hal'9, hreg18, hmem18, hs18_x29, hN_hi_zero, hN_top_nz⟩ :=
    udiv_al_loop_spec env hnum 8 (by decide) s17 rfl hs17_x16 hs17_x29 (fun i hi1 hi2 => by omega)
  have hmem_s1218 : MemEq s12 s18 := fun a =>
    (hmem18 a).trans (by simp only [s17, s16, s15, getMem_setPC, getMem_setReg]; exact (hmem14 a).trans (by simp only [s13, getMem_setPC, getMem_setReg]))
  have hreg_s1218 : RegsEqOutside [.x2, .x5, .x6, .x29] s12 s18 := by
    intro r hr
    have h2 : r ≠ .x2 := fun h => hr (by subst h; decide)
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have h29 : r ≠ .x29 := fun h => hr (by subst h; decide)
    rw [hreg18 r (by simp [h6, h29])]
    simp only [s17, s16, s15, getReg_setPC, getReg_setReg_ne _ _ h29, getReg_setReg_ne _ _ h2, getReg_setReg_ne _ _ h5]
    rw [hreg14 r (by simp [h5, h6])]
    simp only [s13, getReg_setPC, getReg_setReg_ne _ _ h5]
  -- Prove bl' ≤ bl and al' ≤ al!
  have hD18_full : readBigU s18 den = D :=
    (readBigU_eq_of_limbs fun _ _ => hmem_s1218 _).trans
      (readBigU_frame_slots (by omega) (fun b hb => by simp at hb; rcases hb with rfl | rfl; exact hqd.symm; exact hrd.symm) hmem_s12)
  have hN18_full : readBigU s18 num = N :=
    (readBigU_eq_of_limbs fun _ _ => hmem_s1218 _).trans
      (readBigU_frame_slots (by omega) (fun b hb => by simp at hb; rcases hb with rfl | rfl; exact hqn.symm; exact hrn.symm) hmem_s12)
  have hD18_nat : readBigNat s18 den bl' = D := by
    rw [← hD18_full]
    apply readBigNat_eq_readBigU_of_hi_zero (by omega)
    intro i hi1 hi2
    have h1' : slotLimb s18 den i = slotLimb s14 den i := by
      unfold slotLimb; rw [hmem18]; simp only [s17, s16, s15, getMem_setPC, getMem_setReg]
    rw [h1']; exact hD_hi_zero i hi1 hi2
  have hbl'_le : bl' ≤ bl := by
    rcases hD_top_nz with h1 | hnz
    · omega
    · by_contra hgt
      have hlimb_eq : slotLimb s14 den (bl' - 1) = slotLimb s18 den (bl' - 1) := by
        unfold slotLimb; rw [hmem18]; simp only [s17, s16, s15, getMem_setPC, getMem_setReg]
      have h0' := slotLimb_zero_of_readBigU_lt (s := s18) (base := den) (n := bl) (i := bl' - 1)
        (by omega) (by omega) (hD18_full ▸ hDlt)
      exact hnz (hlimb_eq.trans h0')
  have hal'_le : al' ≤ al := by
    rcases hN_top_nz with h1 | hnz
    · omega
    · by_contra hgt
      have h0' := slotLimb_zero_of_readBigU_lt (s := s18) (base := num) (n := al) (i := al' - 1)
        (by omega) (by omega) (hN18_full ▸ hNlt)
      exact hnz h0'
  have hDlt_bl' : D < (2 ^ 64) ^ bl' := by
    rw [← hD18_nat]; exact readBigNat_lt s18 den bl'
  have hN_div_al' : N / 2 ^ (64 * al') = 0 := by
    apply Nat.div_eq_of_lt
    rw [← hN18_full, ← readBigNat_eq_readBigU_of_hi_zero (m := al') (by omega) hN_hi_zero]
    have hlt' := readBigNat_lt s18 num al'
    rwa [← pow_mul] at hlt'
  have hQ18_u : readBigU s18 q = 0 := by
    rw [readBigU_eq_of_limbs fun _ _ => hmem_s1218 _,
        readBigU_frame (by omega) (by rcases hqr with h' | h' <;> omega) hmem12,
        readBigU_eq_of_limbs fun _ _ => hmem_s811 _, hQ8_u]
  have hR18_u : readBigU s18 rem = 0 :=
    (readBigU_eq_of_limbs fun _ _ => hmem_s1218 _).trans hR12_u
  have hQ18_limbs : ∀ i < 9, slotLimb s18 q i = 0 := by
    intro i hi
    exact slotLimb_zero_of_readBigU_lt (s := s18) (base := q) (n := 0) (i := i) hi (Nat.zero_le _) (by rw [hQ18_u]; decide)
  have hR18_limbs : ∀ i < 9, slotLimb s18 rem i = 0 := by
    intro i hi
    exact slotLimb_zero_of_readBigU_lt (s := s18) (base := rem) (n := 0) (i := i) hi (Nat.zero_le _) (by rw [hR18_u]; decide)
  have hR18_nat : readBigNat s18 rem bl' = 0 := by
    unfold readBigNat; apply Finset.sum_eq_zero; intro i hi
    rw [hR18_limbs i (by have := Finset.mem_range.mp hi; omega)]; simp
  have hs18_gp : s18.getReg .x3 = pcAddr retIdx := by
    rw [hreg_s1218 .x3 (by decide), hreg_s12 .x3 (by decide), hgp]
  have hs18_sp : s18.getReg .x2 = BitVec.ofNat 64 (8 * bl') := by
    rw [hreg18 .x2 (by decide)]; simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_sp]
  have hs18_x14 : s18.getReg .x14 = BitVec.ofNat 64 q := by
    rw [hreg_s1218 .x14 (by decide), hs12_x14]
  have hs18_x15 : s18.getReg .x15 = BitVec.ofNat 64 rem := by
    rw [hreg_s1218 .x15 (by decide), hs12_x15]
  have hs18_x16 : s18.getReg .x16 = BitVec.ofNat 64 num := by
    rw [hreg_s1218 .x16 (by decide), hs12_x16]
  have hs18_x17 : s18.getReg .x17 = BitVec.ofNat 64 den := by
    rw [hreg_s1218 .x17 (by decide), hs12_x17]
  -- Run limb loop from al' down to 0
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hrem_hi_t, heq_t, hrem_lt_t⟩ :=
    udiv_limb_loop env hq hrem hnum hden hqr hqn hqd hrn hrd hbl'1 hbl'9 hDpos hDlt_bl'
      al' hal'9 s18 retIdx 0 hret hpc18 hs18_gp hs18_sp hs18_x14 hs18_x15 hs18_x16 hs18_x17
      (by rw [if_neg (by omega)]; exact hs18_x29)
      hN18_full hD18_nat (fun i hi => hQ18_limbs i (by omega)) (by rw [hQ18_u, Nat.zero_mul])
      (by rw [Nat.zero_mul, Nat.zero_add, hR18_nat, hN_div_al']) (by rw [hR18_nat]; exact hDpos)
  have hrem_full_t : readBigU t rem = readBigNat t rem bl' := by
    symm; apply readBigNat_eq_readBigU_of_hi_zero hbl'9
    intro i hi1 hi2
    rw [hrem_hi_t i hi1 hi2, hR18_limbs i hi2]
  rw [← hrem_full_t] at heq_t hrem_lt_t
  have hdiv_eq : readBigU t q = N / D := by
    have h1' : N = D * readBigU t q + readBigU t rem := by rw [← heq_t, Nat.mul_comm]
    rw [h1', Nat.mul_add_div hDpos, Nat.div_eq_of_lt hrem_lt_t, Nat.add_zero]
  have hmod_eq : readBigU t rem = N % D := by
    have h1' : N = D * readBigU t q + readBigU t rem := by rw [← heq_t, Nat.mul_comm]
    rw [h1', Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_t]
  have hcyc : 7 + 32 + 3 + 32 + 1 + (7 * 8 + 5) + 3 + (7 * 8 + 5) +
      (al' * (64 * (28 * bl' + 28) + 11) + 2) ≤ udivCycles al bl := by
    have hmono := udivCycles_mono hal'_le hbl'_le
    unfold udivCycles at hmono ⊢
    omega
  refine ⟨t, (((((((hpre1.trans hzQ).trans hpre2).trans hzR).trans h10).trans hbl_loop).trans hmid1).trans hal_loop).trans hloop |>.weaken hcyc,
    hpc_t, (hreg_s12.trans (hreg_s1218.mono (by decide))).trans hreg_t,
    (hmem_s12.trans (MemEqOutsideSlots.ofMemEq hmem_s1218)).trans hmem_t,
    hdiv_eq, hmod_eq⟩

/-! ## Signed-to-Unsigned Arithmetic Helpers -/

private lemma readBigU_lt_575_of_nonneg {s : State} {base : Nat} (hnn : 0 ≤ readBigS s base) :
    readBigU s base < 2 ^ 575 := by
  unfold readBigS at hnn; dsimp only at hnn
  by_contra hge
  rw [if_neg hge] at hnn
  have hlt : readBigU s base < 2 ^ 576 := readBigU_lt s base
  omega

private lemma readBigU_eq_readBigS_of_nonneg {s : State} {base : Nat} (hnn : 0 ≤ readBigS s base) :
    (readBigU s base : Int) = readBigS s base := by
  have hlt := readBigU_lt_575_of_nonneg hnn
  unfold readBigS; dsimp only; rw [if_pos hlt]

private lemma fits9_neg_of_nat_lt {n : Nat} (h : n < 2 ^ 575) : Fits9 (-(n : Int)) := by
  have h1 : (n : Int) < (2 : Int) ^ 575 := by exact_mod_cast h
  have hp : (0 : Int) < (2 : Int) ^ 575 := pow_pos (by norm_num) _
  exact ⟨by omega, by omega⟩

private lemma fits9_two_mul_of_add_pos {a d : Int} (ha : 0 ≤ a) (hd : 0 < d) (h : Fits9 (2 * a + d)) :
    Fits9 (2 * a) := by
  have hp : (0 : Int) ≤ (2 : Int) ^ 575 := pow_nonneg (by norm_num) _
  have h2a : 0 ≤ 2 * a := by omega
  have hlt : 2 * a < 2 * a + d := lt_add_of_pos_right (2 * a) hd
  exact ⟨le_trans (neg_nonpos.mpr hp) h2a, lt_trans hlt h.2⟩

private lemma nat_lt_575_of_int_lt {n : Nat} (h : (n : Int) < (2 : Int) ^ 575) : n < 2 ^ 575 := by
  have h1 : (n : Int) < ((2 ^ 575 : Nat) : Int) := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact h
  exact Int.ofNat_lt.mp h1

private lemma nat_lt_limb_pow_of_int_lt {n k : Nat} (h : (n : Int) < (2 : Int) ^ (64 * k)) :
    n < (2 ^ 64) ^ k := by
  have h1 : (n : Int) < (((2 ^ 64) ^ k : Nat) : Int) := by
    rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]; exact h
  exact Int.ofNat_lt.mp h1

/-! ## 2. `bi_sdiv_exact(q, num, den)` (PC 339..361): `≤ sdivCycles al bl` cycles -/

/-- Full specification of `bi_sdiv_exact(q, num, den)` (`PC = 339`, returns via `tp = x4`):
    computes exact signed quotient `q = num / den` when `0 < den < 2^(64*bl)`, `|num| < 2^(64*al)`,
    `Fits9 (-num)`, and `den ∣ num`, using `T5 = s0 + 360` and `T6 = s0 + 432` as scratch,
    in `≤ sdivCycles al bl` cycles. -/
theorem bi_sdiv_exact_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {q num den al bl retIdx : Nat}
    (hq : ValidSlot regions q) (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hq5 : SlotDisj q (regions.scratch.1 + 360)) (hq6 : SlotDisj q (regions.scratch.1 + 432))
    (hn5 : SlotDisj num (regions.scratch.1 + 360)) (hn6 : SlotDisj num (regions.scratch.1 + 432))
    (hd5 : SlotDisj den (regions.scratch.1 + 360)) (hd6 : SlotDisj den (regions.scratch.1 + 432))
    (hal1 : 1 ≤ al) (hal9 : al ≤ 9) (hbl1 : 1 ≤ bl) (hbl9 : bl ≤ 9)
    (hret : retIdx < 2 ^ 40)
    (hDpos : 0 < readBigS s den)
    (hDlt : readBigS s den < (2 : Int) ^ (64 * bl))
    (hNlt : |readBigS s num| < (2 : Int) ^ (64 * al))
    (hNfit : Fits9 (-readBigS s num))
    (hdvd : readBigS s den ∣ readBigS s num)
    (hpc : s.pc = pcAddr PC_bi_sdiv_exact)
    (htp : s.getReg .x4 = pcAddr retIdx)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 q)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 num)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 den) :
    ∃ t : State,
      RunsLe regions s t (sdivCycles al bl) ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobSdiv s t ∧
      MemEqOutsideSlots [q, regions.scratch.1 + 360, regions.scratch.1 + 432] s t ∧
      readBigS t q = readBigS s num / readBigS s den := by
  set sb := regions.scratch.1
  set t5 := sb + 360
  set t6 := sb + 432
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
  have hDu_lt : readBigU s den < (2 ^ 64) ^ bl :=
    nat_lt_limb_pow_of_int_lt (by rw [hDu_eq]; exact hDlt)
  -- PC 339..342: save args in x24..x26, load sign limb 8 of num
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_339
  set s1 := (s.setReg .x24 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 340)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_340
  set s2 := (s1.setReg .x25 (s1.getReg .x11 + signExtend12 0)).setPC (pcAddr 341)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_341
  set s3 := (s2.setReg .x26 (s2.getReg .x12 + signExtend12 0)).setPC (pcAddr 342)
  have haccN8 := hnum.limb_access env (i := 8) (by decide) false
  have hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 q := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; exact addr_add_zero q (by omega)
  have hs3_x25 : s3.getReg .x25 = BitVec.ofNat 64 num := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; exact addr_add_zero num (by omega)
  have hs3_x26 : s3.getReg .x26 = BitVec.ofNat 64 den := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; exact addr_add_zero den (by omega)
  have hs3_addrN8 : s3.getReg .x25 + signExtend12 64 = BitVec.ofNat 64 (num + 8 * 8) := by
    rw [hs3_x25]; exact addr_add_imm (base := num) (off := 64) (by omega) (by decide)
  have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_342
    (by rw [hs3_addrN8]; exact haccN8.2.1) (by rw [hs3_addrN8]; exact haccN8.2.2.1) (by rw [hs3_addrN8]; exact haccN8.2.2.2)
  set s4 := (s3.setReg .x5 (s3.getMem (s3.getReg .x25 + signExtend12 64))).setPC (pcAddr 343)
  have hpre := ((h0.trans h1).trans h2).trans h3
  have hs4_x5 : s4.getReg .x5 = slotLimb s num 8 := by
    have h4_5 : s4.getReg .x5 = s3.getMem (s3.getReg .x25 + signExtend12 64) := by
      simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [h4_5, hs3_addrN8]; simp only [s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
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
  have hs4_x24 : s4.getReg .x24 = BitVec.ofNat 64 q := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x24]
  have hs4_x25 : s4.getReg .x25 = BitVec.ofNat 64 num := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x25]
  have hs4_x26 : s4.getReg .x26 = BitVec.ofNat 64 den := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x26]
  -- Branch at PC 343: BLT x5, x0, 28 (-> PC 350 = sdiv_neg)
  by_cases hneg : readBigS s num < 0
  · -- Negative branch: PC 350..361
    have hslt : BitVec.slt (s4.getReg .x5) (s4.getReg .x0) = true := by
      rw [hs4_x5, getReg_x0]; exact (slotLimb_top_slt_zero s num).mpr hneg
    have h4 := step_BLT_taken (regions := regions) (s := s4) (target := 350) (by decide) (by decide) rfl decode_343 (by decide) hslt
    set s5 := s4.setPC (pcAddr 350)
    have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_350
    set s6 := (s5.setReg .x10 (s5.getReg .x8 + signExtend12 360)).setPC (pcAddr 351)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_351
    set s7 := (s6.setReg .x11 (s6.getReg .x25 + signExtend12 0)).setPC (pcAddr 352)
    have h7 := step_JAL (regions := regions) (s := s7) (target := PC_bi_neg) (by decide) (by decide) rfl decode_352 (by decide)
    set s8 := (s7.setReg .x1 (pcAddr 353)).setPC (pcAddr PC_bi_neg)
    have hpre_n1 := ((h4.trans h5).trans h6).trans h7
    have hs8_ra : s8.getReg .x1 = pcAddr 353 := by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs8_x10 : s8.getReg .x10 = BitVec.ofNat 64 t5 := by
      simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_s0]
      exact addr_add_imm (base := sb) (off := 360) (by omega) (by decide)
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
      exact bi_neg_signed (s := s8) (t := s9) ht5_u (by rwa [h8n]) |>.trans (by rw [h8n])
    have ht5_u_eq : (readBigU s9 t5 : Int) = -readBigS s num := by
      have hnn : 0 ≤ readBigS s9 t5 := by rw [ht5_s]; exact neg_nonneg.mpr (le_of_lt hneg)
      rw [readBigU_eq_readBigS_of_nonneg hnn, ht5_s]
    have ht5_lt_al : readBigU s9 t5 < (2 ^ 64) ^ al := by
      apply nat_lt_limb_pow_of_int_lt
      rw [ht5_u_eq, ← abs_of_neg hneg]; exact hNlt
    -- PC 353..357: bi_udiv(q, t6, t5, den)
    have h8 := step_ADDI (regions := regions) (s := s9) (by decide) hpc9 decode_353
    set s10 := (s9.setReg .x10 (s9.getReg .x24 + signExtend12 0)).setPC (pcAddr 354)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_354
    set s11 := (s10.setReg .x11 (s10.getReg .x8 + signExtend12 432)).setPC (pcAddr 355)
    have h10 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_355
    set s12 := (s11.setReg .x12 (s11.getReg .x8 + signExtend12 360)).setPC (pcAddr 356)
    have h11 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_356
    set s13 := (s12.setReg .x13 (s12.getReg .x26 + signExtend12 0)).setPC (pcAddr 357)
    have h12 := step_JAL (regions := regions) (s := s13) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_357 (by decide)
    set s14 := (s13.setReg .x3 (pcAddr 358)).setPC (pcAddr PC_bi_udiv)
    have hpre_n2 := (((h8.trans h9).trans h10).trans h11).trans h12
    have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg9 .x8 (by decide)]; simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s0]
    have hs9_x24 : s9.getReg .x24 = BitVec.ofNat 64 q := by rw [hreg9 .x24 (by decide)]; simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x24]
    have hs9_x26 : s9.getReg .x26 = BitVec.ofNat 64 den := by rw [hreg9 .x26 (by decide)]; simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x26]
    have hs14_gp : s14.getReg .x3 = pcAddr 358 := by simp only [s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs14_x10 : s14.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_x24]; exact addr_add_zero q (by omega)
    have hs14_x11 : s14.getReg .x11 = BitVec.ofNat 64 t6 := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 432) (by omega) (by decide)
    have hs14_x12 : s14.getReg .x12 = BitVec.ofNat 64 t5 := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 360) (by omega) (by decide)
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
      bi_udiv_spec env hq ht6 ht5 hden hq6 hq5 hqd h56.symm hd6.symm hal1 hal9 hbl1 hbl9 (by decide)
        (ht5_14 ▸ ht5_lt_al) (hD14 ▸ hDu_pos) (hD14 ▸ hDu_lt) rfl hs14_gp hs14_x10 hs14_x11 hs14_x12 hs14_x13
    -- PC 358..361: bi_neg(q, q), JALR x0, x4, 0
    have h13 := step_ADDI (regions := regions) (s := s15) (by decide) hpc15 decode_358
    set s16 := (s15.setReg .x10 (s15.getReg .x24 + signExtend12 0)).setPC (pcAddr 359)
    have h14 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_359
    set s17 := (s16.setReg .x11 (s16.getReg .x24 + signExtend12 0)).setPC (pcAddr 360)
    have h15 := step_JAL (regions := regions) (s := s17) (target := PC_bi_neg) (by decide) (by decide) rfl decode_360 (by decide)
    set s18 := (s17.setReg .x1 (pcAddr 361)).setPC (pcAddr PC_bi_neg)
    have hpre_n3 := (h13.trans h14).trans h15
    have hs15_x24 : s15.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg15 .x24 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x24]
    have hs18_ra : s18.getReg .x1 = pcAddr 361 := by simp only [s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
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
    have hret_step := step_JALR_ret (regions := regions) (s := s19) (by decide) hret hpc19 decode_361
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
    have hq_val : readBigS t q = readBigS s num / readBigS s den := by
      have hq18_u : readBigU s18 q = readBigU s9 t5 / readBigU s den := by
        rw [readBigU_eq_of_limbs fun _ _ => hmem_s1518 _, hq15_u, ht5_14, hD14]
      have hq18_lt : readBigU s18 q < 2 ^ 575 := by
        rw [hq18_u]
        have hlt_t5 : readBigU s9 t5 < 2 ^ 575 := nat_lt_575_of_int_lt (ht5_u_eq ▸ hNfit.2)
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt_t5
      have hq18_s : readBigS s18 q = (readBigU s18 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq18_lt]
      have hq18_fit : Fits9 (-readBigS s18 q) := by
        rw [hq18_s]; exact fits9_neg_of_nat_lt hq18_lt
      have hq19_s : readBigS s19 q = -readBigS s18 q := bi_neg_signed hq19_u hq18_fit
      have hquot_nat : ((readBigU s9 t5 / readBigU s den : Nat) : Int) = (-readBigS s num) / readBigS s den := by
        rw [Int.natCast_ediv, ht5_u_eq, hDu_eq]
      have hneg_div : -((-readBigS s num) / readBigS s den) = readBigS s num / readBigS s den := by
        rcases hdvd with ⟨k, hk⟩
        have hne : readBigS s den ≠ 0 := ne_of_gt hDpos
        have h1' : -readBigS s num = readBigS s den * (-k) := by rw [hk]; ring
        rw [h1', hk, Int.mul_ediv_cancel_left _ hne, Int.mul_ediv_cancel_left _ hne, neg_neg]
      rw [show readBigS t q = readBigS s19 q from rfl, hq19_s, hq18_s, hq18_u, hquot_nat, hneg_div]
    exact ⟨t, (((((((hpre.trans hpre_n1).trans hneg1).trans hpre_n2).trans hudiv).trans hpre_n3).trans hneg2).trans hret_step).weaken (by unfold sdivCycles; omega),
      rfl, hreg_s19.setPC_right, hmem_t, hq_val⟩
  · -- Non-negative branch: PC 344..349
    have hnn : 0 ≤ readBigS s num := not_lt.mp hneg
    have hslt : BitVec.slt (s4.getReg .x5) (s4.getReg .x0) = false := by
      rw [hs4_x5, getReg_x0]; exact Bool.eq_false_iff.mpr fun hc => hneg ((slotLimb_top_slt_zero s num).mp hc)
    have h4 := step_BLT_notTaken (regions := regions) (s := s4) (by decide) rfl decode_343 hslt
    set s5 := s4.setPC (pcAddr 344)
    have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_344
    set s6 := (s5.setReg .x10 (s5.getReg .x24 + signExtend12 0)).setPC (pcAddr 345)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_345
    set s7 := (s6.setReg .x11 (s6.getReg .x8 + signExtend12 432)).setPC (pcAddr 346)
    have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_346
    set s8 := (s7.setReg .x12 (s7.getReg .x25 + signExtend12 0)).setPC (pcAddr 347)
    have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_347
    set s9 := (s8.setReg .x13 (s8.getReg .x26 + signExtend12 0)).setPC (pcAddr 348)
    have h9 := step_JAL (regions := regions) (s := s9) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_348 (by decide)
    set s10 := (s9.setReg .x3 (pcAddr 349)).setPC (pcAddr PC_bi_udiv)
    have hpre_p := ((((h4.trans h5).trans h6).trans h7).trans h8).trans h9
    have hs10_gp : s10.getReg .x3 = pcAddr 349 := by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs10_x10 : s10.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x24]; exact addr_add_zero q (by omega)
    have hs10_x11 : s10.getReg .x11 = BitVec.ofNat 64 t6 := by
      simp only [s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_s0]
      exact addr_add_imm (base := sb) (off := 432) (by omega) (by decide)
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
    have hNu_eq : (readBigU s num : Int) = readBigS s num := readBigU_eq_readBigS_of_nonneg hnn
    have hNu_lt_al : readBigU s num < (2 ^ 64) ^ al := by
      apply nat_lt_limb_pow_of_int_lt
      rw [hNu_eq, ← abs_of_nonneg hnn]; exact hNlt
    obtain ⟨s11, hudiv, hpc11, hreg11, hmem11, hq11_u, _⟩ :=
      bi_udiv_spec env hq ht6 hnum hden hq6 hqn hqd hn6.symm hd6.symm hal1 hal9 hbl1 hbl9 (by decide)
        (hN10 ▸ hNu_lt_al) (hD10 ▸ hDu_pos) (hD10 ▸ hDu_lt) rfl hs10_gp hs10_x10 hs10_x11 hs10_x12 hs10_x13
    have hreg_s11 : RegsEqOutside ClobSdiv s s11 :=
      (hreg_s4.trans hreg_s410).trans (hreg11.mono ClobUdiv_sub_Sdiv)
    have hret_step := step_JALR_ret (regions := regions) (s := s11) (by decide) hret hpc11 decode_349
      (by rw [hreg_s11 .x4 (by decide), htp])
    set t := s11.setPC (pcAddr retIdx)
    have hmem_t : MemEqOutsideSlots [q, t5, t6] s t :=
      ((MemEqOutsideSlots.ofMemEq (fun a => (hmem_s410 a).trans (hmem_s4 a))).trans
        (hmem11.mono (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)))).setPC_right
    have hNu_lt : readBigU s num < 2 ^ 575 := readBigU_lt_575_of_nonneg hnn
    have hq_val : readBigS t q = readBigS s num / readBigS s den := by
      have hq_lt : readBigU s11 q < 2 ^ 575 := by
        rw [hq11_u, hN10, hD10]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hNu_lt
      rw [show readBigS t q = readBigS s11 q from rfl]
      have hq11_s : readBigS s11 q = (readBigU s11 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq_lt]
      rw [hq11_s, hq11_u, hN10, hD10, Int.natCast_ediv, hNu_eq, hDu_eq]
    exact ⟨t, (((hpre.trans hpre_p).trans hudiv).trans hret_step).weaken (by unfold sdivCycles; omega),
      rfl, hreg_s11.setPC_right, hmem_t, hq_val⟩

/-! ## 3. `bi_round_div(q, num, den)` (PC 362..404): `≤ rdivCycles al bl` cycles -/

/-- Full specification of `bi_round_div(q, num, den)` (`PC = 362`, returns via `tp = x4`):
    computes `q = roundDiv num den` using `T2 = s0 + 144`, `T3 = s0 + 216`, `T5 = s0 + 360`,
    in `≤ rdivCycles al bl` cycles. -/
theorem bi_round_div_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {q num den al bl retIdx : Nat}
    (hq : ValidSlot regions q) (hnum : ValidSlot regions num) (hden : ValidSlot regions den)
    (hqn : SlotDisj q num) (hqd : SlotDisj q den)
    (hq2 : SlotDisj q (regions.scratch.1 + 144)) (hq3 : SlotDisj q (regions.scratch.1 + 216))
    (hq5 : SlotDisj q (regions.scratch.1 + 360))
    (hn2 : SlotDisj num (regions.scratch.1 + 144)) (hn3 : SlotDisj num (regions.scratch.1 + 216))
    (hn5 : SlotDisj num (regions.scratch.1 + 360))
    (hd2 : SlotDisj den (regions.scratch.1 + 144)) (hd3 : SlotDisj den (regions.scratch.1 + 216))
    (hd5 : SlotDisj den (regions.scratch.1 + 360))
    (hal1 : 1 ≤ al) (hal9 : al ≤ 9) (hbl1 : 1 ≤ bl) (hbl9 : bl ≤ 9)
    (hret : retIdx < 2 ^ 40)
    (hDpos : 0 < readBigS s den)
    (h2Dlt : 2 * readBigS s den < (2 : Int) ^ (64 * bl))
    (h2Dfit : Fits9 (2 * readBigS s den))
    (hNumLt : 2 * |readBigS s num| + readBigS s den < (2 : Int) ^ (64 * al))
    (hNumFit : Fits9 (2 * |readBigS s num| + readBigS s den))
    (hNnegFit : Fits9 (-readBigS s num))
    (hpc : s.pc = pcAddr PC_bi_round_div)
    (htp : s.getReg .x4 = pcAddr retIdx)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 q)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 num)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 den) :
    ∃ t : State,
      RunsLe regions s t (rdivCycles al bl) ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobSdiv s t ∧
      MemEqOutsideSlots [q, regions.scratch.1 + 144, regions.scratch.1 + 216, regions.scratch.1 + 360] s t ∧
      readBigS t q = roundDiv (readBigS s num) (readBigS s den) := by
  set sb := regions.scratch.1
  set t2 := sb + 144
  set t3 := sb + 216
  set t5 := sb + 360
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
  -- PC 362..368: save args in x24..x26, T3 := den + den
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_362
  set s1 := (s.setReg .x24 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 363)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_363
  set s2 := (s1.setReg .x25 (s1.getReg .x11 + signExtend12 0)).setPC (pcAddr 364)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_364
  set s3 := (s2.setReg .x26 (s2.getReg .x12 + signExtend12 0)).setPC (pcAddr 365)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_365
  set s4 := (s3.setReg .x10 (s3.getReg .x8 + signExtend12 216)).setPC (pcAddr 366)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_366
  set s5 := (s4.setReg .x11 (s4.getReg .x26 + signExtend12 0)).setPC (pcAddr 367)
  have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_367
  set s6 := (s5.setReg .x12 (s5.getReg .x26 + signExtend12 0)).setPC (pcAddr 368)
  have h6 := step_JAL (regions := regions) (s := s6) (target := PC_bi_add) (by decide) (by decide) rfl decode_368 (by decide)
  set s7 := (s6.setReg .x1 (pcAddr 369)).setPC (pcAddr PC_bi_add)
  have hpre1 := (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6
  have hs7_x24 : s7.getReg .x24 = BitVec.ofNat 64 q := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; exact addr_add_zero q (by omega)
  have hs7_x25 : s7.getReg .x25 = BitVec.ofNat 64 num := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; exact addr_add_zero num (by omega)
  have hs7_x26 : s7.getReg .x26 = BitVec.ofNat 64 den := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; exact addr_add_zero den (by omega)
  have hs7_ra : s7.getReg .x1 = pcAddr 369 := by simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 t3 := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    exact addr_add_imm (base := sb) (off := 216) (by omega) (by decide)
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
    have hfit : Fits9 (readBigS s7 den + readBigS s7 den) := by rw [h7d, ← two_mul]; exact h2Dfit
    rw [bi_add_signed ht3_u hfit, h7d, two_mul]
  have ht3_u_eq : (readBigU s8 t3 : Int) = 2 * readBigS s den := by
    have hnn : 0 ≤ readBigS s8 t3 := by rw [ht3_s]; exact mul_nonneg (by norm_num) (le_of_lt hDpos)
    rw [readBigU_eq_readBigS_of_nonneg hnn, ht3_s]
  have ht3_pos : 0 < readBigU s8 t3 := Int.ofNat_lt.mp (by rw [ht3_u_eq]; exact mul_pos (by norm_num) hDpos)
  have ht3_lt : readBigU s8 t3 < (2 ^ 64) ^ bl := nat_lt_limb_pow_of_int_lt (by rw [ht3_u_eq]; exact h2Dlt)
  -- PC 369: LD x5, x25, 64
  have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg8 .x8 (by decide), hreg_s7 .x8 (by decide), hs0]
  have hs8_x24 : s8.getReg .x24 = BitVec.ofNat 64 q := by rw [hreg8 .x24 (by decide), hs7_x24]
  have hs8_x25 : s8.getReg .x25 = BitVec.ofNat 64 num := by rw [hreg8 .x25 (by decide), hs7_x25]
  have hs8_x26 : s8.getReg .x26 = BitVec.ofNat 64 den := by rw [hreg8 .x26 (by decide), hs7_x26]
  have haccN8 := hnum.limb_access env (i := 8) (by decide) false
  have hs8_addrN8 : s8.getReg .x25 + signExtend12 64 = BitVec.ofNat 64 (num + 8 * 8) := by
    rw [hs8_x25]; exact addr_add_imm (base := num) (off := 64) (by omega) (by decide)
  have h7 := step_LD (regions := regions) (s := s8) (by decide) hpc8 decode_369
    (by rw [hs8_addrN8]; exact haccN8.2.1) (by rw [hs8_addrN8]; exact haccN8.2.2.1) (by rw [hs8_addrN8]; exact haccN8.2.2.2)
  set s9 := (s8.setReg .x5 (s8.getMem (s8.getReg .x25 + signExtend12 64))).setPC (pcAddr 370)
  have hmem_s9 : MemEqOutsideSlots [q, t2, t3, t5] s s9 :=
    ((MemEqOutsideSlots.ofMemEq hmem_s7).trans (MemEqOutsideSlots.ofSingle (by simp) hmem8)).trans
      (MemEqOutsideSlots.ofMemEq fun _ => by simp only [s9, getMem_setPC, getMem_setReg])
  have hreg_s9 : RegsEqOutside ClobSdiv s s9 := by
    have h1' := hreg_s7.trans (hreg8.mono ClobLeaf_sub_Sdiv)
    intro r hr; have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    simp only [s9, getReg_setPC, getReg_setReg_ne _ _ h5]; exact h1' r hr
  have hs9_x5 : s9.getReg .x5 = slotLimb s num 8 := by
    have h9_5 : s9.getReg .x5 = s8.getMem (s8.getReg .x25 + signExtend12 64) := by
      simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [h9_5, hs8_addrN8]
    have hm := hmem8 (BitVec.ofNat 64 (num + 8 * 8)) (by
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
  -- Branch at PC 370: BLT x5, x0, 60 (-> PC 385 = rdiv_neg)
  by_cases hneg : readBigS s num < 0
  · -- Negative branch: PC 385..404
    have hslt : BitVec.slt (s9.getReg .x5) (s9.getReg .x0) = true := by
      rw [hs9_x5, getReg_x0]; exact (slotLimb_top_slt_zero s num).mpr hneg
    have h8 := step_BLT_taken (regions := regions) (s := s9) (target := 385) (by decide) (by decide) rfl decode_370 (by decide) hslt
    set s10 := s9.setPC (pcAddr 385)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_385
    set s11 := (s10.setReg .x10 (s10.getReg .x8 + signExtend12 144)).setPC (pcAddr 386)
    have h10 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_386
    set s12 := (s11.setReg .x11 (s11.getReg .x25 + signExtend12 0)).setPC (pcAddr 387)
    have h11 := step_JAL (regions := regions) (s := s12) (target := PC_bi_neg) (by decide) (by decide) rfl decode_387 (by decide)
    set s13 := (s12.setReg .x1 (pcAddr 388)).setPC (pcAddr PC_bi_neg)
    have hpre_n1 := ((h8.trans h9).trans h10).trans h11
    have hs13_ra : s13.getReg .x1 = pcAddr 388 := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs13_x10 : s13.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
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
    -- PC 388..391: bi_add(t2, t2, t2)
    have h12 := step_ADDI (regions := regions) (s := s14) (by decide) hpc14 decode_388
    set s15 := (s14.setReg .x10 (s14.getReg .x8 + signExtend12 144)).setPC (pcAddr 389)
    have h13 := step_ADDI (regions := regions) (s := s15) (by decide) rfl decode_389
    set s16 := (s15.setReg .x11 (s15.getReg .x10 + signExtend12 0)).setPC (pcAddr 390)
    have h14 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_390
    set s17 := (s16.setReg .x12 (s16.getReg .x10 + signExtend12 0)).setPC (pcAddr 391)
    have h15 := step_JAL (regions := regions) (s := s17) (target := PC_bi_add) (by decide) (by decide) rfl decode_391 (by decide)
    set s18 := (s17.setReg .x1 (pcAddr 392)).setPC (pcAddr PC_bi_add)
    have hpre_n2 := ((h12.trans h13).trans h14).trans h15
    have hs14_s0 : s14.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg14 .x8 (by decide)]; simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0]
    have hs14_x24 : s14.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg14 .x24 (by decide)]; simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x24]
    have hs14_x26 : s14.getReg .x26 = BitVec.ofNat 64 den := by
      rw [hreg14 .x26 (by decide)]; simp only [s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x26]
    have hs18_ra : s18.getReg .x1 = pcAddr 392 := by simp only [s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs15_x10 : s15.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs14_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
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
    have hfit_2n : Fits9 (2 * (-readBigS s num)) := by
      rw [habs_neg] at hNumFit
      exact fits9_two_mul_of_add_pos (neg_nonneg.mpr (le_of_lt hneg)) hDpos hNumFit
    have ht2_19_s : readBigS s19 t2 = 2 * (-readBigS s num) := by
      have h18t2 : readBigS s18 t2 = -readBigS s num :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s1418 _).trans ht2_14_s
      have hfit : Fits9 (readBigS s18 t2 + readBigS s18 t2) := by rw [h18t2, ← two_mul]; exact hfit_2n
      rw [bi_add_signed ht2_19_u hfit, h18t2, two_mul]
    -- PC 392..395: bi_add(t2, t2, den)
    have h16 := step_ADDI (regions := regions) (s := s19) (by decide) hpc19 decode_392
    set s20 := (s19.setReg .x10 (s19.getReg .x8 + signExtend12 144)).setPC (pcAddr 393)
    have h17 := step_ADDI (regions := regions) (s := s20) (by decide) rfl decode_393
    set s21 := (s20.setReg .x11 (s20.getReg .x10 + signExtend12 0)).setPC (pcAddr 394)
    have h18 := step_ADDI (regions := regions) (s := s21) (by decide) rfl decode_394
    set s22 := (s21.setReg .x12 (s21.getReg .x26 + signExtend12 0)).setPC (pcAddr 395)
    have h19 := step_JAL (regions := regions) (s := s22) (target := PC_bi_add) (by decide) (by decide) rfl decode_395 (by decide)
    set s23 := (s22.setReg .x1 (pcAddr 396)).setPC (pcAddr PC_bi_add)
    have hpre_n3 := ((h16.trans h17).trans h18).trans h19
    have hs19_s0 : s19.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg19 .x8 (by decide)]; simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_s0]
    have hs19_x24 : s19.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg19 .x24 (by decide)]; simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x24]
    have hs19_x26 : s19.getReg .x26 = BitVec.ofNat 64 den := by
      rw [hreg19 .x26 (by decide)]; simp only [s18, s17, s16, s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x26]
    have hs20_x10 : s20.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs19_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
    have hs23_ra : s23.getReg .x1 = pcAddr 396 := by simp only [s23, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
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
      have hfit : Fits9 (readBigS s23 t2 + readBigS s23 den) := by
        rw [h23t2, hD23]; rwa [habs_neg] at hNumFit
      rw [bi_add_signed ht2_24_u hfit, h23t2, hD23]
    have ht2_24_nn : 0 ≤ readBigS s24 t2 := by
      rw [ht2_24_s]; exact add_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr (le_of_lt hneg))) (le_of_lt hDpos)
    have ht2_24_lt : readBigU s24 t2 < 2 ^ 575 := readBigU_lt_575_of_nonneg ht2_24_nn
    have ht2_24_u_eq : (readBigU s24 t2 : Int) = 2 * (-readBigS s num) + readBigS s den := by
      rw [readBigU_eq_readBigS_of_nonneg ht2_24_nn, ht2_24_s]
    have ht2_24_lt_al : readBigU s24 t2 < (2 ^ 64) ^ al := by
      apply nat_lt_limb_pow_of_int_lt
      rw [ht2_24_u_eq, ← habs_neg]; exact hNumLt
    -- PC 396..400: bi_udiv(q, t5, t2, t3)
    have h20 := step_ADDI (regions := regions) (s := s24) (by decide) hpc24 decode_396
    set s25 := (s24.setReg .x10 (s24.getReg .x24 + signExtend12 0)).setPC (pcAddr 397)
    have h21 := step_ADDI (regions := regions) (s := s25) (by decide) rfl decode_397
    set s26 := (s25.setReg .x11 (s25.getReg .x8 + signExtend12 360)).setPC (pcAddr 398)
    have h22 := step_ADDI (regions := regions) (s := s26) (by decide) rfl decode_398
    set s27 := (s26.setReg .x12 (s26.getReg .x8 + signExtend12 144)).setPC (pcAddr 399)
    have h23 := step_ADDI (regions := regions) (s := s27) (by decide) rfl decode_399
    set s28 := (s27.setReg .x13 (s27.getReg .x8 + signExtend12 216)).setPC (pcAddr 400)
    have h24 := step_JAL (regions := regions) (s := s28) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_400 (by decide)
    set s29 := (s28.setReg .x3 (pcAddr 401)).setPC (pcAddr PC_bi_udiv)
    have hpre_n4 := (((h20.trans h21).trans h22).trans h23).trans h24
    have hs24_s0 : s24.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg24 .x8 (by decide)]; simp only [s23, s22, s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_s0]
    have hs24_x24 : s24.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg24 .x24 (by decide)]; simp only [s23, s22, s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_x24]
    have hs29_gp : s29.getReg .x3 = pcAddr 401 := by simp only [s29, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs29_x10 : s29.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_x24]
      exact addr_add_zero q (by omega)
    have hs29_x11 : s29.getReg .x11 = BitVec.ofNat 64 t5 := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_s0]
      exact addr_add_imm (base := sb) (off := 360) (by omega) (by decide)
    have hs29_x12 : s29.getReg .x12 = BitVec.ofNat 64 t2 := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
    have hs29_x13 : s29.getReg .x13 = BitVec.ofNat 64 t3 := by
      simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_s0]
      exact addr_add_imm (base := sb) (off := 216) (by omega) (by decide)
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
      bi_udiv_spec env hq ht5 ht2 ht3 hq5 hq2 hq3 hd25.symm hd35.symm hal1 hal9 hbl1 hbl9 (by decide)
        (ht2_29 ▸ ht2_24_lt_al) (ht3_29 ▸ ht3_pos) (ht3_29 ▸ ht3_lt) rfl hs29_gp hs29_x10 hs29_x11 hs29_x12 hs29_x13
    -- PC 401..404: bi_neg(q, q), JALR x0, x4, 0
    have h25 := step_ADDI (regions := regions) (s := s30) (by decide) hpc30 decode_401
    set s31 := (s30.setReg .x10 (s30.getReg .x24 + signExtend12 0)).setPC (pcAddr 402)
    have h26 := step_ADDI (regions := regions) (s := s31) (by decide) rfl decode_402
    set s32 := (s31.setReg .x11 (s31.getReg .x24 + signExtend12 0)).setPC (pcAddr 403)
    have h27 := step_JAL (regions := regions) (s := s32) (target := PC_bi_neg) (by decide) (by decide) rfl decode_403 (by decide)
    set s33 := (s32.setReg .x1 (pcAddr 404)).setPC (pcAddr PC_bi_neg)
    have hpre_n5 := (h25.trans h26).trans h27
    have hs30_x24 : s30.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg30 .x24 (by decide)]; simp only [s29, s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs24_x24]
    have hs33_ra : s33.getReg .x1 = pcAddr 404 := by simp only [s33, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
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
    have hret_step := step_JALR_ret (regions := regions) (s := s34) (by decide) hret hpc34 decode_404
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
      have hq33_lt : readBigU s33 q < 2 ^ 575 := by
        rw [hq33_u]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht2_24_lt
      have hq33_s : readBigS s33 q = (readBigU s33 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq33_lt]
      have hq33_fit : Fits9 (-readBigS s33 q) := by
        rw [hq33_s]; exact fits9_neg_of_nat_lt hq33_lt
      have hq34_s : readBigS s34 q = -readBigS s33 q := bi_neg_signed hq34_u hq33_fit
      have hquot : ((readBigU s24 t2 / readBigU s8 t3 : Nat) : Int) =
          (2 * (-readBigS s num) + readBigS s den) / (2 * readBigS s den) := by
        rw [Int.natCast_ediv, ht2_24_u_eq, ht3_u_eq]
      rw [show readBigS t q = readBigS s34 q from rfl, hq34_s, hq33_s, hq33_u, hquot]
      unfold roundDiv; rw [if_neg (not_le.mpr hneg)]
    have hruns := ((((((((((((hpre1.trans hadd3).trans h7).trans hpre_n1).trans hneg1).trans hpre_n2).trans
      hadd1).trans hpre_n3).trans hadd2).trans hpre_n4).trans hudiv).trans hpre_n5).trans hneg2).trans hret_step
    exact ⟨t, hruns.weaken (by unfold rdivCycles; omega), rfl, hreg_all.setPC_right, hmem_t, hq_val⟩
  · -- Non-negative branch: PC 371..384
    have hnn : 0 ≤ readBigS s num := not_lt.mp hneg
    have hslt : BitVec.slt (s9.getReg .x5) (s9.getReg .x0) = false := by
      rw [hs9_x5, getReg_x0]; exact Bool.eq_false_iff.mpr fun hc => hneg ((slotLimb_top_slt_zero s num).mp hc)
    have h8 := step_BLT_notTaken (regions := regions) (s := s9) (by decide) rfl decode_370 hslt
    set s10 := s9.setPC (pcAddr 371)
    -- PC 371..374: bi_add(t2, num, num)
    have h9 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_371
    set s11 := (s10.setReg .x10 (s10.getReg .x8 + signExtend12 144)).setPC (pcAddr 372)
    have h10 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_372
    set s12 := (s11.setReg .x11 (s11.getReg .x25 + signExtend12 0)).setPC (pcAddr 373)
    have h11 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_373
    set s13 := (s12.setReg .x12 (s12.getReg .x25 + signExtend12 0)).setPC (pcAddr 374)
    have h12 := step_JAL (regions := regions) (s := s13) (target := PC_bi_add) (by decide) (by decide) rfl decode_374 (by decide)
    set s14 := (s13.setReg .x1 (pcAddr 375)).setPC (pcAddr PC_bi_add)
    have hpre_p1 := (((h8.trans h9).trans h10).trans h11).trans h12
    have hs14_ra : s14.getReg .x1 = pcAddr 375 := by simp only [s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs14_x10 : s14.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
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
    have hfit_2n : Fits9 (2 * readBigS s num) := by
      rw [habs_nn] at hNumFit
      exact fits9_two_mul_of_add_pos hnn hDpos hNumFit
    have ht2_15_s : readBigS s15 t2 = 2 * readBigS s num := by
      have h14n : readBigS s14 num = readBigS s num :=
        (readBigS_eq_of_limbs fun _ _ => hmem_s914 _).trans hN9
      have hfit : Fits9 (readBigS s14 num + readBigS s14 num) := by rw [h14n, ← two_mul]; exact hfit_2n
      rw [bi_add_signed ht2_15_u hfit, h14n, two_mul]
    -- PC 375..378: bi_add(t2, t2, den)
    have h13 := step_ADDI (regions := regions) (s := s15) (by decide) hpc15 decode_375
    set s16 := (s15.setReg .x10 (s15.getReg .x8 + signExtend12 144)).setPC (pcAddr 376)
    have h14 := step_ADDI (regions := regions) (s := s16) (by decide) rfl decode_376
    set s17 := (s16.setReg .x11 (s16.getReg .x10 + signExtend12 0)).setPC (pcAddr 377)
    have h15 := step_ADDI (regions := regions) (s := s17) (by decide) rfl decode_377
    set s18 := (s17.setReg .x12 (s17.getReg .x26 + signExtend12 0)).setPC (pcAddr 378)
    have h16 := step_JAL (regions := regions) (s := s18) (target := PC_bi_add) (by decide) (by decide) rfl decode_378 (by decide)
    set s19 := (s18.setReg .x1 (pcAddr 379)).setPC (pcAddr PC_bi_add)
    have hpre_p2 := ((h13.trans h14).trans h15).trans h16
    have hs15_s0 : s15.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg15 .x8 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0]
    have hs15_x24 : s15.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg15 .x24 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x24]
    have hs15_x26 : s15.getReg .x26 = BitVec.ofNat 64 den := by
      rw [hreg15 .x26 (by decide)]; simp only [s14, s13, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x26]
    have hs16_x10 : s16.getReg .x10 = BitVec.ofNat 64 t2 := by
      simp only [s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs15_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
    have hs19_ra : s19.getReg .x1 = pcAddr 379 := by simp only [s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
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
      have hfit : Fits9 (readBigS s19 t2 + readBigS s19 den) := by
        rw [h19t2, hD19]; rwa [habs_nn] at hNumFit
      rw [bi_add_signed ht2_20_u hfit, h19t2, hD19]
    have ht2_20_nn : 0 ≤ readBigS s20 t2 := by
      rw [ht2_20_s]; exact add_nonneg (mul_nonneg (by norm_num) hnn) (le_of_lt hDpos)
    have ht2_20_lt : readBigU s20 t2 < 2 ^ 575 := readBigU_lt_575_of_nonneg ht2_20_nn
    have ht2_20_u_eq : (readBigU s20 t2 : Int) = 2 * readBigS s num + readBigS s den := by
      rw [readBigU_eq_readBigS_of_nonneg ht2_20_nn, ht2_20_s]
    have ht2_20_lt_al : readBigU s20 t2 < (2 ^ 64) ^ al := by
      apply nat_lt_limb_pow_of_int_lt
      rw [ht2_20_u_eq, ← habs_nn]; exact hNumLt
    -- PC 379..384: bi_udiv(q, t5, t2, t3), JALR x0, x4, 0
    have h17 := step_ADDI (regions := regions) (s := s20) (by decide) hpc20 decode_379
    set s21 := (s20.setReg .x10 (s20.getReg .x24 + signExtend12 0)).setPC (pcAddr 380)
    have h18 := step_ADDI (regions := regions) (s := s21) (by decide) rfl decode_380
    set s22 := (s21.setReg .x11 (s21.getReg .x8 + signExtend12 360)).setPC (pcAddr 381)
    have h19 := step_ADDI (regions := regions) (s := s22) (by decide) rfl decode_381
    set s23 := (s22.setReg .x12 (s22.getReg .x8 + signExtend12 144)).setPC (pcAddr 382)
    have h20 := step_ADDI (regions := regions) (s := s23) (by decide) rfl decode_382
    set s24 := (s23.setReg .x13 (s23.getReg .x8 + signExtend12 216)).setPC (pcAddr 383)
    have h21 := step_JAL (regions := regions) (s := s24) (target := PC_bi_udiv) (by decide) (by decide) rfl decode_383 (by decide)
    set s25 := (s24.setReg .x3 (pcAddr 384)).setPC (pcAddr PC_bi_udiv)
    have hpre_p3 := (((h17.trans h18).trans h19).trans h20).trans h21
    have hs20_s0 : s20.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg20 .x8 (by decide)]; simp only [s19, s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs15_s0]
    have hs20_x24 : s20.getReg .x24 = BitVec.ofNat 64 q := by
      rw [hreg20 .x24 (by decide)]; simp only [s19, s18, s17, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs15_x24]
    have hs25_gp : s25.getReg .x3 = pcAddr 384 := by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have hs25_x10 : s25.getReg .x10 = BitVec.ofNat 64 q := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_x24]
      exact addr_add_zero q (by omega)
    have hs25_x11 : s25.getReg .x11 = BitVec.ofNat 64 t5 := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
      exact addr_add_imm (base := sb) (off := 360) (by omega) (by decide)
    have hs25_x12 : s25.getReg .x12 = BitVec.ofNat 64 t2 := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
      exact addr_add_imm (base := sb) (off := 144) (by omega) (by decide)
    have hs25_x13 : s25.getReg .x13 = BitVec.ofNat 64 t3 := by
      simp only [s25, s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
      exact addr_add_imm (base := sb) (off := 216) (by omega) (by decide)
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
      bi_udiv_spec env hq ht5 ht2 ht3 hq5 hq2 hq3 hd25.symm hd35.symm hal1 hal9 hbl1 hbl9 (by decide)
        (ht2_25 ▸ ht2_20_lt_al) (ht3_25 ▸ ht3_pos) (ht3_25 ▸ ht3_lt) rfl hs25_gp hs25_x10 hs25_x11 hs25_x12 hs25_x13
    have hreg_all : RegsEqOutside ClobSdiv s s26 :=
      ((((((hreg_s9.trans hreg_s914).trans (hreg15.mono ClobLeaf_sub_Sdiv)).trans hreg_s1519).trans
        (hreg20.mono ClobLeaf_sub_Sdiv)).trans hreg_s2025).trans (hreg26.mono ClobUdiv_sub_Sdiv))
    have hret_step := step_JALR_ret (regions := regions) (s := s26) (by decide) hret hpc26 decode_384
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
      have hq26_lt : readBigU s26 q < 2 ^ 575 := by
        rw [hq26_u, ht2_25]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht2_20_lt
      rw [show readBigS t q = readBigS s26 q from rfl]
      have hq26_s : readBigS s26 q = (readBigU s26 q : Int) := by
        unfold readBigS; dsimp only; rw [if_pos hq26_lt]
      rw [hq26_s, hq26_u, ht2_25, ht3_25, Int.natCast_ediv, ht2_20_u_eq, ht3_u_eq]
      unfold roundDiv; rw [if_pos hnn]
    have hruns := ((((((((hpre1.trans hadd3).trans h7).trans hpre_p1).trans hadd1).trans hpre_p2).trans
      hadd2).trans hpre_p3).trans hudiv).trans hret_step
    exact ⟨t, hruns.weaken (by unfold rdivCycles; omega), rfl, hreg_all.setPC_right, hmem_t, hq_val⟩

end HermiteSVP.LLL.BigInt
