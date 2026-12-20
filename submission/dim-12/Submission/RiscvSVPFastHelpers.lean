import Submission.BigInt20MulDiv

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- Small BitVec & Word Arithmetic Lemmas for Fast 5/10-Limb SVP Subroutines
-- ============================================================================

private theorem word_shl3 {j : Nat} (hj : j < 2 ^ 60) :
    word j <<< (3#6).toNat = word (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : j * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64)]
  omega

private theorem word_add_one (n : Nat) : word n + signExtend12 (1#12) = word (n + 1) := by
  rw [show signExtend12 (1#12) = word 1 from rfl, word_add_nat]

private theorem word_add_neg_one {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) :
    word n + signExtend12 (4095#12) = word (n - 1) := by
  have h1 : (signExtend12 (4095#12)).toNat = 2 ^ 64 - 1 := by decide
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  have hrew : n + (2 ^ 64 - 1) = (n - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem slt_word_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (word a) (word b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt]
  have h1 : (word a).toInt = (a : Int) := by
    unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * a < 2 ^ 64 by omega, ↓reduceIte]
  have h2 : (word b).toInt = (b : Int) := by
    unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * b < 2 ^ 64 by omega, ↓reduceIte]
  rw [h1, h2]; exact Int.ofNat_lt

private theorem slt_word_false {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hge : b ≤ a) :
    BitVec.slt (word a) (word b) = false := by
  rw [Bool.eq_false_iff, ne_eq, slt_word_iff ha hb]; omega

private theorem slt_neg_one_zero : BitVec.slt (BitVec.ofInt 64 (-1)) (0#64) = true := by decide

private theorem word_zero_add_neg_one : word 0 + signExtend12 (4095#12) = BitVec.ofInt 64 (-1) := by decide

private theorem bv64_neg_step (a b : Word) (hb : b.toNat ≤ 1) :
    let t1 := 0#64 - a
    let b1 : Word := if BitVec.ult 0#64 a then 1 else 0
    let res := t1 - b
    let b2 : Word := if BitVec.ult t1 b then 1 else 0
    let bout := b1 ||| b2
    res.toNat + a.toNat + b.toNat = bout.toNat * 2 ^ 64 ∧ bout.toNat ≤ 1 := by
  dsimp only
  have ha := BitVec.isLt a
  have hb_eq : b = 0#64 ∨ b = 1#64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  rcases hb_eq with rfl | rfl
  · by_cases ha0 : a = 0#64
    · subst ha0; decide
    · have ha_pos : 0 < a.toNat := by
        by_contra h0; exact ha0 (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega))
      have hb1 : (if BitVec.ult 0#64 a then (1 : Word) else 0) = 1#64 :=
        if_pos (by simp [BitVec.ult, ha_pos])
      have hb2 : (if BitVec.ult (0#64 - a) (0#64) then (1 : Word) else 0) = 0#64 :=
        if_neg (by simp [BitVec.ult])
      have ht1 : (0#64 - a).toNat = 2 ^ 64 - a.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        simp only [Nat.zero_mod, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hb1, hb2, show (1#64 : Word) ||| 0#64 = 1#64 from rfl, BitVec.sub_zero, ht1]
      simp; omega
  · by_cases ha0 : a = 0#64
    · subst ha0; decide
    · have ha_pos : 0 < a.toNat := by
        by_contra h0; exact ha0 (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega))
      have hb1 : (if BitVec.ult 0#64 a then (1 : Word) else 0) = 1#64 :=
        if_pos (by simp [BitVec.ult, ha_pos])
      have ht1 : (0#64 - a).toNat = 2 ^ 64 - a.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        simp only [Nat.zero_mod, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      have hb2 : (if BitVec.ult (0#64 - a) (1#64) then (1 : Word) else 0) = 0#64 :=
        if_neg (by simp [BitVec.ult, ht1]; omega)
      have hres : ((0#64 - a) - 1#64).toNat = 2 ^ 64 - a.toNat - 1 := by
        rw [BitVec.toNat_sub, ht1, show (1#64 : Word).toNat = 1 from rfl]
        have : 2 ^ 64 - 1 + (2 ^ 64 - a.toNat) = 2 ^ 64 + (2 ^ 64 - a.toNat - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hb1, hb2, show (1#64 : Word) ||| 0#64 = 1#64 from rfl, hres]
      simp; omega

private theorem bv64_msub (x y old b : Word) (hy : y.toNat < 2 ^ 62) :
    let lo := x * y
    let hi := rv64_mulhu x y
    let t1 := old - lo
    let b1 : Word := if BitVec.ult old lo then 1 else 0
    let res := t1 - b
    let b2 : Word := if BitVec.ult t1 b then 1 else 0
    let bout := (hi + b1) + b2
    (res.toNat : Int) - (bout.toNat : Int) * (2 : Int) ^ 64 =
      (old.toNat : Int) - (x.toNat : Int) * (y.toNat : Int) - (b.toNat : Int) := by
  dsimp only
  have hx := BitVec.isLt x
  have hold := BitVec.isLt old
  have hb := BitVec.isLt b
  have hmul := bv64_mul_wide x y
  set lo := x * y
  set hi := rv64_mulhu x y
  have hlo := BitVec.isLt lo
  have hhi_small : hi.toNat < 2 ^ 62 := by
    have hxy : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 62 :=
      Nat.mul_lt_mul_of_lt_of_lt hx hy
    nlinarith
  set b1 : Word := if BitVec.ult old lo then 1 else 0
  set b2 : Word := if BitVec.ult (old - lo) b then 1 else 0
  have hb1 : ((old - lo).toNat : Int) - (b1.toNat : Int) * (2 : Int) ^ 64 =
      (old.toNat : Int) - (lo.toNat : Int) ∧ b1.toNat ≤ 1 := by
    dsimp only [b1]
    by_cases h : BitVec.ult old lo = true
    · simp only [h, ↓reduceIte]
      have hlt : old.toNat < lo.toNat := by simpa [BitVec.ult] using h
      have hsub : (old - lo).toNat = 2 ^ 64 + old.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]; omega
      rw [hsub, show (1 : Word).toNat = 1 from rfl]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hge : lo.toNat ≤ old.toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : old.toNat < lo.toNat))
      have hsub : (old - lo).toNat = old.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]; omega
      rw [hsub, show (0 : Word).toNat = 0 from rfl]; omega
  have hb2 : (((old - lo) - b).toNat : Int) - (b2.toNat : Int) * (2 : Int) ^ 64 =
      ((old - lo).toNat : Int) - (b.toNat : Int) ∧ b2.toNat ≤ 1 := by
    dsimp only [b2]
    have ht1 := BitVec.isLt (old - lo)
    by_cases h : BitVec.ult (old - lo) b = true
    · simp only [h, ↓reduceIte]
      have hlt : (old - lo).toNat < b.toNat := by simpa [BitVec.ult] using h
      have hsub : ((old - lo) - b).toNat = 2 ^ 64 + (old - lo).toNat - b.toNat := by
        rw [BitVec.toNat_sub]; omega
      rw [hsub, show (1 : Word).toNat = 1 from rfl]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hge : b.toNat ≤ (old - lo).toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : (old - lo).toNat < b.toNat))
      have hsub : ((old - lo) - b).toNat = (old - lo).toNat - b.toNat := by
        rw [BitVec.toNat_sub]; omega
      rw [hsub, show (0 : Word).toNat = 0 from rfl]; omega
  have hbout_eq : ((hi + b1) + b2).toNat = hi.toNat + b1.toNat + b2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hbout_eq]; push_cast
  have hmulI : (lo.toNat : Int) + (hi.toNat : Int) * (2 : Int) ^ 64 = (x.toNat : Int) * (y.toNat : Int) := by
    exact_mod_cast hmul
  linarith [hb1.1, hb2.1, hmulI]

private theorem bv64_add_carry (old c : Word) :
    let res := old + c
    let cout : Word := if BitVec.ult res old then 1 else 0
    res.toNat + cout.toNat * 2 ^ 64 = old.toNat + c.toNat := by
  dsimp only
  have hold := BitVec.isLt old
  have hc := BitVec.isLt c
  have hadd : (old + c).toNat = (old.toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add old c
  by_cases h : BitVec.ult (old + c) old = true
  · simp only [h, ↓reduceIte]
    have hlt : (old + c).toNat < old.toNat := by simpa [BitVec.ult] using h
    rw [show (1 : Word).toNat = 1 from rfl]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hge : old.toNat ≤ (old + c).toNat := by
      by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : (old + c).toNat < old.toNat))
    rw [show (0 : Word).toNat = 0 from rfl]; omega

private theorem readUN_update_limb {n k : Nat} (hk : k < n) {s0 slot : Nat}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES) (hsl : slot < NUM_SLOTS) (hn : n ≤ LIMBS)
    (m1 m2 : Word → Word) (v : Word)
    (hupd : ∀ a, m2 a = if a = word (slotAddr s0 slot + 8 * k) then v else m1 a) :
    readUN n m2 (slotAddr s0 slot) + (m1 (word (slotAddr s0 slot + 8 * k))).toNat * 2 ^ (64 * k) =
      readUN n m1 (slotAddr s0 slot) + v.toNat * 2 ^ (64 * k) := by
  unfold readUN
  have hmem : k ∈ Finset.range n := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hsame : ∑ j ∈ (Finset.range n).erase k, (m2 (word (slotAddr s0 slot + 8 * j))).toNat * 2 ^ (64 * j) =
      ∑ j ∈ (Finset.range n).erase k, (m1 (word (slotAddr s0 slot + 8 * j))).toNat * 2 ^ (64 * j) := by
    apply Finset.sum_congr rfl; intro j hj
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    have hjlt : j < LIMBS := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hj).2) hn
    rw [hupd, if_neg (slot_addr_ne hin hsl hsl hjlt (lt_of_lt_of_le hk hn) (Or.inr hne))]
  rw [hsame, hupd, if_pos rfl]
  ring

-- ============================================================================
-- 1. zeroN (`1076..1083`)
-- ============================================================================

theorem zeroN_spec {regions : MemoryRegions} {s0 dstSlot n retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hn : n ≤ LIMBS)
    (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 1072) (hra : s.getReg .x1 = pcAt retIdx)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot)) (ha1 : s.getReg .x11 = word n) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (6 * n + 3) (6 * n + 3) ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      (∀ j < n, fin.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0) ∧
      readUN n fin.getMem (slotAddr s0 dstSlot) = 0 ∧
      readSN n fin.getMem (slotAddr s0 dstSlot) = 0 := by
  have hn_lt : n < 2 ^ 60 := by unfold LIMBS at hn; omega
  have hloop : ∀ (rem i : Nat) {sC : State}, i + rem = n →
      sC.pc = pcAt 1073 → sC.getReg .x1 = pcAt retIdx →
      sC.getReg .x10 = word (slotAddr s0 dstSlot) → sC.getReg .x11 = word n →
      sC.getReg .x5 = word i →
      LeafRegsPreserved s sC → MemOnlySlot s0 dstSlot s sC →
      (∀ j < i, sC.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0) →
      ∃ mid, BoundedRuns regions RiscvArtifact.image sC mid (6 * rem + 1) (6 * rem + 1) ∧
        mid.pc = pcAt 1079 ∧ mid.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s mid ∧ MemOnlySlot s0 dstSlot s mid ∧
        ∀ j < n, mid.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro i sC hir hpcC hraC ha0C ha1C hx5C hregC hmemC hdoneC
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1079) hpcC (by decide) dec_1073 (by decide)
      have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x11) = false := by
        rw [hx5C, ha1C]; exact slt_word_false (by omega) (by omega) (by omega)
      rw [if_pos hge] at hpc1
      exact ⟨s1, r1.mono (by omega) (by omega), hpc1, (hrg1 .x1).trans hraC,
        hregC.of_regEq hrg1, hmemC.of_memEq hme1,
        fun j hj => by rw [hme1]; exact hdoneC j (by omega)⟩
    | succ rem ih =>
      intro i sC hir hpcC hraC ha0C ha1C hx5C hregC hmemC hdoneC
      have hi_lt : i < n := by omega
      have hi_L : i < LIMBS := lt_of_lt_of_le hi_lt hn
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1079) hpcC (by decide) dec_1073 (by decide)
      have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x11) = true := by
        rw [hx5C, ha1C, slt_word_iff (by omega) (by omega)]; exact hi_lt
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slli (regions := regions) hpc1 (by decide) dec_1074
      obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_1075
      have hx6_3 : s3.getReg .x6 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
        rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hrg1 .x10, ha0C,
            hu2.get_eq (by decide), hrg1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
      obtain ⟨s4, r4, hpc4, hrg4, hsd4⟩ := exec_sd hpc3 (by decide) dec_1076 hx6_3
        (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).2
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_1077
      obtain ⟨s6, r6, hpc6, hu6⟩ := exec_jal (regions := regions) (tgtIdx := 1073) hpc5 (by decide) dec_1078 (by decide)
      have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
      have hreg6 : LeafRegsPreserved s s6 :=
        (((((hregC.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regEq hrg4).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl
      have hmem6 : MemOnlySlot s0 dstSlot s s6 :=
        (((((hmemC.of_memEq hme1).of_memEq hu2.2).of_memEq hu3.2).of_sd hi_L hsd4).of_memEq hu5.2).of_memEq hu6.2
      have hdone6 : ∀ j < i + 1, s6.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0 := by
        intro j hj
        rw [hu6.2, hu5.2, hsd4]
        by_cases heq : j = i
        · subst j; rw [if_pos rfl]; rfl
        · rw [if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hi_L (Or.inr heq)), hu3.2, hu2.2, hme1]
          exact hdoneC j (by omega)
      obtain ⟨mid, rrest, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
        ih (i + 1) (by omega) hpc6
          (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hrg4 .x1, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x1, hraC])
          (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hrg4 .x10, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x10, ha0C])
          (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hrg4 .x11, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x11, ha1C])
          (by rw [hu6.get_ne (by decide), hu5.get_eq (by decide), hrg4 .x5, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x5, hx5C, word_add_one])
          hreg6 hmem6 hdone6
      exact ⟨mid, (rstep.thenDo rrest).mono (by omega) (by omega), hpcM, hraM, hregM, hmemM, hdoneM⟩
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_1072
  obtain ⟨mid, rlp, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
    hloop n 0 (by omega) hpc1 (by rw [hu0.get_ne (by decide), hra])
      (by rw [hu0.get_ne (by decide), ha0]) (by rw [hu0.get_ne (by decide), ha1])
      (by rw [hu0.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; rfl)
      ((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl)
      (MemOnlySlot.of_memEq (fun _ _ => rfl) hu0.2)
      (fun _ h => by omega)
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcM (by decide) hret dec_1079 hraM
  have hdoneF : ∀ j < n, fin.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0 :=
    fun j hj => by rw [hmeF]; exact hdoneM j hj
  have hU0 : readUN n fin.getMem (slotAddr s0 dstSlot) = 0 := by
    unfold readUN; apply Finset.sum_eq_zero; intro j hj
    rw [hdoneF j (Finset.mem_range.mp hj)]; simp
  have hS0 : readSN n fin.getMem (slotAddr s0 dstSlot) = 0 := by
    cases n with
    | zero => rfl
    | succ m =>
      rw [readSN_eq_readUN (Nat.succ_pos m), hU0]
      simp
  exact ⟨fin, (r0.thenDo rlp |>.thenDo rret).mono (by omega) (by omega), hpcF,
    hregM.of_regEq hrgF, hmemM.of_memEq hmeF, hdoneF, hU0, hS0⟩

-- ============================================================================
-- 2. copyN (`1084..1093`)
-- ============================================================================

theorem copyN_spec {regions : MemoryRegions} {s0 dstSlot srcSlot n retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hsrc : srcSlot < NUM_SLOTS)
    (hne : dstSlot ≠ srcSlot) (hn : n ≤ LIMBS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 1080) (hra : s.getReg .x1 = pcAt retIdx)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 srcSlot))
    (ha2 : s.getReg .x12 = word n) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (8 * n + 3) (8 * n + 3) ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      ∀ j < n, fin.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
        s.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
  have hn_lt : n < 2 ^ 60 := by unfold LIMBS at hn; omega
  have hloop : ∀ (rem i : Nat) {sC : State}, i + rem = n →
      sC.pc = pcAt 1081 → sC.getReg .x1 = pcAt retIdx →
      sC.getReg .x10 = word (slotAddr s0 dstSlot) →
      sC.getReg .x11 = word (slotAddr s0 srcSlot) →
      sC.getReg .x12 = word n → sC.getReg .x5 = word i →
      LeafRegsPreserved s sC → MemOnlySlot s0 dstSlot s sC →
      (∀ j < i, sC.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
        s.getMem (word (slotAddr s0 srcSlot + 8 * j))) →
      ∃ mid, BoundedRuns regions RiscvArtifact.image sC mid (8 * rem + 1) (8 * rem + 1) ∧
        mid.pc = pcAt 1089 ∧ mid.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s mid ∧ MemOnlySlot s0 dstSlot s mid ∧
        ∀ j < n, mid.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
          s.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
    intro rem
    induction rem with
    | zero =>
      intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hregC hmemC hdoneC
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1089) hpcC (by decide) dec_1081 (by decide)
      have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x12) = false := by
        rw [hx5C, ha2C]; exact slt_word_false (by omega) (by omega) (by omega)
      rw [if_pos hge] at hpc1
      exact ⟨s1, r1.mono (by omega) (by omega), hpc1, (hrg1 .x1).trans hraC,
        hregC.of_regEq hrg1, hmemC.of_memEq hme1,
        fun j hj => by rw [hme1]; exact hdoneC j (by omega)⟩
    | succ rem ih =>
      intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hregC hmemC hdoneC
      have hi_lt : i < n := by omega
      have hi_L : i < LIMBS := lt_of_lt_of_le hi_lt hn
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1089) hpcC (by decide) dec_1081 (by decide)
      have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x12) = true := by
        rw [hx5C, ha2C, slt_word_iff (by omega) (by omega)]; exact hi_lt
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slli (regions := regions) hpc1 (by decide) dec_1082
      obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_1083
      have hsrcA : s3.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 srcSlot + 8 * i) := by
        rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hrg1 .x11, ha1C,
            hu2.get_eq (by decide), hrg1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
      obtain ⟨s4, r4, hpc4, hu4⟩ := exec_ld hpc3 (by decide) dec_1084 hsrcA
        (hv.limb_inMem hsrc hi_L) (hv.limb_aligned _ _) (hv.perm srcSlot hsrc i hi_L).1
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_add (regions := regions) hpc4 (by decide) dec_1085
      have hdstA : s5.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
        rw [add_sext_zero, hu5.get_eq (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
            hu2.get_ne (by decide), hrg1 .x10, ha0C, hu4.get_ne (by decide), hu3.get_ne (by decide),
            hu2.get_eq (by decide), hrg1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
      obtain ⟨s6, r6, hpc6, hrg6, hsd6⟩ := exec_sd hpc5 (by decide) dec_1086 hdstA
        (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).2
      obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_1087
      obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 1081) hpc7 (by decide) dec_1088 (by decide)
      have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
      have hreg8 : LeafRegsPreserved s s8 :=
        (((((((hregC.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regEq hrg6).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl
      have hmem8 : MemOnlySlot s0 dstSlot s s8 :=
        (((((((hmemC.of_memEq hme1).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_sd hi_L hsd6).of_memEq hu7.2).of_memEq hu8.2
      have hval : s5.getReg .x28 = s.getMem (word (slotAddr s0 srcSlot + 8 * i)) := by
        rw [hu5.get_ne (by decide), hu4.get_eq (by decide), hu3.2, hu2.2, hme1]
        exact hmemC _ (fun j2 hj2 => slot_addr_ne hv.inMem hsrc hdst hi_L hj2 (Or.inl hne.symm))
      have hdone8 : ∀ j < i + 1, s8.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
          s.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
        intro j hj
        rw [hu8.2, hu7.2, hsd6]
        by_cases heq : j = i
        · subst j; rw [if_pos rfl, hval]
        · rw [if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hi_L (Or.inr heq)),
              hu5.2, hu4.2, hu3.2, hu2.2, hme1]
          exact hdoneC j (by omega)
      obtain ⟨mid, rrest, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
        ih (i + 1) (by omega) hpc8
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6 .x1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x1, hraC])
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6 .x10, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x10, ha0C])
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6 .x11, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x11, ha1C])
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6 .x12, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x12, ha2C])
          (by rw [hu8.get_ne (by decide), hu7.get_eq (by decide), hrg6 .x5, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x5, hx5C, word_add_one])
          hreg8 hmem8 hdone8
      exact ⟨mid, (rstep.thenDo rrest).mono (by omega) (by omega), hpcM, hraM, hregM, hmemM, hdoneM⟩
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_1080
  obtain ⟨mid, rlp, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
    hloop n 0 (by omega) hpc1 (by rw [hu0.get_ne (by decide), hra])
      (by rw [hu0.get_ne (by decide), ha0]) (by rw [hu0.get_ne (by decide), ha1])
      (by rw [hu0.get_ne (by decide), ha2])
      (by rw [hu0.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; rfl)
      ((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl)
      (MemOnlySlot.of_memEq (fun _ _ => rfl) hu0.2)
      (fun _ h => by omega)
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcM (by decide) hret dec_1089 hraM
  exact ⟨fin, (r0.thenDo rlp |>.thenDo rret).mono (by omega) (by omega), hpcF,
    hregM.of_regEq hrgF, hmemM.of_memEq hmeF,
    fun j hj => by rw [hmeF]; exact hdoneM j hj⟩

-- ============================================================================
-- 3. negN (`1094..1109`) — supports BOTH in-place (`dst = src`) and distinct slots!
-- ============================================================================

theorem negN_spec {regions : MemoryRegions} {s0 dstSlot srcSlot n retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hsrc : srcSlot < NUM_SLOTS)
    (hn : n ≤ LIMBS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 1090) (hra : s.getReg .x1 = pcAt retIdx)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 srcSlot))
    (ha2 : s.getReg .x12 = word n) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (13 * n + 4) (13 * n + 4) ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      ((readUN n fin.getMem (slotAddr s0 dstSlot) : Int) +
       (readUN n s.getMem (slotAddr s0 srcSlot) : Int)) % ((2 : Int) ^ (64 * n)) = 0 := by
  have hn_lt : n < 2 ^ 60 := by unfold LIMBS at hn; omega
  have hloop : ∀ (rem i : Nat) {sC : State}, i + rem = n →
      sC.pc = pcAt 1092 → sC.getReg .x1 = pcAt retIdx →
      sC.getReg .x10 = word (slotAddr s0 dstSlot) →
      sC.getReg .x11 = word (slotAddr s0 srcSlot) →
      sC.getReg .x12 = word n → sC.getReg .x5 = word i →
      (sC.getReg .x6).toNat ≤ 1 →
      LeafRegsPreserved s sC → MemOnlySlot s0 dstSlot s sC →
      (∀ j, i ≤ j → j < n → sC.getMem (word (slotAddr s0 srcSlot + 8 * j)) =
        s.getMem (word (slotAddr s0 srcSlot + 8 * j))) →
      readUN i sC.getMem (slotAddr s0 dstSlot) + readUN i s.getMem (slotAddr s0 srcSlot) =
        (sC.getReg .x6).toNat * 2 ^ (64 * i) →
      ∃ mid, BoundedRuns regions RiscvArtifact.image sC mid (13 * rem + 1) (13 * rem + 1) ∧
        mid.pc = pcAt 1105 ∧ mid.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s mid ∧ MemOnlySlot s0 dstSlot s mid ∧
        ∃ b : Nat, readUN n mid.getMem (slotAddr s0 dstSlot) + readUN n s.getMem (slotAddr s0 srcSlot) =
          b * 2 ^ (64 * n) := by
    intro rem
    induction rem with
    | zero =>
      intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hbC hregC hmemC _ hinvC
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1105) hpcC (by decide) dec_1092 (by decide)
      have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x12) = false := by
        rw [hx5C, ha2C]; exact slt_word_false (by omega) (by omega) (by omega)
      rw [if_pos hge] at hpc1
      have hi_eq : i = n := by omega
      subst hi_eq
      exact ⟨s1, r1.mono (by omega) (by omega), hpc1, (hrg1 .x1).trans hraC,
        hregC.of_regEq hrg1, hmemC.of_memEq hme1, (sC.getReg .x6).toNat,
        by rw [readUN_congr (fun _ _ => hme1 _)]; exact hinvC⟩
    | succ rem ih =>
      intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hbC hregC hmemC hsrcUn hinvC
      have hi_lt : i < n := by omega
      have hi_L : i < LIMBS := lt_of_lt_of_le hi_lt hn
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1105) hpcC (by decide) dec_1092 (by decide)
      have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x12) = true := by
        rw [hx5C, ha2C, slt_word_iff (by omega) (by omega)]; exact hi_lt
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slli (regions := regions) hpc1 (by decide) dec_1093
      obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_1094
      have hsrcA : s3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 srcSlot + 8 * i) := by
        rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hrg1 .x11, ha1C,
            hu2.get_eq (by decide), hrg1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
      obtain ⟨s4, r4, hpc4, hu4⟩ := exec_ld hpc3 (by decide) dec_1095 hsrcA
        (hv.limb_inMem hsrc hi_L) (hv.limb_aligned _ _) (hv.perm srcSlot hsrc i hi_L).1
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_sub (regions := regions) hpc4 (by decide) dec_1096
      obtain ⟨s6, r6, hpc6, hu6⟩ := exec_sltu (regions := regions) hpc5 (by decide) dec_1097
      obtain ⟨s7, r7, hpc7, hu7⟩ := exec_sub (regions := regions) hpc6 (by decide) dec_1098
      obtain ⟨s8, r8, hpc8, hu8⟩ := exec_sltu (regions := regions) hpc7 (by decide) dec_1099
      obtain ⟨s9, r9, hpc9, hu9⟩ := exec_or (regions := regions) hpc8 (by decide) dec_1100
      obtain ⟨s10, r10, hpc10, hu10⟩ := exec_add (regions := regions) hpc9 (by decide) dec_1101
      have hdstA : s10.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
        rw [add_sext_zero, hu10.get_eq (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide),
            hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
            hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x10, ha0C,
            hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide),
            hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide),
            hrg1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
      obtain ⟨s11, r11, hpc11, hrg11, hsd11⟩ := exec_sd hpc10 (by decide) dec_1102 hdstA
        (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).2
      obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_1103
      obtain ⟨s13, r13, hpc13, hu13⟩ := exec_jal (regions := regions) (tgtIdx := 1092) hpc12 (by decide) dec_1104 (by decide)
      have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
        |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13
      have hreg13 : LeafRegsPreserved s s13 :=
        ((((((((((((hregC.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).of_regEq hrg11).of_regUpdate hu12 rfl).of_regUpdate hu13 rfl
      have hmem10_C : ∀ a, s10.getMem a = sC.getMem a := fun a => by
        rw [hu10.2, hu9.2, hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
      have hmem13 : MemOnlySlot s0 dstSlot s s13 :=
        (((hmemC.of_memEq hmem10_C).of_sd hi_L hsd11).of_memEq hu12.2).of_memEq hu13.2
      set a := s.getMem (word (slotAddr s0 srcSlot + 8 * i))
      set b := sC.getReg .x6
      have ha_eq : s4.getReg .x29 = a := by
        rw [hu4.get_eq (by decide), hu3.2, hu2.2, hme1]; exact hsrcUn i le_rfl hi_lt
      have ht1_eq : s5.getReg .x30 = 0#64 - a := by
        rw [hu5.get_eq (by decide), show s4.getReg .x0 = 0#64 from rfl, ha_eq]
      have hb1_eq : s6.getReg .x31 = if BitVec.ult 0#64 a then 1 else 0 := by
        rw [hu6.get_eq (by decide), show s5.getReg .x0 = 0#64 from rfl, hu5.get_ne (by decide), ha_eq]
      have hb_s6 : s6.getReg .x6 = b := by
        rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x6]
      have hres_eq : s10.getReg .x14 = (0#64 - a) - b := by
        rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide),
            hu6.get_ne (by decide), ht1_eq, hb_s6]
      have hb2_eq : s8.getReg .x15 = if BitVec.ult (0#64 - a) b then 1 else 0 := by
        rw [hu8.get_eq (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), ht1_eq,
            hu7.get_ne (by decide), hb_s6]
      have hbout_eq : s13.getReg .x6 = (if BitVec.ult 0#64 a then 1 else 0) ||| (if BitVec.ult (0#64 - a) b then 1 else 0) := by
        rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hrg11 .x6, hu10.get_ne (by decide), hu9.get_eq (by decide),
            hu8.get_ne (by decide), hu7.get_ne (by decide), hb1_eq, hb2_eq]
      have ⟨hstep_eq, hbout_le1⟩ := bv64_neg_step a b hbC
      have hinv13 : readUN (i + 1) s13.getMem (slotAddr s0 dstSlot) + readUN (i + 1) s.getMem (slotAddr s0 srcSlot) =
          (s13.getReg .x6).toNat * 2 ^ (64 * (i + 1)) := by
        rw [readUN_succ, readUN_succ]
        have hprev : readUN i s13.getMem (slotAddr s0 dstSlot) = readUN i sC.getMem (slotAddr s0 dstSlot) := by
          apply readUN_congr; intro j hj
          rw [hu13.2, hu12.2, hsd11,
              if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hi_L (Or.inr (by omega))), hmem10_C]
        have hcur : s13.getMem (word (slotAddr s0 dstSlot + 8 * i)) = (0#64 - a) - b := by
          rw [hu13.2, hu12.2, hsd11, if_pos rfl, hres_eq]
        rw [hprev, hcur, hbout_eq]
        have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
          rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
        rw [hpow]
        calc readUN i sC.getMem (slotAddr s0 dstSlot) + ((0#64 - a) - b).toNat * 2 ^ (64 * i) +
              (readUN i s.getMem (slotAddr s0 srcSlot) + a.toNat * 2 ^ (64 * i))
            = (readUN i sC.getMem (slotAddr s0 dstSlot) + readUN i s.getMem (slotAddr s0 srcSlot)) +
              (((0#64 - a) - b).toNat + a.toNat) * 2 ^ (64 * i) := by ring
          _ = (((0#64 - a) - b).toNat + a.toNat + b.toNat) * 2 ^ (64 * i) := by rw [hinvC]; ring
          _ = (((if BitVec.ult 0#64 a then (1 : Word) else 0) ||| (if BitVec.ult (0#64 - a) b then 1 else 0)).toNat * 2 ^ 64) * 2 ^ (64 * i) := by
                rw [hstep_eq]
          _ = ((if BitVec.ult 0#64 a then (1 : Word) else 0) ||| (if BitVec.ult (0#64 - a) b then 1 else 0)).toNat * (2 ^ 64 * 2 ^ (64 * i)) := by ring
      have hsrcUn13 : ∀ j, i + 1 ≤ j → j < n →
          s13.getMem (word (slotAddr s0 srcSlot + 8 * j)) = s.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hu13.2, hu12.2, hsd11,
            if_neg (slot_addr_ne hv.inMem hsrc hdst (lt_of_lt_of_le hj2 hn) hi_L (Or.inr (by omega))),
            hmem10_C]
        exact hsrcUn j (by omega) hj2
      obtain ⟨mid, rrest, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
        ih (i + 1) (by omega) hpc13
          (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hrg11 .x1, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x1, hraC])
          (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hrg11 .x10, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x10, ha0C])
          (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hrg11 .x11, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x11, ha1C])
          (by rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hrg11 .x12, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x12, ha2C])
          (by rw [hu13.get_ne (by decide), hu12.get_eq (by decide), hrg11 .x5, hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x5, hx5C, word_add_one])
          (by rw [hbout_eq]; exact hbout_le1) hreg13 hmem13 hsrcUn13 hinv13
      exact ⟨mid, (rstep.thenDo rrest).mono (by omega) (by omega), hpcM, hraM, hregM, hmemM, hdoneM⟩
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_1090
  obtain ⟨s2, r1, hpc2, hu1⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_1091
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hu1.2, hu0.2]
  obtain ⟨mid, rlp, hpcM, hraM, hregM, hmemM, b, hbEq⟩ :=
    hloop n 0 (by omega) hpc2
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hra])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha0])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha1])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha2])
      (by rw [hu1.get_ne (by decide), hu0.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; rfl)
      (by rw [hu1.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl]; decide)
      (((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl).of_regUpdate hu1 rfl)
      (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem2)
      (fun j _ _ => hmem2 _)
      (by rw [readUN_zero, readUN_zero, hu1.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl]; rfl)
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcM (by decide) hret dec_1105 hraM
  refine ⟨fin, (r0.thenDo r1 |>.thenDo rlp |>.thenDo rret).mono (by omega) (by omega), hpcF,
    hregM.of_regEq hrgF, hmemM.of_memEq hmeF, ?_⟩
  rw [readUN_congr (fun _ _ => hmeF _)]
  have hbI : ((readUN n mid.getMem (slotAddr s0 dstSlot) : Int) +
      (readUN n s.getMem (slotAddr s0 srcSlot) : Int)) = (b : Int) * (2 : Int) ^ (64 * n) := by
    exact_mod_cast hbEq
  rw [hbI, Int.mul_emod_left]

-- ============================================================================
-- 4. mulN_i64_acc (`1110..1148`)
-- ============================================================================

theorem mulN_i64_acc_spec {regions : MemoryRegions} {s0 dstSlot aSlot n retIdx : Nat} {c : Int} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (haS : aSlot < NUM_SLOTS)
    (hne : dstSlot ≠ aSlot) (hn : n ≤ LIMBS) (hret : retIdx < 2 ^ 40)
    (hcLo : -(2 : Int) ^ 62 < c) (hcHi : c < (2 : Int) ^ 62)
    (hpc : s.pc = pcAt 1106) (hra : s.getReg .x1 = pcAt retIdx)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = BitVec.ofInt 64 c)
    (ha3 : s.getReg .x13 = word n) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (17 * n + 6) (19 * n + 6) ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      ((readUN n fin.getMem (slotAddr s0 dstSlot) : Int) -
       ((readUN n s.getMem (slotAddr s0 dstSlot) : Int) +
        c * (readUN n s.getMem (slotAddr s0 aSlot) : Int))) % ((2 : Int) ^ (64 * n)) = 0 := by
  have hn_lt : n < 2 ^ 60 := by unfold LIMBS at hn; omega
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_1106
  obtain ⟨s2, r1, hpc2, hu1⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_1107
  obtain ⟨s3, r2, hpc3, hrg3, hme3⟩ := exec_blt (regions := regions) (tgtIdx := 1126) hpc2 (by decide) dec_1108 (by decide)
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hme3, hu1.2, hu0.2]
  have hreg3 : LeafRegsPreserved s s3 :=
    (((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl).of_regUpdate hu1 rfl).of_regEq hrg3
  have hra3 : s3.getReg .x1 = pcAt retIdx := by rw [hrg3 .x1, hu1.get_ne (by decide), hu0.get_ne (by decide), hra]
  have ha0_3 : s3.getReg .x10 = word (slotAddr s0 dstSlot) := by rw [hrg3 .x10, hu1.get_ne (by decide), hu0.get_ne (by decide), ha0]
  have ha1_3 : s3.getReg .x11 = word (slotAddr s0 aSlot) := by rw [hrg3 .x11, hu1.get_ne (by decide), hu0.get_ne (by decide), ha1]
  have ha2_3 : s3.getReg .x12 = BitVec.ofInt 64 c := by rw [hrg3 .x12, hu1.get_ne (by decide), hu0.get_ne (by decide), ha2]
  have ha3_3 : s3.getReg .x13 = word n := by rw [hrg3 .x13, hu1.get_ne (by decide), hu0.get_ne (by decide), ha3]
  have hx5_3 : s3.getReg .x5 = word 0 := by rw [hrg3 .x5, hu1.get_ne (by decide), hu0.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; rfl
  have hx6_3 : s3.getReg .x6 = 0#64 := by rw [hrg3 .x6, hu1.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl]; rfl
  have hslt_c : BitVec.slt (s2.getReg .x12) (s2.getReg .x0) = true ↔ c < 0 := by
    rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha2, show s2.getReg .x0 = 0#64 from rfl,
        BitVec.slt_iff_toInt_lt, show (0#64 : Word).toInt = 0 from rfl,
        BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  by_cases hc_neg : c < 0
  · -- Negative branch: `c < 0`, `1130..1148`
    rw [if_pos (hslt_c.mpr hc_neg)] at hpc3
    obtain ⟨s4, r3, hpc4, hu3⟩ := exec_sub (regions := regions) hpc3 (by decide) dec_1126
    set cn : Nat := (-c).toNat
    have hcn_eq : (cn : Int) = -c := Int.toNat_of_nonneg (by omega)
    have hcn_lt : cn < 2 ^ 62 := by omega
    have hneg_c_w : s4.getReg .x12 = word cn := by
      rw [hu3.get_eq (by decide), show s3.getReg .x0 = 0#64 from rfl, ha2_3]
      have h1 : (0#64 : Word) - BitVec.ofInt 64 c = BitVec.ofInt 64 (-c) := by
        rw [BitVec.zero_sub, BitVec.ofInt_neg]
      rw [h1, ← hcn_eq]; rfl
    have hloopN : ∀ (rem i : Nat) {sC : State}, i + rem = n →
        sC.pc = pcAt 1127 → sC.getReg .x1 = pcAt retIdx →
        sC.getReg .x10 = word (slotAddr s0 dstSlot) →
        sC.getReg .x11 = word (slotAddr s0 aSlot) →
        sC.getReg .x12 = word cn → sC.getReg .x13 = word n →
        sC.getReg .x5 = word i →
        LeafRegsPreserved s sC → MemOnlySlot s0 dstSlot s sC →
        (∀ j, i ≤ j → j < n → sC.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
          s.getMem (word (slotAddr s0 dstSlot + 8 * j))) →
        (readUN i sC.getMem (slotAddr s0 dstSlot) : Int) - ((sC.getReg .x6).toNat : Int) * (2 : Int) ^ (64 * i) =
          (readUN i s.getMem (slotAddr s0 dstSlot) : Int) - (cn : Int) * (readUN i s.getMem (slotAddr s0 aSlot) : Int) →
        ∃ mid, BoundedRuns regions RiscvArtifact.image sC mid (17 * rem + 1) (19 * rem + 1) ∧
          mid.pc = pcAt 1144 ∧ mid.getReg .x1 = pcAt retIdx ∧
          LeafRegsPreserved s mid ∧ MemOnlySlot s0 dstSlot s mid ∧
          ∃ b : Int, (readUN n mid.getMem (slotAddr s0 dstSlot) : Int) - b * (2 : Int) ^ (64 * n) =
            (readUN n s.getMem (slotAddr s0 dstSlot) : Int) - (cn : Int) * (readUN n s.getMem (slotAddr s0 aSlot) : Int) := by
      intro rem
      induction rem with
      | zero =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C ha3C hx5C hregC hmemC _ hinvC
        obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 1144) hpcC (by decide) dec_1127 (by decide)
        have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x13) = false := by
          rw [hx5C, ha3C]; exact slt_word_false (by omega) (by omega) (by omega)
        rw [if_pos hge] at hpca
        have hi_eq : i = n := by omega
        subst hi_eq
        exact ⟨sa, ra.mono (by omega) (by omega), hpca, (hrga .x1).trans hraC,
          hregC.of_regEq hrga, hmemC.of_memEq hmea, ((sC.getReg .x6).toNat : Int),
          by rw [readUN_congr (fun _ _ => hmea _)]; exact hinvC⟩
      | succ rem ih =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C ha3C hx5C hregC hmemC hdstUn hinvC
        have hi_lt : i < n := by omega
        have hi_L : i < LIMBS := lt_of_lt_of_le hi_lt hn
        obtain ⟨sa1, ra1, hpca1, hrga1, hmea1⟩ := exec_bge (regions := regions) (tgtIdx := 1144) hpcC (by decide) dec_1127 (by decide)
        have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x13) = true := by
          rw [hx5C, ha3C, slt_word_iff (by omega) (by omega)]; exact hi_lt
        rw [if_neg (by rw [hlt]; decide)] at hpca1
        obtain ⟨sa2, ra2, hpca2, hua2⟩ := exec_slli (regions := regions) hpca1 (by decide) dec_1128
        obtain ⟨sa3, ra3, hpca3, hua3⟩ := exec_add (regions := regions) hpca2 (by decide) dec_1129
        have haA : sa3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
          rw [add_sext_zero, hua3.get_eq (by decide), hua2.get_ne (by decide), hrga1 .x11, ha1C,
              hua2.get_eq (by decide), hrga1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
        obtain ⟨sa4, ra4, hpca4, hua4⟩ := exec_ld hpca3 (by decide) dec_1130 haA
          (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).1
        obtain ⟨sa5, ra5, hpca5, hua5⟩ := exec_add (regions := regions) hpca4 (by decide) dec_1131
        have hdstA : sa5.getReg .x14 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
          rw [add_sext_zero, hua5.get_eq (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide),
              hua2.get_ne (by decide), hrga1 .x10, ha0C, hua4.get_ne (by decide), hua3.get_ne (by decide),
              hua2.get_eq (by decide), hrga1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
        obtain ⟨sa6, ra6, hpca6, hua6⟩ := exec_ld hpca5 (by decide) dec_1132 hdstA
          (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).1
        obtain ⟨sa7, ra7, hpca7, hua7⟩ := exec_mul (regions := regions) hpca6 (by decide) dec_1133
        obtain ⟨sa8, ra8, hpca8, hua8⟩ := exec_mulhu (regions := regions) hpca7 (by decide) dec_1134
        obtain ⟨sa9, ra9, hpca9, hua9⟩ := exec_sub (regions := regions) hpca8 (by decide) dec_1135
        obtain ⟨sa10, ra10, hpca10, hua10⟩ := exec_sltu (regions := regions) hpca9 (by decide) dec_1136
        obtain ⟨sa11, ra11, hpca11, hua11⟩ := exec_sub (regions := regions) hpca10 (by decide) dec_1137
        obtain ⟨sa12, ra12, hpca12, hua12⟩ := exec_sltu (regions := regions) hpca11 (by decide) dec_1138
        have hdstA12 : sa12.getReg .x14 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
          rw [hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide),
              hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide),
              hua6.get_ne (by decide)]; exact hdstA
        obtain ⟨sa13, ra13, hpca13, hrga13, hsda13⟩ := exec_sd hpca12 (by decide) dec_1139 hdstA12
          (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).2
        obtain ⟨sa14, ra14, hpca14, hua14⟩ := exec_add (regions := regions) hpca13 (by decide) dec_1140
        obtain ⟨sa15, ra15, hpca15, hua15⟩ := exec_add (regions := regions) hpca14 (by decide) dec_1141
        obtain ⟨sa16, ra16, hpca16, hua16⟩ := exec_addi (regions := regions) hpca15 (by decide) dec_1142
        obtain ⟨sa17, ra17, hpca17, hua17⟩ := exec_jal (regions := regions) (tgtIdx := 1127) hpca16 (by decide) dec_1143 (by decide)
        have rstep := ra1.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo ra6
          |>.thenDo ra7 |>.thenDo ra8 |>.thenDo ra9 |>.thenDo ra10 |>.thenDo ra11 |>.thenDo ra12
          |>.thenDo ra13 |>.thenDo ra14 |>.thenDo ra15 |>.thenDo ra16 |>.thenDo ra17
        have hreg17 : LeafRegsPreserved s sa17 :=
          ((((((((((((((((hregC.of_regEq hrga1).of_regUpdate hua2 rfl).of_regUpdate hua3 rfl).of_regUpdate hua4 rfl).of_regUpdate hua5 rfl).of_regUpdate hua6 rfl).of_regUpdate hua7 rfl).of_regUpdate hua8 rfl).of_regUpdate hua9 rfl).of_regUpdate hua10 rfl).of_regUpdate hua11 rfl).of_regUpdate hua12 rfl).of_regEq hrga13).of_regUpdate hua14 rfl).of_regUpdate hua15 rfl).of_regUpdate hua16 rfl).of_regUpdate hua17 rfl
        have hmem12_C : ∀ a, sa12.getMem a = sC.getMem a := fun a => by
          rw [hua12.2, hua11.2, hua10.2, hua9.2, hua8.2, hua7.2, hua6.2, hua5.2, hua4.2, hua3.2, hua2.2, hmea1]
        have hmem17 : MemOnlySlot s0 dstSlot s sa17 :=
          (((((hmemC.of_memEq hmem12_C).of_sd hi_L hsda13).of_memEq hua14.2).of_memEq hua15.2).of_memEq hua16.2).of_memEq hua17.2
        set x := s.getMem (word (slotAddr s0 aSlot + 8 * i))
        set old := s.getMem (word (slotAddr s0 dstSlot + 8 * i))
        set bw := sC.getReg .x6
        have hx_eq : sa6.getReg .x29 = x := by
          rw [hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_eq (by decide), hua3.2, hua2.2, hmea1]
          exact hmemC _ (fun j2 hj2 => slot_addr_ne hv.inMem haS hdst hi_L hj2 (Or.inl hne.symm))
        have hold_eq : sa6.getReg .x30 = old := by
          rw [hua6.get_eq (by decide), hua5.2, hua4.2, hua3.2, hua2.2, hmea1]; exact hdstUn i le_rfl hi_lt
        have hy_s6 : sa6.getReg .x12 = word cn := by
          rw [hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x12, ha2C]
        have hbw_s10 : sa10.getReg .x6 = bw := by
          rw [hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x6]
        have hlo_eq : sa7.getReg .x31 = x * word cn := by rw [hua7.get_eq (by decide), hx_eq, hy_s6]
        have hhi_eq : sa8.getReg .x15 = rv64_mulhu x (word cn) := by
          rw [hua8.get_eq (by decide), hua7.get_ne (by decide), hx_eq, hua7.get_ne (by decide), hy_s6]
        have ht1_eq : sa9.getReg .x16 = old - x * word cn := by
          rw [hua9.get_eq (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hold_eq, hua8.get_ne (by decide), hlo_eq]
        have hb1_eq : sa10.getReg .x17 = if BitVec.ult old (x * word cn) then 1 else 0 := by
          rw [hua10.get_eq (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hold_eq, hua9.get_ne (by decide), hua8.get_ne (by decide), hlo_eq]
        have hres_eq : sa12.getReg .x30 = (old - x * word cn) - bw := by
          rw [hua12.get_ne (by decide), hua11.get_eq (by decide), hua10.get_ne (by decide), ht1_eq, hbw_s10]
        have hb2_eq : sa12.getReg .x31 = if BitVec.ult (old - x * word cn) bw then 1 else 0 := by
          rw [hua12.get_eq (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), ht1_eq, hua11.get_ne (by decide), hbw_s10]
        have hbout_eq : sa17.getReg .x6 =
            (rv64_mulhu x (word cn) + (if BitVec.ult old (x * word cn) then 1 else 0)) +
            (if BitVec.ult (old - x * word cn) bw then 1 else 0) := by
          rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_eq (by decide), hua14.get_eq (by decide),
              hrga13 .x15, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hhi_eq,
              hrga13 .x17, hua12.get_ne (by decide), hua11.get_ne (by decide), hb1_eq,
              hua14.get_ne (by decide), hrga13 .x31, hb2_eq]
        have hword_cn_toNat : (word cn).toNat = cn := by
          unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hstep := bv64_msub x (word cn) old bw (by rw [hword_cn_toNat]; exact hcn_lt)
        rw [hword_cn_toNat] at hstep
        have hinv17 : (readUN (i + 1) sa17.getMem (slotAddr s0 dstSlot) : Int) - ((sa17.getReg .x6).toNat : Int) * (2 : Int) ^ (64 * (i + 1)) =
            (readUN (i + 1) s.getMem (slotAddr s0 dstSlot) : Int) - (cn : Int) * (readUN (i + 1) s.getMem (slotAddr s0 aSlot) : Int) := by
          rw [readUN_succ, readUN_succ, readUN_succ]
          have hprev : readUN i sa17.getMem (slotAddr s0 dstSlot) = readUN i sC.getMem (slotAddr s0 dstSlot) := by
            apply readUN_congr; intro j hj
            rw [hua17.2, hua16.2, hua15.2, hua14.2, hsda13,
                if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hi_L (Or.inr (by omega))), hmem12_C]
          have hcur : sa17.getMem (word (slotAddr s0 dstSlot + 8 * i)) = (old - x * word cn) - bw := by
            rw [hua17.2, hua16.2, hua15.2, hua14.2, hsda13, if_pos rfl, hres_eq]
          rw [hprev, hcur, hbout_eq]
          push_cast
          have hpow : (2 : Int) ^ (64 * (i + 1)) = (2 : Int) ^ 64 * (2 : Int) ^ (64 * i) := by
            rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
          rw [hpow]
          have hterm : (((old - x * word cn) - bw).toNat : Int) * (2 : Int) ^ (64 * i) -
              (((rv64_mulhu x (word cn) + (if BitVec.ult old (x * word cn) then 1 else 0)) +
                (if BitVec.ult (old - x * word cn) bw then 1 else 0)).toNat : Int) * ((2 : Int) ^ 64 * (2 : Int) ^ (64 * i)) =
              ((old.toNat : Int) - (x.toNat : Int) * (cn : Int) - (bw.toNat : Int)) * (2 : Int) ^ (64 * i) := by
            have := congrArg (· * (2 : Int) ^ (64 * i)) hstep
            linarith
          calc (readUN i sC.getMem (slotAddr s0 dstSlot) : Int) +
                (((old - x * word cn) - bw).toNat : Int) * (2 : Int) ^ (64 * i) -
                (((rv64_mulhu x (word cn) + (if BitVec.ult old (x * word cn) then 1 else 0)) +
                  (if BitVec.ult (old - x * word cn) bw then 1 else 0)).toNat : Int) * ((2 : Int) ^ 64 * (2 : Int) ^ (64 * i))
              = (readUN i sC.getMem (slotAddr s0 dstSlot) : Int) +
                ((old.toNat : Int) - (x.toNat : Int) * (cn : Int) - (bw.toNat : Int)) * (2 : Int) ^ (64 * i) := by linarith [hterm]
            _ = ((readUN i sC.getMem (slotAddr s0 dstSlot) : Int) - (bw.toNat : Int) * (2 : Int) ^ (64 * i)) +
                ((old.toNat : Int) - (cn : Int) * (x.toNat : Int)) * (2 : Int) ^ (64 * i) := by ring
            _ = ((readUN i s.getMem (slotAddr s0 dstSlot) : Int) - (cn : Int) * (readUN i s.getMem (slotAddr s0 aSlot) : Int)) +
                ((old.toNat : Int) - (cn : Int) * (x.toNat : Int)) * (2 : Int) ^ (64 * i) := by rw [hinvC]
            _ = (readUN i s.getMem (slotAddr s0 dstSlot) : Int) + (old.toNat : Int) * (2 : Int) ^ (64 * i) -
                (cn : Int) * ((readUN i s.getMem (slotAddr s0 aSlot) : Int) + (x.toNat : Int) * (2 : Int) ^ (64 * i)) := by ring
        have hdstUn17 : ∀ j, i + 1 ≤ j → j < n →
            sa17.getMem (word (slotAddr s0 dstSlot + 8 * j)) = s.getMem (word (slotAddr s0 dstSlot + 8 * j)) := by
          intro j hj1 hj2
          rw [hua17.2, hua16.2, hua15.2, hua14.2, hsda13,
              if_neg (slot_addr_ne hv.inMem hdst hdst (lt_of_lt_of_le hj2 hn) hi_L (Or.inr (by omega))), hmem12_C]
          exact hdstUn j (by omega) hj2
        obtain ⟨mid, rrest, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
          ih (i + 1) (by omega) hpca17
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x1, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x1, hraC])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x10, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x10, ha0C])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x11, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x11, ha1C])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x12, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x12, ha2C])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x13, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x13, ha3C])
            (by rw [hua17.get_ne (by decide), hua16.get_eq (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x5, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x5, hx5C, word_add_one])
            hreg17 hmem17 hdstUn17 hinv17
        exact ⟨mid, (rstep.thenDo rrest).mono (by omega) (by omega), hpcM, hraM, hregM, hmemM, hdoneM⟩
    obtain ⟨mid, rlp, hpcM, hraM, hregM, hmemM, b, hbEq⟩ :=
      hloopN n 0 (by omega) hpc4
        (by rw [hu3.get_ne (by decide), hra3]) (by rw [hu3.get_ne (by decide), ha0_3])
        (by rw [hu3.get_ne (by decide), ha1_3]) hneg_c_w (by rw [hu3.get_ne (by decide), ha3_3])
        (by rw [hu3.get_ne (by decide), hx5_3])
        (hreg3.of_regUpdate hu3 rfl)
        (MemOnlySlot.of_memEq (fun _ _ => rfl) (fun a => by rw [hu3.2, hmem3]))
        (fun j _ _ => by rw [hu3.2, hmem3])
        (by rw [readUN_zero, readUN_zero, readUN_zero, hu3.get_ne (by decide), hx6_3]; simp)
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcM (by decide) hret dec_1144 hraM
    refine ⟨fin, (r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo rlp |>.thenDo rret).mono (by omega) (by omega),
      hpcF, hregM.of_regEq hrgF, hmemM.of_memEq hmeF, ?_⟩
    rw [readUN_congr (fun _ _ => hmeF _)]
    have hdiff : (readUN n mid.getMem (slotAddr s0 dstSlot) : Int) -
        ((readUN n s.getMem (slotAddr s0 dstSlot) : Int) + c * (readUN n s.getMem (slotAddr s0 aSlot) : Int)) =
        b * (2 : Int) ^ (64 * n) := by
      rw [hcn_eq] at hbEq; linarith
    rw [hdiff, Int.mul_emod_left]
  · -- Nonnegative branch: `c ≥ 0`, `1113..1129`, then `1148`
    rw [if_neg (mt hslt_c.mp hc_neg)] at hpc3
    set cn : Nat := c.toNat
    have hcn_eq : (cn : Int) = c := Int.toNat_of_nonneg (by omega)
    have hpos_c_w : s3.getReg .x12 = word cn := by
      rw [ha2_3, ← hcn_eq]; rfl
    have hloopP : ∀ (rem i : Nat) {sC : State}, i + rem = n →
        sC.pc = pcAt 1109 → sC.getReg .x1 = pcAt retIdx →
        sC.getReg .x10 = word (slotAddr s0 dstSlot) →
        sC.getReg .x11 = word (slotAddr s0 aSlot) →
        sC.getReg .x12 = word cn → sC.getReg .x13 = word n →
        sC.getReg .x5 = word i →
        LeafRegsPreserved s sC → MemOnlySlot s0 dstSlot s sC →
        (∀ j, i ≤ j → j < n → sC.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
          s.getMem (word (slotAddr s0 dstSlot + 8 * j))) →
        readUN i sC.getMem (slotAddr s0 dstSlot) + (sC.getReg .x6).toNat * 2 ^ (64 * i) =
          readUN i s.getMem (slotAddr s0 dstSlot) + cn * readUN i s.getMem (slotAddr s0 aSlot) →
        ∃ mid, BoundedRuns regions RiscvArtifact.image sC mid (17 * rem + 1) (19 * rem + 1) ∧
          mid.pc = pcAt 1144 ∧ mid.getReg .x1 = pcAt retIdx ∧
          LeafRegsPreserved s mid ∧ MemOnlySlot s0 dstSlot s mid ∧
          ∃ k : Nat, readUN n mid.getMem (slotAddr s0 dstSlot) + k * 2 ^ (64 * n) =
            readUN n s.getMem (slotAddr s0 dstSlot) + cn * readUN n s.getMem (slotAddr s0 aSlot) := by
      intro rem
      induction rem with
      | zero =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C ha3C hx5C hregC hmemC _ hinvC
        obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 1144) hpcC (by decide) dec_1109 (by decide)
        have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x13) = false := by
          rw [hx5C, ha3C]; exact slt_word_false (by omega) (by omega) (by omega)
        rw [if_pos hge] at hpca
        have hi_eq : i = n := by omega
        subst hi_eq
        exact ⟨sa, ra.mono (by omega) (by omega), hpca, (hrga .x1).trans hraC,
          hregC.of_regEq hrga, hmemC.of_memEq hmea, (sC.getReg .x6).toNat,
          by rw [readUN_congr (fun _ _ => hmea _)]; exact hinvC⟩
      | succ rem ih =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C ha3C hx5C hregC hmemC hdstUn hinvC
        have hi_lt : i < n := by omega
        have hi_L : i < LIMBS := lt_of_lt_of_le hi_lt hn
        obtain ⟨sa1, ra1, hpca1, hrga1, hmea1⟩ := exec_bge (regions := regions) (tgtIdx := 1144) hpcC (by decide) dec_1109 (by decide)
        have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x13) = true := by
          rw [hx5C, ha3C, slt_word_iff (by omega) (by omega)]; exact hi_lt
        rw [if_neg (by rw [hlt]; decide)] at hpca1
        obtain ⟨sa2, ra2, hpca2, hua2⟩ := exec_slli (regions := regions) hpca1 (by decide) dec_1110
        obtain ⟨sa3, ra3, hpca3, hua3⟩ := exec_add (regions := regions) hpca2 (by decide) dec_1111
        have haA : sa3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
          rw [add_sext_zero, hua3.get_eq (by decide), hua2.get_ne (by decide), hrga1 .x11, ha1C,
              hua2.get_eq (by decide), hrga1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
        obtain ⟨sa4, ra4, hpca4, hua4⟩ := exec_ld hpca3 (by decide) dec_1112 haA
          (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).1
        obtain ⟨sa5, ra5, hpca5, hua5⟩ := exec_add (regions := regions) hpca4 (by decide) dec_1113
        have hdstA : sa5.getReg .x14 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
          rw [add_sext_zero, hua5.get_eq (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide),
              hua2.get_ne (by decide), hrga1 .x10, ha0C, hua4.get_ne (by decide), hua3.get_ne (by decide),
              hua2.get_eq (by decide), hrga1 .x5, hx5C, word_shl3 (by omega), word_add_nat]
        obtain ⟨sa6, ra6, hpca6, hua6⟩ := exec_ld hpca5 (by decide) dec_1114 hdstA
          (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).1
        obtain ⟨sa7, ra7, hpca7, hua7⟩ := exec_mul (regions := regions) hpca6 (by decide) dec_1115
        obtain ⟨sa8, ra8, hpca8, hua8⟩ := exec_mulhu (regions := regions) hpca7 (by decide) dec_1116
        obtain ⟨sa9, ra9, hpca9, hua9⟩ := exec_add (regions := regions) hpca8 (by decide) dec_1117
        obtain ⟨sa10, ra10, hpca10, hua10⟩ := exec_sltu (regions := regions) hpca9 (by decide) dec_1118
        obtain ⟨sa11, ra11, hpca11, hua11⟩ := exec_add (regions := regions) hpca10 (by decide) dec_1119
        obtain ⟨sa12, ra12, hpca12, hua12⟩ := exec_sltu (regions := regions) hpca11 (by decide) dec_1120
        have hdstA12 : sa12.getReg .x14 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * i) := by
          rw [hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide),
              hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide),
              hua6.get_ne (by decide)]; exact hdstA
        obtain ⟨sa13, ra13, hpca13, hrga13, hsda13⟩ := exec_sd hpca12 (by decide) dec_1121 hdstA12
          (hv.limb_inMem hdst hi_L) (hv.limb_aligned _ _) (hv.perm dstSlot hdst i hi_L).2
        obtain ⟨sa14, ra14, hpca14, hua14⟩ := exec_add (regions := regions) hpca13 (by decide) dec_1122
        obtain ⟨sa15, ra15, hpca15, hua15⟩ := exec_add (regions := regions) hpca14 (by decide) dec_1123
        obtain ⟨sa16, ra16, hpca16, hua16⟩ := exec_addi (regions := regions) hpca15 (by decide) dec_1124
        obtain ⟨sa17, ra17, hpca17, hua17⟩ := exec_jal (regions := regions) (tgtIdx := 1109) hpca16 (by decide) dec_1125 (by decide)
        have rstep := ra1.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo ra6
          |>.thenDo ra7 |>.thenDo ra8 |>.thenDo ra9 |>.thenDo ra10 |>.thenDo ra11 |>.thenDo ra12
          |>.thenDo ra13 |>.thenDo ra14 |>.thenDo ra15 |>.thenDo ra16 |>.thenDo ra17
        have hreg17 : LeafRegsPreserved s sa17 :=
          ((((((((((((((((hregC.of_regEq hrga1).of_regUpdate hua2 rfl).of_regUpdate hua3 rfl).of_regUpdate hua4 rfl).of_regUpdate hua5 rfl).of_regUpdate hua6 rfl).of_regUpdate hua7 rfl).of_regUpdate hua8 rfl).of_regUpdate hua9 rfl).of_regUpdate hua10 rfl).of_regUpdate hua11 rfl).of_regUpdate hua12 rfl).of_regEq hrga13).of_regUpdate hua14 rfl).of_regUpdate hua15 rfl).of_regUpdate hua16 rfl).of_regUpdate hua17 rfl
        have hmem12_C : ∀ a, sa12.getMem a = sC.getMem a := fun a => by
          rw [hua12.2, hua11.2, hua10.2, hua9.2, hua8.2, hua7.2, hua6.2, hua5.2, hua4.2, hua3.2, hua2.2, hmea1]
        have hmem17 : MemOnlySlot s0 dstSlot s sa17 :=
          (((((hmemC.of_memEq hmem12_C).of_sd hi_L hsda13).of_memEq hua14.2).of_memEq hua15.2).of_memEq hua16.2).of_memEq hua17.2
        set x := s.getMem (word (slotAddr s0 aSlot + 8 * i))
        set old := s.getMem (word (slotAddr s0 dstSlot + 8 * i))
        set cw := sC.getReg .x6
        have hx_eq : sa6.getReg .x29 = x := by
          rw [hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_eq (by decide), hua3.2, hua2.2, hmea1]
          exact hmemC _ (fun j2 hj2 => slot_addr_ne hv.inMem haS hdst hi_L hj2 (Or.inl hne.symm))
        have hold_eq : sa6.getReg .x30 = old := by
          rw [hua6.get_eq (by decide), hua5.2, hua4.2, hua3.2, hua2.2, hmea1]; exact hdstUn i le_rfl hi_lt
        have hy_s6 : sa6.getReg .x12 = word cn := by
          rw [hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x12, ha2C]
        have hcw_s10 : sa10.getReg .x6 = cw := by
          rw [hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x6]
        have hlo_eq : sa7.getReg .x31 = x * word cn := by rw [hua7.get_eq (by decide), hx_eq, hy_s6]
        have hhi_eq : sa8.getReg .x15 = rv64_mulhu x (word cn) := by
          rw [hua8.get_eq (by decide), hua7.get_ne (by decide), hx_eq, hua7.get_ne (by decide), hy_s6]
        have ht2_eq : sa9.getReg .x16 = old + x * word cn := by
          rw [hua9.get_eq (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hold_eq, hua8.get_ne (by decide), hlo_eq]
        have hc1_eq : sa10.getReg .x17 = if BitVec.ult (old + x * word cn) old then 1 else 0 := by
          rw [hua10.get_eq (by decide), ht2_eq, hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hold_eq]
        have hres_eq : sa12.getReg .x30 = (old + x * word cn) + cw := by
          rw [hua12.get_ne (by decide), hua11.get_eq (by decide), hua10.get_ne (by decide), ht2_eq, hcw_s10]
        have hc2_eq : sa12.getReg .x31 = if BitVec.ult ((old + x * word cn) + cw) (old + x * word cn) then 1 else 0 := by
          rw [hua12.get_eq (by decide), hua11.get_eq (by decide), hua11.get_ne (by decide),
              hua10.get_ne (by decide), ht2_eq, hcw_s10]
        have hcout_eq : sa17.getReg .x6 =
            (rv64_mulhu x (word cn) + (if BitVec.ult (old + x * word cn) old then 1 else 0)) +
            (if BitVec.ult ((old + x * word cn) + cw) (old + x * word cn) then 1 else 0) := by
          rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_eq (by decide), hua14.get_eq (by decide),
              hrga13 .x15, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hhi_eq,
              hrga13 .x17, hua12.get_ne (by decide), hua11.get_ne (by decide), hc1_eq,
              hua14.get_ne (by decide), hrga13 .x31, hc2_eq]
        have hword_cn_toNat : (word cn).toNat = cn := by
          unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hstep := bv64_mac x (word cn) old cw
        rw [hword_cn_toNat] at hstep
        have hinv17 : readUN (i + 1) sa17.getMem (slotAddr s0 dstSlot) + (sa17.getReg .x6).toNat * 2 ^ (64 * (i + 1)) =
            readUN (i + 1) s.getMem (slotAddr s0 dstSlot) + cn * readUN (i + 1) s.getMem (slotAddr s0 aSlot) := by
          rw [readUN_succ, readUN_succ, readUN_succ]
          have hprev : readUN i sa17.getMem (slotAddr s0 dstSlot) = readUN i sC.getMem (slotAddr s0 dstSlot) := by
            apply readUN_congr; intro j hj
            rw [hua17.2, hua16.2, hua15.2, hua14.2, hsda13,
                if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hi_L (Or.inr (by omega))), hmem12_C]
          have hcur : sa17.getMem (word (slotAddr s0 dstSlot + 8 * i)) = (old + x * word cn) + cw := by
            rw [hua17.2, hua16.2, hua15.2, hua14.2, hsda13, if_pos rfl, hres_eq]
          rw [hprev, hcur, hcout_eq]
          have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
            rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
          rw [hpow]
          calc readUN i sC.getMem (slotAddr s0 dstSlot) + ((old + x * word cn) + cw).toNat * 2 ^ (64 * i) +
                ((rv64_mulhu x (word cn) + (if BitVec.ult (old + x * word cn) old then 1 else 0)) +
                  (if BitVec.ult ((old + x * word cn) + cw) (old + x * word cn) then 1 else 0)).toNat * (2 ^ 64 * 2 ^ (64 * i))
              = readUN i sC.getMem (slotAddr s0 dstSlot) +
                (((old + x * word cn) + cw).toNat +
                  ((rv64_mulhu x (word cn) + (if BitVec.ult (old + x * word cn) old then 1 else 0)) +
                    (if BitVec.ult ((old + x * word cn) + cw) (old + x * word cn) then 1 else 0)).toNat * 2 ^ 64) * 2 ^ (64 * i) := by ring
            _ = readUN i sC.getMem (slotAddr s0 dstSlot) + (old.toNat + x.toNat * cn + cw.toNat) * 2 ^ (64 * i) := by rw [hstep]
            _ = (readUN i sC.getMem (slotAddr s0 dstSlot) + cw.toNat * 2 ^ (64 * i)) + (old.toNat + x.toNat * cn) * 2 ^ (64 * i) := by ring
            _ = (readUN i s.getMem (slotAddr s0 dstSlot) + cn * readUN i s.getMem (slotAddr s0 aSlot)) + (old.toNat + x.toNat * cn) * 2 ^ (64 * i) := by rw [hinvC]
            _ = readUN i s.getMem (slotAddr s0 dstSlot) + old.toNat * 2 ^ (64 * i) +
                cn * (readUN i s.getMem (slotAddr s0 aSlot) + x.toNat * 2 ^ (64 * i)) := by ring
        have hdstUn17 : ∀ j, i + 1 ≤ j → j < n →
            sa17.getMem (word (slotAddr s0 dstSlot + 8 * j)) = s.getMem (word (slotAddr s0 dstSlot + 8 * j)) := by
          intro j hj1 hj2
          rw [hua17.2, hua16.2, hua15.2, hua14.2, hsda13,
              if_neg (slot_addr_ne hv.inMem hdst hdst (lt_of_lt_of_le hj2 hn) hi_L (Or.inr (by omega))), hmem12_C]
          exact hdstUn j (by omega) hj2
        obtain ⟨mid, rrest, hpcM, hraM, hregM, hmemM, hdoneM⟩ :=
          ih (i + 1) (by omega) hpca17
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x1, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x1, hraC])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x10, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x10, ha0C])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x11, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x11, ha1C])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x12, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x12, ha2C])
            (by rw [hua17.get_ne (by decide), hua16.get_ne (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x13, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x13, ha3C])
            (by rw [hua17.get_ne (by decide), hua16.get_eq (by decide), hua15.get_ne (by decide), hua14.get_ne (by decide), hrga13 .x5, hua12.get_ne (by decide), hua11.get_ne (by decide), hua10.get_ne (by decide), hua9.get_ne (by decide), hua8.get_ne (by decide), hua7.get_ne (by decide), hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hrga1 .x5, hx5C, word_add_one])
            hreg17 hmem17 hdstUn17 hinv17
        exact ⟨mid, (rstep.thenDo rrest).mono (by omega) (by omega), hpcM, hraM, hregM, hmemM, hdoneM⟩
    obtain ⟨mid, rlp, hpcM, hraM, hregM, hmemM, k, hkEq⟩ :=
      hloopP n 0 (by omega) hpc3 hra3 ha0_3 ha1_3 hpos_c_w ha3_3 hx5_3 hreg3
        (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem3)
        (fun j _ _ => hmem3 _)
        (by rw [readUN_zero, readUN_zero, readUN_zero, hx6_3]; simp)
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcM (by decide) hret dec_1144 hraM
    refine ⟨fin, (r0.thenDo r1 |>.thenDo r2 |>.thenDo rlp |>.thenDo rret).mono (by omega) (by omega),
      hpcF, hregM.of_regEq hrgF, hmemM.of_memEq hmeF, ?_⟩
    rw [readUN_congr (fun _ _ => hmeF _)]
    have hkI : (readUN n mid.getMem (slotAddr s0 dstSlot) : Int) + (k : Int) * (2 : Int) ^ (64 * n) =
        (readUN n s.getMem (slotAddr s0 dstSlot) : Int) + (cn : Int) * (readUN n s.getMem (slotAddr s0 aSlot) : Int) := by
      exact_mod_cast hkEq
    have hdiff : (readUN n mid.getMem (slotAddr s0 dstSlot) : Int) -
        ((readUN n s.getMem (slotAddr s0 dstSlot) : Int) + c * (readUN n s.getMem (slotAddr s0 aSlot) : Int)) =
        (-(k : Int)) * (2 : Int) ^ (64 * n) := by
      rw [hcn_eq] at hkI; linarith
    rw [hdiff, Int.mul_emod_left]


end HermiteSVP.LLL12
