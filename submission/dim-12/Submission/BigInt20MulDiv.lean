import Submission.BigInt20Basic

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- Helpers for mul20 and udiv20
-- ============================================================================

theorem MemOnlySlots_def_placeholder : True := trivial

/-- Memory frame: `s2` agrees with `s1` everywhere outside the listed scratch slots. -/
def MemOnlySlots (s0 : Nat) (slots : List Nat) (s1 s2 : State) : Prop :=
  ∀ a : Word, (∀ slot ∈ slots, ∀ j < LIMBS, a ≠ word (slotAddr s0 slot + 8 * j)) →
    s2.getMem a = s1.getMem a

theorem MemOnlySlots.refl (s0 : Nat) (slots : List Nat) (s : State) :
    MemOnlySlots s0 slots s s := fun _ _ => rfl

theorem MemOnlySlots.trans {s0 : Nat} {slots : List Nat} {s1 s2 s3 : State}
    (h1 : MemOnlySlots s0 slots s1 s2) (h2 : MemOnlySlots s0 slots s2 s3) :
    MemOnlySlots s0 slots s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem MemOnlySlots.of_memEq {s0 : Nat} {slots : List Nat} {s_orig s1 s2 : State}
    (h : MemOnlySlots s0 slots s_orig s1) (heq : ∀ a, s2.getMem a = s1.getMem a) :
    MemOnlySlots s0 slots s_orig s2 :=
  fun a ha => (heq a).trans (h a ha)

theorem MemOnlySlots.of_sd {s0 slot j : Nat} {slots : List Nat} {s_orig s1 s2 : State} {v : Word}
    (h : MemOnlySlots s0 slots s_orig s1) (hmem : slot ∈ slots) (hj : j < LIMBS)
    (hsd : ∀ a, s2.getMem a = if a = word (slotAddr s0 slot + 8 * j) then v else s1.getMem a) :
    MemOnlySlots s0 slots s_orig s2 :=
  fun a ha => by
    rw [hsd a, ite_eq_right (fun heq => absurd heq (ha slot hmem j hj))]
    exact h a ha

theorem MemOnlySlots.of_slot {s0 slot : Nat} {slots : List Nat} {s1 s2 : State}
    (hmem : slot ∈ slots) (h : MemOnlySlot s0 slot s1 s2) :
    MemOnlySlots s0 slots s1 s2 :=
  fun a ha => h a (ha slot hmem)

theorem MemOnlySlots.subset {s0 : Nat} {l1 l2 : List Nat} {s1 s2 : State}
    (hsub : ∀ x ∈ l1, x ∈ l2) (h : MemOnlySlots s0 l1 s1 s2) :
    MemOnlySlots s0 l2 s1 s2 :=
  fun a ha => h a (fun slot hs => ha slot (hsub slot hs))

theorem MemOnlySlots.readU20_other {s0 otherSlot : Nat} {slots : List Nat} {s1 s2 : State}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hoth : otherSlot < NUM_SLOTS) (hslots : ∀ x ∈ slots, x < NUM_SLOTS)
    (hnot : otherSlot ∉ slots) (hmem : MemOnlySlots s0 slots s1 s2) :
    readU20 s2.getMem (slotAddr s0 otherSlot) = readU20 s1.getMem (slotAddr s0 otherSlot) := by
  apply readU20_congr
  intro j hj
  exact hmem _ (fun sl hsl j2 hj2 =>
    slot_addr_ne hin hoth (hslots sl hsl) hj hj2 (Or.inl (fun heq => hnot (heq ▸ hsl))))

theorem MemOnlySlots.readS20_other {s0 otherSlot : Nat} {slots : List Nat} {s1 s2 : State}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hoth : otherSlot < NUM_SLOTS) (hslots : ∀ x ∈ slots, x < NUM_SLOTS)
    (hnot : otherSlot ∉ slots) (hmem : MemOnlySlots s0 slots s1 s2) :
    readS20 s2.getMem (slotAddr s0 otherSlot) = readS20 s1.getMem (slotAddr s0 otherSlot) := by
  rw [readS20_eq_readU20, readS20_eq_readU20, hmem.readU20_other hin hoth hslots hnot]

private theorem pow64_add (a b : Nat) : 2 ^ (64 * (a + b)) = 2 ^ (64 * a) * 2 ^ (64 * b) := by
  rw [Nat.mul_add, pow_add]

private theorem word_toNat_eq' (w : Word) : word w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt w)]

private theorem slt_word_nat_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (word a) (word b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt]
  have h1 : (word a).toInt = (a : Int) := by
    unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * a < 2 ^ 64 by omega, ↓reduceIte]
  have h2 : (word b).toInt = (b : Int) := by
    unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * b < 2 ^ 64 by omega, ↓reduceIte]
  rw [h1, h2]; exact Int.ofNat_lt

private theorem slt_word_nat_false {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hge : b ≤ a) :
    BitVec.slt (word a) (word b) = false := by
  rw [Bool.eq_false_iff, ne_eq, slt_word_nat_iff ha hb]; omega

/-- 64-bit multiply-accumulate step matching `mul20` lines 629..640 without carry overflow. -/
theorem bv64_mac (x y old c : Word) :
    let lo := x * y
    let hi := rv64_mulhu x y
    let t2 := old + lo
    let c1 : Word := if BitVec.ult t2 old then 1 else 0
    let res := t2 + c
    let c2 : Word := if BitVec.ult res t2 then 1 else 0
    let cout := (hi + c1) + c2
    res.toNat + cout.toNat * 2 ^ 64 = old.toNat + x.toNat * y.toNat + c.toNat := by
  dsimp only
  have hx := BitVec.isLt x
  have hy := BitVec.isLt y
  have hold := BitVec.isLt old
  have hc := BitVec.isLt c
  have hmul := bv64_mul_wide x y
  set lo := x * y
  set hi := rv64_mulhu x y
  have hlo := BitVec.isLt lo
  have hhi := BitVec.isLt hi
  have ht2 : (old + lo).toNat = (old.toNat + lo.toNat) % 2 ^ 64 := BitVec.toNat_add old lo
  have hres : ((old + lo) + c).toNat = ((old + lo).toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add (old + lo) c
  set c1 : Word := if BitVec.ult (old + lo) old then 1 else 0
  set c2 : Word := if BitVec.ult ((old + lo) + c) (old + lo) then 1 else 0
  have hc1 : (old + lo).toNat + c1.toNat * 2 ^ 64 = old.toNat + lo.toNat ∧ c1.toNat ≤ 1 := by
    dsimp only [c1]
    by_cases h : BitVec.ult (old + lo) old = true
    · simp only [h, ↓reduceIte]
      have hlt : (old + lo).toNat < old.toNat := by simpa [BitVec.ult] using h
      have h1 : (1 : Word).toNat = 1 := rfl
      rw [h1]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hge : old.toNat ≤ (old + lo).toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : (old + lo).toNat < old.toNat))
      have h0 : (0 : Word).toNat = 0 := rfl
      rw [h0]; omega
  have hc2 : ((old + lo) + c).toNat + c2.toNat * 2 ^ 64 = (old + lo).toNat + c.toNat ∧ c2.toNat ≤ 1 := by
    dsimp only [c2]
    by_cases h : BitVec.ult ((old + lo) + c) (old + lo) = true
    · simp only [h, ↓reduceIte]
      have hlt : ((old + lo) + c).toNat < (old + lo).toNat := by simpa [BitVec.ult] using h
      have h1 : (1 : Word).toNat = 1 := rfl
      rw [h1]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hge : (old + lo).toNat ≤ ((old + lo) + c).toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : ((old + lo) + c).toNat < (old + lo).toNat))
      have h0 : (0 : Word).toNat = 0 := rfl
      rw [h0]; omega
  have hsum : ((old + lo) + c).toNat + (hi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 =
      old.toNat + x.toNat * y.toNat + c.toNat := by
    nlinarith [hc1.1, hc2.1, hmul]
  have hbound : old.toNat + x.toNat * y.toNat + c.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hcout_lt : hi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by nlinarith
  have hcout_eq : ((hi + c1) + c2).toNat = hi.toNat + c1.toNat + c2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcout_eq]; exact hsum

theorem readS20_mul_of_modEq {m1 m2 : Word → Word} {dst a b : Nat}
    (hmod : ((readU20 m2 dst : Int) - (readU20 m1 a : Int) * (readU20 m1 b : Int)) % (MOD20 : Int) = 0)
    (hlo : -(HALF20 : Int) ≤ readS20 m1 a * readS20 m1 b)
    (hhi : readS20 m1 a * readS20 m1 b < (HALF20 : Int)) :
    readS20 m2 dst = readS20 m1 a * readS20 m1 b := by
  apply readS20_of_modEq hlo hhi
  have ha := readS20_modEq m1 a
  have hb := readS20_modEq m1 b
  have hprod : ((readU20 m1 a : Int) * (readU20 m1 b : Int) - readS20 m1 a * readS20 m1 b) % (MOD20 : Int) = 0 := by
    have hrew : (readU20 m1 a : Int) * (readU20 m1 b : Int) - readS20 m1 a * readS20 m1 b =
        ((readU20 m1 a : Int) - readS20 m1 a) * (readU20 m1 b : Int) +
        readS20 m1 a * ((readU20 m1 b : Int) - readS20 m1 b) := by ring
    rw [hrew, Int.add_emod, Int.mul_emod, ha, zero_mul, Int.zero_emod,
        Int.mul_emod, hb, mul_zero, Int.zero_emod, add_zero, Int.zero_emod]
  have hrew2 : (readU20 m2 dst : Int) - readS20 m1 a * readS20 m1 b =
      ((readU20 m2 dst : Int) - (readU20 m1 a : Int) * (readU20 m1 b : Int)) +
      ((readU20 m1 a : Int) * (readU20 m1 b : Int) - readS20 m1 a * readS20 m1 b) := by ring
  rw [hrew2, Int.add_emod, hmod, hprod, add_zero, Int.zero_emod]

-- ============================================================================
-- 8. mul20 (idx 614..645) — requires dstSlot ≠ aSlot and dstSlot ≠ bSlot
-- ============================================================================

private theorem mul20_zero_loop {regions : MemoryRegions} {s0 dstSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ s : State,
      s.pc = pcAt 615 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = s_orig.getReg .x11 →
      s.getReg .x12 = s_orig.getReg .x12 →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      (∀ j < LIMBS - k, s.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (4 * k) (4 * k) ∧
        fin.pc = pcAt 619 ∧ fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x10 = word (slotAddr s0 dstSlot) ∧
        fin.getReg .x11 = s_orig.getReg .x11 ∧ fin.getReg .x12 = s_orig.getReg .x12 ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 dstSlot) = 0 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s hpc hra hgp ha0 ha1 ha2 hx5 hregs hmem hdone
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_615
    have hr7 : s1.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha0, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hrg2, hsd2⟩ := exec_sd hpc1 (by decide) dec_616 hr7
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_617
    obtain ⟨s4, r4, hpc4, hrg4, hme4⟩ := exec_bne (regions := regions) (tgtIdx := 615) hpc3 (by decide) dec_618 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4
    have hx5_3 : s3.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu3.get_eq (by decide), hrg2, hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp3 : s3.getReg .x3 = word SLOT_BYTES := by
      rw [hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hgp]
    have hregs4 := (((hregs.of_regUpdate hu1 rfl).of_regEq hrg2).of_regUpdate hu3 rfl).of_regEq hrg4
    have hra4 : s4.getReg .x1 = pcAt retIdx := by
      rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hra]
    have ha04 : s4.getReg .x10 = word (slotAddr s0 dstSlot) := by
      rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha0]
    have ha14 : s4.getReg .x11 = s_orig.getReg .x11 := by
      rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha1]
    have ha24 : s4.getReg .x12 = s_orig.getReg .x12 := by
      rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha2]
    have hmem4 := (((hmem.of_memEq hu1.2).of_sd hidx hsd2).of_memEq hu3.2).of_memEq hme4
    have hdone4 : ∀ j < idx + 1, s4.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0 := by
      intro j hj
      rw [hme4, hu3.2, hsd2]
      by_cases heq : j = idx
      · subst j; simp only [↓reduceIte]; rfl
      · rw [ite_eq_right (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr heq)), hu1.2]
        exact hdone j (by omega)
    cases m with
    | zero =>
      have heq : s3.getReg .x5 = s3.getReg .x3 := by
        rw [hx5_3, hgp3]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc4
      have hu : readU20 s4.getMem (slotAddr s0 dstSlot) = 0 := by
        unfold readU20 readUN
        apply Finset.sum_eq_zero; intro j hj
        rw [hdone4 j (by have := Finset.mem_range.mp hj; omega)]; simp
      exact ⟨s4, rstep.mono (by omega) (by omega), hpc4, hra4, ha04, ha14, ha24, hregs4, hmem4, hu⟩
    | succ m' =>
      have hne : s3.getReg .x5 ≠ s3.getReg .x3 := by
        rw [hx5_3, hgp3]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc4
      obtain ⟨fin, rrest, hpcF, hraF, ha0F, ha1F, ha2F, hregsF, hmemF, huF⟩ :=
        ih (by omega) (by omega) s4 hpc4 hra4 (by rw [hrg4, hgp3]) ha04 ha14 ha24
          (by rw [hrg4, hx5_3]; exact congrArg word (by omega))
          hregs4 hmem4 (fun j hj => hdone4 j (by omega))
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, ha0F, ha1F, ha2F, hregsF, hmemF, huF⟩

private theorem mul20_inner_loop {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hneA : dstSlot ≠ aSlot) (hneB : dstSlot ≠ bSlot)
    (s_orig s_pre : State) (i : Nat) (hi : i < LIMBS)
    (hmemPre : MemOnlySlot s0 dstSlot s_orig s_pre) :
    ∀ remJ, remJ ≤ LIMBS - i → ∀ (s : State) (carry : Word),
      s.pc = pcAt 626 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = word (slotAddr s0 aSlot) →
      s.getReg .x12 = word (slotAddr s0 bSlot) →
      s.getReg .x5 = word (8 * i) →
      s.getReg .x28 = s_orig.getMem (word (slotAddr s0 aSlot + 8 * i)) →
      s.getReg .x29 = carry →
      s.getReg .x30 = word (8 * (LIMBS - i - remJ)) →
      s.getReg .x31 = word (8 * (LIMBS - i)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      readUN (i + (LIMBS - i - remJ)) s.getMem (slotAddr s0 dstSlot) +
          carry.toNat * 2 ^ (64 * (i + (LIMBS - i - remJ))) =
        readUN (i + (LIMBS - i - remJ)) s_pre.getMem (slotAddr s0 dstSlot) +
          (s_orig.getMem (word (slotAddr s0 aSlot + 8 * i))).toNat * 2 ^ (64 * i) *
            readUN (LIMBS - i - remJ) s_orig.getMem (slotAddr s0 bSlot) →
      (∀ t, i + (LIMBS - i - remJ) ≤ t → t < LIMBS →
        s.getMem (word (slotAddr s0 dstSlot + 8 * t)) = s_pre.getMem (word (slotAddr s0 dstSlot + 8 * t))) →
      ∃ (fin : State) (cEnd : Word), BoundedRuns regions RiscvArtifact.image s fin (17 * remJ + 1) (19 * remJ + 1) ∧
        fin.pc = pcAt 643 ∧ fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x5 = word (8 * i) ∧
        fin.getReg .x10 = word (slotAddr s0 dstSlot) ∧
        fin.getReg .x11 = word (slotAddr s0 aSlot) ∧
        fin.getReg .x12 = word (slotAddr s0 bSlot) ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 dstSlot) + cEnd.toNat * MOD20 =
          readU20 s_pre.getMem (slotAddr s0 dstSlot) +
            (s_orig.getMem (word (slotAddr s0 aSlot + 8 * i))).toNat * 2 ^ (64 * i) *
              readUN (LIMBS - i) s_orig.getMem (slotAddr s0 bSlot) := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro remJ
  induction remJ with
  | zero =>
    intro hrem s carry hpc hra hgp ha0 ha1 ha2 hx5 h28 h29 h30 h31 hregs hmem hsum htail
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 643) hpc (by decide) dec_626 (by decide)
    have hnotlt : BitVec.slt (s.getReg .x30) (s.getReg .x31) = false := by
      rw [h30, h31]; exact slt_word_nat_false (by omega) (by omega) (by omega)
    simp only [hnotlt, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hidx : i + (LIMBS - i - 0) = LIMBS := by omega
    have hsub : LIMBS - i - 0 = LIMBS - i := by omega
    have hpowM : 2 ^ (64 * LIMBS) = MOD20 := rfl
    rw [hidx, hsub, hpowM] at hsum
    have hsum1 : readU20 s1.getMem (slotAddr s0 dstSlot) + carry.toNat * MOD20 =
        readU20 s_pre.getMem (slotAddr s0 dstSlot) +
          (s_orig.getMem (word (slotAddr s0 aSlot + 8 * i))).toNat * 2 ^ (64 * i) *
            readUN (LIMBS - i) s_orig.getMem (slotAddr s0 bSlot) := by
      unfold readU20
      rw [readUN_congr (fun j _ => hme1 _)]; exact hsum
    exact ⟨s1, carry, r1.mono (by omega) (by omega), hpc1,
      by rw [hrg1, hra], by rw [hrg1, hx5], by rw [hrg1, ha0], by rw [hrg1, ha1], by rw [hrg1, ha2],
      hregs.of_regEq hrg1, hmem.of_memEq hme1, hsum1⟩
  | succ rem' ih =>
    intro hrem s carry hpc hra hgp ha0 ha1 ha2 hx5 h28 h29 h30 h31 hregs hmem hsum htail
    set j := LIMBS - i - (rem' + 1)
    have hj : j < LIMBS := by omega
    have hij : i + j < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 643) hpc (by decide) dec_626 (by decide)
    have hlt : BitVec.slt (s.getReg .x30) (s.getReg .x31) = true := by
      rw [h30, h31]; exact (slt_word_nat_iff (by omega) (by omega)).mpr (by omega)
    simp only [hlt, ↓reduceIte] at hpc1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_add (regions := regions) hpc1 (by decide) dec_627
    have haddrB : s2.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * j) := by
      rw [add_sext_zero, hu2.get_eq (by decide), hrg1, ha2, hrg1, h30, word_add_nat]
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_ld hpc2 (by decide) dec_628 haddrB
      (hv.limb_inMem hb hj) (hv.limb_aligned _ _) (hv.perm bSlot hb j hj).1
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mul (regions := regions) hpc3 (by decide) dec_629
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_mulhu (regions := regions) hpc4 (by decide) dec_630
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_add (regions := regions) hpc5 (by decide) dec_631
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_add (regions := regions) hpc6 (by decide) dec_632
    have haddrD : s7.getReg .x16 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * (i + j)) := by
      rw [add_sext_zero, hu7.get_eq (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0,
          hu6.get_eq (by decide),
          hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hrg1, hx5,
          hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hrg1, h30, word_add_nat, word_add_nat]
      exact congrArg word (by omega)
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_ld hpc7 (by decide) dec_633 haddrD
      (hv.limb_inMem hdst hij) (hv.limb_aligned _ _) (hv.perm dstSlot hdst (i + j) hij).1
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_add (regions := regions) hpc8 (by decide) dec_634
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_sltu (regions := regions) hpc9 (by decide) dec_635
    obtain ⟨s11, r11, hpc11, hu11⟩ := exec_add (regions := regions) hpc10 (by decide) dec_636
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_sltu (regions := regions) hpc11 (by decide) dec_637
    have haddrD12 : s12.getReg .x16 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * (i + j)) := by
      rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), haddrD]
    obtain ⟨s13, r13, hpc13, hrg13, hsd13⟩ := exec_sd hpc12 (by decide) dec_638 haddrD12
      (hv.limb_inMem hdst hij) (hv.limb_aligned _ _) (hv.perm dstSlot hdst (i + j) hij).2
    obtain ⟨s14, r14, hpc14, hu14⟩ := exec_add (regions := regions) hpc13 (by decide) dec_639
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_add (regions := regions) hpc14 (by decide) dec_640
    obtain ⟨s16, r16, hpc16, hu16⟩ := exec_addi (regions := regions) hpc15 (by decide) dec_641
    obtain ⟨s17, r17, hpc17, hu17⟩ := exec_jal (regions := regions) (tgtIdx := 626) hpc16 (by decide) dec_642 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13
      |>.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17
    set x := s_orig.getMem (word (slotAddr s0 aSlot + 8 * i))
    set y := s_orig.getMem (word (slotAddr s0 bSlot + 8 * j))
    set old := s_pre.getMem (word (slotAddr s0 dstSlot + 8 * (i + j)))
    have hmem_pre12 : ∀ a, s12.getMem a = s.getMem a := fun a => by
      rw [hu12.2, hu11.2, hu10.2, hu9.2, hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have h13_3 : s3.getReg .x13 = y := by
      rw [hu3.get_eq (by decide), hu2.2, hme1]
      exact hmem _ (fun j2 hj2 => slot_addr_ne hv.inMem hb hdst hj hj2 (Or.inl hneB.symm))
    have h28_3 : s3.getReg .x28 = x := by
      rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, h28]
    have h14_4 : s4.getReg .x14 = x * y := by rw [hu4.get_eq (by decide), h28_3, h13_3]
    have h15_5 : s5.getReg .x15 = rv64_mulhu x y := by
      rw [hu5.get_eq (by decide), hu4.get_ne (by decide), h28_3, hu4.get_ne (by decide), h13_3]
    have h17_8 : s8.getReg .x17 = old := by
      rw [hu8.get_eq (by decide), hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
      exact htail (i + j) le_rfl hij
    have h14_8 : s8.getReg .x14 = x * y := by
      rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), h14_4]
    have h7_9 : s9.getReg .x7 = old + x * y := by rw [hu9.get_eq (by decide), h17_8, h14_8]
    have h13_10 : s10.getReg .x13 = if BitVec.ult (old + x * y) old then 1 else 0 := by
      rw [hu10.get_eq (by decide), h7_9, hu9.get_ne (by decide), h17_8]
    have h29_10 : s10.getReg .x29 = carry := by
      rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide),
          hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, h29]
    have h17_11 : s11.getReg .x17 = (old + x * y) + carry := by
      rw [hu11.get_eq (by decide), hu10.get_ne (by decide), h7_9, h29_10]
    have h14_12 : s12.getReg .x14 = if BitVec.ult ((old + x * y) + carry) (old + x * y) then 1 else 0 := by
      rw [hu12.get_eq (by decide), h17_11, hu11.get_ne (by decide), hu10.get_ne (by decide), h7_9]
    have h17_12 : s12.getReg .x17 = (old + x * y) + carry := by
      rw [hu12.get_ne (by decide), h17_11]
    set resW := (old + x * y) + carry
    set c1W : Word := if BitVec.ult (old + x * y) old then 1 else 0
    set c2W : Word := if BitVec.ult resW (old + x * y) then 1 else 0
    set coutW := (rv64_mulhu x y + c1W) + c2W
    have h29_15 : s15.getReg .x29 = coutW := by
      rw [hu15.get_eq (by decide), hu14.get_eq (by decide), hrg13,
          hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), h15_5,
          hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), h13_10,
          hu14.get_ne (by decide), hrg13, h14_12]
    have hmac := bv64_mac x y old carry
    have hregs17 : LeafRegsPreserved s_orig s17 :=
      ((((((((((((((((hregs.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).of_regUpdate hu11 rfl).of_regUpdate hu12 rfl).of_regEq hrg13).of_regUpdate hu14 rfl).of_regUpdate hu15 rfl).of_regUpdate hu16 rfl).of_regUpdate hu17 rfl
    have hmem17 : MemOnlySlot s0 dstSlot s_orig s17 :=
      ((((((((((((((((hmem.of_memEq hme1).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_memEq hu6.2).of_memEq hu7.2).of_memEq hu8.2).of_memEq hu9.2).of_memEq hu10.2).of_memEq hu11.2).of_memEq hu12.2).of_sd hij hsd13).of_memEq hu14.2).of_memEq hu15.2).of_memEq hu16.2).of_memEq hu17.2
    have hmem_post : ∀ a, s17.getMem a = s13.getMem a := fun a => by
      rw [hu17.2, hu16.2, hu15.2, hu14.2]
    have hsum17 : readUN (i + (j + 1)) s17.getMem (slotAddr s0 dstSlot) +
          coutW.toNat * 2 ^ (64 * (i + (j + 1))) =
        readUN (i + (j + 1)) s_pre.getMem (slotAddr s0 dstSlot) +
          x.toNat * 2 ^ (64 * i) * readUN (j + 1) s_orig.getMem (slotAddr s0 bSlot) := by
      have hij1 : i + (j + 1) = (i + j) + 1 := by omega
      rw [hij1, readUN_succ, readUN_succ, readUN_succ]
      have hprev : readUN (i + j) s17.getMem (slotAddr s0 dstSlot) = readUN (i + j) s.getMem (slotAddr s0 dstSlot) := by
        apply readUN_congr; intro t ht
        rw [hmem_post, hsd13, ite_eq_right (slot_addr_ne hv.inMem hdst hdst (by omega) hij (Or.inr (by omega))), hmem_pre12]
      have hcur : s17.getMem (word (slotAddr s0 dstSlot + 8 * (i + j))) = resW := by
        rw [hmem_post, hsd13]; simp only [↓reduceIte, h17_12]
      rw [hprev, hcur, show 2 ^ (64 * (i + j + 1)) = 2 ^ 64 * 2 ^ (64 * (i + j)) by
            rw [show 64 * (i + j + 1) = 64 + 64 * (i + j) by omega, pow_add],
          pow64_add]
      have hmul : (resW.toNat + coutW.toNat * 2 ^ 64) * 2 ^ (64 * (i + j)) =
          (old.toNat + x.toNat * y.toNat + carry.toNat) * 2 ^ (64 * (i + j)) := by rw [hmac]
      rw [pow64_add] at hmul
      change readUN (i + j) s.getMem (slotAddr s0 dstSlot) + carry.toNat * 2 ^ (64 * (i + j)) =
          readUN (i + j) s_pre.getMem (slotAddr s0 dstSlot) +
            x.toNat * 2 ^ (64 * i) * readUN j s_orig.getMem (slotAddr s0 bSlot) at hsum
      rw [pow64_add] at hsum
      nlinarith [hsum, hmul]
    have hj_next : LIMBS - i - rem' = j + 1 := by omega
    have htail17 : ∀ t, i + (LIMBS - i - rem') ≤ t → t < LIMBS →
        s17.getMem (word (slotAddr s0 dstSlot + 8 * t)) = s_pre.getMem (word (slotAddr s0 dstSlot + 8 * t)) := by
      intro t ht1 ht2
      rw [hmem_post, hsd13, ite_eq_right (slot_addr_ne hv.inMem hdst hdst ht2 hij (Or.inr (by omega))), hmem_pre12]
      exact htail t (by omega) ht2
    rw [← hj_next] at hsum17
    obtain ⟨fin, cEnd, rrest, hpcF, hraF, hx5F, ha0F, ha1F, ha2F, hregsF, hmemF, hsumF⟩ :=
      ih (by omega) s17 coutW hpc17
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hra])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hgp])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha1])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha2])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hx5])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, h28])
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), h29_15])
        (by rw [hu17.get_ne (by decide), hu16.get_eq (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, h30, add_sext_8]
            exact congrArg word (by omega))
        (by rw [hu17.get_ne (by decide), hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
                hrg13, hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, h31])
        hregs17 hmem17 hsum17 htail17
    exact ⟨fin, cEnd, (rstep.thenDo rrest).mono (by omega) (by omega),
      hpcF, hraF, hx5F, ha0F, ha1F, ha2F, hregsF, hmemF, hsumF⟩

private theorem readU20_split (m : Word → Word) (addr : Nat) (k : Nat) (hk : k ≤ LIMBS) :
    ∃ hi, readU20 m addr = readUN k m addr + hi * 2 ^ (64 * k) := by
  have h : ∀ d, k + d ≤ LIMBS → ∃ hi, readUN (k + d) m addr = readUN k m addr + hi * 2 ^ (64 * k) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨0, by simp⟩
    | succ d' ih =>
      intro hd
      obtain ⟨hi, hhi⟩ := ih (by omega)
      rw [show k + (d' + 1) = (k + d') + 1 by omega, readUN_succ, hhi]
      refine ⟨hi + (m (word (addr + 8 * (k + d')))).toNat * 2 ^ (64 * d'), ?_⟩
      rw [pow64_add]; ring
  obtain ⟨hi, hhi⟩ := h (LIMBS - k) (by omega)
  rw [show k + (LIMBS - k) = LIMBS by omega] at hhi
  exact ⟨hi, hhi⟩

private theorem mul20_outer_loop {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hneA : dstSlot ≠ aSlot) (hneB : dstSlot ≠ bSlot) (s_orig : State) :
    ∀ remI, remI ≤ LIMBS → ∀ s : State,
      s.pc = pcAt 620 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = word (slotAddr s0 aSlot) →
      s.getReg .x12 = word (slotAddr s0 bSlot) →
      s.getReg .x5 = word (8 * (LIMBS - remI)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      ((readU20 s.getMem (slotAddr s0 dstSlot) : Int) -
        (readUN (LIMBS - remI) s_orig.getMem (slotAddr s0 aSlot) : Int) *
        (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int)) % (MOD20 : Int) = 0 →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (350 * remI + 1) (390 * remI + 1) ∧
        fin.pc = pcAt 645 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        ((readU20 fin.getMem (slotAddr s0 dstSlot) : Int) -
          (readU20 s_orig.getMem (slotAddr s0 aSlot) : Int) *
          (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int)) % (MOD20 : Int) = 0 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro remI
  induction remI with
  | zero =>
    intro _ s hpc hra hgp ha0 ha1 ha2 hx5 hregs hmem hmod
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 645) hpc (by decide) dec_620 (by decide)
    have hnotlt : BitVec.slt (s.getReg .x5) (s.getReg .x3) = false := by
      rw [hx5, hgp]; exact slt_word_nat_false (by omega) (by decide) (by omega)
    simp only [hnotlt, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hmod1 : ((readU20 s1.getMem (slotAddr s0 dstSlot) : Int) -
        (readU20 s_orig.getMem (slotAddr s0 aSlot) : Int) *
        (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int)) % (MOD20 : Int) = 0 := by
      rw [readU20_congr (fun j _ => hme1 _)]; exact hmod
    exact ⟨s1, r1.mono (by omega) (by omega), hpc1, by rw [hrg1, hra], hregs.of_regEq hrg1, hmem.of_memEq hme1, hmod1⟩
  | succ rem' ih =>
    intro hrem s hpc hra hgp ha0 ha1 ha2 hx5 hregs hmem hmod
    set i := LIMBS - (rem' + 1)
    have hi : i < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 645) hpc (by decide) dec_620 (by decide)
    have hlt : BitVec.slt (s.getReg .x5) (s.getReg .x3) = true := by
      rw [hx5, hgp]; exact (slt_word_nat_iff (by omega) (by decide)).mpr (by omega)
    simp only [hlt, ↓reduceIte] at hpc1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_add (regions := regions) hpc1 (by decide) dec_621
    have haddrA : s2.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
      rw [add_sext_zero, hu2.get_eq (by decide), hrg1, ha1, hrg1, hx5, word_add_nat]
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_ld hpc2 (by decide) dec_622 haddrA
      (hv.limb_inMem ha hi) (hv.limb_aligned _ _) (hv.perm aSlot ha i hi).1
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_623
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_624
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_sub (regions := regions) hpc5 (by decide) dec_625
    have hmem6_eq : ∀ a, s6.getMem a = s.getMem a := fun a => by
      rw [hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have h28_6 : s6.getReg .x28 = s_orig.getMem (word (slotAddr s0 aSlot + 8 * i)) := by
      rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_eq (by decide), hu2.2, hme1]
      exact hmem _ (fun j2 hj2 => slot_addr_ne hv.inMem ha hdst hi hj2 (Or.inl hneA.symm))
    have h31_6 : s6.getReg .x31 = word (8 * (LIMBS - i)) := by
      rw [hu6.get_eq (by decide),
          hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hrg1, hgp,
          hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hrg1, hx5]
      apply BitVec.eq_of_toNat_eq
      unfold word; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show SLOT_BYTES % 2 ^ 64 = SLOT_BYTES by omega,
        show (8 * i) % 2 ^ 64 = 8 * i by omega,
        show (8 * (LIMBS - i)) % 2 ^ 64 = 8 * (LIMBS - i) by omega]
      have hsub : 2 ^ 64 - 8 * i + SLOT_BYTES = 2 ^ 64 + 8 * (LIMBS - i) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hregs6 : LeafRegsPreserved s_orig s6 :=
      (((((hregs.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl
    have hmem6 : MemOnlySlot s0 dstSlot s_orig s6 :=
      (((((hmem.of_memEq hme1).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_memEq hu6.2
    obtain ⟨mid, cEnd, rinn, hpcM, hraM, hx5M, ha0M, ha1M, ha2M, hregsM, hmemM, hsumM⟩ :=
      mul20_inner_loop hv hdst ha hb hneA hneB s_orig s i hi hmem (LIMBS - i) le_rfl s6 0 hpc6
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hra])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hgp])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha1])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha2])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hx5])
        h28_6
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_eq (by decide)]; rfl)
        (by rw [hu6.get_ne (by decide), hu5.get_eq (by decide), Nat.sub_self, Nat.mul_zero]; rfl)
        h31_6 hregs6 hmem6
        (by rw [Nat.sub_self, Nat.add_zero, readUN_zero, Nat.mul_zero,
                show (0 : Word).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
                readUN_congr (fun j _ => hmem6_eq _)])
        (fun t _ _ => hmem6_eq _)
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpcM (by decide) dec_643
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 620) hpc7 (by decide) dec_644 (by decide)
    have hmod8 : ((readU20 s8.getMem (slotAddr s0 dstSlot) : Int) -
        (readUN (LIMBS - rem') s_orig.getMem (slotAddr s0 aSlot) : Int) *
        (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int)) % (MOD20 : Int) = 0 := by
      have hi1 : LIMBS - rem' = i + 1 := by omega
      rw [hi1, readUN_succ, readU20_congr (fun j _ => by rw [hu8.2, hu7.2])]
      obtain ⟨hiB, hhiB⟩ := readU20_split s_orig.getMem (slotAddr s0 bSlot) (LIMBS - i) (by omega)
      have hpowM : 2 ^ (64 * i) * 2 ^ (64 * (LIMBS - i)) = MOD20 := by
        rw [← pow_add, ← Nat.mul_add, show i + (LIMBS - i) = LIMBS by omega]; rfl
      have hsumZ : (readU20 mid.getMem (slotAddr s0 dstSlot) : Int) + (cEnd.toNat : Int) * (MOD20 : Int) =
          (readU20 s.getMem (slotAddr s0 dstSlot) : Int) +
          ((s_orig.getMem (word (slotAddr s0 aSlot + 8 * i))).toNat : Int) * ((2 : Int) ^ (64 * i)) *
            (readUN (LIMBS - i) s_orig.getMem (slotAddr s0 bSlot) : Int) := by exact_mod_cast hsumM
      have hhiBZ : (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int) =
          (readUN (LIMBS - i) s_orig.getMem (slotAddr s0 bSlot) : Int) +
          (hiB : Int) * ((2 : Int) ^ (64 * (LIMBS - i))) := by exact_mod_cast hhiB
      have hpowMZ : ((2 : Int) ^ (64 * i)) * ((2 : Int) ^ (64 * (LIMBS - i))) = (MOD20 : Int) := by
        exact_mod_cast hpowM
      set x := ((s_orig.getMem (word (slotAddr s0 aSlot + 8 * i))).toNat : Int)
      have hrew : (readU20 mid.getMem (slotAddr s0 dstSlot) : Int) -
          ((readUN i s_orig.getMem (slotAddr s0 aSlot) : Int) + x * ((2 : Int) ^ (64 * i))) *
          (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int) =
          ((readU20 s.getMem (slotAddr s0 dstSlot) : Int) -
            (readUN i s_orig.getMem (slotAddr s0 aSlot) : Int) * (readU20 s_orig.getMem (slotAddr s0 bSlot) : Int)) +
          (-(cEnd.toNat : Int) - x * (hiB : Int)) * (MOD20 : Int) := by
        rw [hhiBZ]; linear_combination hsumZ - x * (hiB : Int) * hpowMZ
      push_cast
      rw [hrew, Int.add_mul_emod_self_right]
      exact hmod
    obtain ⟨fin, rrest, hpcF, hraF, hregsF, hmemF, hmodF⟩ :=
      ih (by omega) s8 hpc8
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hraM])
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hregsM.1, ← hregs.1, hgp])
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), ha0M])
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), ha1M])
        (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), ha2M])
        (by rw [hu8.get_ne (by decide), hu7.get_eq (by decide), hx5M, add_sext_8]
            exact congrArg word (by omega))
        ((hregsM.of_regUpdate hu7 rfl).of_regUpdate hu8 rfl)
        ((hmemM.of_memEq hu7.2).of_memEq hu8.2)
        hmod8
    have rpre := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo rinn
      |>.thenDo r7 |>.thenDo r8 |>.thenDo rrest
    exact ⟨fin, rpre.mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hmodF⟩

theorem mul20_spec {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hneA : dstSlot ≠ aSlot) (hneB : dstSlot ≠ bSlot) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 614) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 bSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 7100 8000 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      ((readU20 fin.getMem (slotAddr s0 dstSlot) : Int) -
        (readU20 s.getMem (slotAddr s0 aSlot) : Int) *
        (readU20 s.getMem (slotAddr s0 bSlot) : Int)) % (MOD20 : Int) = 0 := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_614
  obtain ⟨s2, rz, hpc2, hra2, ha02, ha12, ha22, hregs2, hmem2, hu2⟩ :=
    mul20_zero_loop hv hdst s LIMBS (by decide) le_rfl s1 hpc1
      (by rw [hu0.get_ne (by decide), hra])
      (by rw [hu0.get_ne (by decide), hgp])
      (by rw [hu0.get_ne (by decide), ha0])
      (by rw [hu0.get_ne (by decide)])
      (by rw [hu0.get_ne (by decide)])
      (by rw [hu0.get_eq (by decide)]; rfl)
      ((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl)
      (fun a _ => hu0.2 a) (fun _ h => False.elim (by omega))
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_619
  obtain ⟨mid, rout, hpcM, hraM, hregsM, hmemM, hmodM⟩ :=
    mul20_outer_loop hv hdst ha hb hneA hneB s LIMBS le_rfl s3 hpc3
      (by rw [hu3.get_ne (by decide), hra2])
      (by rw [hu3.get_ne (by decide), hregs2.1, hgp])
      (by rw [hu3.get_ne (by decide), ha02])
      (by rw [hu3.get_ne (by decide), ha12, ha1])
      (by rw [hu3.get_ne (by decide), ha22, ha2])
      (by rw [hu3.get_eq (by decide)]; rfl)
      (hregs2.of_regUpdate hu3 rfl) (hmem2.of_memEq hu3.2)
      (by rw [readU20_congr (fun j _ => hu3.2 _), hu2, Nat.sub_self, readUN_zero]
          simp only [Nat.cast_zero, zero_mul, sub_zero, Int.zero_emod])
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_645 hraM
  have hmodF : ((readU20 fin.getMem (slotAddr s0 dstSlot) : Int) -
      (readU20 s.getMem (slotAddr s0 aSlot) : Int) *
      (readU20 s.getMem (slotAddr s0 bSlot) : Int)) % (MOD20 : Int) = 0 := by
    rw [readU20_congr (fun j _ => hmeF _)]; exact hmodM
  exact ⟨fin, (r0.thenDo rz |>.thenDo r3 |>.thenDo rout |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hmodF⟩

end HermiteSVP.LLL12
