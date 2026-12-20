import Submission.BigInt20MulDiv

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- 9. udiv20 (idx 646..713) — 1280-bit unsigned restoring division
-- ============================================================================

private theorem pow64_succ' (n : Nat) : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
  rw [show 64 * (n + 1) = 64 + 64 * n by omega, pow_add]

private theorem word_toNat_eq'' (w : Word) : word w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt w)]

private theorem readU20_split_at (m : Word → Word) (addr : Nat) (k : Nat) (hk : k ≤ LIMBS) :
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
      rw [show 64 * (k + d') = 64 * k + 64 * d' by omega, pow_add]; ring
  obtain ⟨hi, hhi⟩ := h (LIMBS - k) (by omega)
  rw [show k + (LIMBS - k) = LIMBS by omega] at hhi
  exact ⟨hi, hhi⟩

private theorem extract_bit_eq (m : Word → Word) (addr : Nat) (p : Nat) (hp : p < 1280) :
    (readU20 m addr / 2 ^ p) % 2 =
      (((m (word (addr + 8 * (p / 64)))) >>> (p % 64)) &&& (1 : Word)).toNat := by
  set q := p / 64
  set r := p % 64
  have hq : q < LIMBS := by unfold LIMBS; omega
  have hr : r < 64 := by omega
  have hp_eq : p = 64 * q + r := by omega
  obtain ⟨hi, hhi⟩ := readU20_split_at m addr (q + 1) (by omega)
  rw [readUN_succ] at hhi
  have hlo : readUN q m addr < 2 ^ (64 * q) := readUN_lt q m addr
  have hdiv1 : readU20 m addr / 2 ^ (64 * q) = (m (word (addr + 8 * q))).toNat + hi * 2 ^ 64 := by
    rw [hhi, pow64_succ', show readUN q m addr + (m (word (addr + 8 * q))).toNat * 2 ^ (64 * q) +
        hi * (2 ^ 64 * 2 ^ (64 * q)) =
        readUN q m addr + ((m (word (addr + 8 * q))).toNat + hi * 2 ^ 64) * 2 ^ (64 * q) by ring]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hdiv2 : readU20 m addr / 2 ^ p = (m (word (addr + 8 * q))).toNat / 2 ^ r + hi * 2 ^ (64 - r) := by
    rw [hp_eq, pow_add, ← Nat.div_div_eq_div_mul, hdiv1]
    have h64 : 2 ^ 64 = 2 ^ (64 - r) * 2 ^ r := by rw [← pow_add, show 64 - r + r = 64 by omega]
    rw [h64, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
  have heven : 2 ∣ 2 ^ (64 - r) := by
    have h1 : 64 - r = 1 + (63 - r) := by omega
    rw [h1, pow_add, pow_one]; exact dvd_mul_right 2 _
  obtain ⟨t, ht⟩ := heven
  have hmod2 : (readU20 m addr / 2 ^ p) % 2 = ((m (word (addr + 8 * q))).toNat / 2 ^ r) % 2 := by
    rw [hdiv2, ht, show (m (word (addr + 8 * q))).toNat / 2 ^ r + hi * (2 * t) =
        (m (word (addr + 8 * q))).toNat / 2 ^ r + (hi * t) * 2 by ring]
    rw [Nat.add_mul_mod_self_right]
  rw [hmod2, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem udiv_zero_loop {regions : MemoryRegions} {s0 qSlot rSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hq : qSlot < NUM_SLOTS) (hr : rSlot < NUM_SLOTS)
    (hneQR : qSlot ≠ rSlot) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ s : State,
      s.pc = pcAt 647 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 qSlot) →
      s.getReg .x11 = word (slotAddr s0 rSlot) →
      s.getReg .x12 = s_orig.getReg .x12 →
      s.getReg .x13 = s_orig.getReg .x13 →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlots s0 [qSlot, rSlot] s_orig s →
      (∀ j < LIMBS - k, s.getMem (word (slotAddr s0 qSlot + 8 * j)) = 0) →
      (∀ j < LIMBS - k, s.getMem (word (slotAddr s0 rSlot + 8 * j)) = 0) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (6 * k) (6 * k) ∧
        fin.pc = pcAt 653 ∧ fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x10 = word (slotAddr s0 qSlot) ∧ fin.getReg .x11 = word (slotAddr s0 rSlot) ∧
        fin.getReg .x12 = s_orig.getReg .x12 ∧ fin.getReg .x13 = s_orig.getReg .x13 ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlots s0 [qSlot, rSlot] s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 qSlot) = 0 ∧ readU20 fin.getMem (slotAddr s0 rSlot) = 0 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s hpc hra hgp ha0 ha1 ha2 ha3 hx5 hregs hmem hdq hdr
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_647
    have hqA : s1.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 qSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha0, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hrg2, hsd2⟩ := exec_sd hpc1 (by decide) dec_648 hqA
      (hv.limb_inMem hq hidx) (hv.limb_aligned _ _) (hv.perm qSlot hq idx hidx).2
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_649
    have hrA : s3.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 rSlot + 8 * idx) := by
      rw [add_sext_zero, hu3.get_eq (by decide), hrg2, hu1.get_ne (by decide), ha1,
          hrg2, hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s4, r4, hpc4, hrg4, hsd4⟩ := exec_sd hpc3 (by decide) dec_650 hrA
      (hv.limb_inMem hr hidx) (hv.limb_aligned _ _) (hv.perm rSlot hr idx hidx).2
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_651
    obtain ⟨s6, r6, hpc6, hrg6, hme6⟩ := exec_bne (regions := regions) (tgtIdx := 647) hpc5 (by decide) dec_652 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    have hx5_5 : s5.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu5.get_eq (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp5 : s5.getReg .x3 = word SLOT_BYTES := by
      rw [hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hgp]
    have hregs6 := (((((hregs.of_regUpdate hu1 rfl).of_regEq hrg2).of_regUpdate hu3 rfl).of_regEq hrg4).of_regUpdate hu5 rfl).of_regEq hrg6
    have hmem6 : MemOnlySlots s0 [qSlot, rSlot] s_orig s6 :=
      (((((hmem.of_memEq hu1.2).of_sd (by simp) hidx hsd2).of_memEq hu3.2).of_sd (by simp) hidx hsd4).of_memEq hu5.2).of_memEq hme6
    have hdq6 : ∀ j < idx + 1, s6.getMem (word (slotAddr s0 qSlot + 8 * j)) = 0 := by
      intro j hj
      rw [hme6, hu5.2, hsd4, ite_eq_right (slot_addr_ne hv.inMem hq hr (by omega) hidx (Or.inl hneQR)), hu3.2, hsd2]
      by_cases heq : j = idx
      · subst j; simp only [↓reduceIte]; rfl
      · rw [ite_eq_right (slot_addr_ne hv.inMem hq hq (by omega) hidx (Or.inr heq)), hu1.2]
        exact hdq j (by omega)
    have hdr6 : ∀ j < idx + 1, s6.getMem (word (slotAddr s0 rSlot + 8 * j)) = 0 := by
      intro j hj
      rw [hme6, hu5.2, hsd4]
      by_cases heq : j = idx
      · subst j; simp only [↓reduceIte]; rfl
      · rw [ite_eq_right (slot_addr_ne hv.inMem hr hr (by omega) hidx (Or.inr heq)),
            hu3.2, hsd2, ite_eq_right (slot_addr_ne hv.inMem hr hq (by omega) hidx (Or.inl hneQR.symm)), hu1.2]
        exact hdr j (by omega)
    have hra6 : s6.getReg .x1 = pcAt retIdx := by
      rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hra]
    have ha06 : s6.getReg .x10 = word (slotAddr s0 qSlot) := by
      rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha0]
    have ha16 : s6.getReg .x11 = word (slotAddr s0 rSlot) := by
      rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha1]
    have ha26 : s6.getReg .x12 = s_orig.getReg .x12 := by
      rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha2]
    have ha36 : s6.getReg .x13 = s_orig.getReg .x13 := by
      rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha3]
    cases m with
    | zero =>
      have heq : s5.getReg .x5 = s5.getReg .x3 := by
        rw [hx5_5, hgp5]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc6
      have huq : readU20 s6.getMem (slotAddr s0 qSlot) = 0 := by
        unfold readU20 readUN; apply Finset.sum_eq_zero; intro j hj
        rw [hdq6 j (by have := Finset.mem_range.mp hj; omega)]; simp
      have hur : readU20 s6.getMem (slotAddr s0 rSlot) = 0 := by
        unfold readU20 readUN; apply Finset.sum_eq_zero; intro j hj
        rw [hdr6 j (by have := Finset.mem_range.mp hj; omega)]; simp
      exact ⟨s6, rstep.mono (by omega) (by omega), hpc6, hra6, ha06, ha16, ha26, ha36, hregs6, hmem6, huq, hur⟩
    | succ m' =>
      have hne : s5.getReg .x5 ≠ s5.getReg .x3 := by
        rw [hx5_5, hgp5]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc6
      obtain ⟨fin, rrest, hpcF, hraF, ha0F, ha1F, ha2F, ha3F, hregsF, hmemF, huqF, hurF⟩ :=
        ih (by omega) (by omega) s6 hpc6 hra6 (by rw [hrg6, hgp5]) ha06 ha16 ha26 ha36
          (by rw [hrg6, hx5_5]; exact congrArg word (by omega))
          hregs6 hmem6 (fun j hj => hdq6 j (by omega)) (fun j hj => hdr6 j (by omega))
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, ha0F, ha1F, ha2F, ha3F, hregsF, hmemF, huqF, hurF⟩

/-- Generic shift-left-by-1-with-carry-in loop used for both `udiv_shl_q` (657..665) and `udiv_shl_r` (674..682). -/
private theorem udiv_shl_q_loop {regions : MemoryRegions} {s0 qSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hq : qSlot < NUM_SLOTS) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (c : Nat),
      c ≤ 1 →
      s.pc = pcAt 657 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 qSlot) →
      s.getReg .x11 = s_orig.getReg .x11 →
      s.getReg .x12 = s_orig.getReg .x12 →
      s.getReg .x13 = s_orig.getReg .x13 →
      s.getReg .x14 = s_orig.getReg .x14 →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = word c →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 qSlot s_orig s →
      readUN (LIMBS - k) s.getMem (slotAddr s0 qSlot) + c * 2 ^ (64 * (LIMBS - k)) =
        2 * readUN (LIMBS - k) s_orig.getMem (slotAddr s0 qSlot) →
      (0 < LIMBS - k → (s.getMem (word (slotAddr s0 qSlot))).toNat % 2 = 0) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 qSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 qSlot + 8 * j))) →
      ∃ fin cout, cout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin (9 * k) (9 * k) ∧
        fin.pc = pcAt 666 ∧ fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x10 = word (slotAddr s0 qSlot) ∧ fin.getReg .x11 = s_orig.getReg .x11 ∧
        fin.getReg .x12 = s_orig.getReg .x12 ∧ fin.getReg .x13 = s_orig.getReg .x13 ∧
        fin.getReg .x14 = s_orig.getReg .x14 ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 qSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 qSlot) + cout * MOD20 =
          2 * readU20 s_orig.getMem (slotAddr s0 qSlot) ∧
        (fin.getMem (word (slotAddr s0 qSlot))).toNat % 2 = 0 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s c hc hpc hra hgp ha0 ha1 ha2 ha3 ha4 hx5 hx7 hregs hmem hsum heven htail
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_657
    have hqA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 qSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha0, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_658 hqA
      (hv.limb_inMem hq hidx) (hv.limb_aligned _ _) (hv.perm qSlot hq idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_srli (regions := regions) hpc2 (by decide) dec_659
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_slli (regions := regions) hpc3 (by decide) dec_660
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_or (regions := regions) hpc4 (by decide) dec_661
    have hqA5 : s5.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 qSlot + 8 * idx) := by
      rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hqA]
    obtain ⟨s6, r6, hpc6, hrg6, hsd6⟩ := exec_sd hpc5 (by decide) dec_662 hqA5
      (hv.limb_inMem hq hidx) (hv.limb_aligned _ _) (hv.perm qSlot hq idx hidx).2
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_663
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_addi (regions := regions) hpc7 (by decide) dec_664
    obtain ⟨s9, r9, hpc9, hrg9, hme9⟩ := exec_bne (regions := regions) (tgtIdx := 657) hpc8 (by decide) dec_665 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
    set x := s_orig.getMem (word (slotAddr s0 qSlot + 8 * idx))
    have h29_2 : s2.getReg .x29 = x := by rw [hu2.get_eq (by decide), hu1.2]; exact htail idx le_rfl hidx
    have h30_3 : s3.getReg .x30 = x >>> 63 := by rw [hu3.get_eq (by decide), h29_2]; rfl
    have h29_4 : s4.getReg .x29 = x <<< 1 := by rw [hu4.get_eq (by decide), hu3.get_ne (by decide), h29_2]; rfl
    have h29_5 : s5.getReg .x29 = (x <<< 1) ||| word c := by
      rw [hu5.get_eq (by decide), h29_4, hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hu1.get_ne (by decide), hx7]
    have h7_7 : s7.getReg .x7 = x >>> 63 := by
      rw [hu7.get_eq (by decide), hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), h30_3, add_sext_zero]
    have ⟨hcout_le, hshl⟩ := bv64_shl1 x c hc
    have hmem_pre : ∀ a, s5.getMem a = s.getMem a := fun a => by
      rw [hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hmem_post : ∀ a, s9.getMem a = s6.getMem a := fun a => by rw [hme9, hu8.2, hu7.2]
    have hregs9 : LeafRegsPreserved s_orig s9 :=
      ((((((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regEq hrg6).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regEq hrg9
    have hmem9 : MemOnlySlot s0 qSlot s_orig s9 :=
      ((((((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_sd hidx hsd6).of_memEq hu7.2).of_memEq hu8.2).of_memEq hme9
    have hsum9 : readUN (idx + 1) s9.getMem (slotAddr s0 qSlot) + (x >>> 63).toNat * 2 ^ (64 * (idx + 1)) =
        2 * readUN (idx + 1) s_orig.getMem (slotAddr s0 qSlot) := by
      rw [readUN_succ, readUN_succ]
      have hprev : readUN idx s9.getMem (slotAddr s0 qSlot) = readUN idx s.getMem (slotAddr s0 qSlot) := by
        apply readUN_congr; intro j hj
        rw [hmem_post, hsd6, ite_eq_right (slot_addr_ne hv.inMem hq hq (by omega) hidx (Or.inr (by omega))), hmem_pre]
      have hcur : s9.getMem (word (slotAddr s0 qSlot + 8 * idx)) = (x <<< 1) ||| word c := by
        rw [hmem_post, hsd6]; simp only [↓reduceIte, h29_5]
      rw [hprev, hcur, pow64_succ']
      have hmul : (((x <<< 1) ||| word c).toNat + (x >>> 63).toNat * 2 ^ 64) * 2 ^ (64 * idx) =
          (2 * x.toNat + c) * 2 ^ (64 * idx) := by rw [hshl]
      nlinarith
    have heven9 : (s9.getMem (word (slotAddr s0 qSlot))).toNat % 2 = 0 := by
      by_cases h0 : idx = 0
      · have hc0 : c = 0 := by rw [h0] at hsum; simp [readUN] at hsum; omega
        have hcur : s9.getMem (word (slotAddr s0 qSlot)) = (x <<< 1) ||| word 0 := by
          rw [show slotAddr s0 qSlot = slotAddr s0 qSlot + 8 * idx by omega, hmem_post, hsd6]
          simp only [↓reduceIte, h29_5, hc0]
        rw [hcur]
        have hshl0 := (bv64_shl1 x 0 (by decide)).2
        have : ((x <<< 1) ||| word 0).toNat + (x >>> 63).toNat * 2 ^ 64 = 2 * x.toNat := by omega
        omega
      · rw [show slotAddr s0 qSlot = slotAddr s0 qSlot + 8 * 0 by omega, hmem_post, hsd6,
            ite_eq_right (slot_addr_ne hv.inMem hq hq (by decide) hidx (Or.inr (by omega))), hmem_pre]
        simp only [Nat.mul_zero, Nat.add_zero]
        exact heven (by omega)
    have hx5_8 : s8.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu8.get_eq (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp8 : s8.getReg .x3 = word SLOT_BYTES := by
      rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hra9 : s9.getReg .x1 = pcAt retIdx := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
    have ha09 : s9.getReg .x10 = word (slotAddr s0 qSlot) := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0]
    have ha19 : s9.getReg .x11 = s_orig.getReg .x11 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1]
    have ha29 : s9.getReg .x12 = s_orig.getReg .x12 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha2]
    have ha39 : s9.getReg .x13 = s_orig.getReg .x13 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha3]
    have ha49 : s9.getReg .x14 = s_orig.getReg .x14 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha4]
    cases m with
    | zero =>
      have heq : s8.getReg .x5 = s8.getReg .x3 := by
        rw [hx5_8, hgp8]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc9
      have hidx20 : idx + 1 = LIMBS := by omega
      have hpowM : 2 ^ (64 * LIMBS) = MOD20 := rfl
      rw [hidx20, hpowM] at hsum9
      exact ⟨s9, (x >>> 63).toNat, hcout_le, rstep.mono (by omega) (by omega), hpc9,
        hra9, ha09, ha19, ha29, ha39, ha49, hregs9, hmem9, hsum9, heven9⟩
    | succ m' =>
      have hne : s8.getReg .x5 ≠ s8.getReg .x3 := by
        rw [hx5_8, hgp8]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc9
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hsum9
      have htail9 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s9.getMem (word (slotAddr s0 qSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 qSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hmem_post, hsd6, ite_eq_right (slot_addr_ne hv.inMem hq hq hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htail j (by omega) hj2
      obtain ⟨fin, cout, hcout, rrest, hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF, hsumF, hevenF⟩ :=
        ih (by omega) (by omega) s9 (x >>> 63).toNat hcout_le hpc9 hra9 (by rw [hrg9, hgp8])
          ha09 ha19 ha29 ha39 ha49
          (by rw [hrg9, hx5_8]; exact congrArg word (by omega))
          (by rw [hrg9, hu8.get_ne (by decide), h7_7]; exact (word_toNat_eq'' _).symm)
          hregs9 hmem9 hsum9 (fun _ => heven9) htail9
      exact ⟨fin, cout, hcout, (rstep.thenDo rrest).mono (by omega) (by omega),
        hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF, hsumF, hevenF⟩

private theorem udiv_shl_r_loop {regions : MemoryRegions} {s0 rSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hr : rSlot < NUM_SLOTS) (s_orig : State) (bit : Nat) (hbit : bit ≤ 1) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (c : Nat),
      c ≤ 1 →
      s.pc = pcAt 674 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = s_orig.getReg .x10 →
      s.getReg .x11 = word (slotAddr s0 rSlot) →
      s.getReg .x12 = s_orig.getReg .x12 →
      s.getReg .x13 = s_orig.getReg .x13 →
      s.getReg .x14 = s_orig.getReg .x14 →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = word c →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 rSlot s_orig s →
      readUN (LIMBS - k) s.getMem (slotAddr s0 rSlot) + c * 2 ^ (64 * (LIMBS - k)) =
        2 * readUN (LIMBS - k) s_orig.getMem (slotAddr s0 rSlot) + bit →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 rSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 rSlot + 8 * j))) →
      ∃ fin cout, cout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin (9 * k) (9 * k) ∧
        fin.pc = pcAt 683 ∧ fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x10 = s_orig.getReg .x10 ∧ fin.getReg .x11 = word (slotAddr s0 rSlot) ∧
        fin.getReg .x12 = s_orig.getReg .x12 ∧ fin.getReg .x13 = s_orig.getReg .x13 ∧
        fin.getReg .x14 = s_orig.getReg .x14 ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 rSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 rSlot) + cout * MOD20 =
          2 * readU20 s_orig.getMem (slotAddr s0 rSlot) + bit := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s c hc hpc hra hgp ha0 ha1 ha2 ha3 ha4 hx5 hx7 hregs hmem hsum htail
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_674
    have hrA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 rSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_675 hrA
      (hv.limb_inMem hr hidx) (hv.limb_aligned _ _) (hv.perm rSlot hr idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_srli (regions := regions) hpc2 (by decide) dec_676
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_slli (regions := regions) hpc3 (by decide) dec_677
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_or (regions := regions) hpc4 (by decide) dec_678
    have hrA5 : s5.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 rSlot + 8 * idx) := by
      rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrA]
    obtain ⟨s6, r6, hpc6, hrg6, hsd6⟩ := exec_sd hpc5 (by decide) dec_679 hrA5
      (hv.limb_inMem hr hidx) (hv.limb_aligned _ _) (hv.perm rSlot hr idx hidx).2
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_680
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_addi (regions := regions) hpc7 (by decide) dec_681
    obtain ⟨s9, r9, hpc9, hrg9, hme9⟩ := exec_bne (regions := regions) (tgtIdx := 674) hpc8 (by decide) dec_682 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
    set x := s_orig.getMem (word (slotAddr s0 rSlot + 8 * idx))
    have h29_2 : s2.getReg .x29 = x := by rw [hu2.get_eq (by decide), hu1.2]; exact htail idx le_rfl hidx
    have h30_3 : s3.getReg .x30 = x >>> 63 := by rw [hu3.get_eq (by decide), h29_2]; rfl
    have h29_4 : s4.getReg .x29 = x <<< 1 := by rw [hu4.get_eq (by decide), hu3.get_ne (by decide), h29_2]; rfl
    have h29_5 : s5.getReg .x29 = (x <<< 1) ||| word c := by
      rw [hu5.get_eq (by decide), h29_4, hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hu1.get_ne (by decide), hx7]
    have h7_7 : s7.getReg .x7 = x >>> 63 := by
      rw [hu7.get_eq (by decide), hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), h30_3, add_sext_zero]
    have ⟨hcout_le, hshl⟩ := bv64_shl1 x c hc
    have hmem_pre : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hmem_post : ∀ a, s9.getMem a = s6.getMem a := fun a => by rw [hme9, hu8.2, hu7.2]
    have hregs9 : LeafRegsPreserved s_orig s9 :=
      ((((((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regEq hrg6).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regEq hrg9
    have hmem9 : MemOnlySlot s0 rSlot s_orig s9 :=
      ((((((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_sd hidx hsd6).of_memEq hu7.2).of_memEq hu8.2).of_memEq hme9
    have hsum9 : readUN (idx + 1) s9.getMem (slotAddr s0 rSlot) + (x >>> 63).toNat * 2 ^ (64 * (idx + 1)) =
        2 * readUN (idx + 1) s_orig.getMem (slotAddr s0 rSlot) + bit := by
      rw [readUN_succ, readUN_succ]
      have hprev : readUN idx s9.getMem (slotAddr s0 rSlot) = readUN idx s.getMem (slotAddr s0 rSlot) := by
        apply readUN_congr; intro j hj
        rw [hmem_post, hsd6, ite_eq_right (slot_addr_ne hv.inMem hr hr (by omega) hidx (Or.inr (by omega))), hmem_pre]
      have hcur : s9.getMem (word (slotAddr s0 rSlot + 8 * idx)) = (x <<< 1) ||| word c := by
        rw [hmem_post, hsd6]; simp only [↓reduceIte, h29_5]
      rw [hprev, hcur, pow64_succ']
      have hmul : (((x <<< 1) ||| word c).toNat + (x >>> 63).toNat * 2 ^ 64) * 2 ^ (64 * idx) =
          (2 * x.toNat + c) * 2 ^ (64 * idx) := by rw [hshl]
      nlinarith
    have hx5_8 : s8.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu8.get_eq (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp8 : s8.getReg .x3 = word SLOT_BYTES := by
      rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hra9 : s9.getReg .x1 = pcAt retIdx := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
    have ha09 : s9.getReg .x10 = s_orig.getReg .x10 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0]
    have ha19 : s9.getReg .x11 = word (slotAddr s0 rSlot) := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1]
    have ha29 : s9.getReg .x12 = s_orig.getReg .x12 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha2]
    have ha39 : s9.getReg .x13 = s_orig.getReg .x13 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha3]
    have ha49 : s9.getReg .x14 = s_orig.getReg .x14 := by
      rw [hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha4]
    cases m with
    | zero =>
      have heq : s8.getReg .x5 = s8.getReg .x3 := by
        rw [hx5_8, hgp8]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc9
      have hidx20 : idx + 1 = LIMBS := by omega
      have hpowM : 2 ^ (64 * LIMBS) = MOD20 := rfl
      rw [hidx20, hpowM] at hsum9
      exact ⟨s9, (x >>> 63).toNat, hcout_le, rstep.mono (by omega) (by omega), hpc9,
        hra9, ha09, ha19, ha29, ha39, ha49, hregs9, hmem9, hsum9⟩
    | succ m' =>
      have hne : s8.getReg .x5 ≠ s8.getReg .x3 := by
        rw [hx5_8, hgp8]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc9
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hsum9
      have htail9 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s9.getMem (word (slotAddr s0 rSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 rSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hmem_post, hsd6, ite_eq_right (slot_addr_ne hv.inMem hr hr hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htail j (by omega) hj2
      obtain ⟨fin, cout, hcout, rrest, hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF, hsumF⟩ :=
        ih (by omega) (by omega) s9 (x >>> 63).toNat hcout_le hpc9 hra9 (by rw [hrg9, hgp8])
          ha09 ha19 ha29 ha39 ha49
          (by rw [hrg9, hx5_8]; exact congrArg word (by omega))
          (by rw [hrg9, hu8.get_ne (by decide), h7_7]; exact (word_toNat_eq'' _).symm)
          hregs9 hmem9 hsum9 htail9
      exact ⟨fin, cout, hcout, (rstep.thenDo rrest).mono (by omega) (by omega),
        hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF, hsumF⟩

private theorem readUN_lt_iff_high' {n : Nat} {m : Word → Word} {a b : Nat}
    (hne : m (word (a + 8 * n)) ≠ m (word (b + 8 * n))) :
    readUN (n + 1) m a < readUN (n + 1) m b ↔
      (m (word (a + 8 * n))).toNat < (m (word (b + 8 * n))).toNat := by
  rw [readUN_succ, readUN_succ]
  have ha := readUN_lt n m a
  have hb := readUN_lt n m b
  have hP : 0 < 2 ^ (64 * n) := by positivity
  have hneNat : (m (word (a + 8 * n))).toNat ≠ (m (word (b + 8 * n))).toNat :=
    fun h => hne (BitVec.eq_of_toNat_eq h)
  set P := 2 ^ (64 * n)
  set xa := (m (word (a + 8 * n))).toNat
  set xb := (m (word (b + 8 * n))).toNat
  constructor
  · intro hlt; by_contra hge
    have hmul : (xb + 1) * P ≤ xa * P := Nat.mul_le_mul_right P (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · intro hlt
    have hmul : (xa + 1) * P ≤ xb * P := Nat.mul_le_mul_right P (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private theorem udiv_cmp_loop {regions : MemoryRegions} {s0 rSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hr : rSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS) (s_orig : State) :
    ∀ m : Nat, m ≤ LIMBS → ∀ s : State,
      s.pc = pcAt 684 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x10 = s_orig.getReg .x10 →
      s.getReg .x11 = word (slotAddr s0 rSlot) →
      s.getReg .x12 = s_orig.getReg .x12 →
      s.getReg .x13 = word (slotAddr s0 bSlot) →
      s.getReg .x14 = s_orig.getReg .x14 →
      s.getReg .x5 = BitVec.ofInt 64 (8 * (m : Int) - 8) →
      LeafRegsPreserved s_orig s →
      (∀ a, s.getMem a = s_orig.getMem a) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (9 * m + 1) (9 * m + 1) ∧
        fin.pc = (if readUN m s_orig.getMem (slotAddr s0 rSlot) < readUN m s_orig.getMem (slotAddr s0 bSlot)
                  then pcAt 711 else pcAt 693) ∧
        fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x10 = s_orig.getReg .x10 ∧ fin.getReg .x11 = word (slotAddr s0 rSlot) ∧
        fin.getReg .x12 = s_orig.getReg .x12 ∧ fin.getReg .x13 = word (slotAddr s0 bSlot) ∧
        fin.getReg .x14 = s_orig.getReg .x14 ∧
        LeafRegsPreserved s_orig fin ∧ (∀ a, fin.getMem a = s_orig.getMem a) := by
  have hL : LIMBS = 20 := rfl
  intro m
  induction m with
  | zero =>
    intro _ s hpc hra ha0 ha1 ha2 ha3 ha4 hx5 hregs hmem
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 693) hpc (by decide) dec_684 (by decide)
    have hlt : BitVec.slt (s.getReg .x5) (s.getReg .x0) = true := by
      rw [hx5, show s.getReg .x0 = 0 from rfl]; decide
    simp only [hlt, ↓reduceIte] at hpc1
    refine ⟨s1, r1.mono (by omega) (by omega), ?_,
      by rw [hrg1, hra], by rw [hrg1, ha0], by rw [hrg1, ha1], by rw [hrg1, ha2],
      by rw [hrg1, ha3], by rw [hrg1, ha4], hregs.of_regEq hrg1, fun a => by rw [hme1, hmem]⟩
    simp [readUN, hpc1]
  | succ m' ih =>
    intro hm s hpc hra ha0 ha1 ha2 ha3 ha4 hx5 hregs hmem
    have hm'20 : m' < LIMBS := by omega
    have hx5_nat : s.getReg .x5 = word (8 * m') := by
      rw [hx5]; apply BitVec.eq_of_toInt_eq
      have h1 : (BitVec.ofInt 64 (8 * ((m' + 1 : Nat) : Int) - 8)).toInt = 8 * (m' : Int) := by
        rw [BitVec.toInt_ofInt, show (8 * ((m' + 1 : Nat) : Int) - 8) = 8 * (m' : Int) by push_cast; ring]
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
      have h2 : (word (8 * m')).toInt = 8 * (m' : Int) := by
        unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [show 2 * (8 * m') < 2 ^ 64 by omega, ↓reduceIte]; push_cast; ring
      rw [h1, h2]
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 693) hpc (by decide) dec_684 (by decide)
    have hnotlt : BitVec.slt (s.getReg .x5) (s.getReg .x0) = false := by
      rw [hx5_nat, show s.getReg .x0 = 0 from rfl]
      simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
      unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [show 2 * (8 * m') < 2 ^ 64 by omega, ↓reduceIte]
      change ¬(((8 * m' : Nat) : Int) < 0); omega
    simp only [hnotlt, Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_add (regions := regions) hpc1 (by decide) dec_685
    have hrA : s2.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 rSlot + 8 * m') := by
      rw [add_sext_zero, hu2.get_eq (by decide), hrg1, ha1, hrg1, hx5_nat, word_add_nat]
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_ld hpc2 (by decide) dec_686 hrA
      (hv.limb_inMem hr hm'20) (hv.limb_aligned _ _) (hv.perm rSlot hr m' hm'20).1
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_add (regions := regions) hpc3 (by decide) dec_687
    have hbA : s4.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * m') := by
      rw [add_sext_zero, hu4.get_eq (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
          hrg1, ha3, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hx5_nat, word_add_nat]
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_ld hpc4 (by decide) dec_688 hbA
      (hv.limb_inMem hb hm'20) (hv.limb_aligned _ _) (hv.perm bSlot hb m' hm'20).1
    obtain ⟨s6, r6, hpc6, hrg6, hme6⟩ := exec_bltu (regions := regions) (tgtIdx := 711) hpc5 (by decide) dec_689 (by decide)
    set xr := s_orig.getMem (word (slotAddr s0 rSlot + 8 * m'))
    set xb := s_orig.getMem (word (slotAddr s0 bSlot + 8 * m'))
    have h29 : s5.getReg .x29 = xr := by
      rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide), hu2.2, hme1, hmem]
    have h30 : s5.getReg .x30 = xb := by
      rw [hu5.get_eq (by decide), hu4.2, hu3.2, hu2.2, hme1, hmem]
    have hregs6 : LeafRegsPreserved s_orig s6 :=
      (((((hregs.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regEq hrg6
    have hmem6 : ∀ a, s6.getMem a = s_orig.getMem a := fun a => by
      rw [hme6, hu5.2, hu4.2, hu3.2, hu2.2, hme1, hmem]
    have hra6 : s6.getReg .x1 = pcAt retIdx := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hra]
    have ha06 : s6.getReg .x10 = s_orig.getReg .x10 := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0]
    have ha16 : s6.getReg .x11 = word (slotAddr s0 rSlot) := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha1]
    have ha26 : s6.getReg .x12 = s_orig.getReg .x12 := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha2]
    have ha36 : s6.getReg .x13 = word (slotAddr s0 bSlot) := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha3]
    have ha46 : s6.getReg .x14 = s_orig.getReg .x14 := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha4]
    have rpre := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    by_cases hlt : xr.toNat < xb.toNat
    · have hult : BitVec.ult (s5.getReg .x29) (s5.getReg .x30) = true := by
        rw [h29, h30]; simp [BitVec.ult, hlt]
      simp only [hult, ↓reduceIte] at hpc6
      dsimp only [xr, xb] at hlt
      have hne : s_orig.getMem (word (slotAddr s0 rSlot + 8 * m')) ≠
          s_orig.getMem (word (slotAddr s0 bSlot + 8 * m')) := fun heq => by rw [heq] at hlt; omega
      refine ⟨s6, rpre.mono (by omega) (by omega), ?_, hra6, ha06, ha16, ha26, ha36, ha46, hregs6, hmem6⟩
      rw [hpc6]; simp only [(readUN_lt_iff_high' hne).mpr hlt, ↓reduceIte]
    · have hnotult : BitVec.ult (s5.getReg .x29) (s5.getReg .x30) = false := by
        rw [h29, h30]; simp [BitVec.ult, hlt]
      simp only [hnotult, Bool.false_eq_true, ↓reduceIte] at hpc6
      obtain ⟨s7, r7, hpc7, hrg7, hme7⟩ := exec_bne (regions := regions) (tgtIdx := 693) hpc6 (by decide) dec_690 (by decide)
      by_cases heq : xr = xb
      · have hnotne : ¬(s6.getReg .x29 ≠ s6.getReg .x30) := by
          rw [hrg6, h29, hrg6, h30, heq]; exact not_not.mpr rfl
        simp only [hnotne, ↓reduceIte] at hpc7
        obtain ⟨s8, r8, hpc8, hu8⟩ := exec_addi (regions := regions) hpc7 (by decide) dec_691
        obtain ⟨s9, r9, hpc9, hu9⟩ := exec_jal (regions := regions) (tgtIdx := 684) hpc8 (by decide) dec_692 (by decide)
        have hx5_9 : s9.getReg .x5 = BitVec.ofInt 64 (8 * (m' : Int) - 8) := by
          rw [hu9.get_ne (by decide), hu8.get_eq (by decide), hrg7, hrg6,
              hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
              hu2.get_ne (by decide), hrg1, hx5_nat]
          apply BitVec.eq_of_toInt_eq
          have hword : (word (8 * m')).toInt = 8 * (m' : Int) := by
            unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [show 2 * (8 * m') < 2 ^ 64 by omega, ↓reduceIte]; push_cast; ring
          rw [BitVec.toInt_add, hword, show (signExtend12 (4088#12)).toInt = -8 from by decide, BitVec.toInt_ofInt]
          congr 1
        obtain ⟨fin, rrest, hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF⟩ :=
          ih (by omega) s9 hpc9
            (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hrg7, hra6])
            (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hrg7, ha06])
            (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hrg7, ha16])
            (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hrg7, ha26])
            (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hrg7, ha36])
            (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hrg7, ha46])
            hx5_9 (((hregs6.of_regEq hrg7).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl)
            (fun a => by rw [hu9.2, hu8.2, hme7, hmem6])
        refine ⟨fin, (rpre.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo rrest).mono (by omega) (by omega),
          ?_, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF⟩
        dsimp only [xr, xb] at heq
        rw [hpcF, readUN_succ, readUN_succ, heq]
        by_cases hlt' : readUN m' s_orig.getMem (slotAddr s0 rSlot) < readUN m' s_orig.getMem (slotAddr s0 bSlot)
        · rw [if_pos hlt', if_pos (Nat.add_lt_add_right hlt' _)]
        · rw [if_neg hlt', if_neg (fun h => hlt' (Nat.lt_of_add_lt_add_right h))]
      · have hneReg : s6.getReg .x29 ≠ s6.getReg .x30 := by rw [hrg6, h29, hrg6, h30]; exact heq
        rw [if_pos hneReg] at hpc7
        refine ⟨s7, (rpre.thenDo r7).mono (by omega) (by omega), ?_,
          by rw [hrg7, hra6], by rw [hrg7, ha06], by rw [hrg7, ha16], by rw [hrg7, ha26],
          by rw [hrg7, ha36], by rw [hrg7, ha46],
          hregs6.of_regEq hrg7, fun a => by rw [hme7, hmem6]⟩
        dsimp only [xr, xb] at heq hlt
        rw [hpc7, if_neg (fun h => absurd ((readUN_lt_iff_high' heq).mp h) hlt)]

private theorem udiv_sub_loop {regions : MemoryRegions} {s0 rSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hr : rSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hneRB : rSlot ≠ bSlot) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (bor : Nat),
      bor ≤ 1 →
      s.pc = pcAt 695 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = s_orig.getReg .x10 →
      s.getReg .x11 = word (slotAddr s0 rSlot) →
      s.getReg .x12 = s_orig.getReg .x12 →
      s.getReg .x13 = word (slotAddr s0 bSlot) →
      s.getReg .x14 = s_orig.getReg .x14 →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = word bor →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 rSlot s_orig s →
      readUN (LIMBS - k) s.getMem (slotAddr s0 rSlot) +
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 bSlot) =
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 rSlot) + bor * 2 ^ (64 * (LIMBS - k)) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 rSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 rSlot + 8 * j))) →
      ∃ fin bout, bout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin (13 * k) (13 * k) ∧
        fin.pc = pcAt 708 ∧ fin.getReg .x1 = pcAt retIdx ∧
        fin.getReg .x10 = s_orig.getReg .x10 ∧ fin.getReg .x11 = word (slotAddr s0 rSlot) ∧
        fin.getReg .x12 = s_orig.getReg .x12 ∧ fin.getReg .x13 = word (slotAddr s0 bSlot) ∧
        fin.getReg .x14 = s_orig.getReg .x14 ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 rSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 rSlot) + readU20 s_orig.getMem (slotAddr s0 bSlot) =
          readU20 s_orig.getMem (slotAddr s0 rSlot) + bout * MOD20 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s bor hbor hpc hra hgp ha0 ha1 ha2 ha3 ha4 hx5 hx7 hregs hmem hsum htail
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_695
    have hrA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 rSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_696 hrA
      (hv.limb_inMem hr hidx) (hv.limb_aligned _ _) (hv.perm rSlot hr idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_697
    have hbA : s3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * idx) := by
      rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          ha3, hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_ld hpc3 (by decide) dec_698 hbA
      (hv.limb_inMem hb hidx) (hv.limb_aligned _ _) (hv.perm bSlot hb idx hidx).1
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_sltu (regions := regions) hpc4 (by decide) dec_699
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_sub (regions := regions) hpc5 (by decide) dec_700
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_sltu (regions := regions) hpc6 (by decide) dec_701
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_sub (regions := regions) hpc7 (by decide) dec_702
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_or (regions := regions) hpc8 (by decide) dec_703
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_add (regions := regions) hpc9 (by decide) dec_704
    have hrA10 : s10.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 rSlot + 8 * idx) := by
      rw [add_sext_zero, hu10.get_eq (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1,
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s11, r11, hpc11, hrg11, hsd11⟩ := exec_sd hpc10 (by decide) dec_705 hrA10
      (hv.limb_inMem hr hidx) (hv.limb_aligned _ _) (hv.perm rSlot hr idx hidx).2
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_706
    obtain ⟨s13, r13, hpc13, hrg13, hme13⟩ := exec_bne (regions := regions) (tgtIdx := 695) hpc12 (by decide) dec_707 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13
    set x := s_orig.getMem (word (slotAddr s0 rSlot + 8 * idx))
    set y := s_orig.getMem (word (slotAddr s0 bSlot + 8 * idx))
    have h29 : s4.getReg .x29 = x := by
      rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide), hu1.2]
      exact htail idx le_rfl hidx
    have h30 : s4.getReg .x30 = y := by
      rw [hu4.get_eq (by decide), hu3.2, hu2.2, hu1.2]
      exact hmem _ (fun j2 hj2 => slot_addr_ne hv.inMem hb hr hidx hj2 (Or.inl hneRB.symm))
    have h15 : s5.getReg .x15 = if BitVec.ult x y then 1 else 0 := by rw [hu5.get_eq (by decide), h29, h30]
    have h31 : s6.getReg .x31 = x - y := by rw [hu6.get_eq (by decide), hu5.get_ne (by decide), h29, hu5.get_ne (by decide), h30]
    have h7_6 : s6.getReg .x7 = word bor := by
      rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx7]
    have h16 : s7.getReg .x16 = if BitVec.ult (x - y) (word bor) then 1 else 0 := by rw [hu7.get_eq (by decide), h31, h7_6]
    have h17 : s8.getReg .x17 = (x - y) - word bor := by
      rw [hu8.get_eq (by decide), hu7.get_ne (by decide), h31, hu7.get_ne (by decide), h7_6]
    set boutW : Word := (if BitVec.ult x y then 1 else 0) ||| (if BitVec.ult (x - y) (word bor) then 1 else 0)
    have h7_9 : s9.getReg .x7 = boutW := by
      rw [hu9.get_eq (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), h15, hu8.get_ne (by decide), h16]
    have h17_10 : s10.getReg .x17 = (x - y) - word bor := by
      rw [hu10.get_ne (by decide), hu9.get_ne (by decide), h17]
    have ⟨hbout_le, hsbb⟩ := bv64_sbb x y bor hbor
    have hregs13 : LeafRegsPreserved s_orig s13 :=
      ((((((((((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).of_regEq hrg11).of_regUpdate hu12 rfl).of_regEq hrg13
    have hmem13 : MemOnlySlot s0 rSlot s_orig s13 :=
      ((((((((((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_memEq hu6.2).of_memEq hu7.2).of_memEq hu8.2).of_memEq hu9.2).of_memEq hu10.2).of_sd hidx hsd11).of_memEq hu12.2).of_memEq hme13
    have hmem_pre : ∀ a, s10.getMem a = s.getMem a := fun a => by
      rw [hu10.2, hu9.2, hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hsum13 : readUN (idx + 1) s13.getMem (slotAddr s0 rSlot) +
        readUN (idx + 1) s_orig.getMem (slotAddr s0 bSlot) =
        readUN (idx + 1) s_orig.getMem (slotAddr s0 rSlot) + boutW.toNat * 2 ^ (64 * (idx + 1)) := by
      rw [readUN_succ, readUN_succ, readUN_succ]
      have hprev : readUN idx s13.getMem (slotAddr s0 rSlot) = readUN idx s.getMem (slotAddr s0 rSlot) := by
        apply readUN_congr; intro j hj
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem hr hr (by omega) hidx (Or.inr (by omega))), hmem_pre]
      have hcur : s13.getMem (word (slotAddr s0 rSlot + 8 * idx)) = (x - y) - word bor := by
        rw [hme13, hu12.2, hsd11]; simp only [↓reduceIte, h17_10]
      rw [hprev, hcur, pow64_succ']
      have hmul : (((x - y) - word bor).toNat + y.toNat + bor) * 2 ^ (64 * idx) =
          (x.toNat + boutW.toNat * 2 ^ 64) * 2 ^ (64 * idx) := by rw [hsbb]
      nlinarith
    have hx5_12 : s12.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu12.get_eq (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp12 : s12.getReg .x3 = word SLOT_BYTES := by
      rw [hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hra13 : s13.getReg .x1 = pcAt retIdx := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
    have ha013 : s13.getReg .x10 = s_orig.getReg .x10 := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0]
    have ha113 : s13.getReg .x11 = word (slotAddr s0 rSlot) := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1]
    have ha213 : s13.getReg .x12 = s_orig.getReg .x12 := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha2]
    have ha313 : s13.getReg .x13 = word (slotAddr s0 bSlot) := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha3]
    have ha413 : s13.getReg .x14 = s_orig.getReg .x14 := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha4]
    cases m with
    | zero =>
      have heq : s12.getReg .x5 = s12.getReg .x3 := by
        rw [hx5_12, hgp12]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc13
      have hidx20 : idx + 1 = LIMBS := by omega
      have hpowM : 2 ^ (64 * LIMBS) = MOD20 := rfl
      rw [hidx20, hpowM] at hsum13
      exact ⟨s13, boutW.toNat, hbout_le, rstep.mono (by omega) (by omega), hpc13,
        hra13, ha013, ha113, ha213, ha313, ha413, hregs13, hmem13, hsum13⟩
    | succ m' =>
      have hne : s12.getReg .x5 ≠ s12.getReg .x3 := by
        rw [hx5_12, hgp12]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc13
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hsum13
      have htail13 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s13.getMem (word (slotAddr s0 rSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 rSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem hr hr hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htail j (by omega) hj2
      obtain ⟨fin, bout, hbout, rrest, hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF, hsumF⟩ :=
        ih (by omega) (by omega) s13 boutW.toNat hbout_le hpc13 hra13 (by rw [hrg13, hgp12])
          ha013 ha113 ha213 ha313 ha413
          (by rw [hrg13, hx5_12]; exact congrArg word (by omega))
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), h7_9]
              exact (word_toNat_eq'' _).symm)
          hregs13 hmem13 hsum13 htail13
      exact ⟨fin, bout, hbout, (rstep.thenDo rrest).mono (by omega) (by omega),
        hpcF, hraF, ha0F, ha1F, ha2F, ha3F, ha4F, hregsF, hmemF, hsumF⟩

private theorem udiv_bit_loop {regions : MemoryRegions} {s0 qSlot rSlot aSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions)
    (hq : qSlot < NUM_SLOTS) (hr : rSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hneQR : qSlot ≠ rSlot) (hneQA : qSlot ≠ aSlot) (hneQB : qSlot ≠ bSlot)
    (hneRA : rSlot ≠ aSlot) (hneRB : rSlot ≠ bSlot)
    (s_orig : State)
    (hb_pos : 0 < readU20 s_orig.getMem (slotAddr s0 bSlot))
    (hb_half : readU20 s_orig.getMem (slotAddr s0 bSlot) < HALF20) :
    ∀ remBits : Nat, remBits ≤ 1280 → ∀ s : State,
      s.pc = pcAt 654 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 qSlot) →
      s.getReg .x11 = word (slotAddr s0 rSlot) →
      s.getReg .x12 = word (slotAddr s0 aSlot) →
      s.getReg .x13 = word (slotAddr s0 bSlot) →
      s.getReg .x14 = BitVec.ofInt 64 ((remBits : Int) - 1) →
      LeafRegsPreserved s_orig s →
      MemOnlySlots s0 [qSlot, rSlot] s_orig s →
      readU20 s.getMem (slotAddr s0 rSlot) < readU20 s_orig.getMem (slotAddr s0 bSlot) →
      readU20 s.getMem (slotAddr s0 qSlot) * readU20 s_orig.getMem (slotAddr s0 bSlot) +
        readU20 s.getMem (slotAddr s0 rSlot) = readU20 s_orig.getMem (slotAddr s0 aSlot) / 2 ^ remBits →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (830 * remBits + 1) (830 * remBits + 1) ∧
        fin.pc = pcAt 713 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlots s0 [qSlot, rSlot] s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 qSlot) =
          readU20 s_orig.getMem (slotAddr s0 aSlot) / readU20 s_orig.getMem (slotAddr s0 bSlot) ∧
        readU20 fin.getMem (slotAddr s0 rSlot) =
          readU20 s_orig.getMem (slotAddr s0 aSlot) % readU20 s_orig.getMem (slotAddr s0 bSlot) := by
  have hL : LIMBS = 20 := rfl
  set A := readU20 s_orig.getMem (slotAddr s0 aSlot)
  set B := readU20 s_orig.getMem (slotAddr s0 bSlot)
  have hA_lt : A < MOD20 := readU20_lt _ _
  have h2H : MOD20 = 2 * HALF20 := by unfold MOD20 HALF20; rw [show (1280 : Nat) = 1 + 1279 by decide, pow_add, pow_one]
  intro remBits
  induction remBits with
  | zero =>
    intro _ s hpc hra hgp ha0 ha1 ha2 ha3 ha4 hregs hmem hrlt hinv
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 713) hpc (by decide) dec_654 (by decide)
    have hlt : BitVec.slt (s.getReg .x14) (s.getReg .x0) = true := by
      rw [ha4, show s.getReg .x0 = 0 from rfl]; decide
    simp only [hlt, ↓reduceIte] at hpc1
    rw [pow_zero, Nat.div_one] at hinv
    have hq_eq : readU20 s1.getMem (slotAddr s0 qSlot) = A / B := by
      rw [readU20_congr (fun j _ => hme1 _)]
      have : (readU20 s.getMem (slotAddr s0 qSlot) * B + readU20 s.getMem (slotAddr s0 rSlot)) / B =
          readU20 s.getMem (slotAddr s0 qSlot) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt hrlt, Nat.zero_add]
      rw [← hinv, this]
    have hr_eq : readU20 s1.getMem (slotAddr s0 rSlot) = A % B := by
      rw [readU20_congr (fun j _ => hme1 _)]
      have : (readU20 s.getMem (slotAddr s0 qSlot) * B + readU20 s.getMem (slotAddr s0 rSlot)) % B =
          readU20 s.getMem (slotAddr s0 rSlot) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
      rw [← hinv, this]
    exact ⟨s1, r1.mono (by omega) (by omega), hpc1, by rw [hrg1, hra],
      hregs.of_regEq hrg1, hmem.of_memEq hme1, hq_eq, hr_eq⟩
  | succ p ih =>
    intro hp s hpc hra hgp ha0 ha1 ha2 ha3 ha4 hregs hmem hrlt hinv
    have hp1280 : p < 1280 := by omega
    have ha4_nat : s.getReg .x14 = word p := by
      rw [ha4]; apply BitVec.eq_of_toInt_eq
      have h1 : (BitVec.ofInt 64 (((p + 1 : Nat) : Int) - 1)).toInt = (p : Int) := by
        rw [BitVec.toInt_ofInt, show ((p + 1 : Nat) : Int) - 1 = (p : Int) by push_cast; ring]
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
      have h2 : (word p).toInt = (p : Int) := by
        unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [show 2 * p < 2 ^ 64 by omega, ↓reduceIte]
      rw [h1, h2]
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 713) hpc (by decide) dec_654 (by decide)
    have hnotlt : BitVec.slt (s.getReg .x14) (s.getReg .x0) = false := by
      rw [ha4_nat, show s.getReg .x0 = 0 from rfl]
      simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
      unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [show 2 * p < 2 ^ 64 by omega, ↓reduceIte]
      change ¬((p : Int) < 0); omega
    simp only [hnotlt, Bool.false_eq_true, ↓reduceIte] at hpc1
    -- Step 1: shl q by 1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_655
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_656
    have hmem3_eq : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hu3.2, hu2.2, hme1]
    obtain ⟨sQ, coutQ, _, rshq, hpcQ, hraQ, ha0Q, ha1Q, ha2Q, ha3Q, ha4Q, hregsQ, hmemQ, hsumQ, hevenQ⟩ :=
      udiv_shl_q_loop hv hq s LIMBS (by decide) le_rfl s3 0 (by decide) hpc3
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hra])
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hgp])
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0])
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1])
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1])
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1])
        (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1])
        (by rw [hu3.get_ne (by decide), hu2.get_eq (by decide)]; rfl)
        (by rw [hu3.get_eq (by decide)]; rfl)
        (((LeafRegsPreserved.refl s).of_regEq hrg1).of_regUpdate hu2 rfl |>.of_regUpdate hu3 rfl)
        (fun a _ => hmem3_eq a) (by simp [LIMBS, readUN]) (fun h => by unfold LIMBS at h; omega)
        (fun _ _ _ => hmem3_eq _)
    -- Prove 2 * Q < MOD20 so coutQ = 0!
    have h2Q_lt : 2 * readU20 s.getMem (slotAddr s0 qSlot) + 1 < MOD20 := by
      have hQ_le : readU20 s.getMem (slotAddr s0 qSlot) ≤ A / 2 ^ (p + 1) := by
        have h1 : readU20 s.getMem (slotAddr s0 qSlot) * 1 ≤ readU20 s.getMem (slotAddr s0 qSlot) * B :=
          Nat.mul_le_mul_left _ hb_pos
        omega
      have hdiv_lt : 2 * (A / 2 ^ (p + 1)) + 1 < MOD20 := by
        have hM4 : 4 ≤ MOD20 := by
          unfold MOD20; exact Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 2 ≤ 1280)
        by_cases hp0 : p = 0
        · subst hp0; rw [pow_one]
          have : 2 * (A / 2) ≤ A := Nat.mul_div_le A 2
          omega
        · have h4le : 4 ≤ 2 ^ (p + 1) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 4 * (A / 2 ^ (p + 1)) ≤ A :=
            (Nat.mul_le_mul_right _ h4le).trans (Nat.mul_div_le A (2 ^ (p + 1)))
          omega
      omega
    have hQ_eq : readU20 sQ.getMem (slotAddr s0 qSlot) = 2 * readU20 s.getMem (slotAddr s0 qSlot) := by
      have hltQ := readU20_lt sQ.getMem (slotAddr s0 qSlot)
      have hcout0 : coutQ = 0 := by
        by_contra hne; have : 1 ≤ coutQ := by omega
        have : MOD20 ≤ coutQ * MOD20 := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [hcout0, Nat.zero_mul, Nat.add_zero] at hsumQ; exact hsumQ
    -- Step 2: extract bit p of a (idx 666..672)
    obtain ⟨sb1, rb1, hpcb1, hub1⟩ := exec_srli (regions := regions) hpcQ (by decide) dec_666
    obtain ⟨sb2, rb2, hpcb2, hub2⟩ := exec_slli (regions := regions) hpcb1 (by decide) dec_667
    obtain ⟨sb3, rb3, hpcb3, hub3⟩ := exec_add (regions := regions) hpcb2 (by decide) dec_668
    have hp64 : p / 64 < LIMBS := by unfold LIMBS; omega
    have h28_b1 : sb1.getReg .x28 = word (p / 64) := by
      rw [hub1.get_eq (by decide), ha4Q, ha4_nat]
      apply BitVec.eq_of_toNat_eq; unfold word
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [show p % 2 ^ 64 = p by omega, show (p / 64) % 2 ^ 64 = p / 64 by omega, Nat.shiftRight_eq_div_pow]
    have h28_b2 : sb2.getReg .x28 = word (8 * (p / 64)) := by
      rw [hub2.get_eq (by decide), h28_b1]
      apply BitVec.eq_of_toNat_eq; unfold word
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [show (p / 64) % 2 ^ 64 = p / 64 by omega, show (8 * (p / 64)) % 2 ^ 64 = 8 * (p / 64) by omega]
      simp [Nat.shiftLeft_eq]; omega
    have haA : sb3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * (p / 64)) := by
      rw [add_sext_zero, hub3.get_eq (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide),
          ha2Q, ha2, h28_b2, word_add_nat]
    obtain ⟨sb4, rb4, hpcb4, hub4⟩ := exec_ld hpcb3 (by decide) dec_669 haA
      (hv.limb_inMem ha hp64) (hv.limb_aligned _ _) (hv.perm aSlot ha (p / 64) hp64).1
    obtain ⟨sb5, rb5, hpcb5, hub5⟩ := exec_andi (regions := regions) hpcb4 (by decide) dec_670
    obtain ⟨sb6, rb6, hpcb6, hub6⟩ := exec_srl (regions := regions) hpcb5 (by decide) dec_671
    obtain ⟨sb7, rb7, hpcb7, hub7⟩ := exec_andi (regions := regions) hpcb6 (by decide) dec_672
    obtain ⟨sb8, rb8, hpcb8, hub8⟩ := exec_addi (regions := regions) hpcb7 (by decide) dec_673
    have rbit := rb1.thenDo rb2 |>.thenDo rb3 |>.thenDo rb4 |>.thenDo rb5 |>.thenDo rb6 |>.thenDo rb7 |>.thenDo rb8
    have hmem_b8 : ∀ a, sb8.getMem a = sQ.getMem a := fun a => by
      rw [hub8.2, hub7.2, hub6.2, hub5.2, hub4.2, hub3.2, hub2.2, hub1.2]
    have hmemQ_all : MemOnlySlots s0 [qSlot, rSlot] s_orig sQ :=
      hmem.trans (MemOnlySlots.of_slot (by simp) hmemQ)
    have h29_b4 : sb4.getReg .x29 = s_orig.getMem (word (slotAddr s0 aSlot + 8 * (p / 64))) := by
      rw [hub4.get_eq (by decide), hub3.2, hub2.2, hub1.2]
      exact hmemQ_all _ (fun sl hsl j2 hj2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
        rcases hsl with rfl | rfl
        · exact slot_addr_ne hv.inMem ha hq hp64 hj2 (Or.inl hneQA.symm)
        · exact slot_addr_ne hv.inMem ha hr hp64 hj2 (Or.inl hneRA.symm))
    have h30_b5 : sb5.getReg .x30 = word (p % 64) := by
      rw [hub5.get_eq (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide),
          hub2.get_ne (by decide), hub1.get_ne (by decide), ha4Q, ha4_nat]
      apply BitVec.eq_of_toNat_eq; unfold word
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (signExtend12 (63#12)).toNat = 63 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    set bit := (A / 2 ^ p) % 2
    have hbit_le : bit ≤ 1 := by omega
    have h7_b7 : sb7.getReg .x7 = word bit := by
      rw [hub7.get_eq (by decide), hub6.get_eq (by decide), hub5.get_ne (by decide), h29_b4, h30_b5,
          show signExtend12 (1#12) = (1 : Word) from rfl]
      have hsh : (word (p % 64)).toNat % 64 = p % 64 := by
        unfold word; rw [BitVec.toNat_ofNat, show (p % 64) % 2 ^ 64 = p % 64 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hsh]
      apply BitVec.eq_of_toNat_eq
      rw [← extract_bit_eq s_orig.getMem (slotAddr s0 aSlot) p hp1280]
      unfold word; rw [BitVec.toNat_ofNat, show bit % 2 ^ 64 = bit by omega]
    -- Step 3: shl r by 1 with carry-in `bit`
    have hregs_b8 : LeafRegsPreserved sQ sb8 :=
      ((((((((LeafRegsPreserved.refl sQ).of_regUpdate hub1 rfl).of_regUpdate hub2 rfl).of_regUpdate hub3 rfl).of_regUpdate hub4 rfl).of_regUpdate hub5 rfl).of_regUpdate hub6 rfl).of_regUpdate hub7 rfl).of_regUpdate hub8 rfl
    obtain ⟨sR, coutR, _, rshr, hpcR, hraR, ha0R, ha1R, ha2R, ha3R, ha4R, hregsR, hmemR, hsumR⟩ :=
      udiv_shl_r_loop hv hr sQ bit hbit_le LIMBS (by decide) le_rfl sb8 bit hbit_le hpcb8
        (by rw [hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide),
                hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), hraQ])
        (by rw [hregs_b8.1, hregsQ.1, hgp])
        (by rw [hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide),
                hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide)])
        (by rw [hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide),
                hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), ha1Q, ha1])
        (by rw [hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide),
                hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide)])
        (by rw [hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide),
                hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide)])
        (by rw [hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide),
                hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide)])
        (by rw [hub8.get_eq (by decide)]; rfl)
        (by rw [hub8.get_ne (by decide), h7_b7])
        hregs_b8 (fun a _ => hmem_b8 a) (by simp [LIMBS, readUN]) (fun _ _ _ => hmem_b8 _)
    have hrQ_eq : readU20 sQ.getMem (slotAddr s0 rSlot) = readU20 s.getMem (slotAddr s0 rSlot) :=
      hmemQ.readU20_other hv.inMem hq hr hneQR.symm
    have h2R_lt : 2 * readU20 s.getMem (slotAddr s0 rSlot) + bit < MOD20 := by omega
    have hR_eq : readU20 sR.getMem (slotAddr s0 rSlot) = 2 * readU20 s.getMem (slotAddr s0 rSlot) + bit := by
      rw [hrQ_eq] at hsumR
      have hcout0 : coutR = 0 := by
        by_contra hne; have : 1 ≤ coutR := by omega
        have : MOD20 ≤ coutR * MOD20 := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [hcout0, Nat.zero_mul, Nat.add_zero] at hsumR; exact hsumR
    have hQ_sR : readU20 sR.getMem (slotAddr s0 qSlot) = 2 * readU20 s.getMem (slotAddr s0 qSlot) := by
      rw [hmemR.readU20_other hv.inMem hr hq hneQR, hQ_eq]
    have hmemR_all : MemOnlySlots s0 [qSlot, rSlot] s_orig sR :=
      hmemQ_all.trans (MemOnlySlots.of_slot (by simp) hmemR)
    have hB_sR : readU20 sR.getMem (slotAddr s0 bSlot) = B :=
      hmemR_all.readU20_other hv.inMem hb (by simp [hq, hr]) (by simp [hneQB.symm, hneRB.symm])
    -- Step 4: compare r vs b (idx 683..692)
    obtain ⟨sc0, rc0, hpcc0, huc0⟩ := exec_addi (regions := regions) hpcR (by decide) dec_683
    obtain ⟨sC, rcmp, hpcC, hraC, ha0C, ha1C, ha2C, ha3C, ha4C, hregsC, hmemC⟩ :=
      udiv_cmp_loop hv hr hb sR LIMBS le_rfl sc0 hpcc0
        (by rw [huc0.get_ne (by decide), hraR])
        (by rw [huc0.get_ne (by decide), ha0R])
        (by rw [huc0.get_ne (by decide), ha1R])
        (by rw [huc0.get_ne (by decide), ha2R])
        (by rw [huc0.get_ne (by decide), ha3R, ha3Q, ha3])
        (by rw [huc0.get_ne (by decide), ha4R])
        (by rw [huc0.get_eq (by decide), show sR.getReg .x0 = 0 from rfl]; decide)
        ((LeafRegsPreserved.refl sR).of_regUpdate huc0 rfl) (fun a => huc0.2 a)
    have hdiv_step : 2 * (A / 2 ^ (p + 1)) + bit = A / 2 ^ p := by
      dsimp only [bit]
      rw [pow_succ', Nat.mul_comm 2 (2 ^ p), ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (A / 2 ^ p) 2
      omega
    have htot_R : readU20 sR.getMem (slotAddr s0 qSlot) * B + readU20 sR.getMem (slotAddr s0 rSlot) = A / 2 ^ p := by
      rw [hQ_sR, hR_eq]
      nlinarith [hinv, hdiv_step]
    have rpre_C : BoundedRuns regions RiscvArtifact.image s sC 560 560 :=
      (r1.thenDo r2 |>.thenDo r3 |>.thenDo rshq |>.thenDo rbit |>.thenDo rshr |>.thenDo rc0 |>.thenDo rcmp).mono (by omega) (by omega)
    have hregsC_all : LeafRegsPreserved s_orig sC := (hregs.trans hregsQ).trans (hregsR.trans hregsC)
    have hmemC_all : MemOnlySlots s0 [qSlot, rSlot] s_orig sC := hmemR_all.of_memEq hmemC
    rw [show readUN LIMBS sR.getMem (slotAddr s0 rSlot) = readU20 sR.getMem (slotAddr s0 rSlot) from rfl,
        show readUN LIMBS sR.getMem (slotAddr s0 bSlot) = B from hB_sR] at hpcC
    by_cases hltB : readU20 sR.getMem (slotAddr s0 rSlot) < B
    · simp only [hltB, ↓reduceIte] at hpcC
      obtain ⟨sn1, rn1, hpcn1, hun1⟩ := exec_addi (regions := regions) hpcC (by decide) dec_711
      obtain ⟨sn2, rn2, hpcn2, hun2⟩ := exec_jal (regions := regions) (tgtIdx := 654) hpcn1 (by decide) dec_712 (by decide)
      have ha4_next : sn2.getReg .x14 = BitVec.ofInt 64 ((p : Int) - 1) := by
        rw [hun2.get_ne (by decide), hun1.get_eq (by decide), ha4C, ha4R, ha4Q, ha4_nat]
        apply BitVec.eq_of_toInt_eq
        have hword : (word p).toInt = (p : Int) := by
          unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [show 2 * p < 2 ^ 64 by omega, ↓reduceIte]
        rw [BitVec.toInt_add, hword, show (signExtend12 (4095#12)).toInt = -1 from by decide, BitVec.toInt_ofInt]
        congr 1
      have hmem_n2 : ∀ a, sn2.getMem a = sR.getMem a := fun a => by rw [hun2.2, hun1.2, hmemC]
      obtain ⟨fin, rrest, hpcF, hraF, hregsF, hmemF, hqF, hrF⟩ :=
        ih (by omega) sn2 hpcn2
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hraC])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hregsC_all.1, ← hregs.1, hgp])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), ha0C, ha0R, ha0Q])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), ha1C])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), ha2C, ha2R, ha2Q, ha2])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), ha3C])
          ha4_next ((hregsC_all.of_regUpdate hun1 rfl).of_regUpdate hun2 rfl)
          ((hmemC_all.of_memEq hun1.2).of_memEq hun2.2)
          (by rw [readU20_congr (fun j _ => hmem_n2 _)]; exact hltB)
          (by rw [readU20_congr (fun j _ => hmem_n2 _), readU20_congr (fun j _ => hmem_n2 _)]; exact htot_R)
      exact ⟨fin, (rpre_C.thenDo rn1 |>.thenDo rn2 |>.thenDo rrest).mono (by omega) (by omega),
        hpcF, hraF, hregsF, hmemF, hqF, hrF⟩
    · simp only [hltB, ↓reduceIte] at hpcC
      have hgeB : B ≤ readU20 sR.getMem (slotAddr s0 rSlot) := Nat.le_of_not_lt hltB
      obtain ⟨ss0, rs0, hpcs0, hus0⟩ := exec_addi (regions := regions) hpcC (by decide) dec_693
      obtain ⟨ss1, rs1, hpcs1, hus1⟩ := exec_addi (regions := regions) hpcs0 (by decide) dec_694
      have hmem_s1 : ∀ a, ss1.getMem a = sC.getMem a := fun a => by rw [hus1.2, hus0.2]
      obtain ⟨sS, bout, _, rsub, hpcS, hraS, ha0S, ha1S, ha2S, ha3S, ha4S, hregsS, hmemS, hsumS⟩ :=
        udiv_sub_loop hv hr hb hneRB sC LIMBS (by decide) le_rfl ss1 0 (by decide) hpcs1
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide), hraC])
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide), hregsC_all.1, ← hregs.1, hgp])
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide)])
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide), ha1C])
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide)])
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide), ha3C])
          (by rw [hus1.get_ne (by decide), hus0.get_ne (by decide)])
          (by rw [hus1.get_ne (by decide), hus0.get_eq (by decide)]; rfl)
          (by rw [hus1.get_eq (by decide)]; rfl)
          (((LeafRegsPreserved.refl sC).of_regUpdate hus0 rfl).of_regUpdate hus1 rfl)
          (fun a _ => hmem_s1 a) (by simp [LIMBS, readUN]) (fun _ _ _ => hmem_s1 _)
      have hR_sub : readU20 sS.getMem (slotAddr s0 rSlot) = readU20 sR.getMem (slotAddr s0 rSlot) - B := by
        rw [readU20_congr (fun j _ => hmemC _), readU20_congr (fun j _ => hmemC _), hB_sR] at hsumS
        have hltS := readU20_lt sS.getMem (slotAddr s0 rSlot)
        have hltR := readU20_lt sR.getMem (slotAddr s0 rSlot)
        have hbout0 : bout = 0 := by
          by_contra hne; have : 1 ≤ bout := by omega
          have : MOD20 ≤ bout * MOD20 := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hbout0, Nat.zero_mul, Nat.add_zero] at hsumS; omega
      -- Set bit 0 of q (idx 708..710)
      have ha0S_eq : sS.getReg .x10 = word (slotAddr s0 qSlot) := by rw [ha0S, ha0C, ha0R, ha0Q]
      have hqA0 : sS.getReg .x10 + signExtend12 (0#12) = word (slotAddr s0 qSlot + 8 * 0) := by
        rw [add_sext_zero, ha0S_eq]; simp
      obtain ⟨sq1, rq1, hpcq1, huq1⟩ := exec_ld hpcS (by decide) dec_708 hqA0
        (hv.limb_inMem hq (j := 0) (by decide)) (hv.limb_aligned _ _) (hv.perm qSlot hq 0 (by decide)).1
      obtain ⟨sq2, rq2, hpcq2, huq2⟩ := exec_ori (regions := regions) hpcq1 (by decide) dec_709
      have hqA2 : sq2.getReg .x10 + signExtend12 (0#12) = word (slotAddr s0 qSlot + 8 * 0) := by
        rw [huq2.get_ne (by decide), huq1.get_ne (by decide), hqA0]
      obtain ⟨sq3, rq3, hpcq3, hrgq3, hsdq3⟩ := exec_sd hpcq2 (by decide) dec_710 hqA2
        (hv.limb_inMem hq (j := 0) (by decide)) (hv.limb_aligned _ _) (hv.perm qSlot hq 0 (by decide)).2
      obtain ⟨sn1, rn1, hpcn1, hun1⟩ := exec_addi (regions := regions) hpcq3 (by decide) dec_711
      obtain ⟨sn2, rn2, hpcn2, hun2⟩ := exec_jal (regions := regions) (tgtIdx := 654) hpcn1 (by decide) dec_712 (by decide)
      have hmemS_all : MemOnlySlots s0 [qSlot, rSlot] s_orig sS :=
        hmemC_all.trans (MemOnlySlots.of_slot (by simp) hmemS)
      have hmemN2_all : MemOnlySlots s0 [qSlot, rSlot] s_orig sn2 :=
        ((((hmemS_all.of_memEq huq1.2).of_memEq huq2.2).of_sd (by simp) (j := 0) (by decide) hsdq3).of_memEq hun1.2).of_memEq hun2.2
      have hR_n2 : readU20 sn2.getMem (slotAddr s0 rSlot) = readU20 sR.getMem (slotAddr s0 rSlot) - B := by
        have : readU20 sn2.getMem (slotAddr s0 rSlot) = readU20 sS.getMem (slotAddr s0 rSlot) := by
          apply readU20_congr; intro j hj
          rw [hun2.2, hun1.2, hsdq3, ite_eq_right (slot_addr_ne hv.inMem hr hq hj (by decide) (Or.inl hneQR.symm)),
              huq2.2, huq1.2]
        rw [this, hR_sub]
      have hQ_n2 : readU20 sn2.getMem (slotAddr s0 qSlot) = 2 * readU20 s.getMem (slotAddr s0 qSlot) + 1 := by
        have hq0_same : sS.getMem (word (slotAddr s0 qSlot)) = sQ.getMem (word (slotAddr s0 qSlot)) := by
          rw [hmemS _ (fun j2 hj2 => by
                rw [show slotAddr s0 qSlot = slotAddr s0 qSlot + 8 * 0 by omega]
                exact slot_addr_ne hv.inMem hq hr (by decide) hj2 (Or.inl hneQR)),
              hmemC, hmemR _ (fun j2 hj2 => by
                rw [show slotAddr s0 qSlot = slotAddr s0 qSlot + 8 * 0 by omega]
                exact slot_addr_ne hv.inMem hq hr (by decide) hj2 (Or.inl hneQR))]
        have hq0_even : (sS.getMem (word (slotAddr s0 qSlot))).toNat % 2 = 0 := by rw [hq0_same]; exact hevenQ
        have hq_sS : readU20 sS.getMem (slotAddr s0 qSlot) = 2 * readU20 s.getMem (slotAddr s0 qSlot) := by
          rw [hmemS.readU20_other hv.inMem hr hq hneQR, readU20_congr (fun j _ => hmemC _), hQ_sR]
        have hor1 : ((sS.getMem (word (slotAddr s0 qSlot))) ||| signExtend12 (1#12)).toNat =
            (sS.getMem (word (slotAddr s0 qSlot))).toNat + 1 := by
          rw [show signExtend12 (1#12) = (1 : Word) from rfl, BitVec.toNat_or, show (1 : Word).toNat = 1 from rfl]
          have hdiv : (sS.getMem (word (slotAddr s0 qSlot))).toNat =
              2 * ((sS.getMem (word (slotAddr s0 qSlot))).toNat / 2) := by omega
          conv_lhs => rw [hdiv]
          have h2n : ∀ n : Nat, (2 * n) ||| 1 = 2 * n + 1 := by
            intro n; apply Nat.eq_of_testBit_eq; intro idx_b; rw [Nat.testBit_or]
            cases idx_b with
            | zero => simp [Nat.testBit_zero]
            | succ k' =>
              rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
              simp [show (2 * n) / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]
          rw [h2n]; omega
        unfold readU20 readUN at hq_sS ⊢
        rw [show LIMBS = 1 + 19 by rfl, Finset.sum_range_add, Finset.sum_range_add] at hq_sS ⊢
        simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one] at hq_sS ⊢
        have htail_eq : ∑ x ∈ Finset.range 19, (sn2.getMem (word (slotAddr s0 qSlot + 8 * (1 + x)))).toNat * 2 ^ (64 * (1 + x)) =
            ∑ x ∈ Finset.range 19, (sS.getMem (word (slotAddr s0 qSlot + 8 * (1 + x)))).toNat * 2 ^ (64 * (1 + x)) := by
          apply Finset.sum_congr rfl; intro j hj
          have hj' : 1 + j < LIMBS := by have := Finset.mem_range.mp hj; unfold LIMBS; omega
          rw [hun2.2, hun1.2, hsdq3, ite_eq_right (slot_addr_ne hv.inMem hq hq hj' (by decide) (Or.inr (by omega))),
              huq2.2, huq1.2]
        have hhead_eq : (sn2.getMem (word (slotAddr s0 qSlot))).toNat = (sS.getMem (word (slotAddr s0 qSlot))).toNat + 1 := by
          rw [hun2.2, hun1.2, show slotAddr s0 qSlot = slotAddr s0 qSlot + 8 * 0 by omega, hsdq3]
          simp only [↓reduceIte, huq2.get_eq (by decide), huq1.get_eq (by decide), Nat.mul_zero, Nat.add_zero]
          exact hor1
        rw [htail_eq, hhead_eq]; omega
      have hregsN2_all : LeafRegsPreserved s_orig sn2 :=
        ((((((hregsC_all.trans hregsS).of_regUpdate huq1 rfl).of_regUpdate huq2 rfl).of_regEq hrgq3).of_regUpdate hun1 rfl).of_regUpdate hun2 rfl)
      have ha4_next : sn2.getReg .x14 = BitVec.ofInt 64 ((p : Int) - 1) := by
        rw [hun2.get_ne (by decide), hun1.get_eq (by decide), hrgq3, huq2.get_ne (by decide),
            huq1.get_ne (by decide), ha4S, ha4C, ha4R, ha4Q, ha4_nat]
        apply BitVec.eq_of_toInt_eq
        have hword : (word p).toInt = (p : Int) := by
          unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [show 2 * p < 2 ^ 64 by omega, ↓reduceIte]
        rw [BitVec.toInt_add, hword, show (signExtend12 (4095#12)).toInt = -1 from by decide, BitVec.toInt_ofInt]
        congr 1
      obtain ⟨fin, rrest, hpcF, hraF, hregsF, hmemF, hqF, hrF⟩ :=
        ih (by omega) sn2 hpcn2
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hrgq3, huq2.get_ne (by decide), huq1.get_ne (by decide), hraS])
          (by rw [hregsN2_all.1, ← hregs.1, hgp])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hrgq3, huq2.get_ne (by decide), huq1.get_ne (by decide), ha0S_eq])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hrgq3, huq2.get_ne (by decide), huq1.get_ne (by decide), ha1S])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hrgq3, huq2.get_ne (by decide), huq1.get_ne (by decide), ha2S, ha2C, ha2R, ha2Q, ha2])
          (by rw [hun2.get_ne (by decide), hun1.get_ne (by decide), hrgq3, huq2.get_ne (by decide), huq1.get_ne (by decide), ha3S])
          ha4_next hregsN2_all hmemN2_all
          (by rw [hR_n2]; omega)
          (by rw [hQ_n2, hR_n2, Nat.add_mul, Nat.one_mul]; rw [hQ_sR] at htot_R; omega)
      have rpost : BoundedRuns regions RiscvArtifact.image sC sn2 270 270 :=
        (rs0.thenDo rs1 |>.thenDo rsub |>.thenDo rq1 |>.thenDo rq2 |>.thenDo rq3 |>.thenDo rn1 |>.thenDo rn2).mono (by omega) (by omega)
      exact ⟨fin, (rpre_C.thenDo rpost |>.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hqF, hrF⟩

theorem udiv20_spec {regions : MemoryRegions} {s0 qSlot rSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions)
    (hq : qSlot < NUM_SLOTS) (hr : rSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hneQR : qSlot ≠ rSlot) (hneQA : qSlot ≠ aSlot) (hneQB : qSlot ≠ bSlot)
    (hneRA : rSlot ≠ aSlot) (hneRB : rSlot ≠ bSlot)
    (hret : retIdx < 2 ^ 40)
    (hb_pos : 0 < readU20 s.getMem (slotAddr s0 bSlot))
    (hb_half : readU20 s.getMem (slotAddr s0 bSlot) < HALF20)
    (hpc : s.pc = pcAt 646) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 qSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 rSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 aSlot))
    (ha3 : s.getReg .x13 = word (slotAddr s0 bSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 1070000 1070000 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlots s0 [qSlot, rSlot] s fin ∧
      readU20 fin.getMem (slotAddr s0 qSlot) =
        readU20 s.getMem (slotAddr s0 aSlot) / readU20 s.getMem (slotAddr s0 bSlot) ∧
      readU20 fin.getMem (slotAddr s0 rSlot) =
        readU20 s.getMem (slotAddr s0 aSlot) % readU20 s.getMem (slotAddr s0 bSlot) := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_646
  obtain ⟨s2, rz, hpc2, hra2, ha02, ha12, ha22, ha32, hregs2, hmem2, huq2, hur2⟩ :=
    udiv_zero_loop hv hq hr hneQR s LIMBS (by decide) le_rfl s1 hpc1
      (by rw [hu0.get_ne (by decide), hra])
      (by rw [hu0.get_ne (by decide), hgp])
      (by rw [hu0.get_ne (by decide), ha0])
      (by rw [hu0.get_ne (by decide), ha1])
      (by rw [hu0.get_ne (by decide)])
      (by rw [hu0.get_ne (by decide)])
      (by rw [hu0.get_eq (by decide)]; rfl)
      ((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl)
      (fun a _ => hu0.2 a) (fun _ h => False.elim (by omega)) (fun _ h => False.elim (by omega))
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_653
  obtain ⟨mid, rlp, hpcM, hraM, hregsM, hmemM, hqM, hrM⟩ :=
    udiv_bit_loop hv hq hr ha hb hneQR hneQA hneQB hneRA hneRB s hb_pos hb_half 1280 le_rfl s3 hpc3
      (by rw [hu3.get_ne (by decide), hra2])
      (by rw [hu3.get_ne (by decide), hregs2.1, hgp])
      (by rw [hu3.get_ne (by decide), ha02])
      (by rw [hu3.get_ne (by decide), ha12])
      (by rw [hu3.get_ne (by decide), ha22, ha2])
      (by rw [hu3.get_ne (by decide), ha32, ha3])
      (by rw [hu3.get_eq (by decide), show s2.getReg .x0 = 0 from rfl]; decide)
      (hregs2.of_regUpdate hu3 rfl) (hmem2.of_memEq hu3.2)
      (by rw [readU20_congr (fun j _ => hu3.2 _), hur2]; exact hb_pos)
      (by rw [readU20_congr (fun j _ => hu3.2 _), readU20_congr (fun j _ => hu3.2 _), huq2, hur2]
          simp only [Nat.zero_mul, Nat.add_zero]
          exact (Nat.div_eq_of_lt (readU20_lt s.getMem (slotAddr s0 aSlot))).symm)
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_713 hraM
  exact ⟨fin, (r0.thenDo rz |>.thenDo r3 |>.thenDo rlp |>.thenDo rret).mono (by unfold LIMBS; omega) (by unfold LIMBS; omega),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF,
    by rw [readU20_congr (fun j _ => hmeF _)]; exact hqM,
    by rw [readU20_congr (fun j _ => hmeF _)]; exact hrM⟩

end HermiteSVP.LLL12
