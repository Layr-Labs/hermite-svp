import Submission.BigInt20Core

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- Helper lemmas for opaque-state stepping in BigInt20 subroutines
-- ============================================================================

def isCalleeSaved : Reg → Bool
  | .x3 | .x4 | .x8 | .x9 | .x18 | .x19 | .x20 | .x21
  | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

theorem LeafRegsPreserved.of_regUpdate {s0 s1 s2 : State} {rd : Reg} {val : Word}
    (hpre : LeafRegsPreserved s0 s1) (hupd : RegUpdate s1 s2 rd val)
    (hscratch : isCalleeSaved rd = false) : LeafRegsPreserved s0 s2 := by
  have hne : ∀ r, isCalleeSaved r = true → r ≠ rd := by
    intro r hr heq; subst heq; simp [hr] at hscratch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hupd.get_ne (hne .x3 rfl)]; exact hpre.1
  · rw [hupd.get_ne (hne .x4 rfl)]; exact hpre.2.1
  · rw [hupd.get_ne (hne .x8 rfl)]; exact hpre.2.2.1
  · rw [hupd.get_ne (hne .x9 rfl)]; exact hpre.2.2.2.1
  · rw [hupd.get_ne (hne .x18 rfl)]; exact hpre.2.2.2.2.1
  · rw [hupd.get_ne (hne .x19 rfl)]; exact hpre.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x20 rfl)]; exact hpre.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x21 rfl)]; exact hpre.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x22 rfl)]; exact hpre.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x23 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x24 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x25 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x26 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x27 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem LeafRegsPreserved.of_regEq {s0 s1 s2 : State}
    (hpre : LeafRegsPreserved s0 s1) (heq : ∀ r, s2.getReg r = s1.getReg r) :
    LeafRegsPreserved s0 s2 :=
  ⟨(heq _).trans hpre.1, (heq _).trans hpre.2.1, (heq _).trans hpre.2.2.1,
   (heq _).trans hpre.2.2.2.1, (heq _).trans hpre.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem MemOnlySlot.of_memEq {s0 slot : Nat} {s_orig s1 s2 : State}
    (h : MemOnlySlot s0 slot s_orig s1) (heq : ∀ a, s2.getMem a = s1.getMem a) :
    MemOnlySlot s0 slot s_orig s2 :=
  fun a ha => (heq a).trans (h a ha)

theorem MemOnlySlot.of_sd {s0 slot j : Nat} {s_orig s1 s2 : State} {v : Word}
    (h : MemOnlySlot s0 slot s_orig s1) (hj : j < LIMBS)
    (hsd : ∀ a, s2.getMem a = if a = word (slotAddr s0 slot + 8 * j) then v else s1.getMem a) :
    MemOnlySlot s0 slot s_orig s2 :=
  fun a ha => by rw [hsd a, ite_eq_right (fun heq => absurd heq (ha j hj))]; exact h a ha

theorem word_add_nat (a b : Nat) : word a + word b = word (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem add_sext_zero (x : Word) : x + signExtend12 (0#12) = x := by
  change x + 0#64 = x; exact BitVec.add_zero x

theorem add_sext_8 (n : Nat) : word (8 * n) + signExtend12 (8#12) = word (8 * (n + 1)) := by
  rw [show signExtend12 (8#12) = word 8 from rfl, word_add_nat]
  exact congrArg word (by omega)

theorem word_8_ne_slotBytes {m : Nat} (hm : m < LIMBS) : word (8 * m) ≠ word SLOT_BYTES := by
  intro eq
  have h := congrArg BitVec.toNat eq
  unfold word SLOT_BYTES LIMBS at *
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at h
  omega

-- ============================================================================
-- 1. zero20 (idx 528..533)
-- ============================================================================

private theorem zero20_loop {regions : MemoryRegions} {s0 dstSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ s : State,
      s.pc = pcAt 529 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      (∀ j < LIMBS - k, s.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (4 * k) (4 * k) ∧
        fin.pc = pcAt 533 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        ∀ j < LIMBS, fin.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s hpc hra hgp ha0 hx5 hregs hmem hdone
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_529
    have hr7 : s1.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha0, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hrg2, hsd2⟩ := exec_sd hpc1 (by decide) dec_530 hr7
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_531
    obtain ⟨s4, r4, hpc4, hrg4, hme4⟩ := exec_bne (regions := regions) (tgtIdx := 529) hpc3 (by decide) dec_532 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4
    have hx5_3 : s3.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu3.get_eq (by decide), hrg2 .x5, hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp3 : s3.getReg .x3 = word SLOT_BYTES := by
      rw [hu3.get_ne (by decide), hrg2 .x3, hu1.get_ne (by decide), hgp]
    have hregs4 : LeafRegsPreserved s_orig s4 :=
      (((hregs.of_regUpdate hu1 rfl).of_regEq hrg2).of_regUpdate hu3 rfl).of_regEq hrg4
    have hra4 : s4.getReg .x1 = pcAt retIdx := by
      rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hra]
    have hmem4 : MemOnlySlot s0 dstSlot s_orig s4 :=
      (((hmem.of_memEq hu1.2).of_sd hidx hsd2).of_memEq hu3.2).of_memEq hme4
    have hdone4 : ∀ j < idx + 1, s4.getMem (word (slotAddr s0 dstSlot + 8 * j)) = 0 := by
      intro j hj
      rw [hme4, hu3.2, hsd2]
      by_cases heq : j = idx
      · subst j; rw [if_pos rfl]; rfl
      · rw [if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr heq)), hu1.2]
        exact hdone j (by omega)
    cases m with
    | zero =>
      have heq : s3.getReg .x5 = s3.getReg .x3 := by
        rw [hx5_3, hgp3]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc4
      exact ⟨s4, rstep.mono (by omega) (by omega), hpc4, hra4, hregs4, hmem4,
        fun j hj => hdone4 j (by omega)⟩
    | succ m' =>
      have hne : s3.getReg .x5 ≠ s3.getReg .x3 := by
        rw [hx5_3, hgp3]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc4
      have hgp4 : s4.getReg .x3 = word SLOT_BYTES := by rw [hrg4, hgp3]
      have ha04 : s4.getReg .x10 = word (slotAddr s0 dstSlot) := by
        rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha0]
      have hx5_4 : s4.getReg .x5 = word (8 * (LIMBS - (m' + 1))) := by
        rw [hrg4, hx5_3]; exact congrArg word (by omega)
      obtain ⟨fin, rrest, hpcF, hraF, hregsF, hmemF, hdoneF⟩ :=
        ih (by omega) (by omega) s4 hpc4 hra4 hgp4 ha04 hx5_4 hregs4 hmem4
          (fun j hj => hdone4 j (by omega))
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hdoneF⟩

theorem zero20_spec {regions : MemoryRegions} {s0 dstSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 528) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 82 82 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      readU20 fin.getMem (slotAddr s0 dstSlot) = 0 ∧
      readS20 fin.getMem (slotAddr s0 dstSlot) = 0 := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_528
  obtain ⟨mid, rlp, hpcM, hraM, hregsM, hmemM, hdoneM⟩ :=
    zero20_loop hv hdst s LIMBS (by decide) le_rfl s1 hpc1
      (by rw [hu0.get_ne (by decide), hra])
      (by rw [hu0.get_ne (by decide), hgp])
      (by rw [hu0.get_ne (by decide), ha0])
      (by rw [hu0.get_eq (by decide)]; rfl)
      ((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl)
      (fun a _ => hu0.2 a) (fun _ h => False.elim (by omega))
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_533 hraM
  have hu : readU20 fin.getMem (slotAddr s0 dstSlot) = 0 := by
    unfold readU20 readUN
    apply Finset.sum_eq_zero; intro j hj
    rw [hmeF, hdoneM j (Finset.mem_range.mp hj)]; simp
  have hs : readS20 fin.getMem (slotAddr s0 dstSlot) = 0 := by
    rw [readS20_eq_readU20, hu, if_pos (by unfold HALF20; positivity)]; rfl
  exact ⟨fin, (r0.thenDo rlp |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hu, hs⟩

-- ============================================================================
-- 2. set_i64 (idx 534..541): sign-extends 64-bit signed word `a1` into `dstSlot`
-- ============================================================================

private theorem signExt_limbs_eq (v : Word) :
    let ext := BitVec.sshiftRight v 63
    decodeSigned LIMBS (fun j => if j = 0 then v else ext) = v.toInt := by
  dsimp only
  have hlo64 : -(2 : Int) ^ 63 ≤ v.toInt := BitVec.le_toInt (x := v)
  have hhi64 : v.toInt < (2 : Int) ^ 63 := BitVec.toInt_lt (x := v)
  have h2 : (2 : Int) ^ 63 ≤ (2 : Int) ^ (64 * LIMBS - 1) :=
    pow_le_pow_right₀ (by decide) (by unfold LIMBS; omega)
  have hv_lo : -(2 : Int) ^ (64 * LIMBS - 1) ≤ v.toInt := by omega
  have hv_hi : v.toInt < (2 : Int) ^ (64 * LIMBS - 1) := by omega
  have hlimb : (fun j => if j = 0 then v else BitVec.sshiftRight v 63) = signedLimb v.toInt := by
    funext j
    cases j with
    | zero =>
      simp only [↓reduceIte, signedLimb, BitVec.ofInt_toInt]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, signedLimb]
      have hdiv : v.toInt / (2 : Int) ^ (64 * (k + 1)) = if v.toInt < 0 then -1 else 0 := by
        have hpow : (2 : Int) ^ 64 ≤ (2 : Int) ^ (64 * (k + 1)) :=
          pow_le_pow_right₀ (by decide) (by omega)
        have h63 : (2 : Int) ^ 63 < (2 : Int) ^ 64 := by decide
        split_ifs with hneg
        · have hdecomp : v.toInt = (v.toInt + (2 : Int) ^ (64 * (k + 1))) + (-1) * (2 : Int) ^ (64 * (k + 1)) := by ring
          rw [hdecomp, Int.add_mul_ediv_right _ _ (by positivity),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [hdiv]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight]
      split_ifs with hneg
      · have hsh : v.toInt >>> 63 = -1 := by
          rw [Int.shiftRight_eq_div_pow]
          have hdecomp : v.toInt = (v.toInt + ((2 ^ 63 : Nat) : Int)) + (-1) * ((2 ^ 63 : Nat) : Int) := by ring
          rw [hdecomp, Int.add_mul_ediv_right _ _ (by decide),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        rw [hsh]; rfl
      · have hsh : v.toInt >>> 63 = 0 := by
          rw [Int.shiftRight_eq_div_pow]; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [hsh]; rfl
  rw [hlimb]
  exact decodeSigned_signedLimb (by unfold LIMBS; decide) v.toInt hv_lo hv_hi

private theorem set_i64_loop {regions : MemoryRegions} {s0 dstSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (s_orig : State) (v : Word) :
    ∀ k, 0 < k → k ≤ 19 → ∀ s : State,
      s.pc = pcAt 537 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x28 = BitVec.sshiftRight v 63 →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      (∀ j < LIMBS - k, s.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
        if j = 0 then v else BitVec.sshiftRight v 63) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (4 * k) (4 * k) ∧
        fin.pc = pcAt 541 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        ∀ j < LIMBS, fin.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
          if j = 0 then v else BitVec.sshiftRight v 63 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s hpc hra hgp ha0 hext hx5 hregs hmem hdone
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    have hidx_pos : 0 < idx := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_537
    have hr7 : s1.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha0, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hrg2, hsd2⟩ := exec_sd hpc1 (by decide) dec_538 hr7
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_539
    obtain ⟨s4, r4, hpc4, hrg4, hme4⟩ := exec_bne (regions := regions) (tgtIdx := 537) hpc3 (by decide) dec_540 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4
    have hx5_3 : s3.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu3.get_eq (by decide), hrg2, hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp3 : s3.getReg .x3 = word SLOT_BYTES := by
      rw [hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hgp]
    have hregs4 := (((hregs.of_regUpdate hu1 rfl).of_regEq hrg2).of_regUpdate hu3 rfl).of_regEq hrg4
    have hra4 : s4.getReg .x1 = pcAt retIdx := by
      rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hra]
    have hmem4 := (((hmem.of_memEq hu1.2).of_sd hidx hsd2).of_memEq hu3.2).of_memEq hme4
    have hdone4 : ∀ j < idx + 1, s4.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
        if j = 0 then v else BitVec.sshiftRight v 63 := by
      intro j hj
      rw [hme4, hu3.2, hsd2]
      by_cases heq : j = idx
      · subst j; rw [if_pos rfl, if_neg (by omega), hu1.get_ne (by decide), hext]
      · rw [if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr heq)), hu1.2]
        exact hdone j (by omega)
    cases m with
    | zero =>
      have heq : s3.getReg .x5 = s3.getReg .x3 := by
        rw [hx5_3, hgp3]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc4
      exact ⟨s4, rstep.mono (by omega) (by omega), hpc4, hra4, hregs4, hmem4,
        fun j hj => hdone4 j (by omega)⟩
    | succ m' =>
      have hne : s3.getReg .x5 ≠ s3.getReg .x3 := by
        rw [hx5_3, hgp3]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc4
      obtain ⟨fin, rrest, hpcF, hraF, hregsF, hmemF, hdoneF⟩ :=
        ih (by omega) (by omega) s4 hpc4 hra4
          (by rw [hrg4, hgp3])
          (by rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), ha0])
          (by rw [hrg4, hu3.get_ne (by decide), hrg2, hu1.get_ne (by decide), hext])
          (by rw [hrg4, hx5_3]; exact congrArg word (by omega))
          hregs4 hmem4 (fun j hj => hdone4 j (by omega))
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hdoneF⟩

theorem set_i64_spec {regions : MemoryRegions} {s0 dstSlot retIdx : Nat} {s : State} {v : Word}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 534) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot)) (ha1 : s.getReg .x11 = v) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 80 80 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      readS20 fin.getMem (slotAddr s0 dstSlot) = v.toInt := by
  have haddr0 : s.getReg .x10 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * 0) := by
    rw [add_sext_zero, ha0]; simp
  obtain ⟨s1, r0, hpc1, hrg1, hsd1⟩ := exec_sd hpc (by decide) dec_534 haddr0
    (hv.limb_inMem hdst (j := 0) (by decide)) (hv.limb_aligned _ _) (hv.perm dstSlot hdst 0 (by decide)).2
  obtain ⟨s2, r1, hpc2, hu2⟩ := exec_srai (regions := regions) hpc1 (by decide) dec_535
  obtain ⟨s3, r2, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_536
  have hmem0 : MemOnlySlot s0 dstSlot s s := fun _ _ => rfl
  have hmem3 : MemOnlySlot s0 dstSlot s s3 :=
    (((hmem0.of_sd (j := 0) (by decide) hsd1).of_memEq hu2.2).of_memEq hu3.2)
  have hregs3 : LeafRegsPreserved s s3 :=
    (((LeafRegsPreserved.refl s).of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl
  obtain ⟨mid, rlp, hpcM, hraM, hregsM, hmemM, hdoneM⟩ :=
    set_i64_loop hv hdst s v 19 (by decide) le_rfl s3 hpc3
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hra])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hgp])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0])
      (by rw [hu3.get_ne (by decide), hu2.get_eq (by decide), hrg1, ha1]; rfl)
      (by rw [hu3.get_eq (by decide)]; rfl)
      hregs3 hmem3 (fun j hj => by
        have hj0 : j = 0 := by unfold LIMBS at hj; omega
        subst j; rw [hu3.2, hu2.2, hsd1, if_pos rfl, if_pos rfl, ha1])
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_541 hraM
  have hs : readS20 fin.getMem (slotAddr s0 dstSlot) = v.toInt := by
    unfold readS20
    have heq : decodeSigned LIMBS (fun j => fin.getMem (word (slotAddr s0 dstSlot + 8 * j))) =
        decodeSigned LIMBS (fun j => if j = 0 then v else BitVec.sshiftRight v 63) := by
      rw [show decodeSigned LIMBS (fun j => fin.getMem (word (slotAddr s0 dstSlot + 8 * j))) =
          readS20 fin.getMem (slotAddr s0 dstSlot) from rfl]
      have hcongr : ∀ m (f g : Nat → BitVec 64), (∀ j < m, f j = g j) → decodeSigned m f = decodeSigned m g := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          cases m with
          | zero => intro f g h; simp [decodeSigned, h 0 (by omega)]
          | succ m' =>
            intro f g h
            simp only [decodeSigned, h 0 (by omega)]
            rw [ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun j hj => h (j + 1) (by omega))]
      exact hcongr LIMBS _ _ (fun j hj => by rw [hmeF, hdoneM j hj])
    rw [heq]; exact signExt_limbs_eq v
  exact ⟨fin, (r0.thenDo r1 |>.thenDo r2 |>.thenDo rlp |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hs⟩

-- ============================================================================
-- 3. copy20 (idx 542..549)
-- ============================================================================

private theorem copy20_loop {regions : MemoryRegions} {s0 dstSlot srcSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hsrc : srcSlot < NUM_SLOTS)
    (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ s : State,
      s.pc = pcAt 543 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = word (slotAddr s0 srcSlot) →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      (∀ j < LIMBS - k, s.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
        s_orig.getMem (word (slotAddr s0 srcSlot + 8 * j))) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 srcSlot + 8 * j)) =
        s_orig.getMem (word (slotAddr s0 srcSlot + 8 * j))) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (6 * k) (6 * k) ∧
        fin.pc = pcAt 549 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        ∀ j < LIMBS, fin.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
          s_orig.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s hpc hra hgp ha0 ha1 hx5 hregs hmem hdone htail
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_543
    have hsrcA : s1.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 srcSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_544 hsrcA
      (hv.limb_inMem hsrc hidx) (hv.limb_aligned _ _) (hv.perm srcSlot hsrc idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_545
    have hdstA : s3.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          ha0, hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s4, r4, hpc4, hrg4, hsd4⟩ := exec_sd hpc3 (by decide) dec_546 hdstA
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_547
    obtain ⟨s6, r6, hpc6, hrg6, hme6⟩ := exec_bne (regions := regions) (tgtIdx := 543) hpc5 (by decide) dec_548 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    have hval : s3.getReg .x28 = s_orig.getMem (word (slotAddr s0 srcSlot + 8 * idx)) := by
      rw [hu3.get_ne (by decide), hu2.get_eq (by decide), hu1.2]; exact htail idx le_rfl hidx
    have hx5_5 : s5.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu5.get_eq (by decide), hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide),
          hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp5 : s5.getReg .x3 = word SLOT_BYTES := by
      rw [hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide),
          hu1.get_ne (by decide), hgp]
    have hregs6 := (((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regEq hrg4).of_regUpdate hu5 rfl).of_regEq hrg6
    have hra6 : s6.getReg .x1 = pcAt retIdx := by
      rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide),
          hu1.get_ne (by decide), hra]
    have hmem6 := (((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_sd hidx hsd4).of_memEq hu5.2).of_memEq hme6
    have hdone6 : ∀ j < idx + 1, s6.getMem (word (slotAddr s0 dstSlot + 8 * j)) =
        s_orig.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
      intro j hj
      rw [hme6, hu5.2, hsd4]
      by_cases heq : j = idx
      · subst j; rw [if_pos rfl, hval]
      · rw [if_neg (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr heq)), hu3.2, hu2.2, hu1.2]
        exact hdone j (by omega)
    have htail6 : ∀ j, idx + 1 ≤ j → j < LIMBS → s6.getMem (word (slotAddr s0 srcSlot + 8 * j)) =
        s_orig.getMem (word (slotAddr s0 srcSlot + 8 * j)) := by
      intro j hj1 hj2
      rw [hme6, hu5.2, hsd4, if_neg (slot_addr_ne hv.inMem hsrc hdst hj2 hidx (Or.inr (by omega))),
          hu3.2, hu2.2, hu1.2]
      exact htail j (by omega) hj2
    cases m with
    | zero =>
      have heq : s5.getReg .x5 = s5.getReg .x3 := by
        rw [hx5_5, hgp5]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc6
      exact ⟨s6, rstep.mono (by omega) (by omega), hpc6, hra6, hregs6, hmem6,
        fun j hj => hdone6 j (by omega)⟩
    | succ m' =>
      have hne : s5.getReg .x5 ≠ s5.getReg .x3 := by
        rw [hx5_5, hgp5]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc6
      obtain ⟨fin, rrest, hpcF, hraF, hregsF, hmemF, hdoneF⟩ :=
        ih (by omega) (by omega) s6 hpc6 hra6 (by rw [hrg6, hgp5])
          (by rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0])
          (by rw [hrg6, hu5.get_ne (by decide), hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
          (by rw [hrg6, hx5_5]; exact congrArg word (by omega))
          hregs6 hmem6 (fun j hj => hdone6 j (by omega)) (fun j hj1 hj2 => htail6 j (by omega) hj2)
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hdoneF⟩

theorem copy20_spec {regions : MemoryRegions} {s0 dstSlot srcSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS) (hsrc : srcSlot < NUM_SLOTS)
    (hret : retIdx < 2 ^ 40) (hpc : s.pc = pcAt 542) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot)) (ha1 : s.getReg .x11 = word (slotAddr s0 srcSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 122 122 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      readU20 fin.getMem (slotAddr s0 dstSlot) = readU20 s.getMem (slotAddr s0 srcSlot) ∧
      readS20 fin.getMem (slotAddr s0 dstSlot) = readS20 s.getMem (slotAddr s0 srcSlot) := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_542
  obtain ⟨mid, rlp, hpcM, hraM, hregsM, hmemM, hdoneM⟩ :=
    copy20_loop hv hdst hsrc s LIMBS (by decide) le_rfl s1 hpc1
      (by rw [hu0.get_ne (by decide), hra]) (by rw [hu0.get_ne (by decide), hgp])
      (by rw [hu0.get_ne (by decide), ha0]) (by rw [hu0.get_ne (by decide), ha1])
      (by rw [hu0.get_eq (by decide)]; rfl)
      ((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl)
      (fun a _ => hu0.2 a) (fun _ h => False.elim (by omega)) (fun _ _ _ => hu0.2 _)
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_549 hraM
  have hu : readU20 fin.getMem (slotAddr s0 dstSlot) = readU20 s.getMem (slotAddr s0 srcSlot) := by
    unfold readU20 readUN
    apply Finset.sum_congr rfl; intro j hj
    rw [hmeF, hdoneM j (Finset.mem_range.mp hj)]
  have hs : readS20 fin.getMem (slotAddr s0 dstSlot) = readS20 s.getMem (slotAddr s0 srcSlot) := by
    rw [readS20_eq_readU20, readS20_eq_readU20, hu]
  exact ⟨fin, (r0.thenDo rlp |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hu, hs⟩

-- ============================================================================
-- Helper lemmas for modular arithmetic and signed limbs
-- ============================================================================

private theorem pow64_succ (n : Nat) : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
  rw [show 64 * (n + 1) = 64 + 64 * n by omega, pow_add]

private theorem word_toNat_eq (w : Word) : word w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt w)]

theorem readS20_add_of_u {m1 m2 : Word → Word} {dst a b : Nat} {c : Nat}
    (hu : readU20 m2 dst + c * MOD20 = readU20 m1 a + readU20 m1 b)
    (hlo : -(HALF20 : Int) ≤ readS20 m1 a + readS20 m1 b)
    (hhi : readS20 m1 a + readS20 m1 b < (HALF20 : Int)) :
    readS20 m2 dst = readS20 m1 a + readS20 m1 b := by
  apply readS20_of_modEq hlo hhi
  have ha := readS20_modEq m1 a
  have hb := readS20_modEq m1 b
  have huZ : (readU20 m2 dst : Int) + (c : Int) * (MOD20 : Int) = (readU20 m1 a : Int) + (readU20 m1 b : Int) := by
    exact_mod_cast hu
  have hrew : (readU20 m2 dst : Int) - (readS20 m1 a + readS20 m1 b) =
      (((readU20 m1 a : Int) - readS20 m1 a) + ((readU20 m1 b : Int) - readS20 m1 b)) +
        (-(c : Int)) * (MOD20 : Int) := by linarith
  rw [hrew, Int.add_mul_emod_self_right, Int.add_emod, ha, hb, add_zero, Int.zero_emod]

theorem readS20_sub_of_u {m1 m2 : Word → Word} {dst a b : Nat} {bor : Nat}
    (hu : readU20 m2 dst + readU20 m1 b = readU20 m1 a + bor * MOD20)
    (hlo : -(HALF20 : Int) ≤ readS20 m1 a - readS20 m1 b)
    (hhi : readS20 m1 a - readS20 m1 b < (HALF20 : Int)) :
    readS20 m2 dst = readS20 m1 a - readS20 m1 b := by
  apply readS20_of_modEq hlo hhi
  have ha := readS20_modEq m1 a
  have hb := readS20_modEq m1 b
  have huZ : (readU20 m2 dst : Int) + (readU20 m1 b : Int) = (readU20 m1 a : Int) + (bor : Int) * (MOD20 : Int) := by
    exact_mod_cast hu
  have hrew : (readU20 m2 dst : Int) - (readS20 m1 a - readS20 m1 b) =
      (((readU20 m1 a : Int) - readS20 m1 a) - ((readU20 m1 b : Int) - readS20 m1 b)) +
        (bor : Int) * (MOD20 : Int) := by linarith
  rw [hrew, Int.add_mul_emod_self_right, Int.sub_emod, ha, hb, sub_zero, Int.zero_emod]

theorem readS20_neg_of_u {m1 m2 : Word → Word} {dst a : Nat} {bor : Nat}
    (hu : readU20 m2 dst + readU20 m1 a = bor * MOD20)
    (hlo : -(HALF20 : Int) < readS20 m1 a) :
    readS20 m2 dst = -readS20 m1 a := by
  have ⟨_, hhiA⟩ := readS20_bounds m1 a
  apply readS20_of_modEq (by omega) (by omega)
  have ha := readS20_modEq m1 a
  have huZ : (readU20 m2 dst : Int) + (readU20 m1 a : Int) = (bor : Int) * (MOD20 : Int) := by
    exact_mod_cast hu
  have hrew : (readU20 m2 dst : Int) - (-readS20 m1 a) =
      (0 - ((readU20 m1 a : Int) - readS20 m1 a)) + (bor : Int) * (MOD20 : Int) := by linarith
  rw [hrew, Int.add_mul_emod_self_right, Int.sub_emod, Int.zero_emod, ha, sub_zero, Int.zero_emod]

-- ============================================================================
-- 4. add20 (idx 550..565) — allows dstSlot = aSlot or dstSlot = bSlot
-- ============================================================================

private theorem add20_loop {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (c : Nat),
      c ≤ 1 →
      s.pc = pcAt 552 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = word (slotAddr s0 aSlot) →
      s.getReg .x12 = word (slotAddr s0 bSlot) →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = word c →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      readUN (LIMBS - k) s.getMem (slotAddr s0 dstSlot) + c * 2 ^ (64 * (LIMBS - k)) =
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 aSlot) +
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 bSlot) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 aSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 aSlot + 8 * j))) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 bSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 bSlot + 8 * j))) →
      ∃ fin cout, cout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin (13 * k) (13 * k) ∧
        fin.pc = pcAt 565 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 dstSlot) + cout * MOD20 =
          readU20 s_orig.getMem (slotAddr s0 aSlot) + readU20 s_orig.getMem (slotAddr s0 bSlot) := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s c hc hpc hra hgp ha0 ha1 ha2 hx5 hx7 hregs hmem hsum htailA htailB
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_552
    have haddrA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_553 haddrA
      (hv.limb_inMem ha hidx) (hv.limb_aligned _ _) (hv.perm aSlot ha idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_554
    have haddrB : s3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * idx) := by
      rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          ha2, hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_ld hpc3 (by decide) dec_555 haddrB
      (hv.limb_inMem hb hidx) (hv.limb_aligned _ _) (hv.perm bSlot hb idx hidx).1
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_add (regions := regions) hpc4 (by decide) dec_556
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_sltu (regions := regions) hpc5 (by decide) dec_557
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_add (regions := regions) hpc6 (by decide) dec_558
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_sltu (regions := regions) hpc7 (by decide) dec_559
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_or (regions := regions) hpc8 (by decide) dec_560
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_add (regions := regions) hpc9 (by decide) dec_561
    have haddrD : s10.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu10.get_eq (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0,
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s11, r11, hpc11, hrg11, hsd11⟩ := exec_sd hpc10 (by decide) dec_562 haddrD
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_563
    obtain ⟨s13, r13, hpc13, hrg13, hme13⟩ := exec_bne (regions := regions) (tgtIdx := 552) hpc12 (by decide) dec_564 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13
    set x := s_orig.getMem (word (slotAddr s0 aSlot + 8 * idx))
    set y := s_orig.getMem (word (slotAddr s0 bSlot + 8 * idx))
    have h29 : s4.getReg .x29 = x := by
      rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide), hu1.2]
      exact htailA idx le_rfl hidx
    have h30 : s4.getReg .x30 = y := by
      rw [hu4.get_eq (by decide), hu3.2, hu2.2, hu1.2]
      exact htailB idx le_rfl hidx
    have h31 : s5.getReg .x31 = x + y := by rw [hu5.get_eq (by decide), h29, h30]
    have h14 : s6.getReg .x14 = if BitVec.ult (x + y) x then 1 else 0 := by
      rw [hu6.get_eq (by decide), h31, hu5.get_ne (by decide), h29]
    have h15 : s7.getReg .x15 = (x + y) + word c := by
      rw [hu7.get_eq (by decide), hu6.get_ne (by decide), h31,
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx7]
    have h16 : s8.getReg .x16 = if BitVec.ult ((x + y) + word c) (x + y) then 1 else 0 := by
      rw [hu8.get_eq (by decide), h15, hu7.get_ne (by decide), hu6.get_ne (by decide), h31]
    set coutW : Word := (if BitVec.ult (x + y) x then 1 else 0) |||
      (if BitVec.ult ((x + y) + word c) (x + y) then 1 else 0)
    have h7_9 : s9.getReg .x7 = coutW := by
      rw [hu9.get_eq (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), h14, h16]
    have h15_10 : s10.getReg .x15 = (x + y) + word c := by
      rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), h15]
    have ⟨hcout_le, hadc⟩ := bv64_adc x y c hc
    have hregs13 : LeafRegsPreserved s_orig s13 :=
      ((((((((((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).of_regEq hrg11).of_regUpdate hu12 rfl).of_regEq hrg13
    have hmem13 : MemOnlySlot s0 dstSlot s_orig s13 :=
      ((((((((((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_memEq hu6.2).of_memEq hu7.2).of_memEq hu8.2).of_memEq hu9.2).of_memEq hu10.2).of_sd hidx hsd11).of_memEq hu12.2).of_memEq hme13
    have hmem_pre : ∀ a, s10.getMem a = s.getMem a := fun a => by
      rw [hu10.2, hu9.2, hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hsum13 : readUN (idx + 1) s13.getMem (slotAddr s0 dstSlot) + coutW.toNat * 2 ^ (64 * (idx + 1)) =
        readUN (idx + 1) s_orig.getMem (slotAddr s0 aSlot) + readUN (idx + 1) s_orig.getMem (slotAddr s0 bSlot) := by
      rw [readUN_succ, readUN_succ, readUN_succ]
      have hprev : readUN idx s13.getMem (slotAddr s0 dstSlot) = readUN idx s.getMem (slotAddr s0 dstSlot) := by
        apply readUN_congr; intro j hj
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr (by omega))), hmem_pre]
      have hcur : s13.getMem (word (slotAddr s0 dstSlot + 8 * idx)) = (x + y) + word c := by
        rw [hme13, hu12.2, hsd11]; simp only [↓reduceIte, h15_10]
      rw [hprev, hcur, pow64_succ]
      have hmul : (((x + y) + word c).toNat + coutW.toNat * 2 ^ 64) * 2 ^ (64 * idx) =
          (x.toNat + y.toNat + c) * 2 ^ (64 * idx) := by rw [hadc]
      nlinarith
    have hx5_12 : s12.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu12.get_eq (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx5, add_sext_8]
    have hgp12 : s12.getReg .x3 = word SLOT_BYTES := by
      rw [hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hra13 : s13.getReg .x1 = pcAt retIdx := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
    cases m with
    | zero =>
      have heq : s12.getReg .x5 = s12.getReg .x3 := by
        rw [hx5_12, hgp12]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc13
      have hidx20 : idx + 1 = LIMBS := by omega
      rw [hidx20] at hsum13
      exact ⟨s13, coutW.toNat, hcout_le, rstep.mono (by omega) (by omega), hpc13, hra13, hregs13, hmem13, hsum13⟩
    | succ m' =>
      have hne : s12.getReg .x5 ≠ s12.getReg .x3 := by
        rw [hx5_12, hgp12]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc13
      have htailA13 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s13.getMem (word (slotAddr s0 aSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 aSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem ha hdst hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htailA j (by omega) hj2
      have htailB13 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s13.getMem (word (slotAddr s0 bSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 bSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem hb hdst hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htailB j (by omega) hj2
      have hx7_13 : s13.getReg .x7 = word coutW.toNat := by
        rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), h7_9]
        exact (word_toNat_eq coutW).symm
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hsum13
      obtain ⟨fin, cout, hcout, rrest, hpcF, hraF, hregsF, hmemF, hsumF⟩ :=
        ih (by omega) (by omega) s13 coutW.toNat hcout_le hpc13 hra13 (by rw [hrg13, hgp12])
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
                  hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0])
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
                  hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
                  hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha2])
          (by rw [hrg13, hx5_12]; exact congrArg word (by omega))
          hx7_13 hregs13 hmem13 hsum13 htailA13 htailB13
      exact ⟨fin, cout, hcout, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hsumF⟩

theorem add20_spec {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 550) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 bSlot)) :
    ∃ fin cout, cout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin 263 263 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      readU20 fin.getMem (slotAddr s0 dstSlot) + cout * MOD20 =
        readU20 s.getMem (slotAddr s0 aSlot) + readU20 s.getMem (slotAddr s0 bSlot) := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_550
  obtain ⟨s2, r1, hpc2, hu1⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_551
  obtain ⟨mid, cout, hcout, rlp, hpcM, hraM, hregsM, hmemM, hsumM⟩ :=
    add20_loop hv hdst ha hb s LIMBS (by decide) le_rfl s2 0 (by decide) hpc2
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hra])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hgp])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha0])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha1])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha2])
      (by rw [hu1.get_ne (by decide), hu0.get_eq (by decide)]; rfl)
      (by rw [hu1.get_eq (by decide)]; rfl)
      (((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl).of_regUpdate hu1 rfl)
      (fun a _ => by rw [hu1.2, hu0.2])
      (by simp [LIMBS, readUN])
      (fun _ _ _ => by rw [hu1.2, hu0.2])
      (fun _ _ _ => by rw [hu1.2, hu0.2])
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_565 hraM
  have hsumF : readU20 fin.getMem (slotAddr s0 dstSlot) + cout * MOD20 =
      readU20 s.getMem (slotAddr s0 aSlot) + readU20 s.getMem (slotAddr s0 bSlot) := by
    rw [readU20_congr (fun j _ => hmeF _)]; exact hsumM
  exact ⟨fin, cout, hcout, (r0.thenDo r1 |>.thenDo rlp |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hsumF⟩

-- ============================================================================
-- 5. sub20 (idx 566..581) — allows dstSlot = aSlot or dstSlot = bSlot
-- ============================================================================

private theorem sub20_loop {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (bor : Nat),
      bor ≤ 1 →
      s.pc = pcAt 568 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = word (slotAddr s0 aSlot) →
      s.getReg .x12 = word (slotAddr s0 bSlot) →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = word bor →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      readUN (LIMBS - k) s.getMem (slotAddr s0 dstSlot) +
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 bSlot) =
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 aSlot) + bor * 2 ^ (64 * (LIMBS - k)) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 aSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 aSlot + 8 * j))) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 bSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 bSlot + 8 * j))) →
      ∃ fin bout, bout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin (13 * k) (13 * k) ∧
        fin.pc = pcAt 581 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 dstSlot) + readU20 s_orig.getMem (slotAddr s0 bSlot) =
          readU20 s_orig.getMem (slotAddr s0 aSlot) + bout * MOD20 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s bor hbor hpc hra hgp ha0 ha1 ha2 hx5 hx7 hregs hmem hsum htailA htailB
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_568
    have haddrA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_569 haddrA
      (hv.limb_inMem ha hidx) (hv.limb_aligned _ _) (hv.perm aSlot ha idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_570
    have haddrB : s3.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * idx) := by
      rw [add_sext_zero, hu3.get_eq (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          ha2, hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_ld hpc3 (by decide) dec_571 haddrB
      (hv.limb_inMem hb hidx) (hv.limb_aligned _ _) (hv.perm bSlot hb idx hidx).1
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_sltu (regions := regions) hpc4 (by decide) dec_572
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_sub (regions := regions) hpc5 (by decide) dec_573
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_sltu (regions := regions) hpc6 (by decide) dec_574
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_sub (regions := regions) hpc7 (by decide) dec_575
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_or (regions := regions) hpc8 (by decide) dec_576
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_add (regions := regions) hpc9 (by decide) dec_577
    have haddrD : s10.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu10.get_eq (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0,
          hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s11, r11, hpc11, hrg11, hsd11⟩ := exec_sd hpc10 (by decide) dec_578 haddrD
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_579
    obtain ⟨s13, r13, hpc13, hrg13, hme13⟩ := exec_bne (regions := regions) (tgtIdx := 568) hpc12 (by decide) dec_580 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13
    set x := s_orig.getMem (word (slotAddr s0 aSlot + 8 * idx))
    set y := s_orig.getMem (word (slotAddr s0 bSlot + 8 * idx))
    have h29 : s4.getReg .x29 = x := by
      rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide), hu1.2]
      exact htailA idx le_rfl hidx
    have h30 : s4.getReg .x30 = y := by
      rw [hu4.get_eq (by decide), hu3.2, hu2.2, hu1.2]
      exact htailB idx le_rfl hidx
    have h14 : s5.getReg .x14 = if BitVec.ult x y then 1 else 0 := by
      rw [hu5.get_eq (by decide), h29, h30]
    have h31 : s6.getReg .x31 = x - y := by
      rw [hu6.get_eq (by decide), hu5.get_ne (by decide), h29, hu5.get_ne (by decide), h30]
    have h7_6 : s6.getReg .x7 = word bor := by
      rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx7]
    have h15 : s7.getReg .x15 = if BitVec.ult (x - y) (word bor) then 1 else 0 := by
      rw [hu7.get_eq (by decide), h31, h7_6]
    have h16 : s8.getReg .x16 = (x - y) - word bor := by
      rw [hu8.get_eq (by decide), hu7.get_ne (by decide), h31, hu7.get_ne (by decide), h7_6]
    set boutW : Word := (if BitVec.ult x y then 1 else 0) |||
      (if BitVec.ult (x - y) (word bor) then 1 else 0)
    have h7_9 : s9.getReg .x7 = boutW := by
      rw [hu9.get_eq (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), h14, hu8.get_ne (by decide), h15]
    have h16_10 : s10.getReg .x16 = (x - y) - word bor := by
      rw [hu10.get_ne (by decide), hu9.get_ne (by decide), h16]
    have ⟨hbout_le, hsbb⟩ := bv64_sbb x y bor hbor
    have hregs13 : LeafRegsPreserved s_orig s13 :=
      ((((((((((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).of_regEq hrg11).of_regUpdate hu12 rfl).of_regEq hrg13
    have hmem13 : MemOnlySlot s0 dstSlot s_orig s13 :=
      ((((((((((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_memEq hu6.2).of_memEq hu7.2).of_memEq hu8.2).of_memEq hu9.2).of_memEq hu10.2).of_sd hidx hsd11).of_memEq hu12.2).of_memEq hme13
    have hmem_pre : ∀ a, s10.getMem a = s.getMem a := fun a => by
      rw [hu10.2, hu9.2, hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hsum13 : readUN (idx + 1) s13.getMem (slotAddr s0 dstSlot) +
        readUN (idx + 1) s_orig.getMem (slotAddr s0 bSlot) =
        readUN (idx + 1) s_orig.getMem (slotAddr s0 aSlot) + boutW.toNat * 2 ^ (64 * (idx + 1)) := by
      rw [readUN_succ, readUN_succ, readUN_succ]
      have hprev : readUN idx s13.getMem (slotAddr s0 dstSlot) = readUN idx s.getMem (slotAddr s0 dstSlot) := by
        apply readUN_congr; intro j hj
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr (by omega))), hmem_pre]
      have hcur : s13.getMem (word (slotAddr s0 dstSlot + 8 * idx)) = (x - y) - word bor := by
        rw [hme13, hu12.2, hsd11]; simp only [↓reduceIte, h16_10]
      rw [hprev, hcur, pow64_succ]
      have hmul : (((x - y) - word bor).toNat + y.toNat + bor) * 2 ^ (64 * idx) =
          (x.toNat + boutW.toNat * 2 ^ 64) * 2 ^ (64 * idx) := by rw [hsbb]
      nlinarith
    have hx5_12 : s12.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu12.get_eq (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx5, add_sext_8]
    have hgp12 : s12.getReg .x3 = word SLOT_BYTES := by
      rw [hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hra13 : s13.getReg .x1 = pcAt retIdx := by
      rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
          hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
    cases m with
    | zero =>
      have heq : s12.getReg .x5 = s12.getReg .x3 := by
        rw [hx5_12, hgp12]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc13
      have hidx20 : idx + 1 = LIMBS := by omega
      rw [hidx20] at hsum13
      exact ⟨s13, boutW.toNat, hbout_le, rstep.mono (by omega) (by omega), hpc13, hra13, hregs13, hmem13, hsum13⟩
    | succ m' =>
      have hne : s12.getReg .x5 ≠ s12.getReg .x3 := by
        rw [hx5_12, hgp12]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc13
      have htailA13 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s13.getMem (word (slotAddr s0 aSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 aSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem ha hdst hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htailA j (by omega) hj2
      have htailB13 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s13.getMem (word (slotAddr s0 bSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 bSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hme13, hu12.2, hsd11, ite_eq_right (slot_addr_ne hv.inMem hb hdst hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htailB j (by omega) hj2
      have hx7_13 : s13.getReg .x7 = word boutW.toNat := by
        rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), h7_9]
        exact (word_toNat_eq boutW).symm
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hsum13
      obtain ⟨fin, bout, hbout, rrest, hpcF, hraF, hregsF, hmemF, hsumF⟩ :=
        ih (by omega) (by omega) s13 boutW.toNat hbout_le hpc13 hra13 (by rw [hrg13, hgp12])
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
                  hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0])
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
                  hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
          (by rw [hrg13, hu12.get_ne (by decide), hrg11, hu10.get_ne (by decide), hu9.get_ne (by decide),
                  hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha2])
          (by rw [hrg13, hx5_12]; exact congrArg word (by omega))
          hx7_13 hregs13 hmem13 hsum13 htailA13 htailB13
      exact ⟨fin, bout, hbout, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hsumF⟩

theorem sub20_spec {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 566) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 bSlot)) :
    ∃ fin bout, bout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin 263 263 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      readU20 fin.getMem (slotAddr s0 dstSlot) + readU20 s.getMem (slotAddr s0 bSlot) =
        readU20 s.getMem (slotAddr s0 aSlot) + bout * MOD20 := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_566
  obtain ⟨s2, r1, hpc2, hu1⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_567
  obtain ⟨mid, bout, hbout, rlp, hpcM, hraM, hregsM, hmemM, hsumM⟩ :=
    sub20_loop hv hdst ha hb s LIMBS (by decide) le_rfl s2 0 (by decide) hpc2
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hra])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hgp])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha0])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha1])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha2])
      (by rw [hu1.get_ne (by decide), hu0.get_eq (by decide)]; rfl)
      (by rw [hu1.get_eq (by decide)]; rfl)
      (((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl).of_regUpdate hu1 rfl)
      (fun a _ => by rw [hu1.2, hu0.2])
      (by simp [LIMBS, readUN])
      (fun _ _ _ => by rw [hu1.2, hu0.2])
      (fun _ _ _ => by rw [hu1.2, hu0.2])
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_581 hraM
  have hsumF : readU20 fin.getMem (slotAddr s0 dstSlot) + readU20 s.getMem (slotAddr s0 bSlot) =
      readU20 s.getMem (slotAddr s0 aSlot) + bout * MOD20 := by
    rw [readU20_congr (fun j _ => hmeF _)]; exact hsumM
  exact ⟨fin, bout, hbout, (r0.thenDo r1 |>.thenDo rlp |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hsumF⟩

-- ============================================================================
-- 6. neg20 (idx 582..595) — allows dstSlot = aSlot
-- ============================================================================

private theorem neg20_loop {regions : MemoryRegions} {s0 dstSlot aSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (bor : Nat),
      bor ≤ 1 →
      s.pc = pcAt 584 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x10 = word (slotAddr s0 dstSlot) →
      s.getReg .x11 = word (slotAddr s0 aSlot) →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = word bor →
      LeafRegsPreserved s_orig s →
      MemOnlySlot s0 dstSlot s_orig s →
      readUN (LIMBS - k) s.getMem (slotAddr s0 dstSlot) +
        readUN (LIMBS - k) s_orig.getMem (slotAddr s0 aSlot) =
        bor * 2 ^ (64 * (LIMBS - k)) →
      (∀ j, LIMBS - k ≤ j → j < LIMBS →
        s.getMem (word (slotAddr s0 aSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 aSlot + 8 * j))) →
      ∃ fin bout, bout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin (11 * k) (11 * k) ∧
        fin.pc = pcAt 595 ∧ fin.getReg .x1 = pcAt retIdx ∧
        LeafRegsPreserved s_orig fin ∧ MemOnlySlot s0 dstSlot s_orig fin ∧
        readU20 fin.getMem (slotAddr s0 dstSlot) + readU20 s_orig.getMem (slotAddr s0 aSlot) =
          bout * MOD20 := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s bor hbor hpc hra hgp ha0 ha1 hx5 hx7 hregs hmem hsum htailA
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_584
    have haddrA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_585 haddrA
      (hv.limb_inMem ha hidx) (hv.limb_aligned _ _) (hv.perm aSlot ha idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_sltu (regions := regions) hpc2 (by decide) dec_586
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_sub (regions := regions) hpc3 (by decide) dec_587
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_sltu (regions := regions) hpc4 (by decide) dec_588
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_sub (regions := regions) hpc5 (by decide) dec_589
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_or (regions := regions) hpc6 (by decide) dec_590
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_add (regions := regions) hpc7 (by decide) dec_591
    have haddrD : s8.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 dstSlot + 8 * idx) := by
      rw [add_sext_zero, hu8.get_eq (by decide),
          hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
          hu1.get_ne (by decide), ha0,
          hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
          hu1.get_ne (by decide), hx5, word_add_nat]
    obtain ⟨s9, r9, hpc9, hrg9, hsd9⟩ := exec_sd hpc8 (by decide) dec_592 haddrD
      (hv.limb_inMem hdst hidx) (hv.limb_aligned _ _) (hv.perm dstSlot hdst idx hidx).2
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_addi (regions := regions) hpc9 (by decide) dec_593
    obtain ⟨s11, r11, hpc11, hrg11, hme11⟩ := exec_bne (regions := regions) (tgtIdx := 584) hpc10 (by decide) dec_594 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
      |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
    set y := s_orig.getMem (word (slotAddr s0 aSlot + 8 * idx))
    have h29 : s2.getReg .x29 = y := by
      rw [hu2.get_eq (by decide), hu1.2]; exact htailA idx le_rfl hidx
    have h14 : s3.getReg .x14 = if BitVec.ult (0 : Word) y then 1 else 0 := by
      rw [hu3.get_eq (by decide), h29]; rfl
    have h31 : s4.getReg .x31 = (0 : Word) - y := by
      rw [hu4.get_eq (by decide), show s3.getReg .x0 = 0 from rfl, hu3.get_ne (by decide), h29]
    have h7_4 : s4.getReg .x7 = word bor := by
      rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx7]
    have h15 : s5.getReg .x15 = if BitVec.ult ((0 : Word) - y) (word bor) then 1 else 0 := by
      rw [hu5.get_eq (by decide), h31, h7_4]
    have h16 : s6.getReg .x16 = ((0 : Word) - y) - word bor := by
      rw [hu6.get_eq (by decide), hu5.get_ne (by decide), h31, hu5.get_ne (by decide), h7_4]
    set boutW : Word := (if BitVec.ult (0 : Word) y then 1 else 0) |||
      (if BitVec.ult ((0 : Word) - y) (word bor) then 1 else 0)
    have h7_7 : s7.getReg .x7 = boutW := by
      rw [hu7.get_eq (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
          hu4.get_ne (by decide), h14, hu6.get_ne (by decide), h15]
    have h16_8 : s8.getReg .x16 = ((0 : Word) - y) - word bor := by
      rw [hu8.get_ne (by decide), hu7.get_ne (by decide), h16]
    have ⟨hbout_le, hsbb⟩ := bv64_sbb (0 : Word) y bor hbor
    have h0nat : (0 : Word).toNat = 0 := rfl
    rw [h0nat, Nat.zero_add] at hsbb
    have hregs11 : LeafRegsPreserved s_orig s11 :=
      ((((((((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regEq hrg9).of_regUpdate hu10 rfl).of_regEq hrg11
    have hmem11 : MemOnlySlot s0 dstSlot s_orig s11 :=
      ((((((((((hmem.of_memEq hu1.2).of_memEq hu2.2).of_memEq hu3.2).of_memEq hu4.2).of_memEq hu5.2).of_memEq hu6.2).of_memEq hu7.2).of_memEq hu8.2).of_sd hidx hsd9).of_memEq hu10.2).of_memEq hme11
    have hmem_pre : ∀ a, s8.getMem a = s.getMem a := fun a => by
      rw [hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hsum11 : readUN (idx + 1) s11.getMem (slotAddr s0 dstSlot) +
        readUN (idx + 1) s_orig.getMem (slotAddr s0 aSlot) =
        boutW.toNat * 2 ^ (64 * (idx + 1)) := by
      rw [readUN_succ, readUN_succ]
      have hprev : readUN idx s11.getMem (slotAddr s0 dstSlot) = readUN idx s.getMem (slotAddr s0 dstSlot) := by
        apply readUN_congr; intro j hj
        rw [hme11, hu10.2, hsd9, ite_eq_right (slot_addr_ne hv.inMem hdst hdst (by omega) hidx (Or.inr (by omega))), hmem_pre]
      have hcur : s11.getMem (word (slotAddr s0 dstSlot + 8 * idx)) = ((0 : Word) - y) - word bor := by
        rw [hme11, hu10.2, hsd9]; simp only [↓reduceIte, h16_8]
      rw [hprev, hcur, pow64_succ]
      have hmul : ((((0 : Word) - y) - word bor).toNat + y.toNat + bor) * 2 ^ (64 * idx) =
          (boutW.toNat * 2 ^ 64) * 2 ^ (64 * idx) := by rw [hsbb]
      nlinarith
    have hx5_10 : s10.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu10.get_eq (by decide), hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx5, add_sext_8]
    have hgp10 : s10.getReg .x3 = word SLOT_BYTES := by
      rw [hu10.get_ne (by decide), hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hra11 : s11.getReg .x1 = pcAt retIdx := by
      rw [hrg11, hu10.get_ne (by decide), hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide),
          hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
    cases m with
    | zero =>
      have heq : s10.getReg .x5 = s10.getReg .x3 := by
        rw [hx5_10, hgp10]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc11
      have hidx20 : idx + 1 = LIMBS := by omega
      rw [hidx20] at hsum11
      exact ⟨s11, boutW.toNat, hbout_le, rstep.mono (by omega) (by omega), hpc11, hra11, hregs11, hmem11, hsum11⟩
    | succ m' =>
      have hne : s10.getReg .x5 ≠ s10.getReg .x3 := by
        rw [hx5_10, hgp10]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc11
      have htailA11 : ∀ j, LIMBS - (m' + 1) ≤ j → j < LIMBS →
          s11.getMem (word (slotAddr s0 aSlot + 8 * j)) = s_orig.getMem (word (slotAddr s0 aSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hme11, hu10.2, hsd9, ite_eq_right (slot_addr_ne hv.inMem ha hdst hj2 hidx (Or.inr (by omega))), hmem_pre]
        exact htailA j (by omega) hj2
      have hx7_11 : s11.getReg .x7 = word boutW.toNat := by
        rw [hrg11, hu10.get_ne (by decide), hrg9, hu8.get_ne (by decide), h7_7]
        exact (word_toNat_eq boutW).symm
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hsum11
      obtain ⟨fin, bout, hbout, rrest, hpcF, hraF, hregsF, hmemF, hsumF⟩ :=
        ih (by omega) (by omega) s11 boutW.toNat hbout_le hpc11 hra11 (by rw [hrg11, hgp10])
          (by rw [hrg11, hu10.get_ne (by decide), hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide),
                  hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                  hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha0])
          (by rw [hrg11, hu10.get_ne (by decide), hrg9, hu8.get_ne (by decide), hu7.get_ne (by decide),
                  hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
                  hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
          (by rw [hrg11, hx5_10]; exact congrArg word (by omega))
          hx7_11 hregs11 hmem11 hsum11 htailA11
      exact ⟨fin, bout, hbout, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hraF, hregsF, hmemF, hsumF⟩

theorem neg20_spec {regions : MemoryRegions} {s0 dstSlot aSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < NUM_SLOTS)
    (ha : aSlot < NUM_SLOTS) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAt 582) (hra : s.getReg .x1 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot)) :
    ∃ fin bout, bout ≤ 1 ∧ BoundedRuns regions RiscvArtifact.image s fin 223 223 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧ MemOnlySlot s0 dstSlot s fin ∧
      readU20 fin.getMem (slotAddr s0 dstSlot) + readU20 s.getMem (slotAddr s0 aSlot) =
        bout * MOD20 := by
  obtain ⟨s1, r0, hpc1, hu0⟩ := exec_addi (regions := regions) hpc (by decide) dec_582
  obtain ⟨s2, r1, hpc2, hu1⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_583
  obtain ⟨mid, bout, hbout, rlp, hpcM, hraM, hregsM, hmemM, hsumM⟩ :=
    neg20_loop hv hdst ha s LIMBS (by decide) le_rfl s2 0 (by decide) hpc2
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hra])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), hgp])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha0])
      (by rw [hu1.get_ne (by decide), hu0.get_ne (by decide), ha1])
      (by rw [hu1.get_ne (by decide), hu0.get_eq (by decide)]; rfl)
      (by rw [hu1.get_eq (by decide)]; rfl)
      (((LeafRegsPreserved.refl s).of_regUpdate hu0 rfl).of_regUpdate hu1 rfl)
      (fun a _ => by rw [hu1.2, hu0.2])
      (by simp [LIMBS, readUN])
      (fun _ _ _ => by rw [hu1.2, hu0.2])
  obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpcM (by decide) hret dec_595 hraM
  have hsumF : readU20 fin.getMem (slotAddr s0 dstSlot) + readU20 s.getMem (slotAddr s0 aSlot) =
      bout * MOD20 := by
    rw [readU20_congr (fun j _ => hmeF _)]; exact hsumM
  exact ⟨fin, bout, hbout, (r0.thenDo r1 |>.thenDo rlp |>.thenDo rret).mono (by decide) (by decide),
    hpcF, hregsM.of_regEq hrgF, hmemM.of_memEq hmeF, hsumF⟩

-- ============================================================================
-- 7. lt20 (idx 596..613) — exact signed comparison `readS20 a < readS20 b`
-- ============================================================================

theorem readS20_eq_top_add_lower (mem : Word → Word) (addr : Nat) :
    readS20 mem addr =
      (mem (word (addr + 152))).toInt * (2 : Int) ^ (64 * 19) + (readUN 19 mem addr : Int) := by
  rw [readS20_eq_readU20]
  have hdecomp : readU20 mem addr = readUN 19 mem addr + (mem (word (addr + 152))).toNat * 2 ^ (64 * 19) := by
    unfold readU20 LIMBS; rw [readUN_succ]
  have hlo : readUN 19 mem addr < 2 ^ (64 * 19) := readUN_lt 19 mem addr
  have hhalf : HALF20 = 2 ^ 63 * 2 ^ (64 * 19) := by unfold HALF20; rw [← pow_add]
  have hmod : (MOD20 : Int) = (2 : Int) ^ 64 * (2 : Int) ^ (64 * 19) := by
    unfold MOD20; rw [show (1280 : Nat) = 64 + 64 * 19 by decide, pow_add]
    push_cast; ring
  have hPpos : 0 < 2 ^ (64 * 19) := by positivity
  set top := mem (word (addr + 152))
  have htop64 : top.toNat < 2 ^ 64 := BitVec.isLt top
  have hcmp : readU20 mem addr < HALF20 ↔ top.toNat < 2 ^ 63 := by
    rw [hdecomp, hhalf]
    set P := 2 ^ (64 * 19)
    constructor
    · intro h; by_contra hge
      have : 2 ^ 63 * P ≤ top.toNat * P := Nat.mul_le_mul_right P (by omega)
      omega
    · intro h
      have hmul : (top.toNat + 1) * P ≤ 2 ^ 63 * P := Nat.mul_le_mul_right P (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with h1 h2 h2
  · rw [hdecomp]; push_cast; ring
  · have := hcmp.mp h1; omega
  · have := hcmp.mpr (by omega); exact absurd this h1
  · rw [hdecomp, hmod]; push_cast; ring

private theorem readUN_lt_iff_high {n : Nat} {m : Word → Word} {a b : Nat}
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
  · intro hlt
    by_contra hge
    have hgt : xb + 1 ≤ xa := by omega
    have hmul : (xb + 1) * P ≤ xa * P := Nat.mul_le_mul_right P hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · intro hlt
    have hmul : (xa + 1) * P ≤ xb * P := Nat.mul_le_mul_right P (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private theorem lt20_loop {regions : MemoryRegions} {s0 aSlot bSlot retIdx : Nat}
    (hv : ScratchValid s0 regions) (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hret : retIdx < 2 ^ 40) (s_orig : State) :
    ∀ m : Nat, m ≤ 19 → ∀ s : State,
      s.pc = pcAt 602 →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x10 = word (slotAddr s0 aSlot) →
      s.getReg .x11 = word (slotAddr s0 bSlot) →
      s.getReg .x5 = BitVec.ofInt 64 (8 * (m : Int) - 8) →
      LeafRegsPreserved s_orig s →
      (∀ a, s.getMem a = s_orig.getMem a) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (8 * m + 3) (8 * m + 3) ∧
        fin.pc = pcAt retIdx ∧ LeafRegsPreserved s_orig fin ∧
        (∀ a, fin.getMem a = s_orig.getMem a) ∧
        fin.getReg .x10 =
          if readUN m s_orig.getMem (slotAddr s0 aSlot) < readUN m s_orig.getMem (slotAddr s0 bSlot)
          then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ s hpc hra ha0 ha1 hx5 hregs hmem
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 612) hpc (by decide) dec_602 (by decide)
    have hlt : BitVec.slt (s.getReg .x5) (s.getReg .x0) = true := by
      rw [hx5, show s.getReg .x0 = 0 from rfl]; decide
    simp only [hlt, ↓reduceIte] at hpc1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_612
    obtain ⟨fin, r3, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc2 (by decide) hret dec_613
      (by rw [hu2.get_ne (by decide), hrg1, hra])
    have ha0F : fin.getReg .x10 = 0 := by rw [hrgF, hu2.get_eq (by decide)]; rfl
    refine ⟨fin, (r1.thenDo r2 |>.thenDo r3).mono (by omega) (by omega), hpcF,
      ((hregs.of_regEq hrg1).of_regUpdate hu2 rfl).of_regEq hrgF,
      fun a => by rw [hmeF, hu2.2, hme1, hmem], ?_⟩
    simp [readUN, ha0F]
  | succ m' ih =>
    intro hm s hpc hra ha0 ha1 hx5 hregs hmem
    have hm'20 : m' < LIMBS := by unfold LIMBS; omega
    have hx5_nat : s.getReg .x5 = word (8 * m') := by
      rw [hx5]; apply BitVec.eq_of_toInt_eq
      have h1 : (BitVec.ofInt 64 (8 * ((m' + 1 : Nat) : Int) - 8)).toInt = 8 * (m' : Int) := by
        rw [BitVec.toInt_ofInt, show (8 * ((m' + 1 : Nat) : Int) - 8) = 8 * (m' : Int) by push_cast; ring]
        rw [Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
      have h2 : (word (8 * m')).toInt = 8 * (m' : Int) := by
        unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), ite_cond_eq_true _ _ (eq_true (by omega))]
        push_cast; ring
      rw [h1, h2]
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 612) hpc (by decide) dec_602 (by decide)
    have hnotlt : BitVec.slt (s.getReg .x5) (s.getReg .x0) = false := by
      rw [hx5_nat, show s.getReg .x0 = 0 from rfl]
      simp only [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
      unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      simp only [show 2 * (8 * m') < 2 ^ 64 by omega, ↓reduceIte]
      change ¬(((8 * m' : Nat) : Int) < 0); omega
    simp only [hnotlt, Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_add (regions := regions) hpc1 (by decide) dec_603
    have haddrA : s2.getReg .x6 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * m') := by
      rw [add_sext_zero, hu2.get_eq (by decide), hrg1, ha0, hrg1, hx5_nat, word_add_nat]
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_ld hpc2 (by decide) dec_604 haddrA
      (hv.limb_inMem ha hm'20) (hv.limb_aligned _ _) (hv.perm aSlot ha m' hm'20).1
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_add (regions := regions) hpc3 (by decide) dec_605
    have haddrB : s4.getReg .x6 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * m') := by
      rw [add_sext_zero, hu4.get_eq (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
          hrg1, ha1, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hx5_nat, word_add_nat]
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_ld hpc4 (by decide) dec_606 haddrB
      (hv.limb_inMem hb hm'20) (hv.limb_aligned _ _) (hv.perm bSlot hb m' hm'20).1
    obtain ⟨s6, r6, hpc6, hrg6, hme6⟩ := exec_beq (regions := regions) (tgtIdx := 610) hpc5 (by decide) dec_607 (by decide)
    have h28 : s5.getReg .x28 = s_orig.getMem (word (slotAddr s0 aSlot + 8 * m')) := by
      rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide), hu2.2, hme1, hmem]
    have h29 : s5.getReg .x29 = s_orig.getMem (word (slotAddr s0 bSlot + 8 * m')) := by
      rw [hu5.get_eq (by decide), hu4.2, hu3.2, hu2.2, hme1, hmem]
    have hregs6 : LeafRegsPreserved s_orig s6 :=
      (((((hregs.of_regEq hrg1).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regUpdate hu5 rfl).of_regEq hrg6
    have hmem6 : ∀ a, s6.getMem a = s_orig.getMem a := fun a => by
      rw [hme6, hu5.2, hu4.2, hu3.2, hu2.2, hme1, hmem]
    have hra6 : s6.getReg .x1 = pcAt retIdx := by
      rw [hrg6, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hrg1, hra]
    have rpre := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    by_cases heq : s_orig.getMem (word (slotAddr s0 aSlot + 8 * m')) =
        s_orig.getMem (word (slotAddr s0 bSlot + 8 * m'))
    · have hbeq : s5.getReg .x28 = s5.getReg .x29 := by rw [h28, h29, heq]
      simp only [hbeq, ↓reduceIte] at hpc6
      obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_610
      obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 602) hpc7 (by decide) dec_611 (by decide)
      have hx5_8 : s8.getReg .x5 = BitVec.ofInt 64 (8 * (m' : Int) - 8) := by
        rw [hu8.get_ne (by decide), hu7.get_eq (by decide), hrg6, hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, hx5_nat]
        apply BitVec.eq_of_toInt_eq
        have hword : (word (8 * m')).toInt = 8 * (m' : Int) := by
          unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), ite_cond_eq_true _ _ (eq_true (by omega))]
          push_cast; ring
        rw [BitVec.toInt_add, hword, show (signExtend12 (4088#12)).toInt = -8 from by decide,
            BitVec.toInt_ofInt]
        congr 1
      obtain ⟨fin, rrest, hpcF, hregsF, hmemF, ha0F⟩ :=
        ih (by omega) s8 hpc8
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hra6])
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha0])
          (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hrg6, hu5.get_ne (by decide),
                  hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1, ha1])
          hx5_8 ((hregs6.of_regUpdate hu7 rfl).of_regUpdate hu8 rfl)
          (fun a => by rw [hu8.2, hu7.2, hmem6])
      refine ⟨fin, (rpre.thenDo r7 |>.thenDo r8 |>.thenDo rrest).mono (by omega) (by omega),
        hpcF, hregsF, hmemF, ?_⟩
      rw [ha0F, readUN_succ, readUN_succ, heq]
      simp
    · have hne : s5.getReg .x28 ≠ s5.getReg .x29 := by rw [h28, h29]; exact heq
      simp only [hne, ↓reduceIte] at hpc6
      obtain ⟨s7, r7, hpc7, hu7⟩ := exec_sltu (regions := regions) hpc6 (by decide) dec_608
      obtain ⟨fin, r8, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc7 (by decide) hret dec_609
        (by rw [hu7.get_ne (by decide), hra6])
      refine ⟨fin, (rpre.thenDo r7 |>.thenDo r8).mono (by omega) (by omega), hpcF,
        (hregs6.of_regUpdate hu7 rfl).of_regEq hrgF,
        fun a => by rw [hmeF, hu7.2, hmem6], ?_⟩
      rw [hrgF, hu7.get_eq (by decide), hrg6, h28, hrg6, h29]
      simp only [BitVec.ult, decide_eq_true_eq, readUN_lt_iff_high heq]

theorem lt20_spec {regions : MemoryRegions} {s0 aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions) (ha : aSlot < NUM_SLOTS) (hb : bSlot < NUM_SLOTS)
    (hret : retIdx < 2 ^ 40) (hpc : s.pc = pcAt 596) (hra : s.getReg .x1 = pcAt retIdx)
    (ha0 : s.getReg .x10 = word (slotAddr s0 aSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 bSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 160 160 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧
      (∀ a, fin.getMem a = s.getMem a) ∧
      fin.getReg .x10 =
        if readS20 s.getMem (slotAddr s0 aSlot) < readS20 s.getMem (slotAddr s0 bSlot)
        then 1 else 0 := by
  have haddrA : s.getReg .x10 + signExtend12 (152#12) = word (slotAddr s0 aSlot + 8 * 19) := by
    rw [ha0, show signExtend12 (152#12) = word 152 from rfl, word_add_nat]
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_ld hpc (by decide) dec_596 haddrA
    (hv.limb_inMem ha (j := 19) (by decide)) (hv.limb_aligned _ _) (hv.perm aSlot ha 19 (by decide)).1
  have haddrB : s1.getReg .x11 + signExtend12 (152#12) = word (slotAddr s0 bSlot + 8 * 19) := by
    rw [hu1.get_ne (by decide), ha1, show signExtend12 (152#12) = word 152 from rfl, word_add_nat]
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_597 haddrB
    (hv.limb_inMem hb (j := 19) (by decide)) (hv.limb_aligned _ _) (hv.perm bSlot hb 19 (by decide)).1
  obtain ⟨s3, r3, hpc3, hrg3, hme3⟩ := exec_beq (regions := regions) (tgtIdx := 601) hpc2 (by decide) dec_598 (by decide)
  have h28 : s2.getReg .x28 = s.getMem (word (slotAddr s0 aSlot + 152)) := by
    rw [hu2.get_ne (by decide), hu1.get_eq (by decide)]
  have h29 : s2.getReg .x29 = s.getMem (word (slotAddr s0 bSlot + 152)) := by
    rw [hu2.get_eq (by decide), hu1.2]
  have hregs3 : LeafRegsPreserved s s3 :=
    (((LeafRegsPreserved.refl s).of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regEq hrg3
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hme3, hu2.2, hu1.2]
  have hra3 : s3.getReg .x1 = pcAt retIdx := by
    rw [hrg3, hu2.get_ne (by decide), hu1.get_ne (by decide), hra]
  by_cases heq : s.getMem (word (slotAddr s0 aSlot + 152)) = s.getMem (word (slotAddr s0 bSlot + 152))
  · have hbeq : s2.getReg .x28 = s2.getReg .x29 := by rw [h28, h29, heq]
    simp only [hbeq, ↓reduceIte] at hpc3
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_601
    obtain ⟨fin, rlp, hpcF, hregsF, hmemF, ha0F⟩ :=
      lt20_loop hv ha hb hret s 19 le_rfl s4 hpc4
        (by rw [hu4.get_ne (by decide), hra3])
        (by rw [hu4.get_ne (by decide), hrg3, hu2.get_ne (by decide), hu1.get_ne (by decide), ha0])
        (by rw [hu4.get_ne (by decide), hrg3, hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
        (by rw [hu4.get_eq (by decide), show s3.getReg .x0 = 0 from rfl]; decide)
        (hregs3.of_regUpdate hu4 rfl) (fun a => by rw [hu4.2, hmem3])
    refine ⟨fin, (r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo rlp).mono (by decide) (by decide),
      hpcF, hregsF, hmemF, ?_⟩
    rw [ha0F, readS20_eq_top_add_lower, readS20_eq_top_add_lower, heq]
    have hiff : (readUN 19 s.getMem (slotAddr s0 aSlot) : Int) < (readUN 19 s.getMem (slotAddr s0 bSlot) : Int) ↔
        readUN 19 s.getMem (slotAddr s0 aSlot) < readUN 19 s.getMem (slotAddr s0 bSlot) := Int.ofNat_lt
    simp only [add_lt_add_iff_left, hiff]
  · have hne : s2.getReg .x28 ≠ s2.getReg .x29 := by rw [h28, h29]; exact heq
    simp only [hne, ↓reduceIte] at hpc3
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_slt (regions := regions) hpc3 (by decide) dec_599
    obtain ⟨fin, r5, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc4 (by decide) hret dec_600
      (by rw [hu4.get_ne (by decide), hra3])
    refine ⟨fin, (r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5).mono (by decide) (by decide),
      hpcF, (hregs3.of_regUpdate hu4 rfl).of_regEq hrgF, fun a => by rw [hmeF, hu4.2, hmem3], ?_⟩
    rw [hrgF, hu4.get_eq (by decide), hrg3, h28, hrg3, h29, readS20_eq_top_add_lower, readS20_eq_top_add_lower]
    have hneInt : (s.getMem (word (slotAddr s0 aSlot + 152))).toInt ≠
        (s.getMem (word (slotAddr s0 bSlot + 152))).toInt :=
      fun h => heq (BitVec.eq_of_toInt_eq h)
    have hloA : (readUN 19 s.getMem (slotAddr s0 aSlot) : Int) < (2 : Int) ^ (64 * 19) := by
      exact_mod_cast readUN_lt 19 s.getMem (slotAddr s0 aSlot)
    have hloB : (readUN 19 s.getMem (slotAddr s0 bSlot) : Int) < (2 : Int) ^ (64 * 19) := by
      exact_mod_cast readUN_lt 19 s.getMem (slotAddr s0 bSlot)
    have h0A : (0 : Int) ≤ (readUN 19 s.getMem (slotAddr s0 aSlot) : Int) := Int.natCast_nonneg _
    have h0B : (0 : Int) ≤ (readUN 19 s.getMem (slotAddr s0 bSlot) : Int) := Int.natCast_nonneg _
    have hP : (0 : Int) < (2 : Int) ^ (64 * 19) := by positivity
    set P : Int := (2 : Int) ^ (64 * 19)
    set ta : Int := (s.getMem (word (slotAddr s0 aSlot + 152))).toInt
    set tb : Int := (s.getMem (word (slotAddr s0 bSlot + 152))).toInt
    have hiff : ta * P + (readUN 19 s.getMem (slotAddr s0 aSlot) : Int) <
        tb * P + (readUN 19 s.getMem (slotAddr s0 bSlot) : Int) ↔ ta < tb := by
      constructor
      · intro hlt; by_contra hge
        have : tb + 1 ≤ ta := by omega
        nlinarith
      · intro hlt
        have : ta + 1 ≤ tb := by omega
        nlinarith
    have hslt : (s.getMem (word (slotAddr s0 aSlot + 152))).slt (s.getMem (word (slotAddr s0 bSlot + 152))) = true ↔ ta < tb :=
      BitVec.slt_iff_toInt_lt
    simp only [hslt, hiff]

end HermiteSVP.LLL12
