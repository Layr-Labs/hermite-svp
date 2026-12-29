import Submission.BigIntLeaf2

/-!
# Verified Multi-Limb Multiplication (`bi_mul_u`, `bi_mul_s`, Universal in `L`)

- `bi_mul_u` (224..268): unsigned schoolbook `L × L → 2L` multiplication (uses header slots `32, 128..159`).
- `bi_mul_s` (269..336): signed two's-complement `L × L → 2L` multiplication (uses `T_SA`, `T_SB`, header `24, 128..159, 208..215`).
  Exact for ALL signed `L`-limb inputs (even `-2^(64*L - 1)`!).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Callee-saved registers preserved by every non-leaf `bi_*` routine: `ra, s0..s11`. -/
def IsCalleeSaved (r : Reg) : Prop :=
  r = .x1 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨
  r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4

/-- Generalized memory frame: agrees between `s` and `s'` outside predicate `P`. -/
def MemExcept (s s' : State) (P : Nat → Prop) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → ¬P a → rdW s' a = rdW s a

theorem MemExcept.refl (s : State) (P : Nat → Prop) : MemExcept s s P := fun _ _ _ => rfl

theorem MemExcept.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (P : Nat → Prop) :
    MemExcept s s' P := fun a _ _ => by simp [rdW, MachineState.getMem, h]

theorem MemExcept.of_memOnlyIn {s s' : State} {lo hi : Nat} {P : Nat → Prop}
    (h : MemOnlyIn s s' lo hi) (hsub : ∀ a, lo ≤ a → a < hi → P a) : MemExcept s s' P :=
  fun a ha hnot => h a ha (by by_contra h' ; push Not at h'; exact hnot (hsub a h'.1 h'.2))

theorem MemExcept.trans {s0 s1 s2 : State} {P : Nat → Prop}
    (h1 : MemExcept s0 s1 P) (h2 : MemExcept s1 s2 P) : MemExcept s0 s2 P :=
  fun a ha hnot => (h2 a ha hnot).trans (h1 a ha hnot)

theorem MemExcept.mono {s s' : State} {P Q : Nat → Prop}
    (h : MemExcept s s' P) (hsub : ∀ a, P a → Q a) : MemExcept s s' Q :=
  fun a ha hnot => h a ha (fun hp => hnot (hsub a hp))

theorem MemExcept.getU_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getU s' ptr L = getU s ptr L :=
  getU_congr fun j hj => h (ptr + 8 * j) (by omega) (hdisj j hj)

theorem MemExcept.getS_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getS s' ptr L = getS s ptr L := by
  unfold getS; rw [h.getU_eq hptr hdisj]

/-- Common globals frame for `Gen` routines (`sb`, `temps_base`, `stride_d`). -/
def InRange (a lo hi : Nat) : Prop := lo ≤ a ∧ a < hi

/-- `sb` header is writable (32 doublewords = 256 bytes). -/
abbrev HdrOk (regions : MemoryRegions) (sb : Nat) : Prop :=
  BufOk regions sb 32 true

theorem bv64_slli1 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_srli63_msb (w : BitVec 64) :
    w >>> (63 : BitVec 6).toNat = (if w.toNat < 2 ^ 63 then 0#64 else 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  split_ifs with h <;> (norm_num; omega)

/-- Helper: `getU` of `dst` updated at limb `k` (`k < M`) increases by `(w_new - w_old) * 2^(64*k)`. -/
theorem getU_update_limb {s s' : State} {dst M k : Nat} (hk : k < M)
    (hother : ∀ j, j < M → j ≠ k → rdW s' (dst + 8 * j) = rdW s (dst + 8 * j)) :
    getU s' dst M + (rdW s (dst + 8 * k)).toNat * 2 ^ (64 * k) =
      getU s dst M + (rdW s' (dst + 8 * k)).toNat * 2 ^ (64 * k) := by
  unfold getU
  have hmem : k ∈ Finset.range M := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase (Finset.range M) (fun i => (rdW s' (dst + 8 * i)).toNat * 2 ^ (64 * i)) hmem,
      ← Finset.add_sum_erase (Finset.range M) (fun i => (rdW s (dst + 8 * i)).toNat * 2 ^ (64 * i)) hmem]
  have heq : ∑ i ∈ (Finset.range M).erase k, (rdW s' (dst + 8 * i)).toNat * 2 ^ (64 * i) =
      ∑ i ∈ (Finset.range M).erase k, (rdW s (dst + 8 * i)).toNat * 2 ^ (64 * i) :=
    Finset.sum_congr rfl fun i hi => by
      have ⟨hne, hm⟩ := Finset.mem_erase.mp hi
      rw [hother i (Finset.mem_range.mp hm) hne]
  rw [heq]; omega

/-- Helper: exact unsigned partial sum after completing outer iterations `0..i-1` of schoolbook mul. -/
theorem mul_outer_eq (s0 : State) (pa pb i L : Nat) :
    getU s0 pa (i + 1) * getU s0 pb L =
      getU s0 pa i * getU s0 pb L + (rdW s0 (pa + 8 * i)).toNat * getU s0 pb L * 2 ^ (64 * i) := by
  rw [getU_succ]; ring

-- =====================================================================
-- 1. bi_mul_u (224..268): dst[0..2L-1] := pa[0..L-1] * pb[0..L-1]
--    Pre: dst disjoint from pa, pb, and header [sb, sb+256).
-- =====================================================================
private theorem mu_inner {regions : MemoryRegions} {dst pa pb L i ret : Nat} {ai : BitVec 64}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hi : i < L) (hL : L < 2 ^ 59) :
    ∀ (rem j c : Nat) (s0 s : State),
      j + rem = L → c < 2 ^ 64 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 242) →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      s.getReg .x14 = BitVec.ofNat 64 i →
      s.getReg .x15 = BitVec.ofNat 64 j →
      s.getReg .x16 = BitVec.ofNat 64 c →
      s.getReg .x17 = ai →
      (∀ t, t < L → rdW s (pb + 8 * t) = rdW s0 (pb + 8 * t)) →
      (∀ t, i + L ≤ t → t < 2 * L → rdW s (dst + 8 * t) = 0#64) →
      getU s dst (2 * L) + c * 2 ^ (64 * (i + j)) =
        getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb j * 2 ^ (64 * i) →
      ∃ s' : State, GuardedRunsLe regions s s' (5 + 19 * rem) (5 + 21 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * 265) ∧
        (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
        s'.getReg .x10 = BitVec.ofNat 64 dst ∧
        s'.getReg .x11 = s.getReg .x11 ∧
        s'.getReg .x12 = BitVec.ofNat 64 pb ∧
        s'.getReg .x13 = BitVec.ofNat 64 L ∧
        s'.getReg .x14 = BitVec.ofNat 64 i ∧
        MemOnlyIn s s' (dst + 8 * (i + j)) (dst + 8 * (i + L + 1)) ∧
        getU s' dst (2 * L) = getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb L * 2 ^ (64 * i) := by
  have _ := hpa; have _ := hdisj_a
  have hdst_lt := hdst.lt_pow64
  have hpb_lt := hpb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro j c s0 s hsum hc hpc hx10 hx12 hx13 hx14 hx15 hx16 hx17 _ hzero hinv
    have hj : j = L := by omega
    subst hj
    have hge := bv64_bge_true_of_ge (i := j) (L := j) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 242) (target := 261)
      (by omega) hpc dec_242 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx15, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (76 : BitVec 13) = BitVec.ofNat 13 76 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 242) (target := 261) (off := 76) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 261)
      (rd := .x5) (val := BitVec.ofNat 64 (i + j)) (by omega) hpc1 dec_261 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x14).trans hx14, (hr1 .x13).trans hx13, bv64_add]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 262)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * (i + j))) (by omega) hpc2 dec_262 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_2, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 263)
      (rd := .x5) (val := BitVec.ofNat 64 (dst + 8 * (i + j))) (by omega) hpc3 dec_263 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)), hx5_3, bv64_add]) (by decide)
    have hwd := hdst.word (show i + j < 2 * j by omega)
    obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 264)
      (addr := dst + 8 * (i + j)) (by omega) hpc4 dec_264 (by rw [hx5_4, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    have hzero_old : rdW s (dst + 8 * (i + j)) = 0#64 :=
      hzero (i + j) le_rfl (by omega)
    have hU : getU s5 dst (2 * j) = getU s0 pa i * getU s0 pb j + ai.toNat * getU s0 pb j * 2 ^ (64 * i) := by
      have hupd := getU_update_limb (s := s4) (s' := s5) (dst := dst) (M := 2 * j) (k := i + j) (by omega)
        (fun t _ hne => hfr5 (dst + 8 * t) (by omega) (by omega))
      have h4eq : getU s4 dst (2 * j) = getU s dst (2 * j) :=
        getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]
      have hw4 : rdW s4 (dst + 8 * (i + j)) = 0#64 := by
        rw [show rdW s4 (dst + 8 * (i + j)) = rdW s (dst + 8 * (i + j)) by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]]
        exact hzero_old
      have hw5 : rdW s5 (dst + 8 * (i + j)) = BitVec.ofNat 64 c :=
        hwr5.trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16).trans hx16))))
      rw [h4eq, hw4, hw5, bv64_toNat_eq hc] at hupd
      simp at hupd; omega
    have hkeep : ∀ r, r ≠ .x5 → s5.getReg r = s.getReg r := fun r hr =>
      (hr5 r).trans ((hr4 r hr).trans ((hr3 r hr).trans ((hr2 r hr).trans (hr1 r))))
    refine ⟨s5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).mono (by omega) (by simp only [instructionCycles]; omega),
      hpc5, fun r hr => hkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      (hkeep .x10 (by decide)).trans hx10, hkeep .x11 (by decide), (hkeep .x12 (by decide)).trans hx12,
      (hkeep .x13 (by decide)).trans hx13, (hkeep .x14 (by decide)).trans hx14,
      fun a ha hd => by rw [hfr5 a ha (by omega)]; simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1], hU⟩
  | succ rem ih =>
    intro j c s0 s hsum hc hpc hx10 hx12 hx13 hx14 hx15 hx16 hx17 hb_eq hzero hinv
    have hj : j < L := by omega
    have hlt := bv64_bge_false_of_lt (i := j) (L := L) hj (by omega)
    let bj : BitVec 64 := rdW s0 (pb + 8 * j)
    let lo : BitVec 64 := ai * bj
    let hi_w : BitVec 64 := BitVec.ofNat 64 ((ai.toNat * bj.toNat) / 2 ^ 64)
    let dold : BitVec 64 := rdW s (dst + 8 * (i + j))
    let w1 : BitVec 64 := lo + dold
    let c1 : Nat := if w1.toNat < lo.toNat then 1 else 0
    let w2 : BitVec 64 := w1 + BitVec.ofNat 64 c
    let c2 : Nat := if w2.toNat < w1.toNat then 1 else 0
    let c' : Nat := (hi_w + BitVec.ofNat 64 c1 + BitVec.ofNat 64 c2).toNat
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 242) (target := 243)
      (by omega) hpc dec_242 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx15, hx13, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 243)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * j)) (by omega) hpc1 dec_243 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x15).trans hx15, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 244)
      (rd := .x5) (val := BitVec.ofNat 64 (pb + 8 * j)) (by omega) hpc2 dec_244 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12), hx5_2, bv64_add]) (by decide)
    have hwb := hpb.word hj
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 245)
      (addr := pb + 8 * j) (by omega) hpc3 dec_245 (by rw [hx5_3, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
    have hx6_bj : s4.getReg .x6 = bj := by
      rw [hx6_4, show rdW s3 (pb + 8 * j) = rdW s (pb + 8 * j) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact hb_eq j hj
    have hx17_4 : s4.getReg .x17 = ai := (hr4 .x17 (by decide)).trans ((hr3 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans ((hr1 .x17).trans hx17)))
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 246)
      (rd := .x7) (val := lo) (by omega) hpc4 dec_246 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx17_4, hx6_bj]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 247)
      (rd := .x28) (val := hi_w) (by omega) hpc5 dec_247 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x17 (by decide)).trans hx17_4, (hr5 .x6 (by decide)).trans hx6_bj, rv64_mulhu_eq]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 248)
      (rd := .x5) (val := BitVec.ofNat 64 (i + j)) (by omega) hpc6 dec_248 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h14 : s6.getReg .x14 = BitVec.ofNat 64 i := (hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)))))
          have h15 : s6.getReg .x15 = BitVec.ofNat 64 j := (hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15).trans hx15)))))
          rw [h14, h15, bv64_add]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 249)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * (i + j))) (by omega) hpc7 dec_249 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_7, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 250)
      (rd := .x5) (val := BitVec.ofNat 64 (dst + 8 * (i + j))) (by omega) hpc8 dec_250 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h10 : s8.getReg .x10 = BitVec.ofNat 64 dst := (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))))
          rw [h10, hx5_8, bv64_add]) (by decide)
    have hwd := hdst.word (show i + j < 2 * L by omega)
    have hwdr := hdst.toRead.word (show i + j < 2 * L by omega)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9) (idx := 251)
      (addr := dst + 8 * (i + j)) (by omega) hpc9 dec_251 (by rw [hx5_9, sext12_zero, BitVec.add_zero]) hwdr.1 hwdr.2.1 hwdr.2.2 (by decide)
    have hx29_d : s10.getReg .x29 = dold := by
      rw [hx29_10]; simp [dold, rdW, MachineState.getMem, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hx7_10 : s10.getReg .x7 = lo := (hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5))))
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 252)
      (rd := .x30) (val := w1) (by omega) hpc10 dec_252 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx7_10, hx29_d]) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx31_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 253)
      (rd := .x31) (val := BitVec.ofNat 64 c1) (by omega) hpc11 dec_253 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_11, (hr11 .x7 (by decide)).trans hx7_10]
          rw [BitVec.ult]; by_cases h : w1.toNat < lo.toNat <;> simp [c1, h]) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 254)
      (rd := .x28) (val := hi_w + BitVec.ofNat 64 c1) (by omega) hpc12 dec_254 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h28 : s12.getReg .x28 = hi_w := (hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6)))))
          rw [h28, hx31_12]) (by decide)
    have h16_13 : s13.getReg .x16 = BitVec.ofNat 64 c :=
      (hr13 .x16 (by decide)).trans ((hr12 .x16 (by decide)).trans ((hr11 .x16 (by decide)).trans ((hr10 .x16 (by decide)).trans
        ((hr9 .x16 (by decide)).trans ((hr8 .x16 (by decide)).trans ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans
          ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16).trans hx16))))))))))))
    have h30_13 : s13.getReg .x30 = w1 := (hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans hx30_11)
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 255)
      (rd := .x7) (val := w2) (by omega) hpc13 dec_255 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [h30_13, h16_13]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_alu_ex (regions := regions) (s := s14) (idx := 256)
      (rd := .x31) (val := BitVec.ofNat 64 c2) (by omega) hpc14 dec_256 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx7_14, (hr14 .x30 (by decide)).trans h30_13]
          rw [BitVec.ult]; by_cases h : w2.toNat < w1.toNat <;> simp [c2, h]) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx16_16, hr16⟩ := step_alu_ex (regions := regions) (s := s15) (idx := 257)
      (rd := .x16) (val := BitVec.ofNat 64 c') (by omega) hpc15 dec_257 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans hx28_13), hx31_15]
          dsimp [c']; apply congrArg (fun v => (s15.setReg .x16 v).setPC (s15.pc + 4#64))
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]) (by decide)
    obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (regions := regions) (s := s16) (idx := 258)
      (addr := dst + 8 * (i + j)) (by omega) hpc16 dec_258
      (by
        have h5_16 : s16.getReg .x5 = BitVec.ofNat 64 (dst + 8 * (i + j)) :=
          (hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans
            ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9))))))
        rw [h5_16, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_alu_ex (regions := regions) (s := s17) (idx := 259)
      (rd := .x15) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpc17 dec_259 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have h15_17 : s17.getReg .x15 = BitVec.ofNat 64 j :=
          (hr17 .x15).trans ((hr16 .x15 (by decide)).trans ((hr15 .x15 (by decide)).trans ((hr14 .x15 (by decide)).trans
            ((hr13 .x15 (by decide)).trans ((hr12 .x15 (by decide)).trans ((hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans
              ((hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans
                ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15).trans hx15))))))))))))))))
        rw [h15_17, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18) (idx := 260) (target := 242)
      (by omega) hpc18 dec_260 (pc_jal_bwd (off := 2097080) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s19 (dst + 8 * (i + j)) (dst + 8 * (i + j + 1)) := fun a ha hd => by
      rw [show rdW s19 a = rdW s17 a by simp [rdW, MachineState.getMem, hm19, hm18]]
      rw [hfr17 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_w2 : rdW s19 (dst + 8 * (i + j)) = w2 := by
      rw [show rdW s19 (dst + 8 * (i + j)) = rdW s17 (dst + 8 * (i + j)) by simp [rdW, MachineState.getMem, hm19, hm18], hwr17]
      exact (hr16 .x7 (by decide)).trans ((hr15 .x7 (by decide)).trans hx7_14)
    have hc'_exact : c' = hi_w.toNat + c1 + c2 ∧ c' < 2 ^ 64 := by
      have hai_lt := ai.isLt; have hbj_lt := bj.isLt
      have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
      have hc2_le : c2 ≤ 1 := by dsimp [c2]; split_ifs <;> omega
      have hprod_le : ai.toNat * bj.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hlo_t : lo.toNat = (ai.toNat * bj.toNat) % 2 ^ 64 := BitVec.toNat_mul ai bj
      have hhi_t : hi_w.toNat = (ai.toNat * bj.toNat) / 2 ^ 64 := by
        dsimp [hi_w]; exact bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ai.isLt bj.isLt))
      have hsum_lt : hi_w.toNat + c1 + c2 < 2 ^ 64 := by
        have hhi_le : hi_w.toNat ≤ 2 ^ 64 - 2 := by
          rw [hhi_t]; exact (Nat.div_le_div_right hprod_le).trans (by decide)
        by_cases htop : hi_w.toNat = 2 ^ 64 - 2
        · have hlo_le : lo.toNat ≤ 1 := by
            have : lo.toNat + hi_w.toNat * 2 ^ 64 = ai.toNat * bj.toNat := by omega
            omega
          have h1 : w1.toNat + c1 * 2 ^ 64 = lo.toNat + dold.toNat := by
            have : w1.toNat = (lo.toNat + dold.toNat) % 2 ^ 64 := BitVec.toNat_add lo dold
            have := lo.isLt; have := dold.isLt; dsimp [c1]; split_ifs <;> omega
          have h2 : w2.toNat + c2 * 2 ^ 64 = w1.toNat + c := by
            have : w2.toNat = (w1.toNat + c) % 2 ^ 64 := by simp [w2, BitVec.toNat_add, bv64_toNat_eq hc]
            have := w1.isLt; dsimp [c2]; split_ifs <;> omega
          have := dold.isLt
          omega
        · omega
      have hc'_t : c' = hi_w.toNat + c1 + c2 := by
        dsimp [c']
        simp only [bv64_toNat_eq (by omega : c1 < 2 ^ 64), bv64_toNat_eq (by omega : c2 < 2 ^ 64)]
        omega
      exact ⟨hc'_t, by omega⟩
    have hinv' : getU s19 dst (2 * L) + c' * 2 ^ (64 * (i + (j + 1))) =
        getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb (j + 1) * 2 ^ (64 * i) := by
      have hupd := getU_update_limb (s := s) (s' := s19) (dst := dst) (M := 2 * L) (k := i + j) (by omega)
        (fun t _ hne => hmem_step.rdW_eq (by omega) (by omega))
      have hold : rdW s (dst + 8 * (i + j)) = dold := rfl
      rw [hold, hwr_w2] at hupd
      have hlo_t : lo.toNat = (ai.toNat * bj.toNat) % 2 ^ 64 := BitVec.toNat_mul ai bj
      have hhi_t : hi_w.toNat = (ai.toNat * bj.toNat) / 2 ^ 64 := by
        dsimp [hi_w]; exact bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ai.isLt bj.isLt))
      have h1 : w1.toNat + c1 * 2 ^ 64 = lo.toNat + dold.toNat := by
        have : w1.toNat = (lo.toNat + dold.toNat) % 2 ^ 64 := BitVec.toNat_add lo dold
        have := lo.isLt; have := dold.isLt; dsimp [c1]; split_ifs <;> omega
      have h2 : w2.toNat + c2 * 2 ^ 64 = w1.toNat + c := by
        have : w2.toNat = (w1.toNat + c) % 2 ^ 64 := by simp [w2, BitVec.toNat_add, bv64_toNat_eq hc]
        have := w1.isLt; dsimp [c2]; split_ifs <;> omega
      have hmul : lo.toNat + hi_w.toNat * 2 ^ 64 = ai.toNat * bj.toNat := by omega
      have hp1 : 2 ^ (64 * (i + (j + 1))) = 2 ^ 64 * 2 ^ (64 * (i + j)) := by
        rw [show 64 * (i + (j + 1)) = 64 + 64 * (i + j) by omega, Nat.pow_add]
      have hp2 : 2 ^ (64 * (i + j)) = 2 ^ (64 * j) * 2 ^ (64 * i) := by
        rw [show 64 * (i + j) = 64 * j + 64 * i by omega, Nat.pow_add]
      rw [hp1, hc'_exact.1, getU_succ s0 pb j]
      have ha1 : w1.toNat * 2 ^ (64 * (i + j)) + c1 * (2 ^ 64 * 2 ^ (64 * (i + j))) = (lo.toNat + dold.toNat) * 2 ^ (64 * (i + j)) := by
        rw [← h1]; ring
      have ha2 : w2.toNat * 2 ^ (64 * (i + j)) + c2 * (2 ^ 64 * 2 ^ (64 * (i + j))) = (w1.toNat + c) * 2 ^ (64 * (i + j)) := by
        rw [← h2]; ring
      have ha3 : lo.toNat * 2 ^ (64 * (i + j)) + hi_w.toNat * (2 ^ 64 * 2 ^ (64 * (i + j))) = ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by
        have : (lo.toNat + hi_w.toNat * 2 ^ 64) * 2 ^ (64 * (i + j)) = ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by rw [hmul]
        linarith
      have hmid : ai.toNat * (getU s0 pb j + bj.toNat * 2 ^ (64 * j)) * 2 ^ (64 * i) =
          ai.toNat * getU s0 pb j * 2 ^ (64 * i) + ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by
        rw [hp2]; ring
      linarith
    have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x15 → r ≠ .x16 → r ≠ .x28 →
        r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s19.getReg r = s.getReg r := fun r h5 h6 h7 h15 h16 h28 h29 h30 h31 =>
      (hr19 r).trans ((hr18 r h15).trans ((hr17 r).trans ((hr16 r h16).trans ((hr15 r h31).trans
        ((hr14 r h7).trans ((hr13 r h28).trans ((hr12 r h31).trans ((hr11 r h30).trans ((hr10 r h29).trans
          ((hr9 r h5).trans ((hr8 r h5).trans ((hr7 r h5).trans ((hr6 r h28).trans ((hr5 r h7).trans
            ((hr4 r h6).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r))))))))))))))))))
    have r_body := ((((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19)
    obtain ⟨sf, rf, hpcf, hregf, hx10f, hx11f, hx12f, hx13f, hx14f, hmemf, hUf⟩ :=
      ih (j + 1) c' s0 s19 (by omega) hc'_exact.2 hpc19
        ((hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hkeep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14)
        ((hr19 .x15).trans hx15_18)
        ((hr19 .x16).trans ((hr18 .x16 (by decide)).trans ((hr17 .x16).trans hx16_16)))
        ((hkeep .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
        (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_b with h | h <;> omega)]; exact hb_eq t ht)
        (fun t ht1 ht2 => by rw [hmem_step.rdW_eq (by omega) (by omega)]; exact hzero t ht1 ht2) hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      hx10f, hx11f.trans (hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      hx12f, hx13f, hx14f,
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hUf⟩

private theorem mu_outer {regions : MemoryRegions} {dst pa pb L sb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hdisj_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s0 s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 236) →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 pa →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      s.getReg .x14 = BitVec.ofNat 64 i →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      rdW s (sb + 32) = BitVec.ofNat 64 (4096 + 4 * ret) →
      (∀ t, t < L → rdW s (pa + 8 * t) = rdW s0 (pa + 8 * t)) →
      (∀ t, t < L → rdW s (pb + 8 * t) = rdW s0 (pb + 8 * t)) →
      (∀ t, i + L ≤ t → t < 2 * L → rdW s (dst + 8 * t) = 0#64) →
      getU s dst (2 * L) = getU s0 pa i * getU s0 pb L →
      ∃ s' : State, GuardedRunsLe regions s s' (3 + rem * (13 + 19 * L)) (3 + rem * (13 + 21 * L)) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
        s'.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        MemOnlyIn s s' dst (dst + 16 * L) ∧
        getU s' dst (2 * L) = getU s0 pa L * getU s0 pb L := by
  have hdst_lt := hdst.lt_pow64
  have hpa_lt := hpa.lt_pow64
  have hpb_lt := hpb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro i s0 s hsum hpc _ _ _ hx13 hx14 hx21 hsave _ _ _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 236) (target := 267)
      (by omega) hpc dec_236 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx14, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (124 : BitVec 13) = BitVec.ofNat 13 124 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 236) (target := 267) (off := 124) (by decide) (by decide)))
    have hhs := hhdr.toRead.word (show 4 < 32 by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 267)
      (addr := sb + 32) (by omega) hpc1 dec_267
      (by rw [(hr1 .x21).trans hx21, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (off := 32) (by decide)]) hhs.1 hhs.2.1 hhs.2.2 (by decide)
    have hra2 : s2.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_2.trans ((by simp [rdW, MachineState.getMem, hm1] : rdW s1 (sb + 32) = rdW s (sb + 32)).trans hsave)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_ret_ex (regions := regions) (s := s2) (idx := 268) (target := ret)
      (by omega) hpc2 dec_268 hra2 hret
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
      fun r _ hne => (hr3 r).trans ((hr2 r hne).trans (hr1 r)), (hr3 .x1).trans hra2,
      MemOnlyIn.of_mem_eq (hm3.trans (hm2.trans hm1)) _ _,
      by rw [show getU s3 dst (2 * i) = getU s dst (2 * i) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm3.trans (hm2.trans hm1)]]; exact hinv⟩
  | succ rem ih =>
    intro i s0 s hsum hpc hx10 hx11 hx12 hx13 hx14 hx21 hsave ha_eq hb_eq hzero hinv
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    let ai : BitVec 64 := rdW s0 (pa + 8 * i)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 236) (target := 237)
      (by omega) hpc dec_236 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx14, hx13, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 237)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_237 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x14).trans hx14, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 238)
      (rd := .x5) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_238 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx5_2, bv64_add]) (by decide)
    have hwa := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx17_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 239)
      (addr := pa + 8 * i) (by omega) hpc3 dec_239 (by rw [hx5_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx17_ai : s4.getReg .x17 = ai := by
      rw [hx17_4, show rdW s3 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact ha_eq i hi
    obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 240)
      (rd := .x16) (val := BitVec.ofNat 64 0) (by omega) hpc4 dec_240 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 241)
      (rd := .x15) (val := BitVec.ofNat 64 0) (by omega) hpc5 dec_241 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hm6_eq : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → s6.getReg r = s.getReg r := fun r h5 h15 h16 h17 =>
      (hr6 r h15).trans ((hr5 r h16).trans ((hr4 r h17).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r)))))
    obtain ⟨s7, r7, hpc7, hreg7, hx10_7, hx11_7, hx12_7, hx13_7, hx14_7, hmem7, hU7⟩ :=
      mu_inner (ret := ret) hdst hpa hpb hdisj_a hdisj_b hi hL L 0 0 s0 s6 (by omega) (by decide) hpc6
        ((hkeep6 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hkeep6 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hkeep6 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hkeep6 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14)
        hx15_6 ((hr6 .x16 (by decide)).trans hx16_5)
        ((hr6 .x17 (by decide)).trans ((hr5 .x17 (by decide)).trans hx17_ai))
        (fun t ht => by simp [rdW, MachineState.getMem, hm6_eq]; exact hb_eq t ht)
        (fun t ht1 ht2 => by simp [rdW, MachineState.getMem, hm6_eq]; exact hzero t ht1 ht2)
        (by rw [show getU s6 dst (2 * L) = getU s dst (2 * L) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm6_eq]]
            simpa only [Nat.add_zero, Nat.zero_mul, Nat.mul_zero, getU_zero] using hinv)
    obtain ⟨s8, r8, hpc8, hm8, hx14_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 265)
      (rd := .x14) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc7 dec_265 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx14_7, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8) (idx := 266) (target := 236)
      (by omega) hpc8 dec_266 (pc_jal_bwd (off := 2097032) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s9 dst (dst + 16 * L) := fun a ha hd => by
      rw [show rdW s9 a = rdW s7 a by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hmem7.rdW_eq ha (by omega)]
      simp [rdW, MachineState.getMem, hm6_eq]
    have hmem_hi : ∀ t, i + 1 + L ≤ t → t < 2 * L → rdW s9 (dst + 8 * t) = 0#64 := fun t ht1 ht2 => by
      rw [show rdW s9 (dst + 8 * t) = rdW s7 (dst + 8 * t) by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hmem7.rdW_eq (by omega) (by omega)]
      simp [rdW, MachineState.getMem, hm6_eq]
      exact hzero t (by omega) ht2
    have hsave9 : rdW s9 (sb + 32) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      have hdisj_hdr' : sb + 32 < dst + 8 * (i + 0) ∨ dst + 8 * (i + L + 1) ≤ sb + 32 := by
        rcases hdisj_hdr with h | h <;> omega
      rw [show rdW s9 (sb + 32) = rdW s7 (sb + 32) by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hmem7.rdW_eq (by have := hhdr.lt_pow64; omega) hdisj_hdr']
      simp [rdW, MachineState.getMem, hm6_eq]; exact hsave
    have hkeep9 : ∀ r, IsCalleeSaved r → s9.getReg r = s.getReg r := fun r hr => by
      have h14 : r ≠ .x14 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r).trans ((hr8 r h14).trans ((hreg7 r hr).trans (by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact hkeep6 _ (by decide) (by decide) (by decide) (by decide))))
    have hU9 : getU s9 dst (2 * L) = getU s0 pa (i + 1) * getU s0 pb L := by
      have hm9_7 : s9.mem = s7.mem := hm9.trans hm8
      rw [show getU s9 dst (2 * L) = getU s7 dst (2 * L) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm9_7], hU7, mul_outer_eq]
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hUf⟩ := ih (i + 1) s0 s9 (by omega) hpc9
      ((hr9 .x10).trans ((hr8 .x10 (by decide)).trans hx10_7))
      ((hr9 .x11).trans ((hr8 .x11 (by decide)).trans (hx11_7.trans ((hkeep6 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))))
      ((hr9 .x12).trans ((hr8 .x12 (by decide)).trans hx12_7))
      ((hr9 .x13).trans ((hr8 .x13 (by decide)).trans hx13_7))
      ((hr9 .x14).trans hx14_8)
      ((hkeep9 .x21 (by simp [IsCalleeSaved])).trans hx21) hsave9
      (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_a with h | h <;> omega)]; exact ha_eq t ht)
      (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_b with h | h <;> omega)]; exact hb_eq t ht)
      hmem_hi hU9
    have r_pre := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
    refine ⟨sf, ((((GuardedRunsLe.of_exact r_pre).thenDo r7).thenDo (GuardedRunsLe.of_exact (r8.thenDo r9))).thenDo rf).mono
      (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega), hpcf,
      fun r hr hne => (hregf r hr hne).trans (hkeep9 r hr), hraf,
      hmem_step.trans hmemf, hUf⟩

/-- Header slots written by `bi_mul_u`: `sb + 32` and `sb + 128..159`. -/
def MulHdr (sb a : Nat) : Prop :=
  a = sb + 32 ∨ InRange a (sb + 128) (sb + 160)

theorem run_bi_mul_u {regions : MemoryRegions} {s : State} {dst pa pb L sb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hdisj_hdr_d : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hdisj_hdr_a : pa + 8 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hdisj_hdr_b : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_u))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb) :
    ∃ s' : State, GuardedRunsLe regions s s' (18 + 12 * L + L * (13 + 19 * L)) (18 + 12 * L + L * (13 + 21 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a dst (dst + 16 * L) ∨ MulHdr sb a) ∧
      getU s' dst (2 * L) = getU s pa L * getU s pb L ∧
      rdW s' (sb + 128) = BitVec.ofNat 64 dst ∧
      rdW s' (sb + 152) = BitVec.ofNat 64 L := by
  have hs32 := hhdr.word (show 4 < 32 by decide)
  have hs128 := hhdr.word (show 16 < 32 by decide)
  have hs136 := hhdr.word (show 17 < 32 by decide)
  have hs144 := hhdr.word (show 18 < 32 by decide)
  have hs152 := hhdr.word (show 19 < 32 by decide)
  have hs128r := hhdr.toRead.word (show 16 < 32 by decide)
  have hs136r := hhdr.toRead.word (show 17 < 32 by decide)
  have hs144r := hhdr.toRead.word (show 18 < 32 by decide)
  have hs152r := hhdr.toRead.word (show 19 < 32 by decide)
  have hsb_lt := hhdr.lt_pow64
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 224) (addr := sb + 32)
    (by omega) hpc dec_224 (by rw [hx21, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (off := 32) (by decide)]) hs32.1 hs32.2.1 hs32.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 225) (addr := sb + 128)
    (by omega) hpc1 dec_225 (by rw [(hr1 .x21).trans hx21, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128.1 hs128.2.1 hs128.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 226) (addr := sb + 136)
    (by omega) hpc2 dec_226 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136.1 hs136.2.1 hs136.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 227) (addr := sb + 144)
    (by omega) hpc3 dec_227 (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21)), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144.1 hs144.2.1 hs144.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 228) (addr := sb + 152)
    (by omega) hpc4 dec_228 (by rw [(hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21))), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152.1 hs152.2.1 hs152.2.2
  have hkeep5 : ∀ r, s5.getReg r = s.getReg r := fun r =>
    (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 229)
    (rd := .x11) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpc5 dec_229 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hkeep5 .x13).trans hx13, bv64_slli1 (by omega)]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6) (idx := 230) (target := lbl_bi_zero)
    (by omega) hpc6 dec_230 (pc_jal_bwd (off := 2096596) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  obtain ⟨s8, r8, hpc8, hreg8, hmem8, hz8⟩ := run_bi_zero hdst (by omega) (by omega) hpc7 hx1_7
    ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hkeep5 .x10).trans hx10)))
    ((hr7 .x11 (by decide)).trans hx11_6)
  have hmem_pre : MemExcept s s8 (fun a => InRange a dst (dst + 16 * L) ∨ MulHdr sb a) := by
    intro a ha hnot
    have h1 : ¬(dst ≤ a ∧ a < dst + 16 * L) := fun h => hnot (Or.inl h)
    have h2 : ¬MulHdr sb a := fun h => hnot (Or.inr h)
    simp only [MulHdr, InRange] at h2; push Not at h2
    rw [hmem8.rdW_eq ha (by omega)]
    rw [show rdW s7 a = rdW s5 a by simp [rdW, MachineState.getMem, hm7, hm6]]
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hs5_rd : ∀ off, off = 32 ∨ off = 128 ∨ off = 136 ∨ off = 144 ∨ off = 152 →
      rdW s8 (sb + off) = rdW s5 (sb + off) := fun off hoff => by
    rw [hmem8.rdW_eq (by omega) (by rcases hdisj_hdr_d with h | h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hm7, hm6]
  have h21_8 : s8.getReg .x21 = BitVec.ofNat 64 sb :=
    (hreg8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hkeep5 .x21).trans hx21)))
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8) (idx := 231) (addr := sb + 128)
    (by omega) hpc8 dec_231 (by rw [h21_8, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128r.1 hs128r.2.1 hs128r.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9) (idx := 232) (addr := sb + 136)
    (by omega) hpc9 dec_232 (by rw [(hr9 .x21 (by decide)).trans h21_8, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136r.1 hs136r.2.1 hs136r.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10) (idx := 233) (addr := sb + 144)
    (by omega) hpc10 dec_233 (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans h21_8), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144r.1 hs144r.2.1 hs144r.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11) (idx := 234) (addr := sb + 152)
    (by omega) hpc11 dec_234 (by rw [(hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans h21_8)), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152r.1 hs152r.2.1 hs152r.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx14_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 235)
    (rd := .x14) (val := BitVec.ofNat 64 0) (by omega) hpc12 dec_235 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hm13_8 : s13.mem = s8.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
  have hsave13 : rdW s13 (sb + 32) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [show rdW s13 (sb + 32) = rdW s8 (sb + 32) by simp [rdW, MachineState.getMem, hm13_8], hs5_rd 32 (Or.inl rfl)]
    rw [hfr5 (sb + 32) (by omega) (by omega), hfr4 (sb + 32) (by omega) (by omega),
        hfr3 (sb + 32) (by omega) (by omega), hfr2 (sb + 32) (by omega) (by omega), hwr1, hra]
  have hval_ld : ∀ off, rdW s8 (sb + off) = rdW s5 (sb + off) → True := fun _ _ => trivial
  have _ := hval_ld
  have hx10_13 : s13.getReg .x10 = BitVec.ofNat 64 dst :=
    (hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans
      (hx10_9.trans ((hs5_rd 128 (Or.inr (Or.inl rfl))).trans (by
        rw [hfr5 (sb + 128) (by omega) (by omega), hfr4 (sb + 128) (by omega) (by omega),
            hfr3 (sb + 128) (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]))))))
  have hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 pa :=
    (hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans
      (hx11_10.trans ((by simp [rdW, MachineState.getMem, hm9] : rdW s9 (sb + 136) = rdW s8 (sb + 136)).trans
        ((hs5_rd 136 (Or.inr (Or.inr (Or.inl rfl)))).trans (by
          rw [hfr5 (sb + 136) (by omega) (by omega), hfr4 (sb + 136) (by omega) (by omega),
              hwr3, (hr2 .x11).trans ((hr1 .x11).trans hx11)]))))))
  have hx12_13 : s13.getReg .x12 = BitVec.ofNat 64 pb :=
    (hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans
      (hx12_11.trans ((by simp [rdW, MachineState.getMem, hm10, hm9] : rdW s10 (sb + 144) = rdW s8 (sb + 144)).trans
        ((hs5_rd 144 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans (by
          rw [hfr5 (sb + 144) (by omega) (by omega), hwr4, (hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12).trans hx12))])))))
  have hx13_13 : s13.getReg .x13 = BitVec.ofNat 64 L :=
    (hr13 .x13 (by decide)).trans
      (hx13_12.trans ((by simp [rdW, MachineState.getMem, hm11, hm10, hm9] : rdW s11 (sb + 152) = rdW s8 (sb + 152)).trans
        ((hs5_rd 152 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans (by
          rw [hwr5, (hr4 .x13).trans ((hr3 .x13).trans ((hr2 .x13).trans ((hr1 .x13).trans hx13)))]))))
  have h21_13 : s13.getReg .x21 = BitVec.ofNat 64 sb :=
    (hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans h21_8))))
  have hzero13 : ∀ t, 0 + L ≤ t → t < 2 * L → rdW s13 (dst + 8 * t) = 0#64 := fun t _ ht2 => by
    rw [show rdW s13 (dst + 8 * t) = rdW s8 (dst + 8 * t) by simp [rdW, MachineState.getMem, hm13_8]]
    exact (getU_eq_zero_iff s8 dst (2 * L)).mp hz8 t ht2
  obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hUf⟩ :=
    mu_outer hdst hpa hpb hhdr hdisj_a hdisj_b hdisj_hdr_d hL hret L 0 s s13 (by omega) hpc13
      hx10_13 hx11_13 hx12_13 hx13_13 hx14_13 h21_13 hsave13
      (fun t ht => by
        rw [show rdW s13 (pa + 8 * t) = rdW s8 (pa + 8 * t) by simp [rdW, MachineState.getMem, hm13_8]]
        exact hmem_pre (pa + 8 * t) (by have := hpa.lt_pow64; omega) (by rcases hdisj_a with h1 | h1 <;> rcases hdisj_hdr_a with h2 | h2 <;> simp [MulHdr, InRange] <;> omega))
      (fun t ht => by
        rw [show rdW s13 (pb + 8 * t) = rdW s8 (pb + 8 * t) by simp [rdW, MachineState.getMem, hm13_8]]
        exact hmem_pre (pb + 8 * t) (by have := hpb.lt_pow64; omega) (by rcases hdisj_b with h1 | h1 <;> rcases hdisj_hdr_b with h2 | h2 <;> simp [MulHdr, InRange] <;> omega))
      hzero13 (by rw [show getU s13 dst (2 * L) = getU s8 dst (2 * L) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm13_8], hz8, getU_zero, Nat.zero_mul])
  have r_pre1 := ((((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo
    (GuardedRunsLe.of_exact (r6.thenDo r7))).thenDo r8).thenDo
    (GuardedRunsLe.of_exact ((((r9.thenDo r10).thenDo r11).thenDo r12).thenDo r13)))
  refine ⟨sf, (r_pre1.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => by
      by_cases h1 : r = .x1
      · subst h1; exact hraf.trans hra.symm
      · have hnot : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        have h13 : s13.getReg r = s8.getReg r :=
          (hr13 r hnot.2.2.2.2).trans ((hr12 r hnot.2.2.2.1).trans ((hr11 r hnot.2.2.1).trans ((hr10 r hnot.2.1).trans (hr9 r hnot.1))))
        have h8 : s8.getReg r = s.getReg r :=
          (hreg8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans
            ((hr7 r h1).trans ((hr6 r hnot.2.1).trans (hkeep5 r)))
        exact (hregf r hr h1).trans (h13.trans h8),
    (hmem_pre.trans (MemExcept.of_mem_eq hm13_8 _)).trans (MemExcept.of_memOnlyIn hmemf fun a h1 h2 => Or.inl ⟨h1, h2⟩),
    hUf,
    (hmemf.rdW_eq (by omega) (by rcases hdisj_hdr_d with h | h <;> omega)).trans
      ((by simp [rdW, MachineState.getMem, hm13_8] : rdW s13 (sb + 128) = rdW s8 (sb + 128)).trans
        ((hs5_rd 128 (Or.inr (Or.inl rfl))).trans (by
          rw [hfr5 (sb + 128) (by omega) (by omega), hfr4 (sb + 128) (by omega) (by omega),
              hfr3 (sb + 128) (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]))),
    (hmemf.rdW_eq (by omega) (by rcases hdisj_hdr_d with h | h <;> omega)).trans
      ((by simp [rdW, MachineState.getMem, hm13_8] : rdW s13 (sb + 152) = rdW s8 (sb + 152)).trans
        ((hs5_rd 152 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans (by
          rw [hwr5, (hr4 .x13).trans ((hr3 .x13).trans ((hr2 .x13).trans ((hr1 .x13).trans hx13)))])))⟩

end HermiteSVP.Gen
