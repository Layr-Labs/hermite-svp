import Submission.Image
import Submission.Arith

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Template unfolding for one row -/

section RowTemplates
variable (mi mo off : Nat)

theorem rowInstr_ld {j : Nat} (hj : j < mi) :
    rowInstr mi mo off (2 * j) = .base (.LD .x9 .x10 (BitVec.ofNat 12 (8 * j))) := by
  have h1 : 2 * j < 2 * mi := by omega
  have h2 : 2 * j % 2 = 0 := by omega
  have h3 : 2 * j / 2 = j := by omega
  simp only [rowInstr, if_pos h1, if_pos h2, h3]

theorem rowInstr_sd {j : Nat} (hj : j < mi) :
    rowInstr mi mo off (2 * j + 1) = .base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * j))) := by
  have h1 : 2 * j + 1 < 2 * mi := by omega
  have h2 : ¬ (2 * j + 1) % 2 = 0 := by omega
  have h3 : (2 * j + 1) / 2 = j := by omega
  simp only [rowInstr, if_pos h1, if_neg h2, h3]

theorem rowInstr_srai : rowInstr mi mo off (2 * mi) = .base (.SRAI .x9 .x9 63) := by
  have h1 : ¬ 2 * mi < 2 * mi := by omega
  simp only [rowInstr, if_neg h1, if_true]

theorem rowInstr_pad {j : Nat} (hj : mi + j < mo) :
    rowInstr mi mo off (2 * mi + 1 + j) =
      .base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (mi + j)))) := by
  have h1 : ¬ 2 * mi + 1 + j < 2 * mi := by omega
  have h2 : ¬ 2 * mi + 1 + j = 2 * mi := by omega
  have h3 : 2 * mi + 1 + j < mi + mo + 1 := by omega
  have h4 : 2 * mi + 1 + j - mi - 1 = mi + j := by omega
  simp only [rowInstr, if_neg h1, if_neg h2, if_pos h3, h4]

theorem rowInstr_add (hmo : mi < mo) :
    rowInstr mi mo off (mi + mo + 1) = .base (.ADD .x10 .x10 .x6) := by
  have h1 : ¬ mi + mo + 1 < 2 * mi := by omega
  have h2 : ¬ mi + mo + 1 = 2 * mi := by omega
  have h3 : ¬ mi + mo + 1 < mi + mo + 1 := by omega
  simp only [rowInstr, if_neg h1, if_neg h2, if_neg h3]

end RowTemplates

section LoopTemplates
variable (mi mo U : Nat) (er : Reg)

theorem loopInstr_beq : loopInstr mi mo U er 0 =
    .base (.BEQ .x11 er (BitVec.ofNat 13 (4 * (U * rowLen mi mo + 3)))) := by
  simp only [loopInstr, if_true]

theorem loopInstr_addi : loopInstr mi mo U er (U * rowLen mi mo + 1) =
    .base (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * U))) := by
  have h1 : ¬ U * rowLen mi mo + 1 = 0 := by omega
  have h2 : ¬ U * rowLen mi mo + 1 ≤ U * rowLen mi mo := by omega
  simp only [loopInstr, if_neg h1, if_neg h2, if_true]

theorem loopInstr_bne : loopInstr mi mo U er (U * rowLen mi mo + 2) =
    .base (.BNE .x11 er (BitVec.ofInt 13 (-((4 * (U * rowLen mi mo + 1) : Nat) : Int)))) := by
  have h1 : ¬ U * rowLen mi mo + 2 = 0 := by omega
  have h2 : ¬ U * rowLen mi mo + 2 ≤ U * rowLen mi mo := by omega
  have h3 : ¬ U * rowLen mi mo + 2 = U * rowLen mi mo + 1 := by omega
  simp only [loopInstr, if_neg h1, if_neg h2, if_neg h3]

end LoopTemplates

/-! ## Addresses -/

theorem destination_shift (n mi mo base r j : Nat) :
    destination n mi mo (base + r) j = destination n mi mo base 0 + 8 * mo * r + 8 * j := by
  unfold destination; ring

theorem source_limb (n mi row j : Nat) : source n mi row j = source n mi row 0 + 8 * j := by
  unfold source; ring

theorem source_next (n mi row : Nat) :
    source n mi (row + 1) 0 = source n mi row 0 + 8 * (n * mi) := by
  unfold source; ring

section Rows

variable {n mi mo : Nat} {input : Nat → Nat → Word} {regions : MemoryRegions}

theorem source_valid (sizes : Sizes n mi mo) {row limb : Nat} (hr : row < n) (hl : limb < mi) :
    accessValid (word (source n mi row limb)) 8 = true := by
  have sep := source_strict_bounds sizes hr hl
  have zeroBound := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
  unfold MEMORY_BYTES at zeroBound
  apply access_word
  · unfold MEMORY_BYTES; omega
  · unfold source DIMENSION_INPUT_BASE; omega

theorem dest_valid (sizes : Sizes n mi mo) {row limb : Nat} (hr : row < n) (hl : limb < mo) :
    accessValid (word (destination n mi mo row limb)) 8 = true := by
  have bound := destination_bounds sizes hr hl
  apply access_word bound
  unfold destination DIMENSION_INPUT_BASE; omega

theorem dest_eq_iff (sizes : Sizes n mi mo) {r1 r2 : Nat} (h1 : r1 ≤ n) (h2 : r2 ≤ n) :
    word (destination n mi mo r1 0) = word (destination n mi mo r2 0) ↔ r1 = r2 := by
  constructor
  · intro h
    by_contra hne
    have b1 := destination_bounds_le sizes h1 (Nat.zero_le mo)
    have b2 := destination_bounds_le sizes h2 (Nat.zero_le mo)
    unfold MEMORY_BYTES at b1 b2
    have hm : 0 < mo := lt_trans sizes.ipos sizes.order
    refine encoded_ne (a := destination n mi mo r1 0) (b := destination n mi mo r2 0)
      (by omega) (by omega) ?_ h
    intro e
    unfold destination at e
    have : r1 * mo = r2 * mo := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hm this)
  · rintro rfl; rfl

/-- Copy the `mi` input limbs of one row, one load and one store at a time. -/
theorem copy_pairs {b base r row off : Nat} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hrow : row = base + r) (hr : row < n) (hoff : off = 8 * mo * r)
    (hsmall : off + 8 * mo ≤ 2048)
    (code : CodeAt b (rowLen mi mo) (rowInstr mi mo off))
    (pc : s.pc = word (4096 + 4 * b))
    (x10 : s.getReg .x10 = word (source n mi row 0))
    (x11 : s.getReg .x11 = word (destination n mi mo base 0))
    (mem : MemoryReady n mi mo input row 0 s) :
    ∀ j, j ≤ mi → ∃ f, GuardedRuns regions image s f (2 * j) (2 * j) ∧
      f.pc = word (4096 + 4 * (b + 2 * j)) ∧
      (∀ x, x ≠ .x9 → f.getReg x = s.getReg x) ∧
      (0 < j → f.getReg .x9 = input row (j - 1)) ∧
      MemoryReady n mi mo input row j f := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ _ => rfl,
      fun h => absurd h (lt_irrefl _), mem⟩
  | succ j ih =>
    intro hj
    obtain ⟨m, run, pcm, frame, _, memm⟩ := ih (by omega)
    have hjm : j < mi := by omega
    have hord := sizes.order
    have himax := sizes.imax
    have fetch1 : fetch image m = some (.base (.LD .x9 .x10 (BitVec.ofNat 12 (8 * j)))) := by
      rw [← rowInstr_ld mi mo off hjm]
      exact fetch_at code (by unfold rowLen; omega) pcm
    have addr1 : m.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * j)) =
        word (source n mi row j) := by
      rw [frame .x10 (by decide), x10, word_add_signExtend12 _ _ (show 8 * j < 2048 by omega), source_limb n mi row j]
    obtain ⟨s1, run1, w1⟩ := ld_spec (by decide) fetch1
      (by rw [addr1]; exact access.load row hr j hjm)
      (by rw [addr1]; exact source_valid sizes hr hjm)
    have v1 : s1.getReg .x9 = input row j := by
      rw [w1.dest, addr1]; exact memm.inputs row hr j hjm
    have pc1 : s1.pc = word (4096 + 4 * (b + (2 * j + 1))) := by
      rw [w1.pc, pcm, word_add_four]; all_goals (congr 1 <;> omega)
    have fetch2 : fetch image s1 =
        some (.base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * j)))) := by
      rw [← rowInstr_sd mi mo off hjm]
      exact fetch_at code (by unfold rowLen; omega) pc1
    have x11s1 : s1.getReg .x11 = word (destination n mi mo base 0) := by
      rw [w1.other .x11 (by decide), frame .x11 (by decide), x11]
    have addr2 : s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * j)) =
        word (destination n mi mo row j) := by
      rw [x11s1, word_add_signExtend12 _ _ (show off + 8 * j < 2048 by omega), hrow,
        destination_shift, hoff]
      congr 1 <;> omega
    obtain ⟨s2, run2, pc2, reg2, memw2⟩ := sd_spec fetch2
      (by rw [addr2]; exact access.store row hr j (lt_trans hjm hord))
      (by rw [addr2]; exact dest_valid sizes hr (lt_trans hjm hord))
    refine ⟨s2, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (run.thenDo run1).thenDo run2
      rwa [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] at h
    · rw [pc2, pc1, word_add_four]; all_goals (congr 1 <;> omega)
    · intro x hx
      rw [reg2 x, w1.other x hx, frame x hx]
    · intro _
      rw [reg2, v1]; rfl
    · apply MemoryReady.store sizes hr (lt_trans hjm hord) memm
      intro a
      rw [memw2 a, addr2, v1, w1.mem a]
      simp only [padded, if_pos hjm]

/-- Store the sign word into the padding limbs. -/
theorem pad_steps {b base r row off : Nat} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hrow : row = base + r) (hr : row < n) (hoff : off = 8 * mo * r)
    (hsmall : off + 8 * mo ≤ 2048)
    (code : CodeAt b (rowLen mi mo) (rowInstr mi mo off))
    (pc : s.pc = word (4096 + 4 * (b + (2 * mi + 1))))
    (x11 : s.getReg .x11 = word (destination n mi mo base 0))
    (x9 : s.getReg .x9 = (input row (mi - 1)).sshiftRight 63)
    (mem : MemoryReady n mi mo input row mi s) :
    ∀ j, j ≤ mo - mi → ∃ f, GuardedRuns regions image s f j j ∧
      f.pc = word (4096 + 4 * (b + (2 * mi + 1 + j))) ∧
      (∀ x, f.getReg x = s.getReg x) ∧
      MemoryReady n mi mo input row (mi + j) f := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ => rfl, by simpa using mem⟩
  | succ j ih =>
    intro hj
    obtain ⟨m, run, pcm, frame, memm⟩ := ih (by omega)
    have hord := sizes.order
    have hjm : mi + j < mo := by omega
    have fetch1 : fetch image m =
        some (.base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (mi + j))))) := by
      rw [← rowInstr_pad mi mo off hjm]
      exact fetch_at code (by unfold rowLen; omega) pcm
    have addr : m.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * (mi + j))) =
        word (destination n mi mo row (mi + j)) := by
      rw [frame .x11, x11, word_add_signExtend12 _ _
        (show off + 8 * (mi + j) < 2048 by omega), hrow, destination_shift, hoff]
      congr 1 <;> omega
    obtain ⟨s1, run1, pc1, reg1, memw1⟩ := sd_spec fetch1
      (by rw [addr]; exact access.store row hr (mi + j) hjm)
      (by rw [addr]; exact dest_valid sizes hr hjm)
    refine ⟨s1, ?_, ?_, ?_, ?_⟩
    · exact run.thenDo run1
    · rw [pc1, pcm, word_add_four]; all_goals (congr 1 <;> omega)
    · intro x; rw [reg1 x, frame x]
    · rw [show mi + (j + 1) = (mi + j) + 1 by omega]
      apply MemoryReady.store sizes hr hjm memm
      intro a
      rw [memw1 a, addr, frame .x9, x9]
      simp only [padded, if_neg (show ¬ mi + j < mi by omega)]

/-- One complete row: copy, sign-extend, pad and advance the source pointer. -/
theorem row_run {b base r row off : Nat} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hrow : row = base + r) (hr : row < n) (hoff : off = 8 * mo * r)
    (hsmall : off + 8 * mo ≤ 2048)
    (code : CodeAt b (rowLen mi mo) (rowInstr mi mo off))
    (pc : s.pc = word (4096 + 4 * b))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi row 0))
    (x11 : s.getReg .x11 = word (destination n mi mo base 0))
    (mem : MemoryReady n mi mo input row 0 s) :
    ∃ f, GuardedRuns regions image s f (rowLen mi mo) (rowLen mi mo) ∧
      f.pc = word (4096 + 4 * (b + rowLen mi mo)) ∧
      f.getReg .x10 = word (source n mi (row + 1) 0) ∧
      (∀ x, x ≠ .x9 → x ≠ .x10 → f.getReg x = s.getReg x) ∧
      MemoryReady n mi mo input (row + 1) 0 f := by
  have hord := sizes.order
  have hipos := sizes.ipos
  obtain ⟨m, run1, pc1, frame1, last1, mem1⟩ :=
    copy_pairs sizes access hrow hr hoff hsmall code pc x10 x11 mem mi le_rfl
  have x9m := last1 hipos
  -- sign extension
  have fetch2 : fetch image m = some (.base (.SRAI .x9 .x9 63)) := by
    rw [← rowInstr_srai mi mo off]
    exact fetch_at code (by unfold rowLen; omega) pc1
  obtain ⟨m2, run2, w2⟩ := srai_spec (by decide) fetch2
  have x9m2 : m2.getReg .x9 = (input row (mi - 1)).sshiftRight 63 := by
    rw [w2.dest, x9m]; rfl
  have pc2 : m2.pc = word (4096 + 4 * (b + (2 * mi + 1))) := by
    rw [w2.pc, pc1, word_add_four]; all_goals (congr 1 <;> omega)
  have x11m2 : m2.getReg .x11 = word (destination n mi mo base 0) := by
    rw [w2.other .x11 (by decide), frame1 .x11 (by decide), x11]
  have mem2 : MemoryReady n mi mo input row mi m2 := mem1.congr w2.mem
  -- padding
  obtain ⟨m3, run3, pc3, frame3, mem3⟩ :=
    pad_steps sizes access hrow hr hoff hsmall code pc2 x11m2 x9m2 mem2 (mo - mi) le_rfl
  have hmo : mi + (mo - mi) = mo := by omega
  rw [hmo] at mem3
  -- advance the source pointer
  have fetch4 : fetch image m3 = some (.base (.ADD .x10 .x10 .x6)) := by
    rw [← rowInstr_add mi mo off hord]
    exact fetch_at code (by unfold rowLen; omega) (t := mi + mo + 1)
      (by rw [pc3]; all_goals (congr 1 <;> omega))
  obtain ⟨s4, run4, w4⟩ := add_spec (by decide) fetch4
  have x10m3 : m3.getReg .x10 = word (source n mi row 0) := by
    rw [frame3, w2.other .x10 (by decide), frame1 .x10 (by decide), x10]
  have x6m3 : m3.getReg .x6 = word (8 * (n * mi)) := by
    rw [frame3, w2.other .x6 (by decide), frame1 .x6 (by decide), x6]
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ((run1.thenDo run2).thenDo run3).thenDo run4
    rwa [show 2 * mi + 1 + (mo - mi) + 1 = rowLen mi mo by unfold rowLen; omega] at h
  · rw [w4.pc, pc3, word_add_four]; all_goals (congr 1 <;> (unfold rowLen; omega))
  · rw [w4.dest, x10m3, x6m3, word_add_word, source_next]
  · intro x hx9 hx10
    rw [w4.other x hx10, frame3, w2.other x hx9, frame1 x hx9]
  · exact (mem3.advance).congr w4.mem

end Rows

end HermiteSVP.Unrolled
