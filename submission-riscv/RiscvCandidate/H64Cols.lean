import RiscvCandidate.H64Col

/-!
All columns of the packed 64-bit loop and the exit (3233..3282).
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

local notation "W" => (2 ^ 64 : Nat)

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem wordAddress_zero' (base : BitVec 64) : wordAddress base 0 = base := by
  unfold wordAddress; simp

/-- Cycles of `n` columns starting at column `c`, plus the exit and the jump back. -/
def h64Cols (E2 : Nat) : Nat → Nat → Nat
  | _, 0 => 7
  | c, n + 1 => 36 + 19 * min c (E2 - 1) + h64Cols E2 (c + 1) n

/-- The numerator words read from memory. -/
def rwOf (M : ℕ → BitVec 64) (c : ℕ) : ℕ := (M (2 * c)).toNat % B + (M (2 * c + 1)).toNat % B * B

theorem rwOf_lt (M : ℕ → BitVec 64) (c : ℕ) : rwOf M c < W := by
  unfold rwOf
  have h1 := Nat.mod_lt (M (2 * c)).toNat B_pos
  have h2 := Nat.mod_lt (M (2 * c + 1)).toNat B_pos
  have : (M (2 * c + 1)).toNat % B * B ≤ (B - 1) * B := Nat.mul_le_mul_right _ (by omega)
  have : (B - 1) * B + B = W := by rw [W_eq_B, show B = 2 ^ 32 from rfl]; norm_num
  omega

theorem unpair_even (g : ℕ → ℕ) (c : ℕ) : unpairF g (2 * c) = g c % B := by
  unfold unpairF; rw [show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega, pow_zero, Nat.div_one]

theorem unpair_odd (g : ℕ → ℕ) (c : ℕ) (hg : g c < W) : unpairF g (2 * c + 1) = g c / B := by
  unfold unpairF
  rw [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega, pow_one]
  apply Nat.mod_eq_of_lt
  rw [W_eq_B] at hg; exact (Nat.div_lt_iff_lt_mul B_pos).mpr hg

theorem colRunW_succ_fst (Dw Rw : ℕ → ℕ) (E2 inv c x : ℕ) (hx : x ≠ c) :
    (colRunW Dw E2 inv Rw (c + 1)).1 x = (colRunW Dw E2 inv Rw c).1 x := by
  show Function.update _ c _ x = _
  rw [Function.update_of_ne hx]

theorem run_hcols (Dw : ℕ → ℕ) (M : ℕ → BitVec 64) (E2 Q dest : ℕ) (inv : BitVec 64) (hd : dest < 280)
    (hQ : Q ≤ 509) (hE1 : 1 ≤ E2) (hE : E2 ≤ 128)
    (hD : ∀ j, Dw j < W) (hDE : ∀ i, E2 ≤ i → Dw i = 0)
    (hinv : Dw 0 * inv.toNat % W = 1) (hM : ∀ x < Q, (M x).toNat < B) :
    ∀ (count c : ℕ) (state : State), c + count = (Q + 1) / 2 → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 3233) →
      state.getReg .x7 = inv → state.getReg .x10 = pAddr E2 →
      state.getReg .x9 = pAddr (min c (E2 - 1) + 1) → state.getReg .x6 = qpAddr c →
      state.getReg .x14 = qAddr dest (2 * c) → state.getReg .x1 = qAddr dest Q →
      state.getReg .x4 = BitVec.ofNat 64 (colRunW Dw E2 inv.toNat (rwOf M) c).2 →
      state.getReg .x15 = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat (rwOf M) c).2 / W) →
      (∀ x < c, state.getMem (qpAddr x) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat (rwOf M) c).1 x)) →
      (∀ x < E2, state.getMem (pAddr x) = BitVec.ofNat 64 (Dw x)) →
      (∀ x < 2 * c, state.getMem (qAddr dest x) =
        BitVec.ofNat 64 (unpairF (colRunW Dw E2 inv.toNat (rwOf M) c).1 x)) →
      (∀ x, 2 * c ≤ x → x ≤ Q → state.getMem (qAddr dest x) = M x) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ h64Cols E2 c count ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1487) ∧
        finish.getReg .x14 = qAddr dest Q ∧
        finish.getReg .x1 = state.getMem (workSlot 280) ∧
        finish.getReg .x10 = state.getMem (wordAddress (workSlot 280) 8) ∧
        finish.getReg .x3 = mask32 ∧
        (∀ x < 2 * ((Q + 1) / 2), finish.getMem (qAddr dest x) =
          BitVec.ofNat 64 (unpairF (colRunW Dw E2 inv.toNat (rwOf M) ((Q + 1) / 2)).1 x)) ∧
        (∀ address, (∀ x, 2 * c ≤ x → x < 2 * ((Q + 1) / 2) → address ≠ qAddr dest x) →
          (∀ x, c ≤ x → x < (Q + 1) / 2 → address ≠ qpAddr x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 →
          reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro c state _ h; omega
  | succ count ih =>
    intro c state total _ pc r7 r10 r9 r6 r14 r1 r4 r15 memQp memP memOut memIn
    have hdest : dest < 288 := by omega
    have hcQ : 2 * c + 1 ≤ Q := by omega
    have hlo : (M (2 * c)).toNat < B := hM _ (by omega)
    have memLo : state.getMem (qAddr dest (2 * c)) = BitVec.ofNat 64 (M (2 * c)).toNat := by
      rw [memIn _ le_rfl (by omega)]; simp
    have hRw : rwOf M c = (M (2 * c)).toNat + (state.getMem (qAddr dest (2 * c + 1))).toNat % B * B := by
      unfold rwOf; rw [Nat.mod_eq_of_lt hlo, memIn _ (by omega) hcQ]
    obtain ⟨s1, steps1, cycles1, run1, cb1, pc1, x14_1, x6_1, x9_1, x4_1, x15_1, mQp, mLo, mHi, frame1, keep1⟩ :=
      run_hcolumn Dw (rwOf M) E2 Q dest c (M (2 * c)).toNat inv hd hcQ hQ hE1 hE hD (rwOf_lt M) hDE hinv hlo
        state pc r7 r10 r9 r6 r14 r4 r15 memQp memP memLo hRw
    set run := colRunW Dw E2 inv.toNat (rwOf M)
    have hrun_lt : ∀ x, (run (c + 1)).1 x < W :=
      (colRunW_spec Dw E2 inv.toNat (rwOf M) hD (rwOf_lt M) hDE hE1 hinv (c + 1)).1
    have k : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s1.getReg reg = state.getReg reg := keep1
    have x1_1 : s1.getReg .x1 = qAddr dest Q := by
      rw [k .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), r1]
    have qpne : ∀ x, x < 382 → qpAddr x ≠ qAddr dest (2 * c) ∧ qpAddr x ≠ qAddr dest (2 * c + 1) := by
      intro x hx; unfold qpAddr
      exact ⟨(slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm,
        (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm⟩
    have pne : ∀ x, x < 128 → pAddr x ≠ qpAddr c ∧ pAddr x ≠ qAddr dest (2 * c) ∧
        pAddr x ≠ qAddr dest (2 * c + 1) := by
      intro x hx
      refine ⟨pAddr_ne_qp x c (by omega) (by omega), ?_, ?_⟩ <;> unfold pAddr
      · exact (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm
      · exact (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm
    have ws0 : ∀ off, off < 1040 → wordAddress (workSlot 280) off ≠ qpAddr c ∧
        wordAddress (workSlot 280) off ≠ qAddr dest (2 * c) ∧
        wordAddress (workSlot 280) off ≠ qAddr dest (2 * c + 1) := by
      intro off hoff
      refine ⟨wordAddress_ne 280 _ _ (by decide) (by omega) (by omega) (by omega), ?_, ?_⟩
      · exact (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm
      · exact (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm
    have slotMem : s1.getMem (workSlot 280) = state.getMem (workSlot 280) := by
      have h := ws0 0 (by norm_num); rw [wordAddress_zero'] at h
      exact frame1 _ h.1 h.2.1 h.2.2
    have slotMem8 : s1.getMem (wordAddress (workSlot 280) 8) = state.getMem (wordAddress (workSlot 280) 8) := by
      have h := ws0 8 (by norm_num); exact frame1 _ h.1 h.2.1 h.2.2
    -- the stored limbs so far
    have memOut1 : ∀ x < 2 * (c + 1), s1.getMem (qAddr dest x) = BitVec.ofNat 64 (unpairF (run (c + 1)).1 x) := by
      intro x hx
      by_cases h0 : x = 2 * c
      · subst h0; rw [mLo, unpair_even]
      · by_cases h1 : x = 2 * c + 1
        · subst h1; rw [mHi, unpair_odd _ _ (hrun_lt c)]
        · rw [frame1 _ (slot280_ne_dest dest x (1040 + 8 * c) hd (by omega) (by omega))
            (qAddr_ne dest _ _ hdest (by omega) (by omega) h0) (qAddr_ne dest _ _ hdest (by omega) (by omega) h1),
            memOut x (by omega)]
          unfold unpairF
          rw [colRunW_succ_fst _ _ _ _ _ _ (by omega)]
    by_cases last : count = 0
    · subst last
      have notLess : BitVec.ult (s1.getReg .x14) (s1.getReg .x1) = false := by
        rw [x14_1, x1_1, qAddr_ult _ _ _ hdest (by omega) (by omega)]; simp; omega
      have run2 := run_bltu_fall' s1 3275 .x14 .x1 _ pc1 (by decide) rfl notLess
      let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (3275 + 1)))
      obtain ⟨pcE, x14E, x1E, x10E, x3E, memE, regsE⟩ := hexitEnd_fields s2 rfl
      have runE := run_hexit s2 rfl
      have run3 := run_jal0 (hexitEnd s2) 3282 (BitVec.ofInt 21 (-7180)) pcE (by decide) rfl
      have cEq : c + 1 = (Q + 1) / 2 := by omega
      refine ⟨_, _, _, ((run1.thenDo run2).thenDo runE).thenDo run3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [h64Cols]; omega
      · rw [jal0_pc, pcE]; decide
      · rw [jal0_regs, x14E, reg_pc, x1_1]
      · rw [jal0_regs, x1E, mem_pc, slotMem]
      · rw [jal0_regs, x10E, mem_pc, slotMem8]
      · rw [jal0_regs, x3E]
      · intro x hx; rw [jal0_mem, memE, mem_pc, ← cEq]; exact memOut1 x (by omega)
      · intro address h1 h2
        rw [jal0_mem, memE, mem_pc, frame1 address (h2 c le_rfl (by omega)) (h1 _ le_rfl (by omega))
          (h1 _ (by omega) (by omega))]
      · intro reg h1 h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 h14 h15
        rw [jal0_regs, regsE reg h1 h3 h10 h13 h14, reg_pc, keep1 reg h3 h4 h5 h6 h8 h9 h11 h12 h13 h14 h15]
    · have less : BitVec.ult (s1.getReg .x14) (s1.getReg .x1) = true := by
        rw [x14_1, x1_1, qAddr_ult _ _ _ hdest (by omega) (by omega)]; simp; omega
      have run2 := run_bltu_taken' s1 3275 .x14 .x1 _ pc1 (by decide) rfl less
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-168)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3233) := by
        show s1.pc + signExtend13 (BitVec.ofInt 13 (-168)) = _
        rw [pc1]; decide
      have k7 := k .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have k10 := k .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      obtain ⟨finish, steps3, cycles3, run3, cb3, p3, y14, y1, y10, y3, yOut, frame3, keep3⟩ :=
        ih (c + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, k7, r7]) (by rw [reg_pc, k10, r10])
          (by rw [reg_pc, x9_1]) (by rw [reg_pc, x6_1]) (by rw [reg_pc, x14_1]) (by rw [reg_pc, x1_1])
          (by rw [reg_pc, x4_1]) (by rw [reg_pc, x15_1])
          (by
            intro x hx; rw [mem_pc]
            by_cases hxc : x = c
            · subst hxc; exact mQp
            · rw [frame1 _ (qpAddr_ne x c (by omega) (by omega) hxc) (qpne x (by omega)).1 (qpne x (by omega)).2,
                memQp x (by omega), colRunW_succ_fst _ _ _ _ _ _ hxc])
          (by
            intro x hx; rw [mem_pc]
            obtain ⟨a1, a2, a3⟩ := pne x (by omega)
            rw [frame1 _ a1 a2 a3, memP x hx])
          (by intro x hx; rw [mem_pc]; exact memOut1 x hx)
          (by
            intro x h1 h2; rw [mem_pc]
            rw [frame1 _ (slot280_ne_dest dest x (1040 + 8 * c) hd (by omega) (by omega))
              (qAddr_ne dest _ _ hdest (by omega) (by omega) (by omega))
              (qAddr_ne dest _ _ hdest (by omega) (by omega) (by omega)), memIn x (by omega) h2])
      refine ⟨finish, _, _, (run1.thenDo run2).thenDo run3, ?_, p3, y14, ?_, ?_, y3, yOut, ?_, ?_⟩
      · simp only [h64Cols]; omega
      · rw [y1, mem_pc, slotMem]
      · rw [y10, mem_pc, slotMem8]
      · intro address h1 h2
        rw [frame3 address (fun x a b => h1 x (by omega) b) (fun x a b => h2 x (by omega) b), mem_pc,
          frame1 address (h2 c le_rfl (by omega)) (h1 _ le_rfl (by omega)) (h1 _ (by omega) (by omega))]
      · intro reg h1 h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 h14 h15
        rw [keep3 reg h1 h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 h14 h15, reg_pc,
          keep1 reg h3 h4 h5 h6 h8 h9 h11 h12 h13 h14 h15]

theorem h64Cols_bound (E2 : Nat) : ∀ n c, h64Cols E2 c n ≤ 7 + n * (36 + 19 * (E2 - 1))
  | 0, _ => by simp [h64Cols]
  | n + 1, c => by
    simp only [h64Cols]
    have := h64Cols_bound E2 n (c + 1)
    have : min c (E2 - 1) ≤ E2 - 1 := min_le_right _ _
    nlinarith

end HermiteSVP.RiscvCandidate.ExactDiv
