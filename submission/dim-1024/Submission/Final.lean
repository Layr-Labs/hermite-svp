import Submission.Run
import Submission.FirstColumn

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

section Final

variable {n mi mo : Nat} {input : Nat → Nat → Word} {regions : MemoryRegions}

theorem FinishedWithin.mono {s : State} {b1 b2 : Nat}
    (h : FinishedWithin regions n mi mo input s b1) (le : b1 ≤ b2) :
    FinishedWithin regions n mi mo input s b2 := by
  obtain ⟨st, cy, hle, hcy, rest⟩ := h
  exact ⟨st, cy, hle, by omega, rest⟩

theorem finished_compose {s m : State} {a b bound : Nat}
    (run : GuardedRuns regions image s m a b) (hab : a ≤ b)
    (fin : FinishedWithin regions n mi mo input m bound) :
    FinishedWithin regions n mi mo input s (b + bound) := by
  obtain ⟨st, cy, hle, hcy, f, run2, rest⟩ := fin
  exact ⟨a + st, b + cy, by omega, by omega, f, run.thenDo run2, rest⟩

/-- The whole program, from the initial registers to the final `ecall`. -/
theorem execute_all {W : Nat} (s : State) (input : Nat → Nat → Word)
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (pairs : (mi = 5 ∧ mo = 9) ∨ ∃ i < 8, mi = flatInput i ∧ mo = flatOutput i ∧ n ≤ flatMax i)
    (enough : 16672 ≤ W)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n mi mo 0 0))
    (count : s.getReg .x12 = word n) (iw : s.getReg .x13 = word mi)
    (ow : s.getReg .x14 = word mo)
    (endOut : s.getReg .x15 = word (destination n mi mo n 0))
    (inputs : ∀ row < n, ∀ limb < mi, s.getMem (word (source n mi row limb)) = input row limb) :
    let result := execute image W s (some regions)
    result.exit = .success ∧
      (∀ row < n, ∀ limb < mo, result.state.getMem (word (destination n mi mo row limb)) =
        padded input mi row limb) ∧ result.cycles ≤ 16672 := by
  have himax := sizes.imax
  have homax := sizes.omax
  have hn := sizes.nmax
  obtain ⟨p, runP, pcP, x5P, x6P, x10P, frameP, memP⟩ :=
    prologue_run (regions := regions) (s := s) (by rw [pc]; rfl) src count iw ow
  have memReady : MemoryReady n mi mo input 0 0 p :=
    ⟨fun i hi limb hl => by rw [memP]; exact inputs i hi limb hl,
      fun i hi limb hl h => by omega⟩
  have x11P : p.getReg .x11 = word (destination n mi mo 0 0) := by
    rw [frameP .x11 (by decide) (by decide) (by decide), dst]
  have x12P : p.getReg .x12 = word n := by
    rw [frameP .x12 (by decide) (by decide) (by decide), count]
  have x15P : p.getReg .x15 = word (destination n mi mo n 0) := by
    rw [frameP .x15 (by decide) (by decide) (by decide), endOut]
  have fin : FinishedWithin regions n mi mo input s 16671 := by
    rcases pairs with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl, hmax⟩
    · obtain ⟨d, runD, pcD, frameD, memD⟩ :=
        dispatch_walk (regions := regions) (key := 16 * 5 + 9) (by norm_num) pcP x5P 8 le_rfl
          flat_miss_big
      have fin1 := big_case (c := 21) (s := d) sizes access (by norm_num) code_big_setup
        code_big_main code_big_tail code_big_halt (by simpa using pcD)
        (by rw [frameD .x6 (by decide), x6P]) (by rw [frameD .x10 (by decide), x10P])
        (by rw [frameD .x11 (by decide), x11P]) (by rw [frameD .x12 (by decide), x12P])
        (by rw [frameD .x15 (by decide), x15P]) (memReady.congr memD)
      exact (finished_compose (runP.thenDo runD) (by omega) fin1).mono
        (by unfold rowLen; omega)
    · have facts := flat_facts i hi
      obtain ⟨d, runD, pcD, frameD, memD⟩ := dispatch_hit (regions := regions) (p := p) i hi pcP x5P
      have fin1 := flat_case (c := flatStart i) (s := d) sizes access (by omega)
        (code_flat_loop i hi) (code_flat_halt i hi) pcD
        (by rw [frameD .x6 (by decide), x6P]) (by rw [frameD .x10 (by decide), x10P])
        (by rw [frameD .x11 (by decide), x11P]) (by rw [frameD .x15 (by decide), x15P])
        (memReady.congr memD)
      have hm : (rowLen (flatInput i) (flatOutput i) + 2) * n ≤
          (rowLen (flatInput i) (flatOutput i) + 2) * flatMax i := Nat.mul_le_mul_left _ hmax
      have cost := flat_cost i hi
      exact (finished_compose (runP.thenDo runD) (by omega) fin1).mono (by omega)
  obtain ⟨steps, cycles, hle, hb, f, run, fe, h5, h10, memf⟩ := fin
  have halted := run.halt_success fe h5 h10 (W - steps - 1)
  have hfuel : steps + (W - steps - 1 + 1) = W := by omega
  rw [hfuel] at halted
  dsimp only
  rw [halted]
  exact ⟨rfl, fun row hr limb hl => memf.outputs row hr limb hl (Or.inl hr), by dsimp only; omega⟩

/-- Every layout of the track is handled by one of the nine loops. -/
theorem layout_cases {p a b : Nat} (hc : (a ⌈/⌉ b).log2 + 1 = 277) (hp0 : 0 < p)
    (hp : p ≤ 1024) :
    (inputLimbs p = 5 ∧ outputLimbs p a b = 9) ∨
      ∃ i < 8, inputLimbs p = flatInput i ∧ outputLimbs p a b = flatOutput i ∧ p ≤ flatMax i := by
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have ow : outputLimbs p a b = (riscvDimensionEntryBits p + 10 + 277 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  have eb : riscvDimensionEntryBits p = (p + 3) / 4 + 16 := by
    change (p ⌈/⌉ 4) + 16 = _
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  rw [iw, ow, eb]
  by_cases h5 : 957 ≤ p
  · left; omega
  · right
    by_cases h4 : 833 ≤ p
    · exact ⟨0, by norm_num, by rw [show flatInput 0 = 4 from rfl]; omega,
        by rw [show flatOutput 0 = 9 from rfl]; omega, by rw [show flatMax 0 = 956 from rfl]; omega⟩
    by_cases h3 : 701 ≤ p
    · exact ⟨1, by norm_num, by rw [show flatInput 1 = 4 from rfl]; omega,
        by rw [show flatOutput 1 = 8 from rfl]; omega, by rw [show flatMax 1 = 832 from rfl]; omega⟩
    by_cases h2 : 577 ≤ p
    · exact ⟨2, by norm_num, by rw [show flatInput 2 = 3 from rfl]; omega,
        by rw [show flatOutput 2 = 8 from rfl]; omega, by rw [show flatMax 2 = 700 from rfl]; omega⟩
    by_cases h1 : 445 ≤ p
    · exact ⟨3, by norm_num, by rw [show flatInput 3 = 3 from rfl]; omega,
        by rw [show flatOutput 3 = 7 from rfl]; omega, by rw [show flatMax 3 = 576 from rfl]; omega⟩
    by_cases h0 : 321 ≤ p
    · exact ⟨4, by norm_num, by rw [show flatInput 4 = 2 from rfl]; omega,
        by rw [show flatOutput 4 = 7 from rfl]; omega, by rw [show flatMax 4 = 444 from rfl]; omega⟩
    by_cases g1 : 189 ≤ p
    · exact ⟨5, by norm_num, by rw [show flatInput 5 = 2 from rfl]; omega,
        by rw [show flatOutput 5 = 6 from rfl]; omega, by rw [show flatMax 5 = 320 from rfl]; omega⟩
    by_cases g0 : 65 ≤ p
    · exact ⟨6, by norm_num, by rw [show flatInput 6 = 1 from rfl]; omega,
        by rw [show flatOutput 6 = 6 from rfl]; omega, by rw [show flatMax 6 = 188 from rfl]; omega⟩
    · exact ⟨7, by norm_num, by rw [show flatInput 7 = 1 from rfl]; omega,
        by rw [show flatOutput 7 = 5 from rfl]; omega, by rw [show flatMax 7 = 64 from rfl]; omega⟩

end Final

end HermiteSVP.Unrolled

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hn : k ≤ p) (hp : p ≤ 1024)
    (S a b : Nat) (hc : (a ⌈/⌉ b).log2 + 1 = 277) (enough : 16672 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧ riscvDimensionOutput p k a b result.state =
      (fun i : Fin k => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 16672 := by
  have inputPositive : 0 < inputLimbs p := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have inputMax : inputLimbs p ≤ 5 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have pairs := layout_cases (a := a) (b := b) hc (by omega) hp
  have order : inputLimbs p < outputLimbs p a b ∧ outputLimbs p a b ≤ 9 := by
    rcases pairs with ⟨h1, h2⟩ | ⟨i, hi, h1, h2, _⟩
    · omega
    · have facts := flat_facts i hi
      omega
  have sizes : Sizes k (inputLimbs p) (outputLimbs p a b) :=
    ⟨pos, by omega, inputPositive, inputMax, order.1, order.2⟩
  let encoded : Nat → Nat → Word := fun row limb =>
    if h : row < k then signedLimb (basis ⟨row, h⟩ ⟨0, pos⟩) limb else 0
  let initial := riscvDimensionInitial p image basis S a b
  have base : riscvDimensionOutputBase p k = destination k (inputLimbs p) (outputLimbs p a b) 0 0 := by
    simp [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc]
  have endBase : riscvDimensionOutputBase p k + outputBytes p k a b =
      destination k (inputLimbs p) (outputLimbs p a b) k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, destination, Nat.mul_assoc]
  have words : ∀ row < k, ∀ limb < inputLimbs p,
      initial.getMem (word (source k (inputLimbs p) row limb)) = encoded row limb := by
    intro row hr limb hl
    have got := dimensionInitial_limb hp hn image basis S a b ⟨row, hr⟩ ⟨0, pos⟩ limb hl
    simpa only [initial, encoded, dif_pos hr, source, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using got
  have pairs' : (inputLimbs p = 5 ∧ outputLimbs p a b = 9) ∨
      ∃ i < 8, inputLimbs p = flatInput i ∧ outputLimbs p a b = flatOutput i ∧
        k ≤ flatMax i := by
    rcases pairs with h | ⟨i, hi, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h1, h2, by omega⟩
  obtain ⟨halted, outputs, cycles⟩ := execute_all (W := W) initial encoded sizes
    (copyAccess image sizes S) pairs' enough rfl rfl (congrArg word base) rfl rfl rfl
    (congrArg word endBase) words
  refine ⟨halted, ?_, cycles⟩
  funext i
  have encoded_eq (j : Nat) : encoded i.val j = signedLimb (basis i ⟨0, pos⟩) j := by
    simp only [encoded, dif_pos i.isLt, Fin.eta]
  change decodeSigned (outputLimbs p a b) (fun j =>
    (execute image W initial (some (dimensionRegions p k image S a b))).state.getMem
      (word (riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + j)))) = _
  calc
    _ = decodeSigned (outputLimbs p a b) (fun j => padded encoded (inputLimbs p) i.val j) := by
      apply decodeSigned_congr
      intro j hj
      simpa only [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc] using
        outputs i.val i.isLt j hj
    _ = decodeSigned (inputLimbs p) (signedLimb (basis i ⟨0, pos⟩)) := by
      simpa only [padded, encoded_eq] using
        Starter.decodeSigned_sign_extend inputPositive order.1.le (signedLimb (basis i ⟨0, pos⟩))
    _ = basis i ⟨0, pos⟩ := by
      have bits : riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 := by
        simp only [inputLimbs, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
        omega
      have cap := (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by decide) bits)
      have absolute : |basis i ⟨0, pos⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast cap
      exact decodeSigned_signedLimb inputPositive _ (abs_lt.mp absolute).1.le
        (abs_lt.mp absolute).2

end HermiteSVP.Unrolled
