import RiscvCandidate.MulFast3
import RiscvCandidate.MulFast4a
import RiscvCandidate.MulFast4b
import RiscvCandidate.MulFast4c
import RiscvCandidate.MulFast5
import RiscvCandidate.MulFast6
import RiscvCandidate.ProgramFast

/-!
Fourth fast path of `mul64` (image indices 2628..2755). For operands where one side has
more than four limbs: a dispatch at 2628 sends one operand of one to four limbs (two words)
times one of five or six limbs (three words), in either order, to six `MUL`/`MULHU` pairs
and a column carry chain giving the 320-bit product; two operands of five or six limbs go to
the three-by-three-word path at 2756 (`MulFast5.run_tt`); a side of seven or more limbs goes to
the second dispatch at 2885 (`MulFast6.run_b8`); a zero side goes to the general routine at 1628.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem run_dt (state s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (hl1 : 1 ≤ ld.length) (hl4 : ld.length ≤ 4) (hr5 : 5 ≤ rd.length) (hr6 : rd.length ≤ 6)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2644))
    (x10 : s.getReg .x10 = D) (x11 : s.getReg .x11 = X) (x12 : s.getReg .x12 = Y)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem : ∀ a, s.getMem a = state.getMem a)
    (keep : ∀ reg, ¬ MulScratch reg → s.getReg reg = state.getReg reg)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧ cycles ≤ 148 ∧
      MulOut state finish D ls rs ld rd := by
  have x1 : s.getReg .x1 = state.getReg .x1 := keep .x1 (by simp [MulScratch])
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, ma0, ma1, ma2, ma3, va, pa⟩ :=
    operand_words4 state X ls ld left hl1 hl4
  obtain ⟨b0, b1, b2, b3, b4, b5, hb0, hb1, hb2, hb3, hb4, hb5, mb0, mb1, mb2, mb3, mb4, mb5, vb, pb⟩ :=
    operand_words6 state Y rs rd right hr5 hr6
  have hl64 : ld.length < 2 ^ 64 := by omega
  have hr64 : rd.length < 2 ^ 64 := by omega
  have f1 := loadTEnd_fields s X Y ld.length rd.length a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 hl64 hr64 ha0 ha1 ha2 ha3
    hb0 hb1 hb2 hb3 hb4 hb5 pc x11 x12 x13 x14
    (by rw [mem, ma0]) (fun h => by rw [mem, ma1 h]) (fun h => by rw [mem, ma2 h]) (fun h => by rw [mem, ma3 h])
    (by rw [mem, mb0]) (by rw [mem, mb1]) (by rw [mem, mb2]) (by rw [mem, mb3]) (by rw [mem, mb4])
    (fun h => by rw [mem, mb5 h])
  have run1 := run_loadT s X Y sX sY pc x11 x12
  let s1 := loadTEnd s
  set A := limbValue ld with hA
  set B := limbValue rd with hB
  set A0 := (if 2 ≤ ld.length then a1 else 0) * 2 ^ 32 + a0 with hA0
  set A1 := (if 4 ≤ ld.length then a3 else 0) * 2 ^ 32 + (if 3 ≤ ld.length then a2 else 0) with hA1
  set B0 := b1 * 2 ^ 32 + b0 with hB0
  set B1 := b3 * 2 ^ 32 + b2 with hB1
  set B2 := (if 6 ≤ rd.length then b5 else 0) * 2 ^ 32 + b4 with hB2
  have hA064 : A0 < 2 ^ 64 := cword_lt _ a1 a0 ha1 ha0
  have hA164 : A1 < 2 ^ 64 := cword_lt2 _ _ a3 a2 ha3 ha2
  have hB064 : B0 < 2 ^ 64 := word_lt b1 b0 hb1 hb0
  have hB164 : B1 < 2 ^ 64 := word_lt b3 b2 hb3 hb2
  have hB264 : B2 < 2 ^ 64 := cword_lt _ b5 b4 hb5 hb4
  have eA : A = A0 + 2 ^ 64 * A1 := va
  have eB : B = B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2 := vb
  have frame1 := f1.2.2.2.2.2.2.2.2
  have x10_1 : s1.getReg .x10 = D := by
    rw [frame1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x10]
  have f2 := dtArithEnd_fields s1 D (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 B0)
    (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) x10_1 f1.2.2.1 f1.2.2.2.1 f1.2.2.2.2.1 f1.2.2.2.2.2.1
    f1.2.2.2.2.2.2.1
  obtain ⟨g11, g13, g14, g15, g3, g10, g1, gpc, gmem, gframe⟩ := f2
  have run2 := run_dtArith s1 D sD f1.1 x10_1
  let s2 := dtArithEnd s1
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2717) := by rw [gpc, f1.1]; decide
  have q := hex_words (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1)
    (BitVec.ofNat 64 B2) (A0 * B0) (A0 * B1) (A0 * B2) (A1 * B0) (A1 * B1) (A1 * B2)
    (sq_bound _ _ hA064 hB064) (sq_bound _ _ hA064 hB164) (sq_bound _ _ hA064 hB264)
    (sq_bound _ _ hA164 hB064) (sq_bound _ _ hA164 hB164) (sq_bound _ _ hA164 hB264)
    (fmul_lo _ _ hA064 hB064) (fmul_hi _ _ hA064 hB064) (fmul_lo _ _ hA064 hB164) (fmul_hi _ _ hA064 hB164)
    (fmul_lo _ _ hA064 hB264) (fmul_hi _ _ hA064 hB264)
    (fmul_lo _ _ hA164 hB064) (fmul_hi _ _ hA164 hB064) (fmul_lo _ _ hA164 hB164) (fmul_hi _ _ hA164 hB164)
    (fmul_lo _ _ hA164 hB264) (fmul_hi _ _ hA164 hB264)
  have eP : A * B = A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1) + 2 ^ 192 * (A1 * B2) := by
    rw [eA, eB]; exact prod_expand3 A0 A1 B0 B1 B2
  rw [← eP] at q
  have hP : A * B < 2 ^ 320 := by rw [eA, eB]; exact prod320 A0 A1 B0 B1 B2 hA064 hA164 hB064 hB164 hB264
  have big : 2 ^ 128 ≤ A * B := big128' A B pa pb
  have f3 := tailTEnd_fields s2 D _ _ _ _ _ (A * B) hP q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 g11 g13 g14 g15 g3 g10
  have run3 := run_tailT s2 D sD pc2 g10
  let s3 := tailTEnd s2
  have mem3 : ∀ address, s3.getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (hexLen (A * B / 2 ^ 128))
      else if address = D + 88#64 then BitVec.ofNat 64 (A * B / 2 ^ 256 / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 (A * B / 2 ^ 256 % 2 ^ 32)
      else if address = D + 72#64 then BitVec.ofNat 64 (A * B / 2 ^ 192 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 (A * B / 2 ^ 192 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 % 2 ^ 32)
      else if address = D then state.getMem X ^^^ state.getMem Y else state.getMem address := by
    intro address; rw [f3.2.1, gmem, f1.2.1, f1.2.2.2.2.2.2.2.1, mem, mem, mem]
  have lenLe : hexLen (A * B / 2 ^ 128) ≤ ld.length + rd.length := by
    apply hex_length_le A B _ _ hl1 hl4 hr5 hr6
    · rw [va]; exact short4_pow _ a0 a1 a2 a3 hl1 hl4 ha0 ha1 ha2 ha3
    · rw [vb]; exact long6_pow _ b0 b1 b2 b3 b4 b5 hr5 hr6 hb0 hb1 hb2 hb3 hb4 hb5
    · exact big
  have value : signedLimbValue (xor ls rs) (hexDigits (A * B)) = signedLimbValue ls ld * signedLimbValue rs rd := by
    unfold signedLimbValue
    rw [hexDigits_value _ hP]
    cases ls <;> cases rs <;> simp [hA, hB] <;> push_cast <;> ring
  refine ⟨s3, _, _, (run1.thenDo run2).thenDo run3, by omega,
    ⟨xor ls rs, hexDigits (A * B), ?_, value, by rw [hexDigits_length]; exact lenLe⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hexDigits_valid _, fun h => absurd h (hexDigits_ne _),
      fun _ => hexDigits_last _ hP big, ?_⟩
    · rw [mem3, if_neg (show D ≠ D + 8#64 from (waD_ne0 sD 8 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 88#64 from (waD_ne0 sD 88 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 80#64 from (waD_ne0 sD 80 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 72#64 from (waD_ne0 sD 72 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 64#64 from (waD_ne0 sD 64 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 56#64 from (waD_ne0 sD 56 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 48#64 from (waD_ne0 sD 48 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 40#64 from (waD_ne0 sD 40 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 32#64 from (waD_ne0 sD 32 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 24#64 from (waD_ne0 sD 24 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 16#64 from (waD_ne0 sD 16 (by omega) (by omega)).symm), if_pos rfl,
        left.1, right.1, sign_xor]
    · rw [mem3, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl), hexDigits_length]
    · rw [hexDigits_length]; unfold hexLen Program.limbCapacity; split_ifs <;> omega
    · intro ⟨i, hi⟩
      rw [hexDigits_length] at hi
      have h10 : i < 10 := by unfold hexLen at hi; split_ifs at hi <;> omega
      rw [hexDigits_get _ i (by rw [hexDigits_length]; exact hi)]
      show s3.getMem (D + BitVec.ofNat 64 (16 + 8 * i)) = _
      have ne : ∀ p q : Nat, p ≤ 4096 → q ≤ 4096 → p ≠ q → D + BitVec.ofNat 64 p ≠ D + BitVec.ofNat 64 q :=
        fun p q hp hq h => waD_ne sD p q hp hq h
      interval_cases i
      · show s3.getMem (D + 16#64) = _
        rw [mem3, if_neg (ne 16 8 (by omega) (by omega) (by omega)),
          if_neg (ne 16 88 (by omega) (by omega) (by omega)),
          if_neg (ne 16 80 (by omega) (by omega) (by omega)),
          if_neg (ne 16 72 (by omega) (by omega) (by omega)),
          if_neg (ne 16 64 (by omega) (by omega) (by omega)),
          if_neg (ne 16 56 (by omega) (by omega) (by omega)),
          if_neg (ne 16 48 (by omega) (by omega) (by omega)),
          if_neg (ne 16 40 (by omega) (by omega) (by omega)),
          if_neg (ne 16 32 (by omega) (by omega) (by omega)),
          if_neg (ne 16 24 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 24#64) = _
        rw [mem3, if_neg (ne 24 8 (by omega) (by omega) (by omega)),
          if_neg (ne 24 88 (by omega) (by omega) (by omega)),
          if_neg (ne 24 80 (by omega) (by omega) (by omega)),
          if_neg (ne 24 72 (by omega) (by omega) (by omega)),
          if_neg (ne 24 64 (by omega) (by omega) (by omega)),
          if_neg (ne 24 56 (by omega) (by omega) (by omega)),
          if_neg (ne 24 48 (by omega) (by omega) (by omega)),
          if_neg (ne 24 40 (by omega) (by omega) (by omega)),
          if_neg (ne 24 32 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 32#64) = _
        rw [mem3, if_neg (ne 32 8 (by omega) (by omega) (by omega)),
          if_neg (ne 32 88 (by omega) (by omega) (by omega)),
          if_neg (ne 32 80 (by omega) (by omega) (by omega)),
          if_neg (ne 32 72 (by omega) (by omega) (by omega)),
          if_neg (ne 32 64 (by omega) (by omega) (by omega)),
          if_neg (ne 32 56 (by omega) (by omega) (by omega)),
          if_neg (ne 32 48 (by omega) (by omega) (by omega)),
          if_neg (ne 32 40 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 40#64) = _
        rw [mem3, if_neg (ne 40 8 (by omega) (by omega) (by omega)),
          if_neg (ne 40 88 (by omega) (by omega) (by omega)),
          if_neg (ne 40 80 (by omega) (by omega) (by omega)),
          if_neg (ne 40 72 (by omega) (by omega) (by omega)),
          if_neg (ne 40 64 (by omega) (by omega) (by omega)),
          if_neg (ne 40 56 (by omega) (by omega) (by omega)),
          if_neg (ne 40 48 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 48#64) = _
        rw [mem3, if_neg (ne 48 8 (by omega) (by omega) (by omega)),
          if_neg (ne 48 88 (by omega) (by omega) (by omega)),
          if_neg (ne 48 80 (by omega) (by omega) (by omega)),
          if_neg (ne 48 72 (by omega) (by omega) (by omega)),
          if_neg (ne 48 64 (by omega) (by omega) (by omega)),
          if_neg (ne 48 56 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 56#64) = _
        rw [mem3, if_neg (ne 56 8 (by omega) (by omega) (by omega)),
          if_neg (ne 56 88 (by omega) (by omega) (by omega)),
          if_neg (ne 56 80 (by omega) (by omega) (by omega)),
          if_neg (ne 56 72 (by omega) (by omega) (by omega)),
          if_neg (ne 56 64 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 64#64) = _
        rw [mem3, if_neg (ne 64 8 (by omega) (by omega) (by omega)),
          if_neg (ne 64 88 (by omega) (by omega) (by omega)),
          if_neg (ne 64 80 (by omega) (by omega) (by omega)),
          if_neg (ne 64 72 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 72#64) = _
        rw [mem3, if_neg (ne 72 8 (by omega) (by omega) (by omega)),
          if_neg (ne 72 88 (by omega) (by omega) (by omega)),
          if_neg (ne 72 80 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 80#64) = _
        rw [mem3, if_neg (ne 80 8 (by omega) (by omega) (by omega)),
          if_neg (ne 80 88 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 88#64) = _
        rw [mem3, if_neg (ne 88 8 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
  · rw [f3.1, g1, frame1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x1]
  · intro reg h
    have h' := h
    simp only [MulScratch, not_or] at h'
    obtain ⟨n3, n4, n5, n6, n7, n8, n9, n11, n12, n13, n14, n15⟩ := h'
    rw [f3.2.2 reg n4 n5 n6 n7 n8 n9, gframe reg n3 n11 n12 n13 n14 n15,
      frame1 reg n3 n4 n5 n6 n7 n8 n9 n15, keep reg h]
  · intro address o
    rw [mem3, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      if_neg (show address ≠ D + 88#64 from o 88 (by omega)),
      if_neg (show address ≠ D + 80#64 from o 80 (by omega)),
      if_neg (show address ≠ D + 72#64 from o 72 (by omega)),
      if_neg (show address ≠ D + 64#64 from o 64 (by omega)),
      if_neg (show address ≠ D + 56#64 from o 56 (by omega)),
      if_neg (show address ≠ D + 48#64 from o 48 (by omega)),
      if_neg (show address ≠ D + 40#64 from o 40 (by omega)),
      if_neg (show address ≠ D + 32#64 from o 32 (by omega)),
      if_neg (show address ≠ D + 24#64 from o 24 (by omega)),
      if_neg (show address ≠ D + 16#64 from o 16 (by omega)),
      if_neg (show address ≠ D by rw [← D_wa D]; exact o 0 (by omega))]

/-! ### Dispatch (2628..2643) -/

def check7Instructions : List Instr := [.SLTIU .x3 .x13 7, .SLTIU .x4 .x14 7, .AND .x3 .x3 .x4]
def check7End (state : State) : State := check7Instructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem check7End_fields (state : State) (l r : Nat) (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2628))
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r) :
    (check7End state).pc = BitVec.ofNat 64 (4096 + 4 * 2631) ∧
    ((check7End state).getReg .x3 = 0#64 ↔ ¬ (l < 7 ∧ r < 7)) ∧
    (∀ address, (check7End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → (check7End state).getReg reg = state.getReg reg) := by
  have e7 : signExtend12 (7 : BitVec 12) = BitVec.ofNat 64 7 := by decide
  simp only [check7End, check7Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r13, r14, e7,
    fult_ofNat _ _ hl (by norm_num : 7 < 2 ^ 64), fult_ofNat _ _ hr (by norm_num : 7 < 2 ^ 64)]
  refine ⟨by bv_omega, ?_, fun _ => trivial, ?_⟩
  · by_cases a : l < 7 <;> by_cases b : r < 7 <;> simp [a, b]
  · intro reg h3 h4; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_check7 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2628)) :
    Runs Program.image state (check7End state) 3 3 := by
  apply run_path check7Instructions [2628, 2629, 2630] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [check7Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def slt5End (state : State) (rs : Reg) : State := execInstrBr state (.SLTIU .x3 rs 5)

set_option maxRecDepth 100000 in
theorem slt5End_fields (state : State) (rs : Reg) (L : Nat) (hL : L < 2 ^ 64)
    (r : state.getReg rs = BitVec.ofNat 64 L) :
    (slt5End state rs).pc = state.pc + 4 ∧
    ((slt5End state rs).getReg .x3 = 0#64 ↔ ¬ L < 5) ∧
    (∀ address, (slt5End state rs).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → (slt5End state rs).getReg reg = state.getReg reg) := by
  have e5 : signExtend12 (5 : BitVec 12) = BitVec.ofNat 64 5 := by decide
  simp only [slt5End, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, r, e5, fult_ofNat _ _ hL (by norm_num : 5 < 2 ^ 64)]
  refine ⟨by first | trivial | rfl, ?_, fun _ => trivial, ?_⟩
  · by_cases a : L < 5 <;> simp [a]
  · intro reg h3; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_slt5 (state : State) (rs : Reg) (index : Nat) (hidx : index < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.SLTIU .x3 rs 5))) :
    Runs Program.image state (slt5End state rs) 1 1 := by
  apply run_path [.SLTIU .x3 rs 5] [index] state rfl
  · intro i; fin_cases i; exact decoded
  · intro i; fin_cases i; simpa using pc
  · intro i; fin_cases i; exact hidx
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

set_option maxRecDepth 100000 in
theorem swapEnd_fields' (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2638)) :
    (swapEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2644) ∧
    (swapEnd state).getReg .x11 = state.getReg .x12 ∧ (swapEnd state).getReg .x12 = state.getReg .x11 ∧
    (swapEnd state).getReg .x13 = state.getReg .x14 ∧ (swapEnd state).getReg .x14 = state.getReg .x13 ∧
    (∀ address, (swapEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (swapEnd state).getReg reg = state.getReg reg) := by
  simp only [swapEnd, swapInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, reg_zero, BitVec.add_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c d e; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_swap' (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2638)) :
    Runs Program.image state (swapEnd state) 6 6 := by
  apply run_path swapInstructions [2638, 2639, 2640, 2641, 2642, 2643] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [swapInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def bigCycles (l r : Nat) : Nat :=
  if l ≤ 6 ∧ r ≤ 6 then
    (if l = 0 ∨ r = 0 then mul64SlowCycles l r + 4
     else if 5 ≤ l ∧ 5 ≤ r then 193 else 164)
  else b8Cycles l r (mul64SlowCycles l r) + 4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem run_big (state s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256)
    (left : Stores state X ls ld) (right : Stores state Y rs rd)
    (pc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 2628))
    (x10 : s.getReg .x10 = D) (x11 : s.getReg .x11 = X) (x12 : s.getReg .x12 = Y)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem0 : ∀ address, s.getMem address = state.getMem address)
    (keep0 : ∀ reg, ¬ MulScratch reg → s.getReg reg = state.getReg reg)
    (notSmall : ¬ (ld.length < 5 ∧ rd.length < 5)) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧
      cycles ≤ bigCycles ld.length rd.length ∧ MulOut state finish D ls rs ld rd := by
  have hl : ld.length < 2 ^ 64 := by omega
  have hr : rd.length < 2 ^ 64 := by omega
  have f1 := check7End_fields s ld.length rd.length hl hr pc0 x13 x14
  have run1 := run_check7 s pc0
  let s1 := check7End s
  have reg1 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s1.getReg reg = s.getReg reg := f1.2.2.2
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun a => by rw [f1.2.2.1, mem0]
  have keep1 : ∀ reg, ¬ MulScratch reg → s1.getReg reg = state.getReg reg := by
    intro reg h; have h' := h; simp only [MulScratch, not_or] at h'
    rw [reg1 reg h'.1 h'.2.1]; exact keep0 reg h
  -- the general routine from any state at 1628 that agrees with `s1` on the call registers
  have slow : ∀ t : State, t.pc = BitVec.ofNat 64 (4096 + 4 * 1628) →
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → t.getReg reg = s.getReg reg) →
      (∀ a, t.getMem a = state.getMem a) →
      ∃ finish steps cycles, Runs Program.image t finish steps cycles ∧
        cycles + 2 ≤ mul64SlowCycles ld.length rd.length ∧ MulOut state finish D ls rs ld rd := by
    intro t tpc treg tmem
    exact run_mul64_slow state t D X Y ls rs ld rd sD sX sY sepX sepY fit tpc
      (by rw [treg _ (by decide) (by decide), x10]) (by rw [treg _ (by decide) (by decide), x11])
      (by rw [treg _ (by decide) (by decide), x12]) (by rw [treg _ (by decide) (by decide), x13])
      (by rw [treg _ (by decide) (by decide), x14]) tmem
      (fun reg h => by
        have h' := h; simp only [MulScratch, not_or] at h'
        rw [treg reg h'.1 h'.2.1, keep0 reg h]) left right
  by_cases small7 : ld.length < 7 ∧ rd.length < 7
  swap
  · have run2 := run_beq_taken s1 2631 .x3 .x0 1016 f1.1 (by decide) rfl
      (by rw [(f1.2.1).2 small7, reg_zero])
    let t := s1.setPC (s1.pc + signExtend13 1016)
    have treg : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → t.getReg reg = s.getReg reg :=
      fun reg a b => by rw [reg_pc, reg1 reg a b]
    obtain ⟨finish, steps, cycles, run3, cyc, res⟩ :=
      run_b8 state t D X Y ls rs ld rd sD sX sY fit left right
        (by show s1.pc + _ = _; rw [f1.1]; decide)
        (by rw [treg _ (by decide) (by decide), x10]) (by rw [treg _ (by decide) (by decide), x11])
        (by rw [treg _ (by decide) (by decide), x12]) (by rw [treg _ (by decide) (by decide), x13])
        (by rw [treg _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem1])
        (fun reg h => by
          have h' := h; simp only [MulScratch, not_or] at h'
          rw [treg reg h'.1 h'.2.1, keep0 reg h]) small7 (mul64SlowCycles ld.length rd.length)
        (fun u upc ureg umem => slow u upc (fun reg a b => by rw [ureg reg a b, treg reg a b]) umem)
    refine ⟨finish, _, _, (run1.thenDo run2).thenDo run3, ?_, res⟩
    unfold bigCycles; rw [if_neg (by omega)]; omega
  have run2 := run_beq_fall s1 2631 .x3 .x0 1016 f1.1 (by decide) rfl
    (by rw [reg_zero]; intro e; exact ((f1.2.1).1 e) small7)
  let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (2631 + 1)))
  have reg2 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s2.getReg reg = s.getReg reg :=
    fun reg a b => by rw [reg_pc, reg1 reg a b]
  have mem2 : ∀ a, s2.getMem a = state.getMem a := fun a => by rw [mem_pc, mem1]
  by_cases z1 : ld.length = 0
  · have run3 := run_beq_taken s2 2632 .x13 .x0 (BitVec.ofInt 13 (-4016)) rfl (by decide) rfl
      (by rw [reg2 _ (by decide) (by decide), x13, z1, reg_zero])
    obtain ⟨finish, steps, cycles, run4, cyc, res⟩ := slow (s2.setPC (s2.pc + signExtend13 (BitVec.ofInt 13 (-4016))))
      (by show (s1.setPC _).pc + _ = _; rw [pc_set]; decide)
      (fun reg a b => by rw [reg_pc, reg2 reg a b]) (fun a => by rw [mem_pc, mem2])
    refine ⟨finish, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, ?_, res⟩
    unfold bigCycles; rw [if_pos (by omega), if_pos (by omega)]; omega
  have run3 := run_beq_fall s2 2632 .x13 .x0 (BitVec.ofInt 13 (-4016)) rfl (by decide) rfl
    (by rw [reg2 _ (by decide) (by decide), x13, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
  let s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (2632 + 1)))
  have reg3 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s3.getReg reg = s.getReg reg :=
    fun reg a b => by rw [reg_pc, reg2 reg a b]
  have mem3 : ∀ a, s3.getMem a = state.getMem a := fun a => by rw [mem_pc, mem2]
  by_cases z2 : rd.length = 0
  · have run4 := run_beq_taken s3 2633 .x14 .x0 (BitVec.ofInt 13 (-4020)) rfl (by decide) rfl
      (by rw [reg3 _ (by decide) (by decide), x14, z2, reg_zero])
    obtain ⟨finish, steps, cycles, run5, cyc, res⟩ := slow (s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 (-4020))))
      (by show (s2.setPC _).pc + _ = _; rw [pc_set]; decide)
      (fun reg a b => by rw [reg_pc, reg3 reg a b]) (fun a => by rw [mem_pc, mem3])
    refine ⟨finish, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, res⟩
    unfold bigCycles; rw [if_pos (by omega), if_pos (by omega)]; omega
  have run4 := run_beq_fall s3 2633 .x14 .x0 (BitVec.ofInt 13 (-4020)) rfl (by decide) rfl
    (by rw [reg3 _ (by decide) (by decide), x14, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
  let s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (2633 + 1)))
  have reg4 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s4.getReg reg = s.getReg reg :=
    fun reg a b => by rw [reg_pc, reg3 reg a b]
  have mem4 : ∀ a, s4.getMem a = state.getMem a := fun a => by rw [mem_pc, mem3]
  have f5 := slt5End_fields s4 .x13 ld.length hl (by rw [reg4 _ (by decide) (by decide), x13])
  have run5 := run_slt5 s4 .x13 2634 (by decide) rfl rfl
  let s5 := slt5End s4 .x13
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 2635) := by rw [f5.1]; rfl
  have reg5 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s5.getReg reg = s.getReg reg :=
    fun reg a b => by rw [f5.2.2.2 reg a, reg4 reg a b]
  have mem5 : ∀ a, s5.getMem a = state.getMem a := fun a => by rw [f5.2.2.1, mem4]
  have keepR : ∀ t : State, (∀ reg, reg ≠ .x3 → reg ≠ .x4 → t.getReg reg = s.getReg reg) →
      ∀ reg, ¬ MulScratch reg → t.getReg reg = state.getReg reg := by
    intro t ht reg h; have h' := h; simp only [MulScratch, not_or] at h'
    rw [ht reg h'.1 h'.2.1, keep0 reg h]
  by_cases lshort : ld.length < 5
  · have run6 := run_bne_taken s5 2635 .x3 .x0 36 pc5 (by decide) rfl
      (by rw [reg_zero]; intro e; exact ((f5.2.1).1 e) lshort)
    let s6 := s5.setPC (s5.pc + signExtend13 36)
    have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 2644) := by show s5.pc + _ = _; rw [pc5]; decide
    have reg6 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s6.getReg reg = s.getReg reg :=
      fun reg a b => by rw [reg_pc, reg5 reg a b]
    obtain ⟨finish, steps, cycles, run7, cyc, res⟩ :=
      run_dt state s6 D X Y ls rs ld rd sD sX sY (by omega) (by omega) (by omega) (by omega) pc6
        (by rw [reg6 _ (by decide) (by decide), x10]) (by rw [reg6 _ (by decide) (by decide), x11])
        (by rw [reg6 _ (by decide) (by decide), x12]) (by rw [reg6 _ (by decide) (by decide), x13])
        (by rw [reg6 _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem5]) (keepR s6 reg6) left right
    refine ⟨finish, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7,
      ?_, res⟩
    unfold bigCycles; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; omega
  have run6 := run_bne_fall s5 2635 .x3 .x0 36 pc5 (by decide) rfl (by rw [(f5.2.1).2 lshort, reg_zero])
  let s6 := s5.setPC (BitVec.ofNat 64 (4096 + 4 * (2635 + 1)))
  have reg6 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s6.getReg reg = s.getReg reg :=
    fun reg a b => by rw [reg_pc, reg5 reg a b]
  have f7 := slt5End_fields s6 .x14 rd.length hr (by rw [reg6 _ (by decide) (by decide), x14])
  have run7 := run_slt5 s6 .x14 2636 (by decide) rfl rfl
  let s7 := slt5End s6 .x14
  have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 2637) := by rw [f7.1]; rfl
  have reg7 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s7.getReg reg = s.getReg reg :=
    fun reg a b => by rw [f7.2.2.2 reg a, reg6 reg a b]
  have mem7 : ∀ a, s7.getMem a = state.getMem a := fun a => by rw [f7.2.2.1, mem_pc, mem5]
  by_cases rlong : ¬ rd.length < 5
  · have run8 := run_beq_taken s7 2637 .x3 .x0 476 pc7 (by decide) rfl
      (by rw [(f7.2.1).2 rlong, reg_zero])
    let s8 := s7.setPC (s7.pc + signExtend13 476)
    have pc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * 2756) := by show s7.pc + _ = _; rw [pc7]; decide
    have reg8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = s.getReg reg :=
      fun reg a b => by rw [reg_pc, reg7 reg a b]
    obtain ⟨finish, steps, cycles, run9, cyc, res⟩ :=
      run_tt state s8 D X Y ls rs ld rd sD sX sY (by omega) (by omega) (by omega) (by omega) pc8
        (by rw [reg8 _ (by decide) (by decide), x10]) (by rw [reg8 _ (by decide) (by decide), x11])
        (by rw [reg8 _ (by decide) (by decide), x12]) (by rw [reg8 _ (by decide) (by decide), x13])
        (by rw [reg8 _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem7]) (keepR s8 reg8) left right
    refine ⟨finish, _, _, (((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
      run7).thenDo run8).thenDo run9, ?_, res⟩
    unfold bigCycles; rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega
  have run8 := run_beq_fall s7 2637 .x3 .x0 476 pc7 (by decide) rfl
    (by rw [reg_zero]; intro e; exact rlong ((f7.2.1).1 e))
  let s8 := s7.setPC (BitVec.ofNat 64 (4096 + 4 * (2637 + 1)))
  have f9 := swapEnd_fields' s8 rfl
  have run9 := run_swap' s8 rfl
  let s9 := swapEnd s8
  have reg8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = s.getReg reg :=
    fun reg a b => by rw [reg_pc, reg7 reg a b]
  have reg9 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      s9.getReg reg = s.getReg reg :=
    fun reg a b c d e f g => by rw [f9.2.2.2.2.2.2 reg c d e f g, reg8 reg a b]
  obtain ⟨finish, steps, cycles, run10, cyc, res⟩ :=
    run_dt state s9 D Y X rs ls rd ld sD sY sX (by omega) (by omega) (by omega) (by omega) f9.1
      (by rw [reg9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10])
      (by rw [f9.2.1, reg8 _ (by decide) (by decide), x12]) (by rw [f9.2.2.1, reg8 _ (by decide) (by decide), x11])
      (by rw [f9.2.2.2.1, reg8 _ (by decide) (by decide), x14]) (by rw [f9.2.2.2.2.1, reg8 _ (by decide) (by decide), x13])
      (fun a => by rw [f9.2.2.2.2.2.1, mem_pc, mem7])
      (fun reg h => by
        have h' := h; simp only [MulScratch, not_or] at h'
        rw [reg9 reg h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.1
          h'.2.2.2.2.2.2.2.2.2.2.1, keep0 reg h]) right left
  refine ⟨finish, _, _, ((((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
    run7).thenDo run8).thenDo run9).thenDo run10, ?_, MulOut_swap res⟩
  unfold bigCycles; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; omega

/-! ### The whole call -/

def mul64Cycles (l r : Nat) : Nat :=
  if l ≤ 2 ∧ r ≤ 2 then 54 else mwCycles l r 100 (bigCycles l r) + 6

theorem run_mul64 (state : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2436))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ mul64Cycles ld.length rd.length ∧
      (∃ outSign outDigits, Stores finish D outSign outDigits ∧
        signedLimbValue outSign outDigits = signedLimbValue ls ld * signedLimbValue rs rd ∧
        outDigits.length ≤ ld.length + rd.length) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        finish.getMem address = state.getMem address) :=
  run_mul64_head state D X Y ls rs ld rd sD sX sY sepX sepY fit pc r10 r11 r12 left right
    (mwCycles ld.length rd.length 100 (bigCycles ld.length rd.length))
    (fun s3 pc3 x10 x11 x12 x13 x14 mem3 keep3 ns =>
      run_mw state s3 D X Y ls rs ld rd sD sX sY sepX sepY fit left right pc3 x10 x11 x12 x13 x14 mem3 keep3 ns
        100 (fun s9 pc9 y10 y11 y12 y13 y14 mem9 keep9 l3 l4 r3 r4 =>
          run_dd state s9 D X Y ls rs ld rd sD sX sY l3 l4 r3 r4 pc9 y10 y11 y12 y13 y14 mem9 keep9 left right)
        (bigCycles ld.length rd.length) (fun s5 pc5 z10 z11 z12 z13 z14 mem5 keep5 nb =>
          run_big state s5 D X Y ls rs ld rd sD sX sY sepX sepY fit left right pc5 z10 z11 z12 z13 z14 mem5 keep5 nb))

end HermiteSVP.RiscvCandidate.MulWide
