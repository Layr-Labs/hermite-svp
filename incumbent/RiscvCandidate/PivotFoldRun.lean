import RiscvCandidate.PivotFoldCode
import RiscvCandidate.AxpyRun
import RiscvCandidate.NQRun

/-!
The complete fused pivot update from the jump at image index 214: the coefficient
`ν[k][j]` is replaced in place by `σ·|a| + e·d` (computed modulo `B^L` over the divisor's `L`
limbs), with the stored sign `sign(a) xor odd`.
-/
namespace HermiteSVP.RiscvCandidate.PivotFold

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
  ExactDivMath AxpyMath
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem jal214_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 214)) :
    (execInstrBr state (.JAL .x0 16572)).pc = BitVec.ofNat 64 (4096 + 4 * 4357) ∧
    (∀ address, (execInstrBr state (.JAL .x0 16572)).getMem address = state.getMem address) ∧
    (∀ reg, (execInstrBr state (.JAL .x0 16572)).getReg reg = state.getReg reg) := by
  obtain ⟨p, m, r⟩ := jal_fields state 16572
  exact ⟨by rw [p, pc]; decide, m, r⟩

theorem dispatch_dec :
    (fastCode 4374).bind decodeInstruction = some (.base (.BNE .x7 .x0 108)) := rfl

theorem bitWord_ne (b : Bool) : bitWord b ≠ 0#64 ↔ b = true := by
  cases b <;> decide

theorem mem_tAddr_ne_base (T x : Nat) (hT : T < 288) (hx : x ≤ 400) :
    tAddr T x ≠ workSlot T ∧ tAddr T x ≠ workSlot T + 8#64 := by
  constructor
  · have := wordAddress_ne T (16 + 8 * x) 0 hT (by omega) (by decide) (by omega)
    rwa [wordAddress_zero] at this
  · exact wordAddress_ne T (16 + 8 * x) 8 hT (by omega) (by decide) (by omega)

theorem sgn_cases (odd : Bool) : sgn odd = 1 ∨ sgn odd = -1 := by cases odd <;> simp [sgn]
theorem emul_ge (odd : Bool) (m : ℕ) : -(m : ℤ) ≤ emul odd m := by cases odd <;> simp [emul]
theorem emul_le (odd : Bool) (m : ℕ) : emul odd m ≤ m := by cases odd <;> simp [emul]

theorem lastNZ_step (g : ℕ → ℕ) (n : ℕ) : lastNZ g (n + 1) = if g n = 0 then lastNZ g n else n + 1 := rfl

theorem limb_lt_two32 (A x : ℕ) : A / B ^ x % B < 2 ^ 32 := by
  have := Nat.mod_lt (A / B ^ x) B_pos; rw [B_eq] at this; exact this

set_option maxHeartbeats 16000000 in
theorem run_fold (state : State) (k j : Nat) (sig : Bool) (ad dd : List Nat) (m Q : Nat)
    (hk : k < 8) (hjk : j < k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 214))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 m) (r7 : state.getReg .x7 = BitVec.ofNat 64 (Q + 1))
    (r1 : state.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 dd.length)
    (r11 : state.getReg .x11 = workSlot (192 + (j + 1)))
    (sA : Stores state (workSlot (64 + 8 * k + j)) sig ad)
    (sD : Stores state (workSlot (192 + (j + 1))) false dd) (hdd : dd ≠ []) (hlen9 : dd.length ≤ 9)
    (hlen : dd.length - 1 ≤ ad.length) (hm : m ≤ 2 ^ 28) (hQ : Q + 1 < 2 ^ 64)
    (V : ℤ) (hVdef : V = if Q % 2 = 1 then (m : ℤ) * (limbValue dd : ℤ) - (limbValue ad : ℤ)
      else (limbValue ad : ℤ) - (m : ℤ) * (limbValue dd : ℤ))
    (hV0 : 0 ≤ V) (hV1 : V < (B : ℤ) ^ dd.length) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 29 + 16 * dd.length ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1988) ∧
      (∃ digits, Stores finish (workSlot (64 + 8 * k + j))
          ((sig ^^ decide (Q % 2 = 1)) && decide (digits.length ≠ 0)) digits ∧ (limbValue digits : ℤ) = V) ∧
      (∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot (64 + 8 * k + j)) off) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, MainRegister reg → finish.getReg reg = state.getReg reg) := by
  set T := 64 + 8 * k + j with hTdef
  set S := 192 + (j + 1) with hSdef
  have hT : T < 288 := by omega
  have hS : S < 288 := by omega
  have TS : T ≠ S := by omega
  set L := dd.length with hLdef
  set la := ad.length with hladef
  set A := limbValue ad with hA
  set D := limbValue dd with hD
  set af : ℕ → ℕ := fun x => A / B ^ x % B with haf
  set df : ℕ → ℕ := fun x => D / B ^ x % B with hdf
  set odd := decide (Q % 2 = 1) with hodd
  set σ := sgn odd with hσ
  set e := emul odd m with he
  have hL1 : 1 ≤ L := by
    rcases dd with _ | ⟨x, xs⟩
    · exact absurd rfl hdd
    · simp [L]
  have sA' := sA
  have sD' := sD
  obtain ⟨sa0, sa8, saCap, saValid, saEmpty, saLast, _⟩ := sA'
  obtain ⟨_, _, _, sdValid, _, sdLast, _⟩ := sD'
  have hla : la < 2 ^ 20 := by have : la ≤ 256 := saCap; omega
  have haB : ∀ x, af x < B := fun x => Nat.mod_lt _ B_pos
  have hdB : ∀ x, df x < B := fun x => Nat.mod_lt _ B_pos
  have hAlt : A < B ^ la := limbValue_lt_pow ad saValid
  have hDlt : D < B ^ L := limbValue_lt_pow dd sdValid
  -- jump at 214
  let s0 := execInstrBr state (.JAL .x0 16572)
  have run0 : Runs Program.image state s0 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 214 _ (by decide) pc rfl) (by rfl)
  obtain ⟨pc0, mem0, reg0⟩ := jal214_fields state pc
  -- setup
  have runA := run_setupA s0 pc0
  obtain ⟨pcA, x10A, memA', regA⟩ := setupAEnd_fields s0 k j pc0 (by rw [reg0, rk]) (by rw [reg0, rj])
  set s1 := setupAEnd s0
  have g1 : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → s1.getReg reg = state.getReg reg := fun reg a b => by
    rw [regA reg a b, reg0]
  have m1 : ∀ address, s1.getMem address = state.getMem address := fun a => by rw [memA', mem0]
  have runB := run_setupB s1 T hT pcA x10A
  obtain ⟨pcB, x13B, x6B, x15B, x3B, x14B, x5B, x7B, memB, regB⟩ :=
    setupBEnd_fields s1 T S la L (Q + 1) hla hL1 (by omega) hQ pcA x10A
      (by rw [g1 .x4 (by decide) (by decide), r4]) (by rw [g1 .x11 (by decide) (by decide), r11])
      (by rw [g1 .x7 (by decide) (by decide), r7])
      (by rw [m1]; exact sa8)
  set s2 := setupBEnd s1
  have x7odd : s2.getReg .x7 = bitWord odd := by
    rw [x7B]; congr 1; simp only [hodd]; congr 1; apply propext; omega
  have g2 : ∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → s2.getReg reg = state.getReg reg := fun reg a b c d e f g h => by
    rw [regB reg a b c d f g h, g1 reg e f]
  have m2 : ∀ address, s2.getMem address = state.getMem address := fun a => by rw [memB, m1]
  have x10B : s2.getReg .x10 = workSlot T := by
    rw [regB .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10A]
  -- dispatch on the parity of Q
  have disp : ∃ s3, Runs Program.image s2 s3 1 1 ∧
      s3.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd - 1)) ∧
      (∀ address, s3.getMem address = s2.getMem address) ∧ (∀ reg, s3.getReg reg = s2.getReg reg) := by
    cases ho : odd
    · have same : s2.getReg .x7 = s2.getReg .x0 := by rw [x7odd, ho, reg_zero]; rfl
      exact ⟨_, run_bne_fall s2 4374 .x7 .x0 108 pcB (by decide) dispatch_dec same,
        by show BitVec.ofNat 64 (4096 + 4 * (4374 + 1)) = BitVec.ofNat 64 (4096 + 4 * (bodyBase false - 1)); decide,
        fun a => mem_pc _ _ a, fun r => reg_pc _ _ r⟩
    · have diff : s2.getReg .x7 ≠ s2.getReg .x0 := by rw [x7odd, ho, reg_zero]; decide
      refine ⟨_, run_bne_taken s2 4374 .x7 .x0 108 pcB (by decide) dispatch_dec diff, ?_,
        fun a => mem_pc _ _ a, fun r => reg_pc _ _ r⟩
      show s2.pc + signExtend13 108 = _
      rw [pcB]; decide
  obtain ⟨s3, run3, pc3, mem3, reg3⟩ := disp
  have g3 : ∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → s3.getReg reg = state.getReg reg := fun reg a b c d e f g h => by
    rw [reg3, g2 reg a b c d e f g h]
  have m3 : ∀ address, s3.getMem address = state.getMem address := fun a => by rw [mem3, m2]
  have x1_3 : s3.getReg .x1 = mask32 := by
    rw [g3 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1]
    decide
  have x12_3 : s3.getReg .x12 = BitVec.ofNat 64 m := by
    rw [g3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12]
  have memAf : ∀ x < la, s3.getMem (tAddr T x) = BitVec.ofNat 64 (af x) := by
    intro x hx; rw [m3]; exact stores_digit sA x hx
  have memDf : ∀ x < L, s3.getMem (tAddr S x) = BitVec.ofNat 64 (df x) := by
    intro x hx; rw [m3]; exact stores_digit sD x hx
  -- the loop over limbs 0 .. L-2
  have stageF : ∃ sF stF cyF, Runs Program.image s3 sF stF cyF ∧ cyF ≤ 1 + 16 * (L - 1) ∧
      sF.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 13)) ∧
      sF.getReg .x14 = BitVec.ofInt 64 (fc af df σ e (L - 1)).2 ∧
      sF.getReg .x6 = tAddr T (L - 1) ∧ sF.getReg .x15 = tAddr S (L - 1) ∧
      sF.getReg .x5 = tAddr T (lastNZ (fc af df σ e (L - 1)).1 (L - 1)) ∧
      (∀ x < L - 1, sF.getMem (tAddr T x) = BitVec.ofNat 64 ((fc af df σ e (L - 1)).1 x)) ∧
      (∀ address, (∀ x < L - 1, address ≠ tAddr T x) → sF.getMem address = s3.getMem address) ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 →
        sF.getReg reg = s3.getReg reg) := by
    have x6_3 : s3.getReg .x6 = tAddr T 0 := by rw [reg3, x6B]
    have x3_3 : s3.getReg .x3 = tAddr T (L - 1) := by rw [reg3, x3B]
    by_cases one : L = 1
    · have same : s3.getReg .x6 = s3.getReg .x3 := by rw [x6_3, x3_3, one]
      have r := run_beq_taken s3 (bodyBase odd - 1) .x6 .x3 56 pc3
        (by cases odd <;> simp [bodyBase]) (dec_pre odd) same
      refine ⟨_, 1, 1, r, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s3.pc + signExtend13 56 = _
        rw [pc3]; exact pc_pre odd
      · rw [reg_pc, reg3, x14B, one]; rfl
      · rw [reg_pc, x6_3, one]
      · rw [reg_pc, reg3, x15B, one]
      · rw [reg_pc, reg3, x5B, one]; rfl
      · intro x hx; omega
      · intro a _; exact mem_pc _ _ a
      · intro reg _ _ _ _ _ _; exact reg_pc _ _ reg
    · have diff : s3.getReg .x6 ≠ s3.getReg .x3 := by
        rw [x6_3, x3_3]; exact tAddr_ne T 0 (L - 1) hT (by omega) (by omega) (by omega)
      have r := run_beq_fall s3 (bodyBase odd - 1) .x6 .x3 56 pc3
        (by cases odd <;> simp [bodyBase]) (dec_pre odd) diff
      set s3' := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (bodyBase odd - 1 + 1)))
      have pc3' : s3'.pc = BitVec.ofNat 64 (4096 + 4 * bodyBase odd) := pc_prefall odd
      obtain ⟨sF, stF, cyF, runF, costF, pcF, x14F, x6F, x15F, x5F, memF, frameF, regF⟩ :=
        run_foldLoop odd T S hT hS TS (L - 1) (by omega) af df haB hdB m hm (L - 1) 0 s3' (by omega)
          (by omega) pc3' (by rw [reg_pc, x1_3]) (by rw [reg_pc, x12_3]) (by rw [reg_pc, x3_3])
          (by rw [reg_pc, x6_3]) (by rw [reg_pc, reg3, x15B]) (by rw [reg_pc, reg3, x14B]; rfl)
          (by rw [reg_pc, reg3, x5B]; rfl) (by intro x hx; omega)
          (by intro x _ hx; rw [mem_pc]; exact memAf x (by omega))
          (by intro x hx; rw [mem_pc]; exact memDf x (by omega))
      refine ⟨sF, 1 + stF, 1 + cyF, r.thenDo runF, by omega, pcF, x14F, x6F, x15F, x5F, memF, ?_, ?_⟩
      · intro address out; rw [frameF address out, mem_pc]
      · intro reg a b c d e f; rw [regF reg a b c d e f, reg_pc]
  obtain ⟨sF, stF, cyF, runF, costF, pcF, x14F, x6F, x15F, x5F, memF, frameF, regF⟩ := stageF
  have gF : ∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → sF.getReg reg = state.getReg reg :=
    fun reg a b c d e f g h i j => by rw [regF reg b c e f i j, g3 reg a b c d g h i j]
  have x13F : sF.getReg .x13 = (if la < L then 0#64 else BitVec.allOnes 64) := by
    rw [regF .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), reg3, x13B]
  have x10F : sF.getReg .x10 = workSlot T := by
    rw [regF .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), reg3, x10B]
  have x7F : sF.getReg .x7 = bitWord odd := by
    rw [regF .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), reg3, x7odd]
  have x1F : sF.getReg .x1 = mask32 := by
    rw [regF .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x1_3]
  have x12F : sF.getReg .x12 = BitVec.ofNat 64 m := by
    rw [regF .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x12_3]
  have lastT : ∀ x < L - 1, tAddr T (L - 1) ≠ tAddr T x := fun x hx =>
    tAddr_ne T (L - 1) x hT (by omega) (by omega) (by omega)
  -- the final, masked limb
  have runG := run_fin odd sF T S (L - 1) hT hS (by omega) pcF x6F x15F
  obtain ⟨pcG, x6G, x9G, memG0, regG⟩ := fin_fields odd sF pcF
  set sG := finEnd odd sF
  set c := (fc af df σ e (L - 1)).2 with hc
  have ma : sF.getMem (sF.getReg .x6) &&& sF.getReg .x13 = BitVec.ofNat 64 (af (L - 1)) := by
    rw [x6F, frameF _ lastT, x13F]
    by_cases hl : la < L
    · rw [if_pos hl, BitVec.and_zero]
      have : A / B ^ (L - 1) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hAlt (Nat.pow_le_pow_right B_pos (by omega)))
      simp only [af, this, Nat.zero_mod]
    · rw [if_neg hl, BitVec.and_allOnes]; exact memAf (L - 1) (by omega)
  have md : sF.getMem (sF.getReg .x15) = BitVec.ofNat 64 (df (L - 1)) := by
    rw [x15F, frameF _ (fun x hx => (tAddr_cross T S x (L - 1) hT hS (by omega) (by omega) TS).symm)]
    exact memDf (L - 1) (by omega)
  have acc := finAcc_value odd sF (af (L - 1)) (df (L - 1)) m c ma md x12F x14F
  set sv : ℤ := sgn odd * (af (L - 1) : ℤ) + emul odd m * (df (L - 1) : ℤ) + c with hsv
  set g := fd af df σ e (L - 1) with hg
  have gTop : g (L - 1) = (sv % 4294967296).toNat := by
    simp only [hg, fd]; rw [Function.update_self]
  have gLow : ∀ x < L - 1, g x = (fc af df σ e (L - 1)).1 x := by
    intro x hx; simp only [hg, fd]; rw [Function.update_of_ne (by omega)]
  have digitG : finAcc odd sF &&& sF.getReg .x1 = BitVec.ofNat 64 (g (L - 1)) := by
    rw [acc, x1F, mask_ofInt, gTop]
  have gB : ∀ x, g x < B := fd_lt af df σ e m haB hdB (sgn_cases odd) (emul_ge odd m) (emul_le odd m) (L - 1)
  have memG : ∀ x < L, sG.getMem (tAddr T x) = BitVec.ofNat 64 (g x) := by
    intro x hx
    rw [memG0, x6F]
    by_cases hxl : x = L - 1
    · subst hxl; rw [if_pos rfl, digitG]
    · rw [if_neg (tAddr_ne T x (L - 1) hT (by omega) (by omega) hxl), memF x (by omega), gLow x (by omega)]
  have x6G' : sG.getReg .x6 = tAddr T L := by
    rw [x6G, x6F, tAddr_succ, show L - 1 + 1 = L by omega]
  have x9G' : sG.getReg .x9 = BitVec.ofNat 64 (g (L - 1)) := by rw [x9G, digitG]
  have gTopB := gB (L - 1)
  rw [B_eq] at gTopB
  set Lr := lastNZ g L with hLr
  have lnz : Lr = if g (L - 1) = 0 then lastNZ (fc af df σ e (L - 1)).1 (L - 1) else L := by
    rw [hLr, show L = (L - 1) + 1 by omega, lastNZ_step, lastNZ_congr g _ (L - 1) gLow,
      show L - 1 + 1 - 1 = L - 1 by omega]
  -- tracking branch of the final limb
  have stageT : ∃ s4 st cy, Runs Program.image sG s4 st cy ∧ cy ≤ 2 ∧
      s4.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 24)) ∧ s4.getReg .x5 = tAddr T Lr ∧
      (∀ address, s4.getMem address = sG.getMem address) ∧
      (∀ reg, reg ≠ .x5 → s4.getReg reg = sG.getReg reg) := by
    by_cases z : g (L - 1) = 0
    · have same : sG.getReg .x9 = sG.getReg .x0 := by rw [x9G', z]; rfl
      have r := run_beq_taken sG (bodyBase odd + 22) .x9 .x0 8 pcG (base_lt odd 22 (by omega)) (dec_fbeq odd) same
      refine ⟨_, 1, 1, r, by omega, ?_, ?_, fun a => mem_pc _ _ a, fun reg _ => reg_pc _ _ reg⟩
      · show sG.pc + signExtend13 8 = _; rw [pcG]; exact pc_fbeq odd
      · rw [reg_pc, regG .x5 (by decide) (by decide) (by decide), x5F, lnz, if_pos z]
    · have ne : sG.getReg .x9 ≠ sG.getReg .x0 := by
        rw [x9G']; intro h; exact z ((digit_word_zero _ gTopB).mp h)
      have r := run_beq_fall sG (bodyBase odd + 22) .x9 .x0 8 pcG (base_lt odd 22 (by omega)) (dec_fbeq odd) ne
      let s0' := sG.setPC (BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 22 + 1)))
      have ra : Runs Program.image s0' (execInstrBr s0' (.ADDI .x5 .x6 0)) 1 1 :=
        Runs.ordinary (fetch_fast Program.image s0' (bodyBase odd + 23) _ (base_lt odd 23 (by omega)) rfl
          (dec_ftrack odd)) (by rfl)
      obtain ⟨tp, t5, tm, tr⟩ := track5_fields s0'
      refine ⟨_, _, _, r.thenDo ra, by omega, ?_, ?_, ?_, ?_⟩
      · rw [tp]; exact pc_ftrack odd
      · rw [t5, reg_pc, x6G', lnz, if_neg z]
      · intro address; rw [tm, mem_pc]
      · intro reg ne; rw [tr reg ne, reg_pc]
  obtain ⟨s4, st4, cy4, run4, cost4, pc4, x5_4, mem4, reg4⟩ := stageT
  -- jump to the epilogue
  let s5 := execInstrBr s4 (.JAL .x0 (jalOff odd))
  have run5 : Runs Program.image s4 s5 1 1 :=
    Runs.ordinary (fetch_fast Program.image s4 (bodyBase odd + 24) _ (base_lt odd 24 (by omega)) pc4
      (dec_fjal odd)) (by rfl)
  obtain ⟨pc5', mem5, reg5⟩ := jal_fields s4 (jalOff odd)
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 4427) := by rw [pc5', pc4]; exact pc_fjal odd
  have k45 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → s5.getReg reg = sF.getReg reg :=
    fun reg a b c d => by rw [reg5, reg4 reg a, regG reg b c d]
  have baseNe := mem_tAddr_ne_base T (L - 1) hT (by omega)
  have ms : s5.getMem (workSlot T) = bitWord sig := by
    rw [mem5, mem4, memG0, x6F, if_neg (Ne.symm baseNe.1),
      frameF _ (fun x hx => Ne.symm (mem_tAddr_ne_base T x hT (by omega)).1), m3, sa0, bitWord_eq]
  have LrL : Lr ≤ L := lastNZ_le g L
  have runE := run_epi s5 T hT pc5 (by rw [k45 .x10 (by decide) (by decide) (by decide) (by decide), x10F])
  obtain ⟨pcE, memE, regE⟩ := epiEnd_fields s5 T Lr sig odd hT (by omega) pc5
    (by rw [k45 .x10 (by decide) (by decide) (by decide) (by decide), x10F])
    (by rw [reg5, x5_4]) (by rw [k45 .x7 (by decide) (by decide) (by decide) (by decide), x7F]) ms
  set finish := epiEnd s5
  -- the stored result
  have zeros : ∀ x, Lr ≤ x → x < L → g x = 0 := fun x h1 h2 => lastNZ_zero g L x h1 h2
  have stop : Lr = 0 ∨ g (Lr - 1) ≠ 0 := lastNZ_last g L
  set Dg := digitList g 0 Lr with hDg
  have dlen : Dg.length = Lr := digitList_length _ _ _
  have tail : arrVal g L = arrVal g Lr := by
    rw [show L = Lr + (L - Lr) by omega]
    apply arrVal_zero_tail
    intro x h1 h2
    exact zeros x h1 (by omega)
  have value : limbValue Dg = arrVal g Lr := by rw [hDg, digitList_value, winVal_zero_start]
  have gVal : (arrVal g L : ℤ) = V := by
    have cong : ∃ z : ℤ, V = σ * arrVal af (L - 1 + 1) + e * arrVal df (L - 1 + 1) + z * (B : ℤ) ^ (L - 1 + 1) := by
      rw [show L - 1 + 1 = L by omega, show arrVal af L = A % B ^ L from arrVal_digits A L,
        show arrVal df L = D % B ^ L from arrVal_digits D L, Nat.mod_eq_of_lt hDlt]
      have hmd := Nat.mod_add_div A (B ^ L)
      have hmdZ : ((A % B ^ L : ℕ) : ℤ) + (B : ℤ) ^ L * ((A / B ^ L : ℕ) : ℤ) = A := by exact_mod_cast hmd
      by_cases ho : Q % 2 = 1
      · refine ⟨-((A / B ^ L : ℕ) : ℤ), ?_⟩
        have oddT : odd = true := by simp [hodd, ho]
        rw [hVdef, if_pos ho, hσ, he, oddT]
        simp only [sgn, emul, ↓reduceIte]
        linear_combination hmdZ
      · refine ⟨((A / B ^ L : ℕ) : ℤ), ?_⟩
        have oddF : odd = false := by simp [hodd, ho]
        rw [hVdef, if_neg ho, hσ, he, oddF]
        simp only [sgn, emul, Bool.false_eq_true, ↓reduceIte]
        linear_combination -hmdZ
    have := fd_value af df σ e m haB hdB (sgn_cases odd) (emul_ge odd m) (emul_le odd m) (L - 1) V hV0
      (by rw [show L - 1 + 1 = L by omega]; exact hV1) cong
    rwa [show L - 1 + 1 = L by omega] at this
  have memFin : ∀ x < L, finish.getMem (tAddr T x) = BitVec.ofNat 64 (g x) := by
    intro x hx
    have ne := mem_tAddr_ne_base T x hT (by omega)
    rw [memE, if_neg ne.1, if_neg ne.2, mem5, mem4, memG x hx]
  have ne8 : workSlot T + 8 ≠ workSlot T := by
    have := wordAddress_ne T 8 0 hT (by decide) (by decide) (by decide)
    rwa [wordAddress_zero] at this
  have stored : Stores finish (workSlot T) ((sig ^^ odd) && decide (Dg.length ≠ 0)) Dg := by
    refine ⟨?_, ?_, ?_, digitList_valid g gB 0 Lr, ?_, ?_, ?_⟩
    · rw [memE, if_pos rfl, dlen, bitWord_eq]
    · rw [dlen, memE, if_neg ne8, if_pos (show workSlot T + 8 = workSlot T + 8#64 from rfl)]
    · rw [dlen]; show Lr ≤ 256; omega
    · intro h; have := dlen; rw [h] at this; simp at this; simp [h]
    · intro hne
      have Lpos : 0 < Lr := by rw [← dlen]; exact List.length_pos_of_ne_nil hne
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by rw [dlen]; omega), Option.getD_some, digitList_getElem, dlen, zero_add]
      rcases stop with st | st
      · omega
      · exact st
    · intro i
      have hi : i.val < Lr := lt_of_lt_of_eq i.isLt dlen
      show finish.getMem (wordAddress (workSlot T) (16 + 8 * i.val)) = BitVec.ofNat 64 Dg[i.val]
      rw [digitList_getElem, zero_add]
      exact memFin i.val (by omega)
  refine ⟨finish, _, _, run0.thenDo (runA.thenDo (runB.thenDo (run3.thenDo (runF.thenDo (runG.thenDo
    (run4.thenDo (run5.thenDo runE))))))), by omega, pcE, ⟨Dg, stored, by rw [value, ← tail]; exact gVal⟩, ?_, ?_⟩
  · intro address out
    have h0 : address ≠ workSlot T := by have := out 0 (by decide); rwa [wordAddress_zero] at this
    have h8 : address ≠ workSlot T + 8#64 := out 8 (by decide)
    have hx : ∀ x, x ≤ 9 → address ≠ tAddr T x := fun x hx => out (16 + 8 * x) (by omega)
    rw [memE, if_neg h0, if_neg h8, mem5, mem4, memG0, x6F, if_neg (hx (L - 1) (by omega)),
      frameF address (fun x hx' => hx x (by omega)), m3]
  · intro reg main
    obtain ⟨n1, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := main_ne reg main
    rw [regE reg n8 n9, k45 reg n5 n6 n8 n9, gF reg n3 n5 n6 n7 n8 n9 n10 n13 n14 n15]

end HermiteSVP.RiscvCandidate.PivotFold
