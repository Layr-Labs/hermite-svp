import RiscvCandidate.LazyCodeC
import RiscvCandidate.MainReduceProbeBlocks

/-!
The complete lazy catch-up of one coefficient: from the column header at image word 176 through
the jump at 177, the catch-up block at 4455 and its return to the probe at 2194.  The stored
target `v` becomes `v - Σ q_r·s_r` over the pending entries.
-/
namespace HermiteSVP.RiscvCandidate.Lazy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
open ExactDivMath AxpyMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Arithmetic of the accumulated words -/

def listVal (d : List ℕ) : ℕ → ℕ := fun x => d.getD x 0

theorem arrVal_list (d : List ℕ) (valid : ValidLimbs d) (n : ℕ) (hn : d.length ≤ n) :
    arrVal (listVal d) n = limbValue d := by
  rw [← arrVal_stored d valid n hn]
  apply arrVal_congr
  intro x _
  unfold fz listVal
  split
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

theorem accW_rawVal (e : ℕ → ℤ) (sd : ℕ → ℕ → ℕ) (L : ℕ → ℕ) (n : ℕ) :
    ∀ cnt r (W : ℕ → ℤ), rawVal (accW e sd L W r cnt) n =
      rawVal W n + ∑ i ∈ Finset.range cnt, e (r + i) * arrVal (sd (r + i)) (min n (L (r + i))) := by
  intro cnt
  induction cnt with
  | zero => intro r W; simp [accW]
  | succ cnt ih =>
    intro r W
    rw [accW, ih (r + 1), rawVal_addTerm, Finset.sum_range_succ', add_zero]
    have : ∀ i, r + 1 + i = r + (i + 1) := fun i => by ring
    simp only [this]
    ring

theorem accW_bound (e : ℕ → ℤ) (sd : ℕ → ℕ → ℕ) (L : ℕ → ℕ) (E : ℤ) (Rb : ℕ)
    (he : ∀ r < Rb, |e r| ≤ E) (hs : ∀ r < Rb, ∀ x, sd r x < B) :
    ∀ cnt r (W : ℕ → ℤ) (M : ℤ), r + cnt ≤ Rb → (∀ x, |W x| ≤ M) →
      ∀ x, |accW e sd L W r cnt x| ≤ M + cnt * (E * B) := by
  intro cnt
  induction cnt with
  | zero => intro r W M _ hW x; simpa [accW] using hW x
  | succ cnt ih =>
    intro r W M hr hW x
    have step : ∀ y, |addTerm W (e r) (sd r) (L r) y| ≤ M + E * B := by
      intro y
      unfold addTerm
      have hE : 0 ≤ E := le_trans (abs_nonneg _) (he r (by omega))
      split
      · have s0 : (0 : ℤ) ≤ sd r y := by positivity
        have s1 : (sd r y : ℤ) ≤ B := by exact_mod_cast (hs r (by omega) y).le
        have h1 : |e r * (sd r y : ℤ)| ≤ E * B := by
          rw [abs_mul, abs_of_nonneg s0]
          exact mul_le_mul (he r (by omega)) s1 s0 hE
        calc |W y + e r * (sd r y : ℤ)| ≤ |W y| + |e r * (sd r y : ℤ)| := abs_add_le _ _
          _ ≤ M + E * B := add_le_add (hW y) h1
      · have : 0 ≤ E * B := by have := B_pos; positivity
        linarith [hW y]
    have := ih (r + 1) _ _ (by omega) step x
    rw [accW]
    push_cast at this ⊢
    linarith

theorem emul2_sign (q : ℤ) (ρ σ : Bool) (a : ℤ) :
    (if σ then -1 else 1) * (emul2 q ρ σ * a) = -q * ((if ρ then -1 else 1) * a) := by
  unfold emul2
  cases ρ <;> cases σ <;> simp <;> ring

theorem abs_emul2 (q : ℤ) (ρ σ : Bool) : |emul2 q ρ σ| = |q| := by
  unfold emul2; split <;> simp [abs_neg]

theorem signed_eq (neg : Bool) (d : List ℕ) :
    signedLimbValue neg d = (if neg then -1 else 1) * (limbValue d : ℤ) := by
  unfold signedLimbValue; cases neg <;> simp

/-! ### The stored result -/

theorem stores_of_digits (fin : State) (T n : ℕ) (hT : T < 288) (hn : n ≤ 256) (G : ℕ → ℕ)
    (hG : ∀ x, G x < B) (sign : Bool)
    (memG : ∀ x < n, fin.getMem (tAddr T x) = BitVec.ofNat 64 (G x))
    (ms : fin.getMem (workSlot T) = bitWord (sign && decide (lastNZ G n ≠ 0)))
    (ml : fin.getMem (workSlot T + 8#64) = BitVec.ofNat 64 (lastNZ G n)) :
    Stores fin (workSlot T) (sign && decide (lastNZ G n ≠ 0)) (digitList G 0 (lastNZ G n)) ∧
      limbValue (digitList G 0 (lastNZ G n)) = arrVal G n := by
  set Lr := lastNZ G n with hLr
  have LrL : Lr ≤ n := lastNZ_le G n
  have zeros : ∀ x, Lr ≤ x → x < n → G x = 0 := fun x h1 h2 => lastNZ_zero G n x h1 h2
  have stop : Lr = 0 ∨ G (Lr - 1) ≠ 0 := lastNZ_last G n
  set Dg := digitList G 0 Lr with hDg
  have dlen : Dg.length = Lr := digitList_length _ _ _
  have tail : arrVal G n = arrVal G Lr := by
    rw [show n = Lr + (n - Lr) by omega]
    apply arrVal_zero_tail
    intro x h1 h2
    exact zeros x h1 (by omega)
  have value : limbValue Dg = arrVal G Lr := by rw [hDg, digitList_value, winVal_zero_start]
  refine ⟨⟨?_, ?_, ?_, digitList_valid G hG 0 Lr, ?_, ?_, ?_⟩, by rw [value, tail]⟩
  · rw [ms, bitWord_eq]
  · rw [dlen]; exact ml
  · rw [dlen]; show Lr ≤ 256; omega
  · intro h; have := dlen; rw [h] at this; simp at this; simp [← this]
  · intro hne
    have Lpos : 0 < Lr := by rw [← dlen]; exact List.length_pos_of_ne_nil hne
    rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [dlen]; omega), Option.getD_some, digitList_getElem, dlen, zero_add]
    rcases stop with st | st
    · omega
    · exact st
  · intro i
    have hi : i.val < Lr := lt_of_lt_of_eq i.isLt dlen
    show fin.getMem (wordAddress (workSlot T) (16 + 8 * i.val)) = BitVec.ofNat 64 Dg[i.val]
    rw [digitList_getElem, zero_add]
    exact memG i.val (by omega)

/-! ### Setup of a nonempty catch-up (4458..4483) -/

theorem run_cuSetup (st : State) (k c R : ℕ) (hk : k < 8) (hc : c < k) (hR : R < 8)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4458))
    (r16 : st.getReg .x16 = workSlot 270) (r17 : st.getReg .x17 = BitVec.ofNat 64 R)
    (r19 : st.getReg .x19 = BitVec.ofNat 64 k) (r20 : st.getReg .x20 = BitVec.ofNat 64 c)
    (σ : Bool) (dT : List ℕ) (tgt : Stores st (workSlot (64 + 8 * k + c)) σ dT)
    (hLT : dT.length ≤ ncw c) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 24 + 3 * ncw c ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 4484) ∧
      fin.getReg .x16 = listAddr 16 ∧ fin.getReg .x17 = listAddr (16 + 16 * R) ∧
      fin.getReg .x22 = BitVec.ofNat 64 (4096 * c) ∧ fin.getReg .x5 = bitWord σ ∧
      fin.getReg .x10 = workSlot (64 + 8 * k + c) ∧ fin.getReg .x14 = tAddr (64 + 8 * k + c) (ncw c) ∧
      (∀ x < ncw c, fin.getMem (tAddr (64 + 8 * k + c) x) = BitVec.ofInt 64 (listVal dT x : ℤ)) ∧
      (∀ a, (∀ x < ncw c, a ≠ tAddr (64 + 8 * k + c) x) → fin.getMem a = st.getMem a) ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x22 → fin.getReg reg = st.getReg reg) := by
  set T := 64 + 8 * k + c with hTdef
  set Nc := ncw c with hNc
  have hT : T < 288 := by omega
  have hNc8 : Nc ≤ 10 := by rw [hNc]; unfold ncw; omega
  have hNc2 : 2 ≤ Nc := by rw [hNc]; unfold ncw; omega
  have run1 := run_su1 st pc
  obtain ⟨p1, x16a, x17a, x22a, x10a, g1, m1⟩ := su1_fields st R k c hR hk (by omega) pc r16 r17 r19 r20
  set s1 := su1Instructions.foldl execInstrBr st
  have run2 := run_ld1 s1 4467 .x5 .x10 0 T 0 (by decide) hT (by decide) (by decide) p1 rfl
    (by rw [x10a, ext0, BitVec.add_zero, wordAddress_zero])
  obtain ⟨p2, x5b, g2, m2⟩ := ld_fields s1 .x5 .x10 0 (by decide)
  set s2 := execInstrBr s1 (.LD .x5 .x10 0)
  have run3 := run_ld1 s2 4468 .x12 .x10 8 T 8 (by decide) hT (by decide) (by decide)
    (by rw [p2, p1, pc_step]) rfl (by rw [g2 .x10 (by decide), x10a, ext8]; rfl)
  obtain ⟨p3, x12c, g3, m3⟩ := ld_fields s2 .x12 .x10 8 (by decide)
  set s3 := execInstrBr s2 (.LD .x12 .x10 8)
  have p3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4469) := by rw [p3, p2, p1, pc_step, pc_step]
  have x5c : s3.getReg .x5 = bitWord σ := by
    rw [g3 .x5 (by decide), x5b, x10a, ext0, BitVec.add_zero, m1, tgt.1, bitWord_eq]
  have x10c : s3.getReg .x10 = workSlot T := by rw [g3 .x10 (by decide), g2 .x10 (by decide), x10a]
  have x12v : s3.getReg .x12 = BitVec.ofNat 64 dT.length := by
    rw [x12c, g2 .x10 (by decide), x10a, ext8, m2, m1]; exact tgt.2.1
  have mem3 : ∀ a, s3.getMem a = st.getMem a := by intro a; rw [m3, m2, m1]
  have run4 := run_su2 s3 p3'
  obtain ⟨p4, x6d, x14d, x12d, g4, m4⟩ := su2_fields s3 T c dT.length (by omega) (by omega) p3' x10c x12v
    (by rw [g3 .x20 (by decide), g2 .x20 (by decide), g1 .x20 (by decide) (by decide) (by decide) (by decide)
      (by decide), r20])
  set s4 := su2Instructions.foldl execInstrBr s3
  have keep4 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x22 → s4.getReg reg = st.getReg reg := by
    intro reg a b c d e f h i j l
    rw [g4 reg b d e f, g3 reg d, g2 reg a, g1 reg c h i j l]
  have mem4 : ∀ a, s4.getMem a = st.getMem a := by intro a; rw [m4, mem3]
  have digitsT : ∀ x < dT.length, s4.getMem (tAddr T x) = BitVec.ofInt 64 (listVal dT x : ℤ) := by
    intro x hx
    rw [mem4, tAddr_val, storesZ_digits tgt x hx, BitVec.ofInt_natCast]; rfl
  have zeroT : ∀ x, dT.length ≤ x → listVal dT x = 0 := by
    intro x hx; unfold listVal; rw [List.getD_eq_default _ _ (by omega)]
  -- zero fill
  have zf : ∃ s5 st5 cy5, Runs Program.image s4 s5 st5 cy5 ∧ cy5 ≤ 1 + 3 * Nc ∧
      s5.pc = BitVec.ofNat 64 (4096 + 4 * 4484) ∧
      (∀ x < Nc, s5.getMem (tAddr T x) = BitVec.ofInt 64 (listVal dT x : ℤ)) ∧
      (∀ a, (∀ x < Nc, a ≠ tAddr T x) → s5.getMem a = s4.getMem a) ∧
      (∀ reg, reg ≠ .x12 → s5.getReg reg = s4.getReg reg) := by
    by_cases full : dT.length = Nc
    · have same : s4.getReg .x12 = s4.getReg .x14 := by rw [x12d, x14d, full]
      have rb := run_beq_taken s4 4480 .x12 .x14 (BitVec.ofInt 13 16) p4 (by decide) rfl same
      refine ⟨_, _, _, rb, by omega, ?_, ?_, fun a _ => mem_pc _ _ a, fun reg _ => reg_pc _ _ reg⟩
      · show s4.pc + _ = _; rw [p4]; decide
      · intro x hx; rw [mem_pc, digitsT x (by omega)]
    · have diff : s4.getReg .x12 ≠ s4.getReg .x14 := by
        rw [x12d, x14d]; exact tAddr_ne T _ _ hT (by omega) (by omega) full
      have rb := run_beq_fall s4 4480 .x12 .x14 _ p4 (by decide) rfl diff
      obtain ⟨s5, run5, p5, x12e, memz, frame5, regs5⟩ := run_zfLoop T Nc hT (by omega)
        (Nc - dT.length) dT.length (s4.setPC (BitVec.ofNat 64 (4096 + 4 * (4480 + 1)))) (by omega) (by omega) rfl (by rw [reg_pc, x12d]) (by rw [reg_pc, x14d])
      refine ⟨s5, _, _, rb.thenDo run5, by omega, p5, ?_, ?_, ?_⟩
      · intro x hx
        by_cases h : x < dT.length
        · rw [frame5 _ (fun y h1 _ => tAddr_ne T x y hT (by omega) (by omega) (by omega)), mem_pc, digitsT x h]
        · rw [memz x (by omega) hx, zeroT x (by omega)]; rfl
      · intro a h; rw [frame5 a (fun y _ h2 => h y h2), mem_pc]
      · intro reg h; rw [regs5 reg h, reg_pc]
  obtain ⟨s5, st5, cy5, run5, c5, p5, mem5, frame5, regs5⟩ := zf
  refine ⟨s5, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega, p5, ?_, ?_, ?_, ?_, ?_,
    ?_, mem5, ?_, ?_⟩
  · rw [regs5 .x16 (by decide), g4 .x16 (by decide) (by decide) (by decide) (by decide),
      g3 .x16 (by decide), g2 .x16 (by decide), x16a]
  · rw [regs5 .x17 (by decide), g4 .x17 (by decide) (by decide) (by decide) (by decide),
      g3 .x17 (by decide), g2 .x17 (by decide), x17a]
  · rw [regs5 .x22 (by decide), g4 .x22 (by decide) (by decide) (by decide) (by decide),
      g3 .x22 (by decide), g2 .x22 (by decide), x22a]
  · rw [regs5 .x5 (by decide), g4 .x5 (by decide) (by decide) (by decide) (by decide), x5c]
  · rw [regs5 .x10 (by decide), g4 .x10 (by decide) (by decide) (by decide) (by decide), x10c]
  · rw [regs5 .x14 (by decide), x14d]
  · intro a h; rw [frame5 a h, mem4]
  · intro reg a b c d e f h i j l; rw [regs5 reg d, keep4 reg a b c d e f h i j l]

/-! ### Sign of the result -/

theorem final_sign (σ : Bool) (V : ℤ) (Lr m : ℕ) (hm : (m : ℤ) = |V|) (hz : Lr = 0 → m = 0) :
    (if (σ ^^ decide (V < 0)) && decide (Lr ≠ 0) then -1 else 1) * (m : ℤ) = (if σ then -1 else 1) * V := by
  by_cases hL : Lr = 0
  · have m0 := hz hL
    rw [m0] at hm
    have : V = 0 := by
      have := abs_nonneg V
      exact abs_eq_zero.mp (by push_cast at hm; linarith)
    rw [m0, this]; simp
  · have dL : decide (Lr ≠ 0) = true := decide_eq_true hL
    rw [dL, Bool.and_true, hm]
    by_cases hV : V < 0
    · rw [decide_eq_true hV, abs_of_neg hV]; cases σ <;> simp
    · rw [decide_eq_false hV, abs_of_nonneg (not_lt.mp hV)]; cases σ <;> simp

theorem kept_ne {reg : Reg} (h : SweepKept reg) :
    reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x10 ∧
      reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧
      reg ≠ .x22 := by
  obtain ⟨m, a, b, c⟩ := h
  unfold MainRegister at m
  rcases m with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp_all

theorem catchup_value (σ : Bool) (dT : List ℕ) (R Nc : ℕ) (q : ℕ → ℤ) (ρ : ℕ → Bool) (ds : ℕ → List ℕ)
    (vT : ValidLimbs dT) (hLT : dT.length ≤ Nc) (vs : ∀ r < R, ValidLimbs (ds r))
    (hLs : ∀ r < R, (ds r).length ≤ Nc) :
    (if σ then -1 else 1) * rawVal (accW (fun r => emul2 (q r) (ρ r) σ) (fun r x => (ds r).getD x 0)
      (fun r => (ds r).length) (fun x => (listVal dT x : ℤ)) 0 R) Nc =
      signedLimbValue σ dT - ∑ r ∈ Finset.range R, q r * signedLimbValue (ρ r) (ds r) := by
  rw [accW_rawVal, rawVal_nat _ (listVal dT) Nc (fun _ _ => rfl), arrVal_list dT vT Nc hLT, signed_eq,
    mul_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [zero_add, min_eq_right (hLs i hi),
    show arrVal (fun x => (ds i).getD x 0) (ds i).length = limbValue (ds i) from
      arrVal_list _ (vs i hi) _ le_rfl, emul2_sign, signed_eq]
  ring

def catchupCost (c R NS : ℕ) : ℕ := if R = 0 then 6 else 57 + 17 * ncw c + R * (16 + 11 * NS)

/-! ### The whole catch-up: 176 → 2194 -/

theorem run_catchup (st : State) (k c R NS : ℕ) (hk : k < 8) (hc : c < k) (hR : R + c + 1 ≤ k)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 176))
    (r19 : st.getReg .x19 = BitVec.ofNat 64 k) (r20 : st.getReg .x20 = BitVec.ofNat 64 c)
    (q : ℕ → ℤ) (jr : ℕ → ℕ) (ρ : ℕ → Bool) (ds : ℕ → List ℕ)
    (hq : ∀ r < R, |q r| ≤ 2 ^ 27) (hj : ∀ r < R, c < jr r ∧ jr r < k)
    (mR : st.getMem (workSlot 270) = BitVec.ofNat 64 R)
    (mq : ∀ r < R, st.getMem (listAddr (16 + 16 * r)) = BitVec.ofInt 64 (-q r))
    (mj : ∀ r < R, st.getMem (listAddr (24 + 16 * r)) = workSlot (64 + 8 * jr r))
    (src : ∀ r < R, Stores st (workSlot (64 + 8 * jr r + c)) (ρ r) (ds r))
    (hNS : ∀ r < R, (ds r).length ≤ NS) (hNSc : NS ≤ ncw c)
    (σ : Bool) (dT : List ℕ) (tgt : Stores st (workSlot (64 + 8 * k + c)) σ dT)
    (hLT : R ≠ 0 → dT.length ≤ ncw c) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ catchupCost c R NS ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 2194) ∧
      StoresInt fin (workSlot (64 + 8 * k + c))
        (signedLimbValue σ dT - ∑ r ∈ Finset.range R, q r * signedLimbValue (ρ r) (ds r)) ∧
      (∀ index, index < 288 → index ≠ 64 + 8 * k + c → SlotMemoryEq st fin (workSlot index)) ∧
      fin.getReg .x24 = BitVec.ofNat 64 (c + 1) ∧
      (∀ reg, SweepKept reg → reg ≠ .x24 → fin.getReg reg = st.getReg reg) := by
  set T := 64 + 8 * k + c with hTdef
  have hT : T < 288 := by omega
  -- header and jump
  have run1 := run_probeHeader st pc
  obtain ⟨p1, x24a, g1, m1⟩ := probeHeader_fields st c pc r20
  set s1 := probeHeader st
  have run2 := AddSubWide.run_jal s1 177 (17112 : BitVec 21) p1 (by decide) rfl
  set s2 := execInstrBr s1 (.JAL .x0 (17112 : BitVec 21))
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4455) := by rw [AddSubWide.jal_pc, p1]; decide
  have g2 : ∀ reg, reg ≠ .x24 → s2.getReg reg = st.getReg reg := by
    intro reg h; rw [AddSubWide.jal_regs, g1 reg h]
  have m2 : ∀ a, s2.getMem a = st.getMem a := by intro a; rw [AddSubWide.jal_mem, m1]
  have x24b : s2.getReg .x24 = BitVec.ofNat 64 (c + 1) := by rw [AddSubWide.jal_regs, x24a]
  -- entry
  have run3 := run_cu0 s2 p2
  obtain ⟨p3, x16c, x17c, g3, m3⟩ := cu0_fields s2 p2
  set s3 := cu0Instructions.foldl execInstrBr s2
  have x17v : s3.getReg .x17 = BitVec.ofNat 64 R := by rw [x17c, m2, mR]
  have mem3 : ∀ a, s3.getMem a = st.getMem a := by intro a; rw [m3, m2]
  have keep3 : ∀ reg, reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x24 → s3.getReg reg = st.getReg reg := by
    intro reg a b c; rw [g3 reg a b, g2 reg c]
  by_cases hR0 : R = 0
  · -- nothing pending
    have same : s3.getReg .x17 = s3.getReg .x0 := by rw [x17v, hR0]; rfl
    have run4 := run_beq_taken s3 4457 .x17 .x0 (BitVec.ofInt 13 424) p3 (by decide) rfl same
    set s4 := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 424))
    have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4563) := by show s3.pc + _ = _; rw [p3]; decide
    have run5 := AddSubWide.run_jal s4 4563 (BitVec.ofInt 21 (-9476)) p4 (by decide) rfl
    have memF : ∀ a, (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-9476)))).getMem a = st.getMem a := by
      intro a; rw [AddSubWide.jal_mem, mem_pc, mem3]
    refine ⟨_, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold catchupCost; rw [if_pos hR0]
    · rw [AddSubWide.jal_pc, p4]; decide
    · subst hR0
      refine ⟨σ, dT, ?_, by simp⟩
      exact stores_keep (fun off _ => memF _) tgt
    · intro index _ _ off _; exact memF _
    · rw [AddSubWide.jal_regs, reg_pc, g3 .x24 (by decide) (by decide), x24b]
    · intro reg h h24
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n16, n17, _⟩ := kept_ne h
      rw [AddSubWide.jal_regs, reg_pc, keep3 reg n16 n17 h24]
  · have diff : s3.getReg .x17 ≠ s3.getReg .x0 := by
      have z : s3.getReg .x0 = 0#64 := rfl
      rw [x17v, z]; intro h
      have := congrArg BitVec.toNat h
      simp at this; omega
    have run4 := run_beq_fall s3 4457 .x17 .x0 _ p3 (by decide) rfl diff
    set s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (4457 + 1)))
    have keep4 : ∀ reg, reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x24 → s4.getReg reg = st.getReg reg := by
      intro reg a b c; rw [reg_pc, keep3 reg a b c]
    have mem4 : ∀ a, s4.getMem a = st.getMem a := by intro a; rw [mem_pc, mem3]
    obtain ⟨s5, st5, cy5, run5, c5, p5, x16e, x17e, x22e, x5e, x10e, x14e, memW0, frame5, regs5⟩ :=
      run_cuSetup s4 k c R hk hc (by omega) rfl (by rw [reg_pc, x16c]) (by rw [reg_pc, x17v])
        (by rw [keep4 .x19 (by decide) (by decide) (by decide), r19])
        (by rw [keep4 .x20 (by decide) (by decide) (by decide), r20])
        σ dT (stores_keep (fun off _ => mem4 _) tgt) (hLT hR0)
    set Nc := ncw c with hNc
    have hNc8 : Nc ≤ 10 := by rw [hNc]; unfold ncw; omega
    have hNc2 : 2 ≤ Nc := by rw [hNc]; unfold ncw; omega
    -- frames of the source rows and the list
    have slotKeep5 : ∀ S, S < 288 → S ≠ T → ∀ off < 4096,
        s5.getMem (wordAddress (workSlot S) off) = st.getMem (wordAddress (workSlot S) off) := by
      intro S h1 h2 off hoff
      rw [frame5 _ (fun x hx => slots_ne S T off (16 + 8 * x) h1 hT hoff (by omega) h2), mem4]
    have hT270 : T ≠ 270 := by omega
    have entries : ∀ r', 0 ≤ r' → r' < R →
        EntryOK s5 c T (q r') (jr r') (ρ r') (ds r') r' Nc := by
      intro r' _ hr
      obtain ⟨hj1, hj2⟩ := hj r' hr
      refine ⟨?_, ?_, by omega, by omega, stores_keep (slotKeep5 _ (by omega) (by omega)) (src r' hr),
        by have := hNS r' hr; omega⟩
      · rw [show listAddr (16 + 16 * r') = wordAddress (workSlot 270) (16 + 16 * r') from rfl,
          slotKeep5 270 (by decide) (Ne.symm hT270) _ (by omega)]; exact mq r' hr
      · rw [show listAddr (24 + 16 * r') = wordAddress (workSlot 270) (24 + 16 * r') from rfl,
          slotKeep5 270 (by decide) (Ne.symm hT270) _ (by omega)]; exact mj r' hr
    set W0 : ℕ → ℤ := fun x => (listVal dT x : ℤ) with hW0
    obtain ⟨s6, st6, cy6, run6, c6, p6, mem6, frame6, regs6⟩ :=
      run_terms T c Nc R NS hT hT270 (by omega) (by omega) (by omega) σ q jr ρ ds hNS R 0 s5 W0
        (by omega) (by omega) p5 (by rw [x16e]) x17e x22e x5e x10e memW0 entries
    set e : ℕ → ℤ := fun r => emul2 (q r) (ρ r) σ with he
    set sd : ℕ → ℕ → ℕ := fun r x => (ds r).getD x 0 with hsd
    set Ls : ℕ → ℕ := fun r => (ds r).length with hLs
    set W := accW e sd Ls W0 0 R with hWdef
    have keep6 : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 →
        reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 → s6.getReg reg = s5.getReg reg := regs6
    -- word bounds
    have hW : ∀ x, -2 ^ 62 ≤ W x ∧ W x ≤ 2 ^ 62 := by
      intro x
      have b := accW_bound e sd Ls (2 ^ 27) R
        (fun r hr => by rw [he]; dsimp only; rw [abs_emul2]; exact hq r hr)
        (fun r hr x => getD_lt _ (src r hr).2.2.2.1 x) R 0 W0 (B : ℤ) (by omega)
        (fun y => by
          rw [hW0]; dsimp only
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (getD_lt dT tgt.2.2.2.1 y).le) x
      rw [B_eq] at b
      have hR8 : (R : ℤ) ≤ 7 := by omega
      have : |W x| ≤ 2 ^ 62 := by
        rw [hWdef]
        calc |accW e sd Ls W0 0 R x| ≤ (4294967296 : ℤ) + R * (2 ^ 27 * 4294967296) := by
              push_cast at b; exact b
          _ ≤ 2 ^ 62 := by nlinarith
      exact ⟨by linarith [neg_abs_le (W x)], le_trans (le_abs_self _) this⟩
    obtain ⟨fin, st7, cy7, run7, c7, p7, memG, ms, ml, frame7, regs7⟩ :=
      run_tail T Nc hT (by omega) (by omega) W hW σ (nc W Nc).1 (tailDigits (nc W Nc).1 (nc W Nc).2 Nc)
        (nc W Nc).2 rfl rfl rfl s6 p6
        (by rw [keep6 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), x10e])
        (by rw [keep6 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), x14e])
        (by rw [keep6 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), x5e])
        (by intro x hx; rw [mem6 x hx])
    set G := tailDigits (nc W Nc).1 (nc W Nc).2 Nc with hG
    obtain ⟨ncv, ncd, ncc1, ncc2⟩ := nc_spec W hW Nc
    obtain ⟨tdv, tdd, tds, _⟩ := tailDigits_spec (nc W Nc).1 (nc W Nc).2 Nc ncd ncc1 ncc2
    rw [← hG] at tdv tdd
    obtain ⟨stored, value⟩ := stores_of_digits fin T (Nc + 1) hT (by omega) G tdd
      (σ ^^ decide ((nc W Nc).2 < 0)) (fun x hx => memG x (by omega)) ms ml
    have w0 : workSlot T = wordAddress (workSlot T) 0 := (wordAddress_zero _).symm
    have w8 : workSlot T + 8#64 = wordAddress (workSlot T) 8 := rfl
    have finFrame : ∀ index, index < 288 → index ≠ T → ∀ off < 4096,
        fin.getMem (wordAddress (workSlot index) off) = st.getMem (wordAddress (workSlot index) off) := by
      intro index h1 h2 off hoff
      have ne : ∀ p, p < 4096 → wordAddress (workSlot index) off ≠ wordAddress (workSlot T) p :=
        fun p hp => slots_ne index T off p h1 hT hoff hp h2
      rw [frame7 _ (fun x hx => ne _ (by omega)) (by rw [w0]; exact ne 0 (by decide))
          (by rw [w8]; exact ne 8 (by decide)),
        frame6 _ (fun x hx => ne _ (by omega)), frame5 _ (fun x hx => ne _ (by omega)), mem4]
    have keepAll : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
        reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x22 → fin.getReg reg = s4.getReg reg := by
      intro reg a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a22
      rw [regs7 reg a3 a4 a5 a6 a8 a11 a12 a13 a15, keep6 reg a4 a6 a7 a8 a9 a11 a13 a15 a16,
        regs5 reg a5 a6 a10 a12 a13 a14 a15 a16 a17 a22]
    refine ⟨fin, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7,
      ?_, p7, ⟨_, _, stored, ?_⟩, fun index h1 h2 off hoff => finFrame index h1 h2 off hoff, ?_, ?_⟩
    · unfold catchupCost; rw [if_neg hR0]; omega
    · rw [signed_eq, value, tds, ncv, final_sign σ (rawVal W Nc) _ (arrVal G (Nc + 1)) (by rw [tdv, ncv])
        (fun h => by rw [← value, h]; rfl)]
      exact catchup_value σ dT R Nc q ρ ds tgt.2.2.2.1 (hLT hR0) (fun r hr => (src r hr).2.2.2.1)
        (fun r hr => by have := hNS r hr; omega)
    · rw [keepAll .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), reg_pc, g3 .x24 (by decide) (by decide), x24b]
    · intro reg h h24
      obtain ⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a22⟩ := kept_ne h
      rw [keepAll reg a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a22, keep4 reg a16 a17 h24]

end HermiteSVP.RiscvCandidate.Lazy
