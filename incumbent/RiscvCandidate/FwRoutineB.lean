import RiscvCandidate.FwRoutineA

/-!
Wide fused later-row path, routine part B2 (words 5208..5253): sign fix of the Hensel quotient,
canonical store of six limbs and return.
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem jalr_pc (s : State) : (execInstrBr s (.JALR .x0 .x1 0)).pc = s.getReg .x1 &&& ~~~(1#64) := by
  have : signExtend12 (0#12) = 0#64 := by decide
  simp [execInstrBr, MachineState.setPC, MachineState.setReg, this]

/-- Signed integer with an optional sign flip. -/
def svi (b : Bool) (z : Int) : Int := if b then -z else z

theorem jalr_mem (s : State) (a : BitVec 64) : (execInstrBr s (.JALR .x0 .x1 0)).getMem a = s.getMem a := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getMem]

theorem jalr_reg (s : State) (r : Reg) : (execInstrBr s (.JALR .x0 .x1 0)).getReg r = s.getReg r := by
  cases r <;> simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem bv_of (x : BitVec 64) (n : Nat) (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt)]

theorem or_window_bv (a b : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    (a >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
      ((b <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 (63 - sh)).toNat % 64)) =
    BitVec.ofNat 64 ((a.toNat + b.toNat * 2 ^ 64) / 2 ^ sh % 2 ^ 64) := by
  have := or_window a.toNat b.toNat sh a.isLt b.isLt hsh
  rwa [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq] at this

theorem win0 (a b c d e sh : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64)
    (hsh : sh < 64) :
    (a + b * 2 ^ 64) / 2 ^ sh % 2 ^ 64 + (b + c * 2 ^ 64) / 2 ^ sh % 2 ^ 64 * 2 ^ 64 +
      (c + d * 2 ^ 64) / 2 ^ sh % 2 ^ 64 * 2 ^ 128 =
    (a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192 + e * 2 ^ 256) / 2 ^ sh % 2 ^ 192 := by
  set R := a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192 + e * 2 ^ 256
  have w0 : (a + b * 2 ^ 64) / 2 ^ sh % 2 ^ 64 = R / 2 ^ sh % 2 ^ 64 := by
    rw [window_hi a b (c + d * 2 ^ 64 + e * 2 ^ 128) sh ha hsh]; congr 2; simp only [R]; ring
  have d64 : R / 2 ^ 64 = b + c * 2 ^ 64 + (d + e * 2 ^ 64) * 2 ^ 128 := by simp only [R]; omega
  have d128 : R / 2 ^ 128 = c + d * 2 ^ 64 + e * 2 ^ 128 := by simp only [R]; omega
  have w1 : (b + c * 2 ^ 64) / 2 ^ sh % 2 ^ 64 = R / 2 ^ sh / 2 ^ 64 % 2 ^ 64 := by
    rw [window_hi b c (d + e * 2 ^ 64) sh hb hsh, ← d64, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have w2 : (c + d * 2 ^ 64) / 2 ^ sh % 2 ^ 64 = R / 2 ^ sh / 2 ^ 128 % 2 ^ 64 := by
    rw [window_hi c d e sh hc hsh, ← d128, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [w0, w1, w2]
  generalize R / 2 ^ sh = y
  omega

theorem win1 (a b c d e sh : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64)
    (he : e < 2 ^ 64) (hsh : sh < 64) :
    (b + c * 2 ^ 64) / 2 ^ sh % 2 ^ 64 + (c + d * 2 ^ 64) / 2 ^ sh % 2 ^ 64 * 2 ^ 64 +
      (d + e * 2 ^ 64) / 2 ^ sh % 2 ^ 64 * 2 ^ 128 =
    (a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192 + e * 2 ^ 256) / 2 ^ (64 + sh) % 2 ^ 192 := by
  rw [win0 b c d e 0 sh hb hc hd he hsh, pow_add, ← Nat.div_div_eq_div_mul]
  congr 2; omega

set_option maxRecDepth 200000 in
theorem rwB1 (s : State) (jw sh o : Nat) (q Z : Int) (hjw : jw ≤ 1) (hsh : sh < 64)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 5168)) (r15 : s.getReg .x15 = 2195456#64)
    (m136 : s.getMem 2195592#64 = BitVec.ofNat 64 (8 * jw)) (m144 : s.getMem 2195600#64 = BitVec.ofNat 64 sh)
    (m152 : s.getMem 2195608#64 = BitVec.ofNat 64 (63 - sh))
    (hinv : (s.getMem 2195624#64).toNat * (s.getMem 2195616#64).toNat % 2 ^ 64 = 1)
    (ho : w2v (s.getMem 2195624#64) (s.getMem 2195632#64) = o) (hodd : o % 2 = 1)
    (hR : ((w5v (s.getMem 2195720#64) (s.getMem 2195728#64) (s.getMem 2195736#64) (s.getMem 2195744#64)
      (s.getMem 2195752#64) : Nat) : Int) % 2 ^ 320 = Z % 2 ^ 320)
    (hZ : Z = ((2 ^ (64 * jw + sh) * o : Nat) : Int) * q) :
    ∃ f k c, Runs Program.image s f k c ∧ c = 64 ∧ f.pc = BitVec.ofNat 64 (4096 + 4 * 5208) ∧
      ((w3v (f.getReg .x3) (f.getReg .x4) (f.getReg .x5) : Nat) : Int) % 2 ^ 192 = q % 2 ^ 192 ∧
      (∀ a, f.getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → f.getReg reg = s.getReg reg) := by
  have runA := run_rwSH0 s pc (by rw [r15, ST_lit])
  obtain ⟨pcA, x12A, x13A, x14A, memA, regsA⟩ := rwSH0_fields s r15
  set s1 := rwSH0End s
  have J : s1.getReg .x12 = wordAddress (workSlot 280) (8 * jw) := by
    rw [x12A, m136]; unfold wordAddress; rw [ST_lit, BitVec.add_comm]
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 5172) := by rw [pcA, pc]; decide
  have runB := run_rwSH1 s1 jw hjw pc1 J
  obtain ⟨pcB, x3B, x4B, x5B, -, -, memB, regsB⟩ := rwSH1_fields s1 _ J
  set s2 := rwSH1End s1
  have m2 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [memB, memA]
  rw [x13A, x14A, m144, m152, or_window_bv _ _ sh hsh, stash_eq, stash_eq, memA, memA] at x3B x4B x5B
  set R := w5v (s.getMem 2195720#64) (s.getMem 2195728#64) (s.getMem 2195736#64) (s.getMem 2195744#64)
    (s.getMem 2195752#64)
  have hW : w3v (s2.getReg .x3) (s2.getReg .x4) (s2.getReg .x5) = R / 2 ^ (64 * jw + sh) % 2 ^ 192 := by
    unfold w3v; rw [x3B, x4B, x5B]
    simp only [BitVec.toNat_ofNat, Nat.mod_mod]
    have := (s.getMem 2195720#64).isLt; have := (s.getMem 2195728#64).isLt; have := (s.getMem 2195736#64).isLt
    have := (s.getMem 2195744#64).isLt; have := (s.getMem 2195752#64).isLt
    interval_cases jw
    · simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, R, w5v]
      exact win0 _ _ _ _ _ sh (by assumption) (by assumption) (by assumption) (by assumption) hsh
    · simp only [Nat.reduceMul, Nat.reduceAdd, R, w5v]
      exact win1 _ _ _ _ _ sh (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hsh
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 5188) := by rw [pcB, pc1]; decide
  have x15_2 : s2.getReg .x15 = 2195456#64 := by
    rw [regsB .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
      regsA .x15 (by decide) (by decide) (by decide), r15]
  have runH := run_rwH s2 pc2 (by rw [x15_2, ST_lit])
  obtain ⟨pcH, x3H, x4H, x5H, -, -, -, -, -, -, -, memH, regsH⟩ := rwH_fields s2 x15_2
  set s3 := rwHEnd s2
  have hQo : (w3v (s3.getReg .x3) (s3.getReg .x4) (s3.getReg .x5) * o) % 2 ^ 192 =
      w3v (s2.getReg .x3) (s2.getReg .x4) (s2.getReg .x5) % 2 ^ 192 := by
    rw [← ho, ← m2, ← m2]
    simp only [w3v, w2v, x3H, x4H, x5H]
    exact rwH_arith _ _ _ _ _ _ (by rw [m2, m2]; exact hinv)
  have hW' : ((w3v (s2.getReg .x3) (s2.getReg .x4) (s2.getReg .x5) : Nat) : Int) % 2 ^ 192 = (o * q) % 2 ^ 192 := by
    rw [hW, shift_mod R Z (64 * jw + sh) o q (by omega) hR hZ, Int.emod_emod_of_dvd _ (dvd_refl _)]
  refine ⟨s3, _, _, (runA.thenDo runB).thenDo runH, rfl, by rw [pcH, pc2]; decide,
    hensel_unique _ _ o q hodd hQo hW', fun a => by rw [memH, m2], ?_⟩
  intro reg h3 h4 h5 h6 h7 h10 h11 h12 h13 h14
  rw [regsH reg h3 h4 h5 h6 h7 h10 h11 h12 h13 h14, regsB reg h3 h4 h5 h6 h7, regsA reg h12 h13 h14]

set_option maxRecDepth 200000 in
theorem rwB2 (f : State) (dst : Nat) (hd : dst < 288) (q : Int) (hq : q.natAbs < 2 ^ 180) (s1 : Bool)
    (pc : f.pc = BitVec.ofNat 64 (4096 + 4 * 5208))
    (hQ : ((w3v (f.getReg .x3) (f.getReg .x4) (f.getReg .x5) : Nat) : Int) % 2 ^ 192 = q % 2 ^ 192)
    (r8 : f.getReg .x8 &&& signExtend12 1 = signWordOf s1)
    (r9 : f.getReg .x9 = workSlot dst) :
    ∃ fin k c, Runs Program.image f fin k c ∧ c = 46 ∧ fin.pc = f.getReg .x1 &&& ~~~(1#64) ∧
      StoresInt fin (workSlot dst) (svi s1 q) ∧
      (∀ a, (∀ off < 4096, a ≠ wordAddress (workSlot dst) off) → fin.getMem a = f.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x13 →
        reg ≠ .x14 → fin.getReg reg = f.getReg reg) := by
  -- sign fix
  have runF := run_rwF f pc
  obtain ⟨pcF, x3F, x4F, x5F, -, x7F, x8F, -, memF, regsF⟩ := rwF_fields f
  set g := rwFEnd f
  obtain ⟨Hpos, Hneg⟩ := negfix (f.getReg .x3) (f.getReg .x4) (f.getReg .x5)
  have hQlt : w3v (f.getReg .x3) (f.getReg .x4) (f.getReg .x5) < 2 ^ 192 := by
    unfold w3v; have := (f.getReg .x3).isLt; have := (f.getReg .x4).isLt; have := (f.getReg .x5).isLt; omega
  obtain ⟨Rpos, Rneg⟩ := recover _ q hQlt hQ hq
  set P := q.natAbs
  have mag : w3v (g.getReg .x3) (g.getReg .x4) (g.getReg .x5) = P ∧
      g.getReg .x7 = (if q < 0 then 1#64 else 0#64) := by
    by_cases hneg : q < 0
    · obtain ⟨big, hm⟩ := Rneg hneg
      have h2 : 2 ^ 63 ≤ (f.getReg .x5).toNat := by
        unfold w3v at big; have := (f.getReg .x3).isLt; have := (f.getReg .x4).isLt; omega
      obtain ⟨hc, hv⟩ := Hneg h2
      refine ⟨?_, by rw [x7F, hc, if_pos hneg]⟩
      unfold w3v at hm ⊢; rw [x3F, x4F, x5F, hv]; exact hm
    · obtain ⟨small, hm⟩ := Rpos (by omega)
      have h2 : (f.getReg .x5).toNat < 2 ^ 63 := by
        unfold w3v at small; have := (f.getReg .x3).isLt; have := (f.getReg .x4).isLt; omega
      obtain ⟨hc, e0, e1, e2⟩ := Hpos h2
      refine ⟨?_, by rw [x7F, hc, if_neg hneg]⟩
      rw [x3F, x4F, x5F, e2, e1, e0]; exact hm
  obtain ⟨hmag, x7v⟩ := mag
  have x8v : g.getReg .x8 = signWordOf s1 ^^^ (if q < 0 then 1#64 else 0#64) := by
    rw [x8F, r8, ← x7v, x7F]
  have pcG : g.pc = BitVec.ofNat 64 (4096 + 4 * 5220) := by rw [pcF, pc]; decide
  have x9G : g.getReg .x9 = workSlot dst := by
    rw [regsF .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9]
  -- store
  have runS := run_rwS g dst hd pcG x9G
  obtain ⟨pcS, -, -, -, -, -, -, -, -, memS, regsS⟩ := rwS_fields g (workSlot dst) x9G
  set h := rwSEnd g
  obtain ⟨⟨n, hn, nle, hP, htop⟩, h17, e12, e5, e1, l0, l1, l2⟩ := store6 (g.getReg .x3) (g.getReg .x4) (g.getReg .x5)
  have hPw : (g.getReg .x3).toNat + (g.getReg .x4).toNat * 2 ^ 64 + (g.getReg .x5).toNat * 2 ^ 128 = P := hmag
  rw [hPw] at hP htop h17 e12 e5 e1 l0 l1 l2
  set neg' := (s1 != decide (q < 0)) && decide (P ≠ 0)
  have signW : (g.getReg .x8 &&& (if BitVec.ult 0#64 ((((g.getReg .x5 ||| g.getReg .x4) |||
      g.getReg .x3 >>> (32 : BitVec 6).toNat) ||| g.getReg .x3)) then (1 : BitVec 64) else 0)) = signWordOf neg' := by
    have hb := bv_of _ _ h17
    rw [hb, x8v]; unfold signWordOf
    by_cases hz : P = 0
    · have : neg' = false := by simp [neg', hz]
      rw [this, if_pos hz]; cases s1 <;> by_cases hn' : q < 0 <;> simp [hn'] <;> decide
    · have : neg' = (s1 != decide (q < 0)) := by simp [neg', hz]
      rw [this, if_neg hz]; cases s1 <;> by_cases hn' : q < 0 <;> simp [hn'] <;> decide
  have a0 : workSlot dst = wordAddress (workSlot dst) 0 := (ExactDiv.wordAddress_zero _).symm
  have ne : ∀ p r, p < 4096 → r < 4096 → p ≠ r → wordAddress (workSlot dst) p ≠ wordAddress (workSlot dst) r :=
    fun p r hp hr h => ExactDiv.wordAddress_ne dst p r hd (by omega) (by omega) h
  have memH : ∀ a, h.getMem a =
      if a = wordAddress (workSlot dst) 48 then BitVec.ofNat 64 (P / 2 ^ 128 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 32 then BitVec.ofNat 64 (P / 2 ^ 64 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 16 then BitVec.ofNat 64 (P % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 8 then BitVec.ofNat 64 n
      else if a = wordAddress (workSlot dst) 0 then signWordOf neg'
      else if a = wordAddress (workSlot dst) 24 then BitVec.ofNat 64 (P / 2 ^ 32 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 40 then BitVec.ofNat 64 (P / 2 ^ 96 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 56 then BitVec.ofNat 64 (P / 2 ^ 160 % 2 ^ 32)
      else g.getMem a := by
    intro a
    rw [memS, ← a0, ← hn, ← signW, ← bv_of _ _ l2, ← bv_of _ _ l1, ← bv_of _ _ l0, ← bv_of _ _ e12,
      ← bv_of _ _ e5, ← bv_of _ _ e1]
    rfl
  have lv : ∀ k : Nat, k < 6 → P / 2 ^ (32 * k) % 2 ^ 32 =
      [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32,
        P / 2 ^ 160 % 2 ^ 32].getD k 0 := by
    intro k hk; interval_cases k <;> simp
  obtain ⟨st, vl⟩ := fz_stores h (workSlot dst) (workSlot_safe dst hd) P n neg' (by omega) hP htop
    (by intro h0; have : P = 0 := by rw [h0] at hP; simpa using hP
        simp [neg', this])
    (by
      rw [a0, memH]
      simp only [if_neg (ne 0 48 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 32 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 16 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 8 (by norm_num) (by norm_num) (by norm_num)), if_true])
    (by
      rw [show workSlot dst + 8 = wordAddress (workSlot dst) 8 from rfl, memH]
      simp only [if_neg (ne 8 48 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 8 32 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 8 16 (by norm_num) (by norm_num) (by norm_num)), if_true])
    (by
      intro i hi
      have hi6 : i < 6 := by omega
      rw [show limbAddress (workSlot dst) i = wordAddress (workSlot dst) (16 + 8 * i) from rfl, memH, lv i hi6]
      interval_cases i <;>
        simp only [Nat.reduceMul, Nat.reduceAdd, if_true, List.getD_cons_zero, List.getD_cons_succ,
          if_neg (ne 16 48 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 16 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 48 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 16 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 8 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 0 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 32 48 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 48 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 16 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 8 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 0 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 24 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 48 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 16 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 8 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 0 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 24 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 56 40 (by norm_num) (by norm_num) (by norm_num))])
  -- return
  have pcH : h.pc = BitVec.ofNat 64 (4096 + 4 * 5253) := by rw [pcS, pcG]; decide
  have runR : Runs Program.image h (execInstrBr h (.JALR .x0 .x1 0)) 1 1 :=
    Runs.ordinary (fetch_fast Program.image h 5253 (.base (.JALR .x0 .x1 0)) (by decide) pcH (by rfl)) (by rfl)
  refine ⟨execInstrBr h (.JALR .x0 .x1 0), _, _, (runF.thenDo runS).thenDo runR, rfl, ?_, ?_, ?_, ?_⟩
  · rw [jalr_pc, regsS .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), regsF .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · refine ⟨neg', limbsOf P n, ?_, ?_⟩
    · exact ExactDiv.stores_frame st (fun off _ => jalr_mem _ _)
    · rw [signedLimbValue, vl]
      unfold svi; cases s1 <;> by_cases hn' : q < 0 <;> by_cases hz : P = 0 <;> simp [neg', hn', hz] <;> omega
  · intro a outside
    rw [jalr_mem, memH, if_neg (outside 48 (by norm_num)), if_neg (outside 32 (by norm_num)),
      if_neg (outside 16 (by norm_num)), if_neg (outside 8 (by norm_num)), if_neg (outside 0 (by norm_num)),
      if_neg (outside 24 (by norm_num)), if_neg (outside 40 (by norm_num)), if_neg (outside 56 (by norm_num)), memF]
  · intro reg h3 h4 h5 h6 h7 h8 h13 h14
    rw [jalr_reg, regsS reg h3 h4 h5 h6 h7 h8 h13 h14, regsF reg h3 h4 h5 h6 h7 h8 h13]

end HermiteSVP.RiscvCandidate.Fw
