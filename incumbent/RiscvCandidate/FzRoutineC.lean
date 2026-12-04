import RiscvCandidate.FzRoutineB
import RiscvCandidate.MulFast6d
import RiscvCandidate.ExactDivQf
import RiscvCandidate.H64Code

/-!
Fused later-row routine, part C: the shifted window, the one-word quotient, and canonical
stores of a quotient given by its words.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- `(lo >> s) + ((hi << 1) << (63 - s))` is the low word of `(lo + 2^64·hi) >> s`. -/
theorem window2 (lo hi sh : Nat) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) (hsh : sh < 64) :
    (BitVec.ofNat 64 lo >>> ((BitVec.ofNat 64 sh).toNat % 64)) +
      ((BitVec.ofNat 64 hi <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 (63 - sh)).toNat % 64)) =
    BitVec.ofNat 64 ((lo + hi * 2 ^ 64) / 2 ^ sh % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have h1' : (1 : BitVec 6).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1']
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := sh) (by omega), Nat.mod_eq_of_lt (a := sh) (by omega),
    Nat.mod_eq_of_lt (a := 63 - sh) (by omega), Nat.mod_eq_of_lt (a := 63 - sh) (by omega),
    Nat.mod_eq_of_lt (a := lo) hlo, Nat.mod_eq_of_lt (a := hi) hhi]
  have split : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← pow_add]; congr 1; omega
  have shift : hi * 2 ^ 1 % 2 ^ 64 * 2 ^ (63 - sh) % 2 ^ 64 = hi * 2 ^ (64 - sh) % 2 ^ 64 := by
    rw [Nat.mod_mul_mod, mul_assoc, ← pow_add, show 1 + (63 - sh) = 64 - sh by omega]
  rw [shift, show lo + hi * 2 ^ 64 = lo + hi * 2 ^ (64 - sh) * 2 ^ sh by rw [split]; ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod_mod, Nat.mod_mod]

/-- Canonical stores of a value `P < 2^(32n)` with exactly `n` limbs. -/
theorem fz_stores (f : State) (D : BitVec 64) (safe : SlotSafe D) (P n : Nat) (neg : Bool)
    (hn : n ≤ 256) (hP : P < 2 ^ (32 * n)) (top : 0 < n → 2 ^ (32 * (n - 1)) ≤ P) (zero : n = 0 → neg = false)
    (msign : f.getMem D = signWordOf neg)
    (mlen : f.getMem (D + 8) = BitVec.ofNat 64 n)
    (mlimb : ∀ i < n, f.getMem (limbAddress D i) = BitVec.ofNat 64 (P / 2 ^ (32 * i) % 2 ^ 32)) :
    Stores f D neg (limbsOf P n) ∧ limbValue (limbsOf P n) = P := by
  refine ⟨⟨?_, ?_, ?_, limbsOf_valid P n, ?_, ?_, ?_⟩, limbsOf_value P n hP⟩
  · rw [msign]; unfold signWordOf; cases neg <;> rfl
  · rw [limbsOf_length]; exact mlen
  · rw [limbsOf_length]; exact hn
  · intro h; apply zero; have := congrArg List.length h; rw [limbsOf_length] at this; simpa using this
  · intro h
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with e | e
      · subst e; exact absurd rfl h
      · exact e
    exact limbsOf_last P n hn0 (top hn0) hP
  · intro i
    have hi : i.val < n := lt_of_lt_of_eq i.isLt (limbsOf_length P n)
    rw [limbsOf_get]; exact mlimb i.val hi

def ltBit (x : BitVec 64) : BitVec 64 := if (0#64).ult x = true then 1 else 0

set_option maxRecDepth 100000 in
theorem rzHEnd_fields (s : State) (lo hi t A B Dd sw Q : BitVec 64)
    (r11 : s.getReg .x11 = lo) (r3 : s.getReg .x3 = hi) (r13 : s.getReg .x13 = t) (r14 : s.getReg .x14 = A)
    (r15 : s.getReg .x15 = B) (r7 : s.getReg .x7 = sw) (r9 : s.getReg .x9 = Dd)
    (hQ : (lo >>> (t.toNat % 64) + hi <<< (1 : BitVec 6).toNat <<< (A.toNat % 64)) * B = Q) :
    (rzHEnd s).pc = s.getReg .x1 &&& ~~~(1#64) ∧
    (∀ a, (rzHEnd s).getMem a =
      if a = Dd + signExtend12 24 then Q >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 16 then Q <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 8 then ltBit (Q >>> (32 : BitVec 6).toNat) + ltBit Q
      else if a = Dd + signExtend12 0 then sw &&& ltBit Q
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (rzHEnd s).getReg reg = s.getReg reg) := by
  simp only [rzHEnd, rzHInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, reg_zero, r11, r3, r13, r14, r15, r7, r9, hQ]
  refine ⟨?_, fun a => ?_, ?_⟩
  · rw [ExactDiv.ext0, BitVec.add_zero]
  · rfl
  · intro reg h3 h7 h11 h12 h13 h14
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h7, h11, h12, h13, h14, ↓reduceIte]

theorem ltBit_toNat (x : BitVec 64) : (ltBit x).toNat = if x.toNat = 0 then 0 else 1 := by
  unfold ltBit BitVec.ult; split <;> split <;> simp_all <;> omega

theorem ltBit_val (x : BitVec 64) : ltBit x = BitVec.ofNat 64 (if x.toNat = 0 then 0 else 1) := by
  apply BitVec.eq_of_toNat_eq; rw [ltBit_toNat, BitVec.toNat_ofNat]; split <;> rfl

/-- Routine contract: the quotient is stored at `dst`, nothing outside `dst` changes, and the
return address is followed. -/
structure RoutineOut (s f : State) (dst : Nat) (value : Int) : Prop where
  pc : f.pc = s.getReg .x1 &&& ~~~(1#64)
  stored : StoresInt f (workSlot dst) value
  mem : ∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot dst) off) → f.getMem address = s.getMem address
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 →
    reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → f.getReg reg = s.getReg reg

theorem sv_div (S : Bool) (q D : Nat) (hD : 0 < D) : sv S (q * D) / (D : Int) = sv S q := by
  unfold sv; cases S
  · simp only [Bool.false_eq_true, if_false]; push_cast; rw [Int.mul_ediv_cancel _ (by omega)]
  · simp only [if_true]; push_cast; rw [neg_mul_eq_neg_mul, Int.mul_ediv_cancel _ (by omega)]

theorem natAbs_sv (S : Bool) (m : Nat) : (sv S m).natAbs = m := by
  unfold sv; cases S <;> simp

set_option maxRecDepth 100000 in
theorem short_out (s f0 : State) (dst D t : Nat) (hd : dst < 288) (inv : BitVec 64) (N : Int)
    (num : NumOut s f0 N (BitVec.ofNat 64 D) (BitVec.ofNat 64 t) (BitVec.ofNat 64 (63 - t)) inv)
    (hD : 0 < D) (hD64 : D < 2 ^ 64) (ht : t < 64) (hdvd : 2 ^ t ∣ D)
    (hinv : D / 2 ^ t * inv.toNat % 2 ^ 64 = 1) (hN : (D : Int) ∣ N)
    (r9 : f0.getReg .x9 = workSlot dst)
    (top0 : f0.getReg .x5 = 0#64) (hiLt : (f0.getReg .x3).toNat < D) :
    ∃ fin, Runs Program.image f0 fin 19 22 ∧ RoutineOut f0 fin dst (N / D) := by
  obtain ⟨S, x7S, valS⟩ := num.sign
  have runA := ExactDiv.run_bne_fall f0 3723 .x5 .x0 _ num.pc (by decide) rfl (by rw [top0, reg_zero])
  set f1 := f0.setPC (BitVec.ofNat 64 (4096 + 4 * (3723 + 1)))
  have less : BitVec.ult (f1.getReg .x3) (f1.getReg .x12) = true := by
    rw [reg_pc, reg_pc, num.den]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD64, decide_eq_true_eq]; exact hiLt
  have runB := ExactDiv.run_bltu_taken' f1 3724 .x3 .x12 192 rfl (by decide) rfl less
  set f2 := f1.setPC (f1.pc + signExtend13 192)
  have pc2 : f2.pc = BitVec.ofNat 64 (4096 + 4 * 3772) := by
    show f1.pc + signExtend13 192 = _
    rw [show f1.pc = BitVec.ofNat 64 (4096 + 4 * (3723 + 1)) from rfl]; decide
  set lo := (f0.getReg .x11).toNat
  set hi := (f0.getReg .x3).toNat
  have hlo : lo < 2 ^ 64 := (f0.getReg .x11).isLt
  have hhi : hi < 2 ^ 64 := (f0.getReg .x3).isLt
  have Mdef : numMag f0 = lo + hi * 2 ^ 64 := by
    unfold numMag; rw [top0]; simp; rfl
  -- the quotient
  set M := numMag f0
  have dvdM : D ∣ M := by
    have := Int.natAbs_dvd_natAbs.mpr hN; rw [← valS, natAbs_sv] at this; simpa using this
  obtain ⟨q, hq⟩ := dvdM
  have hqD : M = q * D := by rw [hq]; ring
  have qlt : q < 2 ^ 64 := by
    by_contra h; push_neg at h
    have : 2 ^ 64 * D ≤ q * D := Nat.mul_le_mul_right D h
    have : lo + hi * 2 ^ 64 < 2 ^ 64 * D := by nlinarith
    omega
  obtain ⟨o, ho⟩ := hdvd
  have hpos : 0 < 2 ^ t := by positivity
  have hodd : D / 2 ^ t = o := by rw [ho]; exact Nat.mul_div_cancel_left o hpos
  have Wv : (lo + hi * 2 ^ 64) / 2 ^ t % 2 ^ 64 = q * o % 2 ^ 64 := by
    rw [← Mdef, hqD, ho, show q * (2 ^ t * o) = q * o * 2 ^ t by ring, Nat.mul_div_cancel _ hpos]
  have qv : ((lo + hi * 2 ^ 64) / 2 ^ t % 2 ^ 64) * inv.toNat % 2 ^ 64 = q :=
    ExactDiv.qf_quotient _ _ q o (by rw [← hodd]; exact hinv) (by rw [Nat.mod_mod, Wv]) qlt
  set Q := BitVec.ofNat 64 q
  have hQ : ((BitVec.ofNat 64 lo) >>> ((BitVec.ofNat 64 t).toNat % 64) +
      (BitVec.ofNat 64 hi) <<< (1 : BitVec 6).toNat <<< ((BitVec.ofNat 64 (63 - t)).toNat % 64)) * inv = Q := by
    rw [window2 lo hi t hlo hhi ht]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod, qv, Nat.mod_eq_of_lt qlt]
  obtain ⟨pcH, memH, regsH⟩ := rzHEnd_fields f2 _ _ _ _ _ _ _ Q
    (by rw [reg_pc, reg_pc, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [reg_pc, reg_pc, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by rw [reg_pc, reg_pc, num.sh]) (by rw [reg_pc, reg_pc, num.sh'])
    (by rw [reg_pc, reg_pc, num.inv]) (by rw [reg_pc, reg_pc, x7S]) (by rw [reg_pc, reg_pc, r9]) hQ
  have runH := run_rzH f2 dst hd pc2 (by rw [reg_pc, reg_pc, r9])
  set fin := rzHEnd f2
  -- words
  have hiW : Q >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (q / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt qlt,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]; rfl
  have loW : Q <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (q % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt qlt, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    show q * 2 ^ 32 % 2 ^ 64 / 2 ^ 32 = q % 2 ^ 32 % 2 ^ 64
    rw [Nat.mod_eq_of_lt (a := q % 2 ^ 32) (by omega), show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num,
      Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by norm_num)]
  have qT : Q.toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt qlt]
  have hiT : (Q >>> (32 : BitVec 6).toNat).toNat = q / 2 ^ 32 := by
    rw [hiW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set n := (if q / 2 ^ 32 = 0 then 0 else 1) + (if q = 0 then 0 else 1)
  have lenW : ltBit (Q >>> (32 : BitVec 6).toNat) + ltBit Q = BitVec.ofNat 64 n := by
    rw [ltBit_val, ltBit_val, hiT, qT, BitVec.ofNat_add]
  have signW : signWordOf S &&& ltBit Q = signWordOf (S && decide (q ≠ 0)) := by
    rw [ltBit_val, qT]; unfold signWordOf; cases S <;> by_cases h : q = 0 <;> simp [h] <;> decide
  have a0 : workSlot dst + signExtend12 0 = wordAddress (workSlot dst) 0 := by
    unfold wordAddress; congr 1
  have a8 : workSlot dst + signExtend12 8 = wordAddress (workSlot dst) 8 := by
    unfold wordAddress; congr 1
  have a16 : workSlot dst + signExtend12 16 = wordAddress (workSlot dst) 16 := by
    unfold wordAddress; congr 1
  have a24 : workSlot dst + signExtend12 24 = wordAddress (workSlot dst) 24 := by
    unfold wordAddress; congr 1
  have ne : ∀ p r, p < 4096 → r < 4096 → p ≠ r → wordAddress (workSlot dst) p ≠ wordAddress (workSlot dst) r :=
    fun p r hp hr h => ExactDiv.wordAddress_ne dst p r hd (by omega) (by omega) h
  have memF : ∀ a, fin.getMem a =
      if a = wordAddress (workSlot dst) 24 then BitVec.ofNat 64 (q / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 16 then BitVec.ofNat 64 (q % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 8 then BitVec.ofNat 64 n
      else if a = wordAddress (workSlot dst) 0 then signWordOf (S && decide (q ≠ 0))
      else f0.getMem a := by
    intro a
    rw [memH, a24, a16, a8, a0, lenW, signW, hiW, loW, mem_pc, mem_pc]
  have nlim : n ≤ 2 := by simp only [n]; split <;> split <;> omega
  have hnv : q < 2 ^ (32 * n) ∧ (0 < n → 2 ^ (32 * (n - 1)) ≤ q) ∧ (n = 0 → q = 0) := by
    simp only [n]
    by_cases h0 : q = 0
    · subst h0; simp
    · by_cases h1 : q / 2 ^ 32 = 0
      · simp only [h0, h1, if_true, if_false]; refine ⟨by norm_num; omega, by norm_num; omega, by simp⟩
      · simp only [h0, h1, if_true, if_false]; refine ⟨by norm_num; omega, by norm_num; omega, by simp⟩
  obtain ⟨st, vl⟩ := fz_stores fin (workSlot dst) (workSlot_safe dst hd) q n (S && decide (q ≠ 0)) (by omega)
    hnv.1 hnv.2.1 (by intro h; have := hnv.2.2 h; simp [this])
    (by rw [← ExactDiv.wordAddress_zero (workSlot dst), memF, if_neg (ne 0 24 (by decide) (by decide) (by decide)), if_neg (ne 0 16 (by decide) (by decide) (by decide)),
          if_neg (ne 0 8 (by decide) (by decide) (by decide)), if_pos rfl])
    (by rw [show workSlot dst + 8 = wordAddress (workSlot dst) 8 from rfl, memF,
          if_neg (ne 8 24 (by decide) (by decide) (by decide)), if_neg (ne 8 16 (by decide) (by decide) (by decide)), if_pos rfl])
    (by
      intro i hi
      have hi2 : i < 2 := by omega
      rw [show limbAddress (workSlot dst) i = wordAddress (workSlot dst) (16 + 8 * i) from rfl, memF]
      interval_cases i
      · rw [if_neg (ne _ 24 (by decide) (by decide) (by decide)), if_pos rfl]; simp
      · rw [if_pos rfl]; congr 1; norm_num; omega)
  refine ⟨fin, ?_, ⟨?_, ⟨_, _, st, ?_⟩, ?_, ?_⟩⟩
  · have := (runA.thenDo runB).thenDo runH
    simpa [rzHCycles] using this
  · rw [pcH, reg_pc, reg_pc]
  · rw [signedLimbValue, vl, ← valS, hqD, sv_div S q D hD]
    unfold sv; cases S <;> by_cases h : q = 0 <;> simp [h]
  · intro a outside
    rw [memF, if_neg (outside 24 (by decide)), if_neg (outside 16 (by decide)), if_neg (outside 8 (by decide)),
      if_neg (outside 0 (by decide))]
  · intro reg h3 h4 h5 h6 h7 h11 h12 h13 h14 h15
    rw [regsH reg h3 h7 h11 h12 h13 h14, reg_pc, reg_pc]

end HermiteSVP.RiscvCandidate.Fz
