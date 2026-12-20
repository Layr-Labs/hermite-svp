import Submission.RiscvLLLCore
import Submission.RiscvSVPFastHelpers
import Submission.RiscvSVPRdiv10
import Submission.MathSVPEnum

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- 1. Address Macros, BitVec/ReadSN Helpers, and Compact SVP Memory Invariant
-- ============================================================================

theorem CoreRegs.of_regEqExcept2 {s0 k outBase inBase : Nat} {s1 s2 : State} {r1 r2 : Reg}
    (hc : CoreRegs s0 k outBase inBase s1)
    (h : ∀ r, r ≠ r1 → r ≠ r2 → s2.getReg r = s1.getReg r)
    (h1 : r1 ≠ .x3 ∧ r1 ≠ .x4 ∧ r1 ≠ .x8 ∧ r1 ≠ .x9 ∧ r1 ≠ .x18 ∧ r1 ≠ .x19)
    (h2 : r2 ≠ .x3 ∧ r2 ≠ .x4 ∧ r2 ≠ .x8 ∧ r2 ≠ .x9 ∧ r2 ≠ .x18 ∧ r2 ≠ .x19) :
    CoreRegs s0 k outBase inBase s2 :=
  ⟨(h .x3 h1.1.symm h2.1.symm).trans hc.1, (h .x4 h1.2.1.symm h2.2.1.symm).trans hc.2.1,
   (h .x8 h1.2.2.1.symm h2.2.2.1.symm).trans hc.2.2.1, (h .x9 h1.2.2.2.1.symm h2.2.2.2.1.symm).trans hc.2.2.2.1,
   (h .x18 h1.2.2.2.2.1.symm h2.2.2.2.2.1.symm).trans hc.2.2.2.2.1,
   (h .x19 h1.2.2.2.2.2.symm h2.2.2.2.2.2.symm).trans hc.2.2.2.2.2⟩

theorem exec_slot_plus_reg (regions : MemoryRegions) {s0 base v idx : Nat} {rd r : Reg} {imm : BitVec 12} {s : State}
    (hpc : s.pc = pcAt idx) (hidx : idx + 3 < 2 ^ 40)
    (hd0 : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd r imm)))
    (hd1 : (RiscvArtifact.image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL rd rd .x3)))
    (hd2 : (RiscvArtifact.image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (himm : signExtend12 imm = word base)
    (hrd0 : rd ≠ .x0) (hrd3 : rd ≠ .x3) (hrd8 : rd ≠ .x8)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (hs0 : s.getReg .x8 = word s0)
    (hr : s.getReg r = word v) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 3 4 ∧
      s'.pc = pcAt (idx + 3) ∧
      RegUpdate s s' rd (word (slotAddr s0 (base + v))) := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by omega) hd0
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_mul (regions := regions) hpc1 (by omega) hd1
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by omega) hd2
  have hval : s3.getReg rd = word (slotAddr s0 (base + v)) := by
    rw [hu3.get_eq hrd0, hu2.get_ne hrd8.symm, hu1.get_ne hrd8.symm, hs0,
        hu2.get_eq hrd0, hu1.get_ne hrd3.symm, hgp,
        hu1.get_eq hrd0, hr, himm]
    unfold slotAddr
    rw [word_add_nat, word_mul_nat, word_add_nat]
    congr 1; ring
  refine ⟨s3, (r1.thenDo r2 |>.thenDo r3).mono (by omega) (by omega),
    hpc3, ⟨?_, fun a => by rw [hu3.2, hu2.2, hu1.2]⟩⟩
  intro r'
  by_cases h : r' = rd
  · subst h; simp only [hrd0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hval]
  · simp only [h, ↓reduceIte, false_and]; rw [hu3.get_ne h, hu2.get_ne h, hu1.get_ne h]

theorem exec_word_addr (regions : MemoryRegions) {s0 slot v idx : Nat} {rd r : Reg} {imm : BitVec 12} {s : State}
    (hpc : s.pc = pcAt idx) (hidx : idx + 5 < 2 ^ 40) (hv_lt : v < 2 ^ 50)
    (hd0 : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd .x0 imm)))
    (hd1 : (RiscvArtifact.image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL rd rd .x3)))
    (hd2 : (RiscvArtifact.image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (hd3 : (RiscvArtifact.image.code[idx + 3]?).bind decodeInstruction = some (.base (.SLLI .x31 r (3#6))))
    (hd4 : (RiscvArtifact.image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD rd rd .x31)))
    (himm : signExtend12 imm = word slot)
    (hrd0 : rd ≠ .x0) (hrd3 : rd ≠ .x3) (hrd8 : rd ≠ .x8) (hrd31 : rd ≠ .x31) (hrdr : rd ≠ r)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (hs0 : s.getReg .x8 = word s0)
    (hr : s.getReg r = word v) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 5 6 ∧
      s'.pc = pcAt (idx + 5) ∧
      s'.getReg rd = word (slotAddr s0 slot + 8 * v) ∧
      (∀ reg, reg ≠ rd → reg ≠ .x31 → s'.getReg reg = s.getReg reg) ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_slot_addr regions slot hpc (by omega) hd0 hd1 hd2 himm hgp hs0 hrd0 hrd3 hrd8
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_slli (regions := regions) hpc3 (by omega) hd3
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_add (regions := regions) hpc4 (by omega) hd4
  have hshl : (word v <<< (3#6).toNat) = word (8 * v) := by
    unfold word; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : v * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * v < 2 ^ 64)]
    omega
  have hval : s5.getReg rd = word (slotAddr s0 slot + 8 * v) := by
    rw [hu5.get_eq hrd0, hu4.get_ne hrd31, hu3.get_eq hrd0,
        hu4.get_eq (by decide), hu3.get_ne hrdr.symm, hr, hshl, word_add_nat]
  refine ⟨s5, (r3.thenDo r4 |>.thenDo r5).mono (by omega) (by omega), hpc5, hval, ?_,
    fun a => by rw [hu5.2, hu4.2, hu3.2]⟩
  intro reg h1 h2
  rw [hu5.get_ne h1, hu4.get_ne h2, hu3.get_ne h1]

theorem bv64_ofInt_toInt_small {z : Int} (hlo : -(2 : Int) ^ 63 ≤ z) (hhi : z < (2 : Int) ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_ofInt_slt_iff {a b : Int}
    (ha1 : -(2 : Int) ^ 63 ≤ a) (ha2 : a < (2 : Int) ^ 63)
    (hb1 : -(2 : Int) ^ 63 ≤ b) (hb2 : b < (2 : Int) ^ 63) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  unfold BitVec.slt
  rw [bv64_ofInt_toInt_small ha1 ha2, bv64_ofInt_toInt_small hb1 hb2]

theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  have h := BitVec.ofInt_add (n := 64) (a - b) b
  simp only [sub_add_cancel] at h
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have h1 := (BitVec.ofInt 64 (a - b)).isLt
  have h2 := (BitVec.ofInt 64 b).isLt
  omega

theorem bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul a b).symm

theorem bv64_ofInt_add_one (z : Int) :
    BitVec.ofInt 64 z + signExtend12 (1#12) = BitVec.ofInt 64 (z + 1) := by
  rw [show signExtend12 (1#12) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]

theorem bv64_ofInt_nat (n : Nat) : word n = BitVec.ofInt 64 (n : Int) := by
  unfold word; rfl

theorem bv64_ofInt_sub_nat (z : Int) (n : Nat) :
    BitVec.ofInt 64 z - word n = BitVec.ofInt 64 (z - (n : Int)) := by
  rw [bv64_ofInt_nat]; exact bv64_ofInt_sub z (n : Int)

theorem bv64_ofInt_add_nat (z : Int) (n : Nat) :
    BitVec.ofInt 64 z + word n = BitVec.ofInt 64 (z + (n : Int)) := by
  rw [bv64_ofInt_nat, ← BitVec.ofInt_add]

theorem bv64_ofInt_shl1 (z : Int) :
    BitVec.ofInt 64 z <<< (1#6).toNat = BitVec.ofInt 64 (2 * z) := by
  have h : BitVec.ofInt 64 z <<< (1#6).toNat = BitVec.ofInt 64 z * BitVec.ofInt 64 2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, show (BitVec.ofInt 64 2).toNat = 2 from rfl,
               show (1#6 : BitVec 6).toNat = 1 from rfl, Nat.shiftLeft_eq]
  rw [h, bv64_ofInt_mul, mul_comm]

theorem bv64_ofInt_nonneg_eq_word {z : Int} (hz : 0 ≤ z) :
    BitVec.ofInt 64 z = word z.toNat := by
  rw [bv64_ofInt_nat, Int.toNat_of_nonneg hz]

theorem int_ediv_of_natDiv_nonneg {num den : Int} (hn : 0 ≤ num) (hd : 0 < den) :
    ((num.toNat / den.toNat : Nat) : Int) = num / den := by
  set a : Nat := num.toNat
  set b : Nat := den.toNat
  have ha : (a : Int) = num := Int.toNat_of_nonneg hn
  have hb : (b : Int) = den := Int.toNat_of_nonneg (le_of_lt hd)
  have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hmod : a % b < b := Nat.mod_lt a (by omega)
  have hdivZ : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by exact_mod_cast hdiv
  rw [ha, hb] at hdivZ
  have h1 : num / den = ((a / b : Nat) : Int) + ((a % b : Nat) : Int) / den := by
    rw [hdivZ, Int.mul_add_ediv_left _ _ (ne_of_gt hd)]
  rw [h1, Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]

theorem int_ediv_of_natDiv_neg {num den : Int} (hn : num < 0) (hd : 0 < den) :
    -(((den - 1 - num).toNat / den.toNat : Nat) : Int) = num / den := by
  set a : Nat := (den - 1 - num).toNat
  set b : Nat := den.toNat
  have ha : (a : Int) = den - 1 - num := Int.toNat_of_nonneg (by omega)
  have hb : (b : Int) = den := Int.toNat_of_nonneg (le_of_lt hd)
  have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hmod : a % b < b := Nat.mod_lt a (by omega)
  have hdivZ : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by exact_mod_cast hdiv
  rw [ha, hb] at hdivZ
  have hnum_eq : num = den * (-((a / b : Nat) : Int)) + (den - 1 - ((a % b : Nat) : Int)) := by linarith
  have hrem_lo : 0 ≤ den - 1 - ((a % b : Nat) : Int) := by omega
  have hrem_hi : den - 1 - ((a % b : Nat) : Int) < den := by omega
  have h1 : num / den = -((a / b : Nat) : Int) + (den - 1 - ((a % b : Nat) : Int)) / den := by
    rw [hnum_eq, Int.mul_add_ediv_left _ _ (ne_of_gt hd)]
  rw [h1, Int.ediv_eq_zero_of_lt hrem_lo hrem_hi, add_zero]

theorem bv64_u128_sq_add {lo hi : Word} {cur acc : Nat}
    (hacc : acc < 2 ^ 41) (hcur : cur + acc * acc < 2 ^ 128)
    (hrep : lo.toNat + 2 ^ 64 * hi.toNat = cur) :
    let w := word acc
    let pLo := w * w
    let pHi := rv64_mulhu w w
    let lo' := lo + pLo
    let c := if BitVec.ult lo' pLo then (1#64 : Word) else 0#64
    let hi' := hi + pHi + c
    lo'.toNat + 2 ^ 64 * hi'.toNat = cur + acc * acc := by
  dsimp only
  have hacc64 : acc < 2 ^ 64 := by omega
  have hw_nat : (word acc).toNat = acc := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hacc64)
  have hmul := bv64_mul_wide (word acc) (word acc)
  rw [hw_nat] at hmul
  set pLo := word acc * word acc
  set pHi := rv64_mulhu (word acc) (word acc)
  by_cases hov : lo.toNat + pLo.toNat < 2 ^ 64
  · have hhi_lt : hi.toNat + pHi.toNat < 2 ^ 64 := by omega
    have hlo' : (lo + pLo).toNat = lo.toNat + pLo.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hov]
    have hult : BitVec.ult (lo + pLo) pLo = false := by
      rw [BitVec.ult_eq_decide, hlo']; simp
    rw [hult, if_neg (by decide), BitVec.add_zero]
    have hhi' : (hi + pHi).toNat = hi.toNat + pHi.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hhi_lt]
    rw [hlo', hhi']; omega
  · have hge : 2 ^ 64 ≤ lo.toNat + pLo.toNat := by omega
    have hhi_sum : hi.toNat + pHi.toNat + 1 < 2 ^ 64 := by omega
    have hlt2 : lo.toNat + pLo.toNat < 2 * 2 ^ 64 := by
      have := lo.isLt; have := pLo.isLt; omega
    have hlo' : (lo + pLo).toNat = lo.toNat + pLo.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hult : BitVec.ult (lo + pLo) pLo = true := by
      rw [BitVec.ult_eq_decide, hlo']
      have := lo.isLt; simp; omega
    rw [hult, if_pos rfl]
    have hhi1 : (hi + pHi).toNat = hi.toNat + pHi.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hhi' : (hi + pHi + 1#64).toNat = hi.toNat + pHi.toNat + 1 := by
      rw [BitVec.toNat_add, hhi1, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [hlo', hhi']; omega

theorem readS20_low_limb_uncond (mem : Word → Word) (addr : Nat) :
    mem (word addr) = BitVec.ofInt 64 (readS20 mem addr) := by
  have hdec : readS20 mem addr =
      ((mem (word addr)).toNat : Int) + (2 : Int) ^ 64 * decodeSigned 19 (fun i => mem (word (addr + 8 * (i + 1)))) := by
    unfold readS20 LIMBS
    change ((mem (word (addr + 8 * 0))).toNat : Int) + _ = _
    simp only [Nat.mul_zero, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, hdec]
  have hlt := (mem (word addr)).isLt
  have hmod : (((mem (word addr)).toNat : Int) + (2 : Int) ^ 64 * decodeSigned 19 (fun i => mem (word (addr + 8 * (i + 1))))) %
      ((2 ^ 64 : Nat) : Int) = ((mem (word addr)).toNat : Int) := by
    rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 by norm_num, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod, Int.toNat_natCast]

theorem readSN_of_mulN_acc {n : Nat} (hn : 1 ≤ n) {m1 m2 : Word → Word} {dst a : Nat} {c old x : Int}
    (hmod : ((readUN n m2 dst : Int) - ((readUN n m1 dst : Int) + c * (readUN n m1 a : Int))) % ((2 : Int) ^ (64 * n)) = 0)
    (hold : readSN n m1 dst = old) (hx : readSN n m1 a = x)
    (hlo : -((2 : Int) ^ (64 * n - 1)) ≤ old + c * x) (hhi : old + c * x < (2 : Int) ^ (64 * n - 1)) :
    readSN n m2 dst = old + c * x := by
  apply readSN_of_modEq hn hlo hhi
  have h1 : ((readUN n m1 dst : Int) - old) % ((2 : Int) ^ (64 * n)) = 0 := hold ▸ readSN_modEq hn m1 dst
  have h2 : ((readUN n m1 a : Int) - x) % ((2 : Int) ^ (64 * n)) = 0 := hx ▸ readSN_modEq hn m1 a
  have hrew : (readUN n m2 dst : Int) - (old + c * x) =
      ((readUN n m2 dst : Int) - ((readUN n m1 dst : Int) + c * (readUN n m1 a : Int))) +
      (((readUN n m1 dst : Int) - old) + c * ((readUN n m1 a : Int) - x)) := by ring
  rw [hrew, Int.add_emod, hmod, Int.add_emod ((readUN n m1 dst : Int) - old), h1, Int.mul_emod, h2]; simp

theorem readSN_of_negN {n : Nat} (hn : 1 ≤ n) {m1 m2 : Word → Word} {dst src : Nat} {x : Int}
    (hmod : ((readUN n m2 dst : Int) + (readUN n m1 src : Int)) % ((2 : Int) ^ (64 * n)) = 0)
    (hx : readSN n m1 src = x)
    (hlo : -((2 : Int) ^ (64 * n - 1)) ≤ -x) (hhi : -x < (2 : Int) ^ (64 * n - 1)) :
    readSN n m2 dst = -x := by
  apply readSN_of_modEq hn hlo hhi
  have h1 : ((readUN n m1 src : Int) - x) % ((2 : Int) ^ (64 * n)) = 0 := hx ▸ readSN_modEq hn m1 src
  have hrew : (readUN n m2 dst : Int) - (-x) =
      ((readUN n m2 dst : Int) + (readUN n m1 src : Int)) - ((readUN n m1 src : Int) - x) := by ring
  rw [hrew, Int.sub_emod, hmod, h1]; simp

theorem coord_fit64_of_le_B0 {k : Nat} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {v : Fin k → Int} (hle : normSqZ v ≤ normSqZ (st.B ⟨0, hk1⟩)) :
    ∀ t : Fin k, -(2 : Int) ^ 63 ≤ v t ∧ v t < (2 : Int) ^ 63 := by
  obtain ⟨_, _, gs, _, _, _, _⟩ := hinv.exists_gs
  let f0 : Fin k := ⟨0, hk1⟩
  have hB0_norm : normSqZ (st.B f0) = st.d 1 := by
    have hQ : (normSqZ (st.B f0) : ℚ) = (st.d 1 : ℚ) := by
      rw [gs.normSq_eq f0, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul, Finset.sum_eq_single f0]
      · rw [gs.diag_one, one_pow, one_mul]
      · intro r _ hne
        have hgt : f0 < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [gs.upper_zero f0 r hgt]; simp
      · intro h; exact absurd (Finset.mem_univ f0) h
    exact_mod_cast hQ
  intro t
  have h1 : v t * v t ≤ (2 : Int) ^ 42 := by
    have := ((coord_sq_le_normSqZ v t).trans hle).trans (hB0_norm.symm ▸ gs.d_bound 1 hk1)
    simpa [M0_INT] using this
  have h2 : |v t| ≤ (2 : Int) ^ 21 := by
    have hsq : (v t) ^ 2 ≤ ((2 : Int) ^ 21) ^ 2 := by rw [sq]; linarith
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have h3 : (2 : Int) ^ 21 < (2 : Int) ^ 63 := by norm_num
  have := abs_le.mp h2; omega

theorem bestN_lt_2p64 {k : Nat} (hk1 : 1 ≤ k) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {bestN : Int} (hpos : 0 < bestN) (hle : bestN ≤ normSqZ (st.B ⟨0, hk1⟩)) :
    bestN.toNat < 2 ^ 64 := by
  obtain ⟨_, _, gs, _, _, _, _⟩ := hinv.exists_gs
  let f0 : Fin k := ⟨0, hk1⟩
  have hB0_norm : normSqZ (st.B f0) = st.d 1 := by
    have hQ : (normSqZ (st.B f0) : ℚ) = (st.d 1 : ℚ) := by
      rw [gs.normSq_eq f0, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul, Finset.sum_eq_single f0]
      · rw [gs.diag_one, one_pow, one_mul]
      · intro r _ hne
        have hgt : f0 < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [gs.upper_zero f0 r hgt]; simp
      · intro h; exact absurd (Finset.mem_univ f0) h
    exact_mod_cast hQ
  have h1 : bestN ≤ (2 : Int) ^ 42 := by
    have := hle.trans (hB0_norm.symm ▸ gs.d_bound 1 hk1)
    simpa [M0_INT] using this
  omega

/-- Work slots for reg64 SVP: `{301, 302, 305}` (preserving `B`, `lam`, `d`, `304`, `309`, `310`, `311`). -/
def isSVPWorkSlot (sl : Nat) : Prop :=
  sl = 301 ∨ sl = 302 ∨ sl = 305

/-- Pure memory invariant for reg64 SVP (`bestN` is held directly in register `x23`!). -/
structure SVPMemInv {k : Nat} (s0 : Nat) (basis0 : Basis k) (st : LLLState k)
    (s : State) (bestV : Fin k → Int) (bestN : Int) (c hi : Nat → Int) : Prop where
  lll : StateMatchesLLL s0 k s st
  R_ok : ∀ i < 12, s.getMem (word (slotAddr s0 311 + 8 * i)) = word (R_val i)
  bestV_ok : ∀ t : Fin k, s.getMem (word (slotAddr s0 304 + 8 * t.val)) = BitVec.ofInt 64 (bestV t)
  c_ok : ∀ i < k, s.getMem (word (slotAddr s0 309 + 8 * i)) = BitVec.ofInt 64 (c i)
  hi_ok : ∀ i < k, s.getMem (word (slotAddr s0 310 + 8 * i)) = BitVec.ofInt 64 (hi i)
  best_ne0 : bestV ≠ 0
  best_lat : InLattice basis0 bestV
  best_norm : bestN = normSqZ bestV
  best_pos : 0 < bestN
  best_le_B0 : ∀ hk1 : 1 ≤ k, bestN ≤ normSqZ (st.B ⟨0, hk1⟩)

theorem SVPMemInv.of_memEq {k s0 : Nat} {basis0 : Basis k} {st : LLLState k}
    {s1 s2 : State} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int}
    (h : SVPMemInv s0 basis0 st s1 bestV bestN c hi) (heq : ∀ a, s2.getMem a = s1.getMem a) :
    SVPMemInv s0 basis0 st s2 bestV bestN c hi :=
  { lll := h.lll.of_memEq heq
    R_ok := fun i hi' => (heq _).trans (h.R_ok i hi')
    bestV_ok := fun t => (heq _).trans (h.bestV_ok t)
    c_ok := fun i hi' => (heq _).trans (h.c_ok i hi')
    hi_ok := fun i hi' => (heq _).trans (h.hi_ok i hi')
    best_ne0 := h.best_ne0
    best_lat := h.best_lat
    best_norm := h.best_norm
    best_pos := h.best_pos
    best_le_B0 := h.best_le_B0 }

theorem SVPMemInv.preserve_work_slots {regions : MemoryRegions} {k s0 : Nat} {basis0 : Basis k} {st : LLLState k}
    {s1 s2 : State} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int} {slots : List Nat}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (h : SVPMemInv s0 basis0 st s1 bestV bestN c hi)
    (hwork : ∀ sl ∈ slots, isSVPWorkSlot sl)
    (hmem : MemOnlySlots s0 slots s1 s2) :
    SVPMemInv s0 basis0 st s2 bestV bestN c hi := by
  have hslot_lt : ∀ sl ∈ slots, sl < NUM_SLOTS := fun sl hsl => by
    have := hwork sl hsl; unfold isSVPWorkSlot at this; unfold NUM_SLOTS; omega
  have hword_ne : ∀ (sl0 j0 : Nat), sl0 < NUM_SLOTS → j0 < LIMBS →
      (∀ sl ∈ slots, sl ≠ sl0) → s2.getMem (word (slotAddr s0 sl0 + 8 * j0)) = s1.getMem (word (slotAddr s0 sl0 + 8 * j0)) := by
    intro sl0 j0 hsl0 hj0 hne
    apply hmem
    intro sl hsl j hj
    exact slot_addr_ne hv.inMem hsl0 (hslot_lt sl hsl) hj0 hj (Or.inl (hne sl hsl).symm)
  exact
    { lll := h.lll.preserve_temps hv.inMem hk12
        (fun sl hsl => ⟨by have := hwork sl hsl; unfold isSVPWorkSlot at this; omega, hslot_lt sl hsl⟩) hmem
      R_ok := fun i hi' => (hword_ne 311 i (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega)
        (fun sl hsl => by have := hwork sl hsl; unfold isSVPWorkSlot at this; omega)).trans (h.R_ok i hi')
      bestV_ok := fun t => (hword_ne 304 t.val (by unfold NUM_SLOTS; omega) (by have := t.isLt; unfold LIMBS; omega)
        (fun sl hsl => by have := hwork sl hsl; unfold isSVPWorkSlot at this; omega)).trans (h.bestV_ok t)
      c_ok := fun i hi' => (hword_ne 309 i (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega)
        (fun sl hsl => by have := hwork sl hsl; unfold isSVPWorkSlot at this; omega)).trans (h.c_ok i hi')
      hi_ok := fun i hi' => (hword_ne 310 i (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega)
        (fun sl hsl => by have := hwork sl hsl; unfold isSVPWorkSlot at this; omega)).trans (h.hi_ok i hi')
      best_ne0 := h.best_ne0
      best_lat := h.best_lat
      best_norm := h.best_norm
      best_pos := h.best_pos
      best_le_B0 := h.best_le_B0 }

theorem SVPMemInv.preserve_work_slot {regions : MemoryRegions} {k s0 sl : Nat} {basis0 : Basis k} {st : LLLState k}
    {s1 s2 : State} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (h : SVPMemInv s0 basis0 st s1 bestV bestN c hi)
    (hwork : isSVPWorkSlot sl)
    (hmem : MemOnlySlot s0 sl s1 s2) :
    SVPMemInv s0 basis0 st s2 bestV bestN c hi :=
  h.preserve_work_slots hv hk12 (slots := [sl]) (by simp [hwork]) (MemOnlySlots.of_slot (by simp) hmem)

theorem SVPMemInv.update_c_word {regions : MemoryRegions} {k s0 lvl : Nat} {basis0 : Basis k} {st : LLLState k}
    {s1 s2 : State} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int} {v : Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12) (hlvl : lvl < k)
    (h : SVPMemInv s0 basis0 st s1 bestV bestN c hi)
    (hsd : ∀ a, s2.getMem a = if a = word (slotAddr s0 309 + 8 * lvl) then BitVec.ofInt 64 v else s1.getMem a) :
    SVPMemInv s0 basis0 st s2 bestV bestN (fun i => if i = lvl then v else c i) hi := by
  have hslot : MemOnlySlot s0 309 s1 s2 := fun a ha => by
    rw [hsd a, if_neg (ha lvl (by unfold LIMBS; omega))]
  have hother : ∀ sl0 < NUM_SLOTS, sl0 ≠ 309 → ∀ j0 < LIMBS,
      s2.getMem (word (slotAddr s0 sl0 + 8 * j0)) = s1.getMem (word (slotAddr s0 sl0 + 8 * j0)) :=
    fun sl0 hsl0 hne j0 hj0 => hslot _ (fun j hj => slot_addr_ne hv.inMem hsl0 (by unfold NUM_SLOTS; omega) hj0 hj (Or.inl hne))
  exact
    { lll := h.lll.preserve_temp_slot hv.inMem hk12 (by omega) (by unfold NUM_SLOTS; omega) hslot
      R_ok := fun i hi' => (hother 311 (by unfold NUM_SLOTS; omega) (by omega) i (by unfold LIMBS; omega)).trans (h.R_ok i hi')
      bestV_ok := fun t => (hother 304 (by unfold NUM_SLOTS; omega) (by omega) t.val (by have := t.isLt; unfold LIMBS; omega)).trans (h.bestV_ok t)
      c_ok := fun i hi' => by
        rw [hsd]
        by_cases heq : i = lvl
        · subst heq; simp
        · rw [if_neg (slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
            (by unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr heq)), if_neg heq]
          exact h.c_ok i hi'
      hi_ok := fun i hi' => (hother 310 (by unfold NUM_SLOTS; omega) (by omega) i (by unfold LIMBS; omega)).trans (h.hi_ok i hi')
      best_ne0 := h.best_ne0
      best_lat := h.best_lat
      best_norm := h.best_norm
      best_pos := h.best_pos
      best_le_B0 := h.best_le_B0 }

theorem SVPMemInv.update_hi_word {regions : MemoryRegions} {k s0 lvl : Nat} {basis0 : Basis k} {st : LLLState k}
    {s1 s2 : State} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int} {v : Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12) (hlvl : lvl < k)
    (h : SVPMemInv s0 basis0 st s1 bestV bestN c hi)
    (hsd : ∀ a, s2.getMem a = if a = word (slotAddr s0 310 + 8 * lvl) then BitVec.ofInt 64 v else s1.getMem a) :
    SVPMemInv s0 basis0 st s2 bestV bestN c (fun i => if i = lvl then v else hi i) := by
  have hslot : MemOnlySlot s0 310 s1 s2 := fun a ha => by
    rw [hsd a, if_neg (ha lvl (by unfold LIMBS; omega))]
  have hother : ∀ sl0 < NUM_SLOTS, sl0 ≠ 310 → ∀ j0 < LIMBS,
      s2.getMem (word (slotAddr s0 sl0 + 8 * j0)) = s1.getMem (word (slotAddr s0 sl0 + 8 * j0)) :=
    fun sl0 hsl0 hne j0 hj0 => hslot _ (fun j hj => slot_addr_ne hv.inMem hsl0 (by unfold NUM_SLOTS; omega) hj0 hj (Or.inl hne))
  exact
    { lll := h.lll.preserve_temp_slot hv.inMem hk12 (by omega) (by unfold NUM_SLOTS; omega) hslot
      R_ok := fun i hi' => (hother 311 (by unfold NUM_SLOTS; omega) (by omega) i (by unfold LIMBS; omega)).trans (h.R_ok i hi')
      bestV_ok := fun t => (hother 304 (by unfold NUM_SLOTS; omega) (by omega) t.val (by have := t.isLt; unfold LIMBS; omega)).trans (h.bestV_ok t)
      c_ok := fun i hi' => (hother 309 (by unfold NUM_SLOTS; omega) (by omega) i (by unfold LIMBS; omega)).trans (h.c_ok i hi')
      hi_ok := fun i hi' => by
        rw [hsd]
        by_cases heq : i = lvl
        · subst heq; simp
        · rw [if_neg (slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
            (by unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr heq)), if_neg heq]
          exact h.hi_ok i hi'
      best_ne0 := h.best_ne0
      best_lat := h.best_lat
      best_norm := h.best_norm
      best_pos := h.best_pos
      best_le_B0 := h.best_le_B0 }

-- ============================================================================
-- 2. 64-bit Register Leaf Evaluation `svp_leaf_spec` (`988..1036` -> `1037`)
-- ============================================================================

private theorem svp_leaf_inner_spec {regions : MemoryRegions} {s0 k t : Nat}
    {st : LLLState k} {c : Nat → Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12) (ht : t < k) :
    ∀ (rem i : Nat) {sC : State} (acc : Int),
      1 ≤ rem → i + rem = k →
      sC.pc = pcAt 1004 →
      sC.getReg .x5 = word (slotAddr s0 (12 * i + t)) →
      sC.getReg .x7 = word (slotAddr s0 309 + 8 * i) →
      sC.getReg .x28 = BitVec.ofInt 64 acc →
      sC.getReg .x30 = word (slotAddr s0 309 + 8 * k) →
      StateMatchesLLL s0 k sC st →
      (∀ idx < k, sC.getMem (word (slotAddr s0 309 + 8 * idx)) = BitVec.ofInt 64 (c idx)) →
      ∃ sL, BoundedRuns regions RiscvArtifact.image sC sL (7 * rem) (8 * rem) ∧
        sL.pc = pcAt 1011 ∧
        sL.getReg .x28 = BitVec.ofInt 64 (acc + ∑ r : Fin k, if i ≤ r.val then c r.val * st.B r ⟨t, ht⟩ else 0) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x31 → sL.getReg r = sC.getReg r) ∧
        (∀ a, sL.getMem a = sC.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem ih =>
    intro i sC acc _ hir hpcC hx5C hx7C hx28C hx30C hlllC hcC
    have hik : i < k := by omega
    let ifin : Fin k := ⟨i, hik⟩
    let tfin : Fin k := ⟨t, ht⟩
    -- 1004: ld x6, 0(x5)
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_ld (regions := regions) (addr := slotAddr s0 (12 * i + t)) hpcC (by decide) dec_1004
      (by rw [hx5C, add_sext_zero])
      (by have := hv.limb_inMem (slot := 12 * i + t) (by unfold NUM_SLOTS; omega) (j := 0) (by decide); simpa using this)
      (by have := hv.limb_aligned (12 * i + t) 0; simpa using this)
      (by have := (hv.perm (12 * i + t) (by unfold NUM_SLOTS; omega) 0 (by decide)).1; simpa using this)
    -- 1005: ld x31, 0(x7)
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld (regions := regions) (addr := slotAddr s0 309 + 8 * i) hpc1 (by decide) dec_1005
      (by rw [hu1.get_ne (by decide), hx7C, add_sext_zero])
      (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 309 i) (hv.perm 309 (by unfold NUM_SLOTS; omega) i (by unfold LIMBS; omega)).1
    -- 1006: mul x6, x6, x31
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mul (regions := regions) hpc2 (by decide) dec_1006
    -- 1007: add x28, x28, x6
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_add (regions := regions) hpc3 (by decide) dec_1007
    -- 1008: addi x5, x5, 1920
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_1008
    -- 1009: addi x7, x7, 8
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_addi (regions := regions) hpc5 (by decide) dec_1009
    -- 1010: bne x7, x30, 1004
    obtain ⟨s7, r7, hpc7, hrg7, hme7⟩ := exec_bne (regions := regions) (tgtIdx := 1004) hpc6 (by decide) dec_1010 (by decide)
    have hmem7_C : ∀ a, s7.getMem a = sC.getMem a := fun a => by rw [hme7, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hreg7_C : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x31 → s7.getReg r = sC.getReg r := by
      intro r h5 h6 h7 h28 h31
      rw [hrg7 r, hu6.get_ne h7, hu5.get_ne h5, hu4.get_ne h28, hu3.get_ne h6, hu2.get_ne h31, hu1.get_ne h6]
    have hx6_1 : s1.getReg .x6 = BitVec.ofInt 64 (st.B ifin tfin) := by
      rw [hu1.get_eq (by decide)]
      have hB := hlllC.match_B ifin tfin
      rw [← hB]; exact readS20_low_limb_uncond sC.getMem _
    have hx31_2 : s2.getReg .x31 = BitVec.ofInt 64 (c i) := by
      rw [hu2.get_eq (by decide), hu1.2]; exact hcC i hik
    have hx6_3 : s3.getReg .x6 = BitVec.ofInt 64 (c i * st.B ifin tfin) := by
      rw [hu3.get_eq (by decide), hu2.get_ne (by decide), hx6_1, hx31_2, bv64_ofInt_mul, mul_comm]
    have hx28_7 : s7.getReg .x28 = BitVec.ofInt 64 (acc + c i * st.B ifin tfin) := by
      rw [hrg7 .x28, hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_eq (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx28C, hx6_3, bv64_ofInt_add]
    have hx5_7 : s7.getReg .x5 = word (slotAddr s0 (12 * (i + 1) + t)) := by
      rw [hrg7 .x5, hu6.get_ne (by decide), hu5.get_eq (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx5C, show signExtend12 (1920#12) = word 1920 from rfl, word_add_nat]
      unfold slotAddr SLOT_BYTES; congr 1; ring
    have hx7_6 : s6.getReg .x7 = word (slotAddr s0 309 + 8 * (i + 1)) := by
      rw [hu6.get_eq (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx7C, show signExtend12 (8#12) = word 8 from rfl, word_add_nat]
      congr 1
    have hx30_6 : s6.getReg .x30 = word (slotAddr s0 309 + 8 * k) := by
      rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx30C]
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
    cases rem with
    | zero =>
      have hi1k : i + 1 = k := by omega
      have heq : s6.getReg .x7 = s6.getReg .x30 := by rw [hx7_6, hx30_6, hi1k]
      rw [if_neg (not_not.mpr heq)] at hpc7
      have hsum : (∑ r : Fin k, if i ≤ r.val then c r.val * st.B r tfin else 0) = c i * st.B ifin tfin := by
        rw [Finset.sum_eq_single ifin]
        · simp [ifin]
        · intro r _ hne; rw [if_neg]; intro hle; have := r.isLt
          exact hne (Fin.ext (by dsimp only [ifin]; omega))
        · intro h; exact absurd (Finset.mem_univ ifin) h
      exact ⟨s7, rstep.mono (by omega) (by omega), hpc7, by rw [hx28_7, hsum], hreg7_C, hmem7_C⟩
    | succ rem' =>
      have hne : s6.getReg .x7 ≠ s6.getReg .x30 := by
        rw [hx7_6, hx30_6]
        exact slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
          (by unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr (by omega))
      rw [if_pos hne] at hpc7
      obtain ⟨sL, rrest, hpcL, hx28L, hregL, hmemL⟩ :=
        ih (i + 1) (acc + c i * st.B ifin tfin) (by omega) (by omega) hpc7
          hx5_7 ((hrg7 .x7).trans hx7_6) hx28_7 ((hrg7 .x30).trans hx30_6)
          (hlllC.of_memEq hmem7_C) (fun idx hidx => (hmem7_C _).trans (hcC idx hidx))
      have hsum_eq : acc + c i * st.B ifin tfin + (∑ r : Fin k, if i + 1 ≤ r.val then c r.val * st.B r tfin else 0) =
          acc + ∑ r : Fin k, if i ≤ r.val then c r.val * st.B r tfin else 0 := by
        have hsplit : ∀ r : Fin k, (if i ≤ r.val then c r.val * st.B r tfin else 0) =
            (if r = ifin then c i * st.B ifin tfin else 0) +
            (if i + 1 ≤ r.val then c r.val * st.B r tfin else 0) := by
          intro r
          by_cases hr : r = ifin
          · subst hr; simp [ifin]
          · have hne_v : r.val ≠ i := fun h => hr (Fin.ext h)
            by_cases hge : i ≤ r.val
            · rw [if_pos hge, if_neg hr, zero_add, if_pos (by omega)]
            · rw [if_neg hge, if_neg hr, zero_add, if_neg (by omega)]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      exact ⟨sL, (rstep.thenDo rrest).mono (by omega) (by omega), hpcL,
        by rw [hx28L, hsum_eq],
        fun r h5 h6 h7 h28 h31 => (hregL r h5 h6 h7 h28 h31).trans (hreg7_C r h5 h6 h7 h28 h31),
        fun a => (hmemL a).trans (hmem7_C a)⟩

theorem svp_leaf_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} {st : LLLState k} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int}
    (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hinv : LLLInv basis0 k st)
    (hbox : InBox st c)
    {s : State} (hpc : s.pc = pcAt 988) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word 0) (hx23 : s.getReg .x23 = word bestN.toNat)
    (hmem : SVPMemInv s0 basis0 st s bestV bestN c hi) :
    ∃ (bestV' : Fin k → Int) (bestN' : Int) (s' : State),
      BoundedRuns regions RiscvArtifact.image s s' (C_SVP_LEAF - 50) (C_SVP_LEAF - 50) ∧
      s'.pc = pcAt 1037 ∧ CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word 0 ∧ s'.getReg .x23 = word bestN'.toNat ∧
      MemOnlyScratch s0 s s' ∧ SVPMemInv s0 basis0 st s' bestV' bestN' c hi ∧
      bestN' ≤ bestN ∧
      (linComb st c ≠ 0 → bestN' ≤ normSqZ (linComb st c)) := by
  obtain ⟨_, _, _, hlcB, hsqB, hnpB, hnfB⟩ := svp_leaf_reg64_bounds hk12 hinv hbox
  -- Setup (`988..999`): x24=0, x25=0, x21=0, x22=s0, x29=slotAddr 309, x30=slotAddr 309+8*k, x16=slotAddr 305
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_988
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_989
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_990
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_991
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_slot_addr regions 309 hpc4 (by decide) dec_992 dec_993 dec_994 (by decide)
    (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
    (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.2.2.1])
    (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hu6⟩ := exec_slli (regions := regions) hpc5 (by decide) dec_995
  obtain ⟨s7, r7, hpc7, hu7⟩ := exec_add (regions := regions) hpc6 (by decide) dec_996
  obtain ⟨s8, r8, hpc8, hu8⟩ := exec_slot_addr regions 305 hpc7 (by decide) dec_997 dec_998 dec_999 (by decide)
    (by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
    (by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.2.2.1])
    (by decide) (by decide) (by decide)
  have hmem8_s : ∀ a, s8.getMem a = s.getMem a := fun a => by
    rw [hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
  have hc8 : CoreRegs s0 k outBase inBase s8 :=
    (((((((hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_8 : s8.getReg .x20 = word 0 := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
        hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx20]
  have hx23_8 : s8.getReg .x23 = word bestN.toNat := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
        hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx23]
  have hx24_8 : s8.getReg .x24 = word 0 := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
        hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_eq (by decide),
        show s.getReg .x0 = 0#64 from rfl]; decide
  have hx25_8 : s8.getReg .x25 = word 0 := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
        hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide),
        show s1.getReg .x0 = 0#64 from rfl]; decide
  have hx21_8 : s8.getReg .x21 = word 0 := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
        hu4.get_ne (by decide), hu3.get_eq (by decide), show s2.getReg .x0 = 0#64 from rfl]; decide
  have hx22_8 : s8.getReg .x22 = word (slotAddr s0 0) := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
        hu4.get_eq (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
        hc.2.2.1, add_sext_zero]
    unfold slotAddr; simp
  have hx29_8 : s8.getReg .x29 = word (slotAddr s0 309) := by
    rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_eq (by decide)]
  have hx30_8 : s8.getReg .x30 = word (slotAddr s0 309 + 8 * k) := by
    rw [hu8.get_ne (by decide), hu7.get_eq (by decide), hu6.get_ne (by decide), hu5.get_eq (by decide),
        hu6.get_eq (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
        hu2.get_ne (by decide), hu1.get_ne (by decide), hc.2.2.2.1]
    have hsh : word k <<< (3#6).toNat = word (8 * k) := by
      apply BitVec.eq_of_toNat_eq; unfold word
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : k * 2 ^ 3 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
      omega
    rw [hsh, word_add_nat]
  have hx16_8 : s8.getReg .x16 = word (slotAddr s0 305 + 8 * 0) := by
    rw [hu8.get_eq (by decide)]; simp
  -- Outer loop (`1000..1023` -> `1024`) over `t = 0..k-1`
  have htloop : ∀ (rem t : Nat) {sC : State}, t + rem = k →
      sC.pc = pcAt 1000 → CoreRegs s0 k outBase inBase sC →
      sC.getReg .x20 = word 0 → sC.getReg .x23 = word bestN.toNat →
      sC.getReg .x21 = word t → sC.getReg .x22 = word (slotAddr s0 t) →
      sC.getReg .x29 = word (slotAddr s0 309) → sC.getReg .x30 = word (slotAddr s0 309 + 8 * k) →
      sC.getReg .x16 = word (slotAddr s0 305 + 8 * t) →
      SVPMemInv s0 basis0 st sC bestV bestN c hi →
      (sC.getReg .x24).toNat + 2 ^ 64 * (sC.getReg .x25).toNat =
        (∑ idx : Fin k, if idx.val < t then linComb st c idx * linComb st c idx else 0).toNat →
      (∀ idx : Fin k, idx.val < t → sC.getMem (word (slotAddr s0 305 + 8 * idx.val)) = BitVec.ofInt 64 (linComb st c idx)) →
      ∃ sT, BoundedRuns regions RiscvArtifact.image sC sT (102 * rem + 1) (115 * rem + 1) ∧
        sT.pc = pcAt 1024 ∧ CoreRegs s0 k outBase inBase sT ∧
        sT.getReg .x20 = word 0 ∧ sT.getReg .x23 = word bestN.toNat ∧
        MemOnlyScratch s0 sC sT ∧ SVPMemInv s0 basis0 st sT bestV bestN c hi ∧
        (sT.getReg .x24).toNat + 2 ^ 64 * (sT.getReg .x25).toNat = (normSqZ (linComb st c)).toNat ∧
        (∀ idx : Fin k, sT.getMem (word (slotAddr s0 305 + 8 * idx.val)) = BitVec.ofInt 64 (linComb st c idx)) := by
    intro rem
    induction rem with
    | zero =>
      intro t sC htr hpcC hcC hx20C hx23C hx21C _ _ _ _ hmemC hcurC hlowC
      obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 1024) hpcC (by decide) dec_1000 (by decide)
      have hge : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = false := by
        rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
      rw [if_pos hge] at hpca
      have hfull_eq : (∑ idx : Fin k, if idx.val < t then linComb st c idx * linComb st c idx else 0) = normSqZ (linComb st c) := by
        unfold normSqZ dotZ; apply Finset.sum_congr rfl; intro idx _; rw [if_pos (by have := idx.isLt; omega)]
      exact ⟨sa, ra.mono (by omega) (by omega), hpca, hcC.of_regEq hrga,
        (hrga .x20).trans hx20C, (hrga .x23).trans hx23C, MemOnlyScratch.of_memEq hmea, hmemC.of_memEq hmea,
        by rw [hrga .x24, hrga .x25, hcurC, hfull_eq],
        fun idx => (hmea _).trans (hlowC idx (by have := idx.isLt; omega))⟩
    | succ rem ih =>
      intro t sC htr hpcC hcC hx20C hx23C hx21C hx22C hx29C hx30C hx16C hmemC hcurC hlowC
      have htk : t < k := by omega
      let tfin : Fin k := ⟨t, htk⟩
      -- 1000: bge x21, x9, 1024 (not taken)
      obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 1024) hpcC (by decide) dec_1000 (by decide)
      have hlt : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = true := by
        rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
      rw [if_neg (by rw [hlt]; decide)] at hpca
      -- 1001..1003: x28=0, x5=x22, x7=x29
      obtain ⟨sb1, rb1, hpcb1, hub1⟩ := exec_addi (regions := regions) hpca (by decide) dec_1001
      obtain ⟨sb2, rb2, hpcb2, hub2⟩ := exec_addi (regions := regions) hpcb1 (by decide) dec_1002
      obtain ⟨sb3, rb3, hpcb3, hub3⟩ := exec_addi (regions := regions) hpcb2 (by decide) dec_1003
      have hmemb3_C : ∀ a, sb3.getMem a = sC.getMem a := fun a => by rw [hub3.2, hub2.2, hub1.2, hmea]
      -- Inner i-loop (`1004..1010` -> `1011`)
      obtain ⟨sc, rc, hpcc, hx28c, hregc, hmec⟩ :=
        svp_leaf_inner_spec (st := st) (c := c) hv hk12 htk k 0 (0 : Int) hk1 (by omega) hpcb3
          (by rw [hub3.get_ne (by decide), hub2.get_eq (by decide), hub1.get_ne (by decide), hrga .x22, hx22C, add_sext_zero]; simp)
          (by rw [hub3.get_eq (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), hrga .x29, hx29C, add_sext_zero]; simp)
          (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_eq (by decide), show sa.getReg .x0 = 0#64 from rfl]; rfl)
          (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), hrga .x30, hx30C])
          (hmemC.lll.of_memEq hmemb3_C) (fun idx hidx => (hmemb3_C _).trans (hmemC.c_ok idx hidx))
      have hlc_eq : (0 : Int) + (∑ r : Fin k, if 0 ≤ r.val then c r.val * st.B r tfin else 0) = linComb st c tfin := by
        unfold linComb; rw [zero_add]; apply Finset.sum_congr rfl; intro r _; simp
      have hx28_val : sc.getReg .x28 = BitVec.ofInt 64 (linComb st c tfin) := by rw [hx28c, hlc_eq]
      have hmemc_C : ∀ a, sc.getMem a = sC.getMem a := fun a => by rw [hmec, hmemb3_C]
      have hregc_C : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x31 → sc.getReg r = sC.getReg r := by
        intro r h5 h6 h7 h28 h31
        rw [hregc r h5 h6 h7 h28 h31, hub3.get_ne h7, hub2.get_ne h5, hub1.get_ne h28, hrga r]
      -- 1011: sd x16, x28, 0; 1012: addi x16, x16, 8
      obtain ⟨sd1, rd1, hpcd1, hrgd1, hsdd1⟩ := exec_sd (regions := regions) (addr := slotAddr s0 305 + 8 * t) hpcc (by decide) dec_1011
        (by rw [hregc_C .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16C, add_sext_zero])
        (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
        (hv.limb_aligned 305 t) (hv.perm 305 (by unfold NUM_SLOTS; omega) t (by unfold LIMBS; omega)).2
      obtain ⟨sd2, rd2, hpcd2, hud2⟩ := exec_addi (regions := regions) hpcd1 (by decide) dec_1012
      -- 1013: bge x28, x0, 1015; 1014: sub x28, x0, x28
      obtain ⟨sd3, rd3, hpcd3, hrgd3, hmed3⟩ := exec_bge (regions := regions) (tgtIdx := 1015) hpcd2 (by decide) dec_1013 (by decide)
      have hx28_d2 : sd2.getReg .x28 = BitVec.ofInt 64 (linComb st c tfin) := by
        rw [hud2.get_ne (by decide), hrgd1 .x28, hx28_val]
      have hlc_abs := abs_le.mp (hlcB tfin)
      have h2p40 : (2 : Int) ^ 40 < (2 : Int) ^ 63 := by norm_num
      have hslt_acc : BitVec.slt (sd2.getReg .x28) (sd2.getReg .x0) = decide (linComb st c tfin < 0) := by
        rw [hx28_d2, show sd2.getReg .x0 = BitVec.ofInt 64 0 from rfl]
        exact bv64_ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)
      -- Merge both branches (`linComb >= 0` vs `< 0`) into `se` at PC 1015 with `x28 = word (linComb st c tfin).natAbs`
      have habs_branch : ∃ se, BoundedRuns regions RiscvArtifact.image sd3 se 1 1 ∧
          se.pc = pcAt 1015 ∧
          se.getReg .x28 = word (linComb st c tfin).natAbs ∧
          (∀ r, r ≠ .x28 → se.getReg r = sd3.getReg r) ∧
          (∀ a, se.getMem a = sd3.getMem a) := by
        by_cases hneg : linComb st c tfin < 0
        · rw [if_neg (by rw [hslt_acc, decide_eq_true hneg]; decide)] at hpcd3
          obtain ⟨se, re, hpce, hue⟩ := exec_sub (regions := regions) hpcd3 (by decide) dec_1014
          refine ⟨se, re, hpce, ?_, fun r hr => hue.get_ne hr, hue.2⟩
          rw [hue.get_eq (by decide), show sd3.getReg .x0 = BitVec.ofInt 64 0 from rfl, hrgd3 .x28, hx28_d2,
              bv64_ofInt_sub, zero_sub, bv64_ofInt_nonneg_eq_word (by omega)]
          congr 1; omega
        · rw [if_pos (by rw [hslt_acc, decide_eq_false hneg])] at hpcd3
          refine ⟨sd3, (BoundedRuns.zero regions RiscvArtifact.image sd3).mono (by omega) (by omega), hpcd3, ?_, fun _ _ => rfl, fun _ => rfl⟩
          rw [hrgd3 .x28, hx28_d2, bv64_ofInt_nonneg_eq_word (by omega)]
          congr 1; omega
      obtain ⟨se, re, hpce, hx28e, hrge, hmee⟩ := habs_branch
      -- 1015..1023: mul, mulhu, add, sltu, add, add, addi x22, addi x21, jal 1000
      obtain ⟨sf1, rf1, hpcf1, huf1⟩ := exec_mul (regions := regions) hpce (by decide) dec_1015
      obtain ⟨sf2, rf2, hpcf2, huf2⟩ := exec_mulhu (regions := regions) hpcf1 (by decide) dec_1016
      obtain ⟨sf3, rf3, hpcf3, huf3⟩ := exec_add (regions := regions) hpcf2 (by decide) dec_1017
      obtain ⟨sf4, rf4, hpcf4, huf4⟩ := exec_sltu (regions := regions) hpcf3 (by decide) dec_1018
      obtain ⟨sf5, rf5, hpcf5, huf5⟩ := exec_add (regions := regions) hpcf4 (by decide) dec_1019
      obtain ⟨sf6, rf6, hpcf6, huf6⟩ := exec_add (regions := regions) hpcf5 (by decide) dec_1020
      obtain ⟨sf7, rf7, hpcf7, huf7⟩ := exec_addi (regions := regions) hpcf6 (by decide) dec_1021
      obtain ⟨sf8, rf8, hpcf8, huf8⟩ := exec_addi (regions := regions) hpcf7 (by decide) dec_1022
      obtain ⟨sf9, rf9, hpcf9, huf9⟩ := exec_jal (regions := regions) (tgtIdx := 1000) hpcf8 (by decide) dec_1023 (by decide)
      -- Memory preservation: ONLY slot 305 at word `t` changed (at `sd1`)!
      have hmemf9_d1 : ∀ a, sf9.getMem a = sd1.getMem a := fun a => by
        rw [huf9.2, huf8.2, huf7.2, huf6.2, huf5.2, huf4.2, huf3.2, huf2.2, huf1.2, hmee, hmed3, hud2.2]
      have hms305 : MemOnlySlot s0 305 sC sf9 := fun a ha => by
        rw [hmemf9_d1, hsdd1 a, if_neg (ha t (by unfold LIMBS; omega)), hmemc_C]
      have hreg_other : ∀ r, r ≠ .x0 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x16 → r ≠ .x21 → r ≠ .x22 →
          r ≠ .x24 → r ≠ .x25 → r ≠ .x28 → r ≠ .x31 → sf9.getReg r = sC.getReg r := by
        intro r h0 h5 h6 h7 h16 h21 h22 h24 h25 h28 h31
        rw [huf9.get_ne h0, huf8.get_ne h21, huf7.get_ne h22, huf6.get_ne h25, huf5.get_ne h25, huf4.get_ne h6,
            huf3.get_ne h24, huf2.get_ne h31, huf1.get_ne h6, hrge r h28, hrgd3 r,
            hud2.get_ne h16, hrgd1 r, hregc_C r h5 h6 h7 h28 h31]
      have hcf9 : CoreRegs s0 k outBase inBase sf9 :=
        ⟨(hreg_other .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcC.1,
         (hreg_other .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcC.2.1,
         (hreg_other .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcC.2.2.1,
         (hreg_other .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcC.2.2.2.1,
         (hreg_other .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcC.2.2.2.2.1,
         (hreg_other .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcC.2.2.2.2.2⟩
      -- Prove 128-bit `curLo:curHi` update!
      have hx24_e : se.getReg .x24 = sC.getReg .x24 := by
        rw [hrge .x24 (by decide), hrgd3 .x24, hud2.get_ne (by decide), hrgd1 .x24,
            hregc_C .x24 (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hx25_e : se.getReg .x25 = sC.getReg .x25 := by
        rw [hrge .x25 (by decide), hrgd3 .x25, hud2.get_ne (by decide), hrgd1 .x25,
            hregc_C .x25 (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hx6_f1 : sf1.getReg .x6 = word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs := by
        rw [huf1.get_eq (by decide), hx28e]
      have hx31_f2 : sf2.getReg .x31 = rv64_mulhu (word (linComb st c tfin).natAbs) (word (linComb st c tfin).natAbs) := by
        rw [huf2.get_eq (by decide), huf1.get_ne (by decide), hx28e]
      have hx24_f3 : sf3.getReg .x24 = sC.getReg .x24 + word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs := by
        rw [huf3.get_eq (by decide), huf2.get_ne (by decide), huf1.get_ne (by decide), hx24_e,
            huf2.get_ne (by decide), hx6_f1]
      have hx6_f4 : sf4.getReg .x6 =
          (if BitVec.ult (sC.getReg .x24 + word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs)
              (word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs) then 1#64 else 0#64) := by
        rw [huf4.get_eq (by decide), hx24_f3, huf3.get_ne (by decide), huf2.get_ne (by decide), hx6_f1]; rfl
      have hx25_f5 : sf5.getReg .x25 = sC.getReg .x25 +
          rv64_mulhu (word (linComb st c tfin).natAbs) (word (linComb st c tfin).natAbs) := by
        rw [huf5.get_eq (by decide), huf4.get_ne (by decide), huf3.get_ne (by decide), huf2.get_ne (by decide),
            huf1.get_ne (by decide), hx25_e, huf4.get_ne (by decide), huf3.get_ne (by decide), hx31_f2]
      have hx24_f9 : sf9.getReg .x24 = sC.getReg .x24 + word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs := by
        rw [huf9.get_ne (by decide), huf8.get_ne (by decide), huf7.get_ne (by decide), huf6.get_ne (by decide),
            huf5.get_ne (by decide), huf4.get_ne (by decide), hx24_f3]
      have hx25_f9 : sf9.getReg .x25 = sC.getReg .x25 +
          rv64_mulhu (word (linComb st c tfin).natAbs) (word (linComb st c tfin).natAbs) +
          (if BitVec.ult (sC.getReg .x24 + word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs)
              (word (linComb st c tfin).natAbs * word (linComb st c tfin).natAbs) then 1#64 else 0#64) := by
        rw [huf9.get_ne (by decide), huf8.get_ne (by decide), huf7.get_ne (by decide), huf6.get_eq (by decide),
            hx25_f5, huf5.get_ne (by decide), hx6_f4]
      have hnatAbs_lt : (linComb st c tfin).natAbs < 2 ^ 41 := by omega
      have hsq_nat : ((linComb st c tfin).natAbs * (linComb st c tfin).natAbs : Nat) =
          (linComb st c tfin * linComb st c tfin).toNat := by
        have h1 : ((linComb st c tfin).natAbs : Int) * ((linComb st c tfin).natAbs : Int) =
            linComb st c tfin * linComb st c tfin := by
          rcases Int.natAbs_eq (linComb st c tfin) with h | h <;> nlinarith
        omega
      have hsum_t1 : (∑ idx : Fin k, if idx.val < t + 1 then linComb st c idx * linComb st c idx else 0) =
          (∑ idx : Fin k, if idx.val < t then linComb st c idx * linComb st c idx else 0) +
          linComb st c tfin * linComb st c tfin := by
        have hsplit : ∀ idx : Fin k, (if idx.val < t + 1 then linComb st c idx * linComb st c idx else 0) =
            (if idx.val < t then linComb st c idx * linComb st c idx else 0) +
            (if idx = tfin then linComb st c tfin * linComb st c tfin else 0) := by
          intro idx
          by_cases h1 : idx.val < t
          · rw [if_pos (by omega), if_pos h1, if_neg (fun heq => by subst heq; dsimp only [tfin] at h1; omega), add_zero]
          · by_cases h2 : idx.val = t
            · have heq : idx = tfin := Fin.ext h2
              rw [if_pos (by omega), if_neg h1, if_pos heq, zero_add, heq]
            · rw [if_neg (by omega), if_neg h1, if_neg (fun heq => h2 (congrArg Fin.val heq)), add_zero]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcur_f9 : (sf9.getReg .x24).toNat + 2 ^ 64 * (sf9.getReg .x25).toNat =
          (∑ idx : Fin k, if idx.val < t + 1 then linComb st c idx * linComb st c idx else 0).toNat := by
        rw [hx24_f9, hx25_f9]
        have hnp_t := hnpB t
        have hsq_t := hsqB tfin
        have hadd := bv64_u128_sq_add hnatAbs_lt (by
          have : (∑ idx : Fin k, if idx.val < t then linComb st c idx * linComb st c idx else 0).toNat ≤ 2 ^ 84 := by omega
          have : (linComb st c tfin).natAbs * (linComb st c tfin).natAbs ≤ 2 ^ 80 := by omega
          omega) hcurC
        rw [hadd, hsq_nat, hsum_t1, Int.toNat_add hnp_t.1 hsq_t.1]
      have hx21_f9 : sf9.getReg .x21 = word (t + 1) := by
        rw [huf9.get_ne (by decide), huf8.get_eq (by decide), huf7.get_ne (by decide), huf6.get_ne (by decide),
            huf5.get_ne (by decide), huf4.get_ne (by decide), huf3.get_ne (by decide), huf2.get_ne (by decide),
            huf1.get_ne (by decide), hrge .x21 (by decide), hrgd3 .x21, hud2.get_ne (by decide), hrgd1 .x21,
            hregc_C .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21C, word_add_sext_one]
      have hx22_f9 : sf9.getReg .x22 = word (slotAddr s0 (t + 1)) := by
        rw [huf9.get_ne (by decide), huf8.get_ne (by decide), huf7.get_eq (by decide), huf6.get_ne (by decide),
            huf5.get_ne (by decide), huf4.get_ne (by decide), huf3.get_ne (by decide), huf2.get_ne (by decide),
            huf1.get_ne (by decide), hrge .x22 (by decide), hrgd3 .x22, hud2.get_ne (by decide), hrgd1 .x22,
            hregc_C .x22 (by decide) (by decide) (by decide) (by decide) (by decide), hx22C,
            show signExtend12 (160#12) = word 160 from rfl, word_add_nat]
        exact congrArg word (by unfold slotAddr SLOT_BYTES; ring)
      have hx16_f9 : sf9.getReg .x16 = word (slotAddr s0 305 + 8 * (t + 1)) := by
        rw [huf9.get_ne (by decide), huf8.get_ne (by decide), huf7.get_ne (by decide), huf6.get_ne (by decide),
            huf5.get_ne (by decide), huf4.get_ne (by decide), huf3.get_ne (by decide), huf2.get_ne (by decide),
            huf1.get_ne (by decide), hrge .x16 (by decide), hrgd3 .x16, hud2.get_eq (by decide), hrgd1 .x16,
            hregc_C .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16C,
            show signExtend12 (8#12) = word 8 from rfl, word_add_nat]
        exact congrArg word (by omega)
      have hlow_f9 : ∀ idx : Fin k, idx.val < t + 1 →
          sf9.getMem (word (slotAddr s0 305 + 8 * idx.val)) = BitVec.ofInt 64 (linComb st c idx) := by
        intro idx hidx
        rw [hmemf9_d1, hsdd1]
        by_cases heq : idx.val = t
        · have hf : idx = tfin := Fin.ext heq
          rw [hf, if_pos rfl, hx28_val]
        · rw [if_neg (slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
              (by have := idx.isLt; unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr heq)), hmemc_C]
          exact hlowC idx (by omega)
      obtain ⟨sT, rrest, hpcT, hcT, hx20T, hx23T, hmsT, hmemT, hcurT, hlowT⟩ :=
        ih (t + 1) (by omega) hpcf9 hcf9
          ((hreg_other .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20C)
          ((hreg_other .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23C)
          hx21_f9 hx22_f9
          ((hreg_other .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx29C)
          ((hreg_other .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx30C)
          hx16_f9 (hmemC.preserve_work_slot hv hk12 (by unfold isSVPWorkSlot; omega) hms305) hcur_f9 hlow_f9
      have rstep := ra.thenDo rb1 |>.thenDo rb2 |>.thenDo rb3 |>.thenDo rc |>.thenDo rd1 |>.thenDo rd2
        |>.thenDo rd3 |>.thenDo re |>.thenDo rf1 |>.thenDo rf2 |>.thenDo rf3 |>.thenDo rf4
        |>.thenDo rf5 |>.thenDo rf6 |>.thenDo rf7 |>.thenDo rf8 |>.thenDo rf9
      exact ⟨sT, (rstep.thenDo rrest).mono (by omega) (by omega), hpcT, hcT, hx20T, hx23T,
        (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms305).trans hmsT, hmemT, hcurT, hlowT⟩
  obtain ⟨sT, rT, hpcT, hcT, hx20T, hx23T, hmsT, hmemT, hcurT, hlowT⟩ :=
    htloop k 0 (by omega) hpc8 hc8 hx20_8 hx23_8 hx21_8 hx22_8 hx29_8 hx30_8 hx16_8
      (hmem.of_memEq hmem8_s) (by rw [hx24_8, hx25_8]; simp [word]) (fun _ h => by omega)
  have hms_s_T : MemOnlyScratch s0 s sT := (MemOnlyScratch.of_memEq hmem8_s).trans hmsT
  have rSetup := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo rT
  -- Compare & conditional update (`1024..1036` -> `1037`)
  have hbestN64 : bestN.toNat < 2 ^ 64 := bestN_lt_2p64 hk1 hinv hmem.best_pos (hmem.best_le_B0 hk1)
  have hcur_nz_iff : linComb st c ≠ 0 ↔ 0 < normSqZ (linComb st c) := by
    constructor
    · intro hne
      have hnn := normSqZ_nonneg (linComb st c)
      by_contra hle; push_neg at hle
      have h0 : normSqZ (linComb st c) = 0 := by omega
      apply hne; funext t
      have ht := coord_sq_le_normSqZ (linComb st c) t
      rw [h0] at ht; exact mul_self_eq_zero.mp (le_antisymm ht (mul_self_nonneg _))
    · intro hpos h0; rw [h0] at hpos; simp [normSqZ, dotZ] at hpos
  -- 1024: bne x25, x0, 1037
  obtain ⟨sc1, rc1, hpcc1, hrgc1, hmec1⟩ := exec_bne (regions := regions) (tgtIdx := 1037) hpcT (by decide) dec_1024 (by decide)
  by_cases hhi_nz : sT.getReg .x25 ≠ 0#64
  · rw [if_pos (by rw [show sT.getReg .x0 = 0#64 from rfl]; exact hhi_nz)] at hpcc1
    have hhi_pos : 1 ≤ (sT.getReg .x25).toNat := by
      by_contra h0; apply hhi_nz; apply BitVec.eq_of_toNat_eq; simp; omega
    have hcur_ge : bestN ≤ normSqZ (linComb st c) := by
      have : 2 ^ 64 ≤ (normSqZ (linComb st c)).toNat := by omega
      have := hnfB.1; have := hmem.best_pos; omega
    exact ⟨bestV, bestN, sc1, (rSetup.thenDo rc1).mono (by unfold C_SVP_LEAF; omega) (by unfold C_SVP_LEAF; omega),
      hpcc1, hcT.of_regEq hrgc1, (hrgc1 .x20).trans hx20T, (hrgc1 .x23).trans hx23T,
      hms_s_T.trans (MemOnlyScratch.of_memEq hmec1), hmemT.of_memEq hmec1, le_rfl, fun _ => hcur_ge⟩
  · push_neg at hhi_nz
    rw [if_neg (by rw [show sT.getReg .x0 = 0#64 from rfl]; exact not_not.mpr hhi_nz)] at hpcc1
    have hhi0 : (sT.getReg .x25).toNat = 0 := by rw [hhi_nz]; rfl
    have hlo_eq : (sT.getReg .x24).toNat = (normSqZ (linComb st c)).toNat := by omega
    -- 1025: beq x24, x0, 1037
    obtain ⟨sc2, rc2, hpcc2, hrgc2, hmec2⟩ := exec_beq (regions := regions) (tgtIdx := 1037) hpcc1 (by decide) dec_1025 (by decide)
    by_cases hlo_z : sT.getReg .x24 = 0#64
    · rw [if_pos (by rw [hrgc1 .x24, hlo_z]; rfl)] at hpcc2
      have hcur0 : normSqZ (linComb st c) = 0 := by
        have h1 : (sT.getReg .x24).toNat = 0 := by rw [hlo_z]; rfl
        have := hnfB.1; omega
      exact ⟨bestV, bestN, sc2, (rSetup.thenDo rc1 |>.thenDo rc2).mono (by unfold C_SVP_LEAF; omega) (by unfold C_SVP_LEAF; omega),
        hpcc2, (hcT.of_regEq hrgc1).of_regEq hrgc2, (hrgc2 .x20).trans ((hrgc1 .x20).trans hx20T),
        (hrgc2 .x23).trans ((hrgc1 .x23).trans hx23T),
        hms_s_T.trans (MemOnlyScratch.of_memEq (fun a => by rw [hmec2, hmec1])),
        hmemT.of_memEq (fun a => by rw [hmec2, hmec1]), le_rfl,
        fun hne => absurd (hcur_nz_iff.mp hne) (by omega)⟩
    · rw [if_neg (by rw [hrgc1 .x24, show sc1.getReg .x0 = 0#64 from rfl]; exact hlo_z)] at hpcc2
      have hcur_pos : 0 < normSqZ (linComb st c) := by
        have h1 : 0 < (sT.getReg .x24).toNat := by
          by_contra h0; apply hlo_z; apply BitVec.eq_of_toNat_eq; simp; omega
        have := hnfB.1; omega
      -- 1026: sltu x5, x24, x23; 1027: beq x5, x0, 1037
      obtain ⟨sc3, rc3, hpcc3, huc3⟩ := exec_sltu (regions := regions) hpcc2 (by decide) dec_1026
      obtain ⟨sc4, rc4, hpcc4, hrgc4, hmec4⟩ := exec_beq (regions := regions) (tgtIdx := 1037) hpcc3 (by decide) dec_1027 (by decide)
      have hult_iff : BitVec.ult (sc2.getReg .x24) (sc2.getReg .x23) = decide (normSqZ (linComb st c) < bestN) := by
        rw [hrgc2 .x24, hrgc1 .x24, hrgc2 .x23, hrgc1 .x23, hx23T, BitVec.ult_eq_decide, hlo_eq]
        have h23 : (word bestN.toNat).toNat = bestN.toNat := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hbestN64)
        rw [h23]; have := hmem.best_pos; have := hnfB.1
        by_cases hlt : normSqZ (linComb st c) < bestN <;> simp [hlt] <;> omega
      have hmem4_T : ∀ a, sc4.getMem a = sT.getMem a := fun a => by rw [hmec4, huc3.2, hmec2, hmec1]
      have hc4 := (((hcT.of_regEq hrgc1).of_regEq hrgc2).of_regUpdate huc3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regEq hrgc4
      have hx20_4 : sc4.getReg .x20 = word 0 := by rw [hrgc4 .x20, huc3.get_ne (by decide), hrgc2 .x20, hrgc1 .x20, hx20T]
      have hx23_4 : sc4.getReg .x23 = word bestN.toNat := by rw [hrgc4 .x23, huc3.get_ne (by decide), hrgc2 .x23, hrgc1 .x23, hx23T]
      by_cases hlt : normSqZ (linComb st c) < bestN
      · -- Strict improvement! `1028..1036`: x23 = x24; copyN(304, 305, k)
        have hx5_3 : sc3.getReg .x5 = 1#64 := by rw [huc3.get_eq (by decide), hult_iff, decide_eq_true hlt]; rfl
        rw [if_neg (by rw [hx5_3, show sc3.getReg .x0 = 0#64 from rfl]; decide)] at hpcc4
        obtain ⟨su0, ru0, hpcu0, huu0⟩ := exec_addi (regions := regions) hpcc4 (by decide) dec_1028
        obtain ⟨su1, ru1, hpcu1, huu1⟩ := exec_slot_addr regions 304 hpcu0 (by decide) dec_1029 dec_1030 dec_1031 (by decide)
          (by rw [huu0.get_ne (by decide), hc4.1]) (by rw [huu0.get_ne (by decide), hc4.2.2.1]) (by decide) (by decide) (by decide)
        obtain ⟨su2, ru2, hpcu2, huu2⟩ := exec_slot_addr regions 305 hpcu1 (by decide) dec_1032 dec_1033 dec_1034 (by decide)
          (by rw [huu1.get_ne (by decide), huu0.get_ne (by decide), hc4.1])
          (by rw [huu1.get_ne (by decide), huu0.get_ne (by decide), hc4.2.2.1]) (by decide) (by decide) (by decide)
        obtain ⟨su3, ru3, hpcu3, huu3⟩ := exec_addi (regions := regions) hpcu2 (by decide) dec_1035
        obtain ⟨su4, ru4, hpcu4, huu4⟩ := exec_jal (regions := regions) (tgtIdx := 1080) hpcu3 (by decide) dec_1036 (by decide)
        have hmemu4_T : ∀ a, su4.getMem a = sT.getMem a := fun a => by rw [huu4.2, huu3.2, huu2.2, huu1.2, huu0.2, hmem4_T]
        have hcu4 := ((((hc4.of_regUpdate huu0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨su5, ru5, hpcu5, hlru5, hmsu5, hcp5⟩ := copyN_spec hv (dstSlot := 304) (srcSlot := 305) (n := k) (retIdx := 1037)
          (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega) (by decide) (by unfold LIMBS; omega) (by decide)
          hpcu4 (huu4.get_eq (by decide))
          (by rw [huu4.get_ne (by decide), huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_eq (by decide)])
          (by rw [huu4.get_ne (by decide), huu3.get_ne (by decide), huu2.get_eq (by decide)])
          (by rw [huu4.get_ne (by decide), huu3.get_eq (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide),
                  huu0.get_ne (by decide), hc4.2.2.2.1, add_sext_zero])
        have hx23_u5 : su5.getReg .x23 = word (normSqZ (linComb st c)).toNat := by
          rw [hlru5.2.2.2.2.2.2.2.2.2.1, huu4.get_ne (by decide), huu3.get_ne (by decide), huu2.get_ne (by decide),
              huu1.get_ne (by decide), huu0.get_eq (by decide), hrgc4 .x24, huc3.get_ne (by decide),
              hrgc2 .x24, hrgc1 .x24, add_sext_zero]
          apply BitVec.eq_of_toNat_eq; rw [hlo_eq]; unfold word
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (sT.getReg .x24).isLt; omega)]
        obtain ⟨_, _, gs, _, _, _, _⟩ := hinv.exists_gs
        have hmem_new : SVPMemInv s0 basis0 st su5 (linComb st c) (normSqZ (linComb st c)) c hi :=
          { lll := (hmemT.lll.of_memEq hmemu4_T).preserve_temp_slot hv.inMem hk12 (by omega) (by unfold NUM_SLOTS; omega) hmsu5
            R_ok := fun i hi' => by
              rw [hmsu5 _ (fun j hj => slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
                (by unfold LIMBS; omega) hj (Or.inl (by decide))), hmemu4_T]; exact hmemT.R_ok i hi'
            bestV_ok := fun t => by rw [hcp5 t.val t.isLt, hmemu4_T]; exact hlowT t
            c_ok := fun i hi' => by
              rw [hmsu5 _ (fun j hj => slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
                (by unfold LIMBS; omega) hj (Or.inl (by decide))), hmemu4_T]; exact hmemT.c_ok i hi'
            hi_ok := fun i hi' => by
              rw [hmsu5 _ (fun j hj => slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
                (by unfold LIMBS; omega) hj (Or.inl (by decide))), hmemu4_T]; exact hmemT.hi_ok i hi'
            best_ne0 := hcur_nz_iff.mpr hcur_pos
            best_lat := linComb_inLattice gs c
            best_norm := rfl
            best_pos := hcur_pos
            best_le_B0 := fun hk1' => (le_of_lt hlt).trans (hmem.best_le_B0 hk1') }
        have rAll := rSetup.thenDo rc1 |>.thenDo rc2 |>.thenDo rc3 |>.thenDo rc4
          |>.thenDo ru0 |>.thenDo ru1 |>.thenDo ru2 |>.thenDo ru3 |>.thenDo ru4 |>.thenDo ru5
        exact ⟨linComb st c, normSqZ (linComb st c), su5,
          rAll.mono (by unfold C_SVP_LEAF; omega) (by unfold C_SVP_LEAF; omega),
          hpcu5, hcu4.of_leaf hlru5,
          by rw [hlru5.2.2.2.2.2.2.1, huu4.get_ne (by decide), huu3.get_ne (by decide), huu2.get_ne (by decide),
                 huu1.get_ne (by decide), huu0.get_ne (by decide), hx20_4],
          hx23_u5,
          (hms_s_T.trans (MemOnlyScratch.of_memEq hmemu4_T)).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hmsu5),
          hmem_new, le_of_lt hlt, fun _ => le_rfl⟩
      · -- Not shorter (`normSqZ ≥ bestN`)
        have hx5_3 : sc3.getReg .x5 = 0#64 := by rw [huc3.get_eq (by decide), hult_iff, decide_eq_false hlt]; rfl
        rw [if_pos (by rw [hx5_3]; rfl)] at hpcc4
        exact ⟨bestV, bestN, sc4,
          (rSetup.thenDo rc1 |>.thenDo rc2 |>.thenDo rc3 |>.thenDo rc4).mono (by unfold C_SVP_LEAF; omega) (by unfold C_SVP_LEAF; omega),
          hpcc4, hc4, hx20_4, hx23_4, hms_s_T.trans (MemOnlyScratch.of_memEq hmem4_T),
          hmemT.of_memEq hmem4_T, le_rfl, fun _ => by omega⟩

-- ============================================================================
-- 3. Center Computation `svp_center_spec` (`867..984` -> `985`)
-- ============================================================================

private theorem svp_center_store_spec {regions : MemoryRegions} {s0 k outBase inBase lvl : Nat}
    {basis0 : Basis k} {st : LLLState k} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12) (hlvl : lvl < k) (htop : lvl + 1 ≠ k)
    {s : State} (hpc : s.pc = pcAt 965) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word lvl) (hx23 : s.getReg .x23 = word bestN.toNat)
    (hx10 : s.getReg .x10 = BitVec.ofInt 64 (svpCenter st ⟨lvl, hlvl⟩ c))
    (hmem : SVPMemInv s0 basis0 st s bestV bestN c hi) :
    let flvl : Fin k := ⟨lvl, hlvl⟩
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 25 25 ∧
      s'.pc = pcAt 985 ∧ CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word lvl ∧ s'.getReg .x23 = word bestN.toNat ∧
      MemOnlyScratch s0 s s' ∧
      SVPMemInv s0 basis0 st s' bestV bestN
        (fun i => if i = lvl then svpLo st flvl c else c i)
        (fun i => if i = lvl then svpHi st flvl c else hi i) := by
  intro flvl
  obtain ⟨se1, re1, hpce1, hx5e1, hrge1, hmee1⟩ := exec_word_addr regions (slot := 311) (v := lvl) hpc (by decide) (by omega)
    dec_965 dec_966 dec_967 dec_968 dec_969 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc.1 hc.2.2.1 hx20
  obtain ⟨se2, re2, hpce2, hue2⟩ := exec_ld (regions := regions) (addr := slotAddr s0 311 + 8 * lvl) hpce1 (by decide) dec_970
    (by rw [hx5e1, add_sext_zero])
    (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
    (hv.limb_aligned 311 lvl) (hv.perm 311 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).1
  obtain ⟨se3, re3, hpce3, hue3⟩ := exec_sub (regions := regions) hpce2 (by decide) dec_971
  obtain ⟨se4, re4, hpce4, hue4⟩ := exec_add (regions := regions) hpce3 (by decide) dec_972
  have hce4 := (((hc.of_regEqExcept2 hrge1 (by decide) (by decide)).of_regUpdate hue2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    |>.of_regUpdate hue3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    |>.of_regUpdate hue4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20e4 : se4.getReg .x20 = word lvl := by
    rw [hue4.get_ne (by decide), hue3.get_ne (by decide), hue2.get_ne (by decide), hrge1 .x20 (by decide) (by decide), hx20]
  have hx23e4 : se4.getReg .x23 = word bestN.toNat := by
    rw [hue4.get_ne (by decide), hue3.get_ne (by decide), hue2.get_ne (by decide), hrge1 .x23 (by decide) (by decide), hx23]
  have hx28e2 : se2.getReg .x28 = word (R_val lvl) := by
    rw [hue2.get_eq (by decide), hmee1]; exact hmem.R_ok lvl (by omega)
  have hx10e2 : se2.getReg .x10 = BitVec.ofInt 64 (svpCenter st flvl c) := by
    rw [hue2.get_ne (by decide), hrge1 .x10 (by decide) (by decide), hx10]
  have hx29e4 : se4.getReg .x29 = BitVec.ofInt 64 (svpLo st flvl c) := by
    rw [hue4.get_ne (by decide), hue3.get_eq (by decide), hx10e2, hx28e2, bv64_ofInt_sub_nat]
    unfold svpLo; dsimp only [flvl]; rw [if_neg htop]
  have hx30e4 : se4.getReg .x30 = BitVec.ofInt 64 (svpHi st flvl c) := by
    rw [hue4.get_eq (by decide), hue3.get_ne (by decide), hx10e2, hue3.get_ne (by decide), hx28e2, bv64_ofInt_add_nat]
    unfold svpHi; dsimp only [flvl]; rw [if_neg htop]
  obtain ⟨se5, re5, hpce5, hx5e5, hrge5, hmee5⟩ := exec_word_addr regions (slot := 309) (v := lvl) hpce4 (by decide) (by omega)
    dec_973 dec_974 dec_975 dec_976 dec_977 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hce4.1 hce4.2.2.1 hx20e4
  obtain ⟨se6, re6, hpce6, hrge6, hsde6⟩ := exec_sd (regions := regions) (addr := slotAddr s0 309 + 8 * lvl) hpce5 (by decide) dec_978
    (by rw [hx5e5, add_sext_zero])
    (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
    (hv.limb_aligned 309 lvl) (hv.perm 309 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).2
  have hce6 := (hce4.of_regEqExcept2 hrge5 (by decide) (by decide)).of_regEq hrge6
  have hx20e6 : se6.getReg .x20 = word lvl := by rw [hrge6 .x20, hrge5 .x20 (by decide) (by decide), hx20e4]
  have hx23e6 : se6.getReg .x23 = word bestN.toNat := by rw [hrge6 .x23, hrge5 .x23 (by decide) (by decide), hx23e4]
  obtain ⟨se7, re7, hpce7, hx5e7, hrge7, hmee7⟩ := exec_word_addr regions (slot := 310) (v := lvl) hpce6 (by decide) (by omega)
    dec_979 dec_980 dec_981 dec_982 dec_983 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hce6.1 hce6.2.2.1 hx20e6
  obtain ⟨se8, re8, hpce8, hrge8, hsde8⟩ := exec_sd (regions := regions) (addr := slotAddr s0 310 + 8 * lvl) hpce7 (by decide) dec_984
    (by rw [hx5e7, add_sext_zero])
    (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
    (hv.limb_aligned 310 lvl) (hv.perm 310 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).2
  have hmeme5_s : ∀ a, se5.getMem a = s.getMem a := fun a => by rw [hmee5, hue4.2, hue3.2, hue2.2, hmee1]
  have hmeme6 : SVPMemInv s0 basis0 st se6 bestV bestN (fun i => if i = lvl then svpLo st flvl c else c i) hi :=
    (hmem.of_memEq hmeme5_s).update_c_word hv hk12 hlvl (fun a => by
      rw [hsde6 a, hrge5 .x29 (by decide) (by decide), hx29e4])
  have hmeme8 : SVPMemInv s0 basis0 st se8 bestV bestN
      (fun i => if i = lvl then svpLo st flvl c else c i)
      (fun i => if i = lvl then svpHi st flvl c else hi i) :=
    (hmeme6.of_memEq hmee7).update_hi_word hv hk12 hlvl (fun a => by
      rw [hsde8 a, hrge7 .x30 (by decide) (by decide), hrge6 .x30, hrge5 .x30 (by decide) (by decide), hx30e4])
  have hms_e6 : MemOnlySlot s0 309 se5 se6 := fun a ha => by rw [hsde6 a, if_neg (ha lvl (by unfold LIMBS; omega))]
  have hms_e8 : MemOnlySlot s0 310 se7 se8 := fun a ha => by rw [hsde8 a, if_neg (ha lvl (by unfold LIMBS; omega))]
  have rAll := re1.thenDo re2 |>.thenDo re3 |>.thenDo re4 |>.thenDo re5 |>.thenDo re6 |>.thenDo re7 |>.thenDo re8
  exact ⟨se8, rAll.mono (by omega) (by omega), hpce8,
    (hce6.of_regEqExcept2 hrge7 (by decide) (by decide)).of_regEq hrge8,
    by rw [hrge8 .x20, hrge7 .x20 (by decide) (by decide), hx20e6],
    by rw [hrge8 .x23, hrge7 .x23 (by decide) (by decide), hx23e6],
    ((MemOnlyScratch.of_memEq hmeme5_s).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms_e6)).trans
      ((MemOnlyScratch.of_memEq hmee7).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms_e8)),
    hmeme8⟩

private theorem svp_c0_loop_spec {regions : MemoryRegions} {s0 k : Nat}
    {st : LLLState k} {c : Nat → Int}
    (hv : ScratchValid s0 regions) (hk2 : 2 ≤ k) (hk12 : k ≤ 12) :
    let f0 : Fin k := ⟨0, by omega⟩
    ∀ (rem l : Nat) {sC : State} (acc : Int),
      1 ≤ rem → 1 ≤ l → l + rem = k →
      sC.pc = pcAt 899 →
      sC.getReg .x5 = word (slotAddr s0 (144 + 12 * l)) →
      sC.getReg .x7 = word (slotAddr s0 309 + 8 * l) →
      sC.getReg .x28 = BitVec.ofInt 64 acc →
      sC.getReg .x30 = word (slotAddr s0 309 + 8 * k) →
      StateMatchesLLL s0 k sC st →
      (∀ idx < k, sC.getMem (word (slotAddr s0 309 + 8 * idx)) = BitVec.ofInt 64 (c idx)) →
      ∃ sL, BoundedRuns regions RiscvArtifact.image sC sL (7 * rem) (8 * rem) ∧
        sL.pc = pcAt 906 ∧
        sL.getReg .x28 = BitVec.ofInt 64 (acc + ∑ r : Fin k, if l ≤ r.val then c r.val * st.lam r f0 else 0) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → sL.getReg r = sC.getReg r) ∧
        (∀ a, sL.getMem a = sC.getMem a) := by
  intro f0 rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem ih =>
    intro l sC acc _ hl1 hlr hpcC hx5C hx7C hx28C hx30C hlllC hcC
    have hlk : l < k := by omega
    let lfin : Fin k := ⟨l, hlk⟩
    -- 899: ld x6, 0(x5) (lam[l][0]); 900: ld x29, 0(x7) (c[l])
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_ld (regions := regions) (addr := slotAddr s0 (144 + 12 * l)) hpcC (by decide) dec_899
      (by rw [hx5C, add_sext_zero])
      (by have := hv.limb_inMem (slot := 144 + 12 * l) (by unfold NUM_SLOTS; omega) (j := 0) (by decide); simpa using this)
      (by have := hv.limb_aligned (144 + 12 * l) 0; simpa using this)
      (by have := (hv.perm (144 + 12 * l) (by unfold NUM_SLOTS; omega) 0 (by decide)).1; simpa using this)
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld (regions := regions) (addr := slotAddr s0 309 + 8 * l) hpc1 (by decide) dec_900
      (by rw [hu1.get_ne (by decide), hx7C, add_sext_zero])
      (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 309 l) (hv.perm 309 (by unfold NUM_SLOTS; omega) l (by unfold LIMBS; omega)).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mul (regions := regions) hpc2 (by decide) dec_901
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_add (regions := regions) hpc3 (by decide) dec_902
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_903
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_addi (regions := regions) hpc5 (by decide) dec_904
    obtain ⟨s7, r7, hpc7, hrg7, hme7⟩ := exec_bne (regions := regions) (tgtIdx := 899) hpc6 (by decide) dec_905 (by decide)
    have hmem7_C : ∀ a, s7.getMem a = sC.getMem a := fun a => by rw [hme7, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
    have hreg7_C : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s7.getReg r = sC.getReg r := by
      intro r h5 h6 h7 h28 h29
      rw [hrg7 r, hu6.get_ne h7, hu5.get_ne h5, hu4.get_ne h28, hu3.get_ne h6, hu2.get_ne h29, hu1.get_ne h6]
    have hx6_1 : s1.getReg .x6 = BitVec.ofInt 64 (st.lam lfin f0) := by
      rw [hu1.get_eq (by decide)]
      have hL := hlllC.match_lam lfin f0 (by change 0 < l; omega)
      simp only [f0, Nat.add_zero] at hL
      rw [← hL]; exact readS20_low_limb_uncond sC.getMem _
    have hx29_2 : s2.getReg .x29 = BitVec.ofInt 64 (c l) := by
      rw [hu2.get_eq (by decide), hu1.2]; exact hcC l hlk
    have hx6_3 : s3.getReg .x6 = BitVec.ofInt 64 (c l * st.lam lfin f0) := by
      rw [hu3.get_eq (by decide), hu2.get_ne (by decide), hx6_1, hx29_2, bv64_ofInt_mul, mul_comm]
    have hx28_7 : s7.getReg .x28 = BitVec.ofInt 64 (acc + c l * st.lam lfin f0) := by
      rw [hrg7 .x28, hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_eq (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx28C, hx6_3, bv64_ofInt_add]
    have hx5_7 : s7.getReg .x5 = word (slotAddr s0 (144 + 12 * (l + 1))) := by
      rw [hrg7 .x5, hu6.get_ne (by decide), hu5.get_eq (by decide),
          hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx5C, show signExtend12 (1920#12) = word 1920 from rfl, word_add_nat]
      exact congrArg word (by unfold slotAddr SLOT_BYTES; ring)
    have hx7_6 : s6.getReg .x7 = word (slotAddr s0 309 + 8 * (l + 1)) := by
      rw [hu6.get_eq (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide),
          hx7C, show signExtend12 (8#12) = word 8 from rfl, word_add_nat]
      exact congrArg word (by omega)
    have hx30_6 : s6.getReg .x30 = word (slotAddr s0 309 + 8 * k) := by
      rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx30C]
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
    cases rem with
    | zero =>
      have hl1k : l + 1 = k := by omega
      rw [if_neg (not_not.mpr (by rw [hx7_6, hx30_6, hl1k]))] at hpc7
      have hsum : (∑ r : Fin k, if l ≤ r.val then c r.val * st.lam r f0 else 0) = c l * st.lam lfin f0 := by
        rw [Finset.sum_eq_single lfin]
        · simp [lfin]
        · intro r _ hne; rw [if_neg]; intro hle; have := r.isLt
          exact hne (Fin.ext (by dsimp only [lfin]; omega))
        · intro h; exact absurd (Finset.mem_univ lfin) h
      exact ⟨s7, rstep.mono (by omega) (by omega), hpc7, by rw [hx28_7, hsum], hreg7_C, hmem7_C⟩
    | succ rem' =>
      have hne : s6.getReg .x7 ≠ s6.getReg .x30 := by
        rw [hx7_6, hx30_6]
        exact slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
          (by unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr (by omega))
      rw [if_pos hne] at hpc7
      obtain ⟨sL, rrest, hpcL, hx28L, hregL, hmemL⟩ :=
        ih (l + 1) (acc + c l * st.lam lfin f0) (by omega) (by omega) (by omega) hpc7
          hx5_7 ((hrg7 .x7).trans hx7_6) hx28_7 ((hrg7 .x30).trans hx30_6)
          (hlllC.of_memEq hmem7_C) (fun idx hidx => (hmem7_C _).trans (hcC idx hidx))
      have hsum_eq : acc + c l * st.lam lfin f0 + (∑ r : Fin k, if l + 1 ≤ r.val then c r.val * st.lam r f0 else 0) =
          acc + ∑ r : Fin k, if l ≤ r.val then c r.val * st.lam r f0 else 0 := by
        have hsplit : ∀ r : Fin k, (if l ≤ r.val then c r.val * st.lam r f0 else 0) =
            (if r = lfin then c l * st.lam lfin f0 else 0) +
            (if l + 1 ≤ r.val then c r.val * st.lam r f0 else 0) := by
          intro r
          by_cases hr : r = lfin
          · subst hr; simp [lfin]
          · have hne_v : r.val ≠ l := fun h => hr (Fin.ext h)
            by_cases hge : l ≤ r.val
            · rw [if_pos hge, if_neg hr, zero_add, if_pos (by omega)]
            · rw [if_neg hge, if_neg hr, zero_add, if_neg (by omega)]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      exact ⟨sL, (rstep.thenDo rrest).mono (by omega) (by omega), hpcL,
        by rw [hx28L, hsum_eq],
        fun r h5 h6 h7 h28 h29 => (hregL r h5 h6 h7 h28 h29).trans (hreg7_C r h5 h6 h7 h28 h29),
        fun a => (hmemL a).trans (hmem7_C a)⟩

theorem svp_center_spec {regions : MemoryRegions} {s0 k outBase inBase lvl : Nat}
    {basis0 : Basis k} {st : LLLState k} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int}
    (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hinv : LLLInv basis0 k st)
    (hlvl : lvl < k) (hbox : InBoxAbove st (lvl + 1) c)
    {s : State} (hpc : s.pc = pcAt 867) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word lvl) (hx23 : s.getReg .x23 = word bestN.toNat)
    (hmem : SVPMemInv s0 basis0 st s bestV bestN c hi) :
    let flvl : Fin k := ⟨lvl, hlvl⟩
    let budget := if lvl = 0 then C_SVP_ENTER_0 else C_SVP_ENTER
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' budget budget ∧
      s'.pc = pcAt 985 ∧ CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word lvl ∧ s'.getReg .x23 = word bestN.toNat ∧
      MemOnlyScratch s0 s s' ∧
      SVPMemInv s0 basis0 st s' bestV bestN
        (fun i => if i = lvl then svpLo st flvl c else c i)
        (fun i => if i = lvl then svpHi st flvl c else hi i) := by
  intro flvl budget
  -- 867: addi x5, x9, -1; 868: bne x20, x5, 888
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_867
  obtain ⟨s2, r2, hpc2, hrg2, hme2⟩ := exec_bne (regions := regions) (tgtIdx := 888) hpc1 (by decide) dec_868 (by decide)
  have hx5_1 : s1.getReg .x5 = word (k - 1) := by
    rw [hu1.get_eq (by decide), hc.2.2.2.1, show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hk1]
  have hx20_1 : s1.getReg .x20 = word lvl := by rw [hu1.get_ne (by decide), hx20]
  have hc2 := (hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regEq hrg2
  have hx20_2 : s2.getReg .x20 = word lvl := (hrg2 .x20).trans hx20_1
  have hx23_2 : s2.getReg .x23 = word bestN.toNat := by rw [hrg2 .x23, hu1.get_ne (by decide), hx23]
  have hmem2_s : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hme2, hu1.2]
  by_cases htop : lvl + 1 = k
  · -- Top level `lvl = k - 1`: `869..887` -> `985`
    have heq_w : s1.getReg .x20 = s1.getReg .x5 := by rw [hx20_1, hx5_1, show k - 1 = lvl by omega]
    rw [if_neg (not_not.mpr heq_w)] at hpc2
    obtain ⟨s3, r3, hpc3, hx5_3, hrg3, hme3⟩ := exec_word_addr regions (slot := 309) (v := lvl) hpc2 (by decide) (by omega)
      dec_869 dec_870 dec_871 dec_872 dec_873 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc2.1 hc2.2.2.1 hx20_2
    obtain ⟨s4, r4, hpc4, hrg4, hsd4⟩ := exec_sd (regions := regions) (addr := slotAddr s0 309 + 8 * lvl) hpc3 (by decide) dec_874
      (by rw [hx5_3, add_sext_zero])
      (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 309 lvl) (hv.perm 309 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).2
    have hc4 := (hc2.of_regEqExcept2 hrg3 (by decide) (by decide)).of_regEq hrg4
    have hx20_4 : s4.getReg .x20 = word lvl := by rw [hrg4 .x20, hrg3 .x20 (by decide) (by decide), hx20_2]
    have hx23_4 : s4.getReg .x23 = word bestN.toNat := by rw [hrg4 .x23, hrg3 .x23 (by decide) (by decide), hx23_2]
    obtain ⟨s5, r5, hpc5, hx5_5, hrg5, hme5⟩ := exec_word_addr regions (slot := 311) (v := lvl) hpc4 (by decide) (by omega)
      dec_875 dec_876 dec_877 dec_878 dec_879 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc4.1 hc4.2.2.1 hx20_4
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_ld (regions := regions) (addr := slotAddr s0 311 + 8 * lvl) hpc5 (by decide) dec_880
      (by rw [hx5_5, add_sext_zero])
      (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 311 lvl) (hv.perm 311 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).1
    have hc6 := (hc4.of_regEqExcept2 hrg5 (by decide) (by decide)).of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_6 : s6.getReg .x20 = word lvl := by rw [hu6.get_ne (by decide), hrg5 .x20 (by decide) (by decide), hx20_4]
    have hx23_6 : s6.getReg .x23 = word bestN.toNat := by rw [hu6.get_ne (by decide), hrg5 .x23 (by decide) (by decide), hx23_4]
    obtain ⟨s7, r7, hpc7, hx5_7, hrg7, hme7⟩ := exec_word_addr regions (slot := 310) (v := lvl) hpc6 (by decide) (by omega)
      dec_881 dec_882 dec_883 dec_884 dec_885 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc6.1 hc6.2.2.1 hx20_6
    obtain ⟨s8, r8, hpc8, hrg8, hsd8⟩ := exec_sd (regions := regions) (addr := slotAddr s0 310 + 8 * lvl) hpc7 (by decide) dec_886
      (by rw [hx5_7, add_sext_zero])
      (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 310 lvl) (hv.perm 310 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).2
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_jal (regions := regions) (tgtIdx := 985) hpc8 (by decide) dec_887 (by decide)
    have hlo_eq : svpLo st flvl c = 0 := by unfold svpLo; dsimp only [flvl]; rw [if_pos htop]
    have hhi_eq : svpHi st flvl c = (R_val lvl : Int) := by unfold svpHi; dsimp only [flvl]; rw [if_pos htop]
    have hmem4 : SVPMemInv s0 basis0 st s4 bestV bestN (fun i => if i = lvl then svpLo st flvl c else c i) hi :=
      ((hmem.of_memEq hmem2_s).of_memEq hme3).update_c_word hv hk12 hlvl (fun a => by rw [hsd4 a, hlo_eq]; rfl)
    have hx6_7 : s7.getReg .x6 = BitVec.ofInt 64 (svpHi st flvl c) := by
      rw [hrg7 .x6 (by decide) (by decide), hu6.get_eq (by decide), hme5, hmem4.R_ok lvl (by omega), hhi_eq, bv64_ofInt_nat]
    have hmem9 : SVPMemInv s0 basis0 st s9 bestV bestN
        (fun i => if i = lvl then svpLo st flvl c else c i)
        (fun i => if i = lvl then svpHi st flvl c else hi i) :=
      ((((hmem4.of_memEq hme5).of_memEq hu6.2).of_memEq hme7).update_hi_word hv hk12 hlvl (fun a => by
        rw [hsd8 a, hx6_7])).of_memEq hu9.2
    have hms4 : MemOnlySlot s0 309 s3 s4 := fun a ha => by rw [hsd4 a, if_neg (ha lvl (by unfold LIMBS; omega))]
    have hms8 : MemOnlySlot s0 310 s7 s8 := fun a ha => by rw [hsd8 a, if_neg (ha lvl (by unfold LIMBS; omega))]
    have hmsAll : MemOnlyScratch s0 s s9 :=
      ((((((MemOnlyScratch.of_memEq hmem2_s).trans (MemOnlyScratch.of_memEq hme3)).trans
        (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms4)).trans
        (MemOnlyScratch.of_memEq (fun a => by rw [hme7, hu6.2, hme5]))).trans
        (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms8)).trans (MemOnlyScratch.of_memEq hu9.2))
    have rAll := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
    have hbud : 30 ≤ budget := by dsimp only [budget]; split_ifs <;> [unfold C_SVP_ENTER_0; unfold C_SVP_ENTER] <;> omega
    exact ⟨s9, rAll.mono (by omega) (by omega), hpc9,
      ((hc6.of_regEqExcept2 hrg7 (by decide) (by decide)).of_regEq hrg8).of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [hu9.get_ne (by decide), hrg8 .x20, hrg7 .x20 (by decide) (by decide), hx20_6],
      by rw [hu9.get_ne (by decide), hrg8 .x23, hrg7 .x23 (by decide) (by decide), hx23_6],
      hmsAll, hmem9⟩
  · -- Non-top level `lvl + 1 < k`: at PC `888` (`bne x20, x0, 921`)
    have hlvl_lt : lvl + 1 < k := by omega
    have hne_w : s1.getReg .x20 ≠ s1.getReg .x5 := by
      rw [hx20_1, hx5_1]; intro heq
      have h := congrArg BitVec.toNat heq
      unfold word at h; simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (by omega : lvl < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)] at h; omega
    rw [if_pos hne_w] at hpc2
    obtain ⟨s3, r3, hpc3, hrg3, hme3⟩ := exec_bne (regions := regions) (tgtIdx := 921) hpc2 (by decide) dec_888 (by decide)
    have hc3 := hc2.of_regEq hrg3
    have hx20_3 : s3.getReg .x20 = word lvl := (hrg3 .x20).trans hx20_2
    have hx23_3 : s3.getReg .x23 = word bestN.toNat := (hrg3 .x23).trans hx23_2
    have hmem3_s : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hme3, hmem2_s]
    by_cases hlvl0 : lvl = 0
    · -- Fast 64-bit path for `lvl = 0` (`889..920` -> `965` -> `985`)
      subst hlvl0
      rw [if_neg (not_not.mpr (by rw [hx20_2]; rfl))] at hpc3
      have hk2 : 2 ≤ k := by omega
      obtain ⟨hd1_pos, hd1_le, _, _, _, hfull0⟩ := svp_center0_reg64_bounds hk2 hk12 hinv hbox
      -- 889..898: x28=0, x5=slotAddr 156, x7=slotAddr 309+8, x30=slotAddr 309+8*k
      obtain ⟨sa1, ra1, hpca1, hua1⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_889
      obtain ⟨sa2, ra2, hpca2, hua2⟩ := exec_slot_addr regions 156 hpca1 (by decide) dec_890 dec_891 dec_892 (by decide)
        (by rw [hua1.get_ne (by decide), hc3.1]) (by rw [hua1.get_ne (by decide), hc3.2.2.1]) (by decide) (by decide) (by decide)
      obtain ⟨sa3, ra3, hpca3, hua3⟩ := exec_slot_addr regions 309 hpca2 (by decide) dec_893 dec_894 dec_895 (by decide)
        (by rw [hua2.get_ne (by decide), hua1.get_ne (by decide), hc3.1])
        (by rw [hua2.get_ne (by decide), hua1.get_ne (by decide), hc3.2.2.1]) (by decide) (by decide) (by decide)
      obtain ⟨sa4, ra4, hpca4, hua4⟩ := exec_slli (regions := regions) hpca3 (by decide) dec_896
      obtain ⟨sa5, ra5, hpca5, hua5⟩ := exec_add (regions := regions) hpca4 (by decide) dec_897
      obtain ⟨sa6, ra6, hpca6, hua6⟩ := exec_addi (regions := regions) hpca5 (by decide) dec_898
      have hmema6_s : ∀ a, sa6.getMem a = s.getMem a := fun a => by
        rw [hua6.2, hua5.2, hua4.2, hua3.2, hua2.2, hua1.2, hmem3_s]
      have hca6 := (((((hc3.of_regUpdate hua1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx30_a6 : sa6.getReg .x30 = word (slotAddr s0 309 + 8 * k) := by
        rw [hua6.get_ne (by decide), hua5.get_eq (by decide), hua4.get_ne (by decide), hua3.get_eq (by decide),
            hua4.get_eq (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hc3.2.2.2.1]
        have hsh : word k <<< (3#6).toNat = word (8 * k) := by
          apply BitVec.eq_of_toNat_eq; unfold word
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : k * 2 ^ 3 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega
        rw [hsh, word_add_nat]
      obtain ⟨sL, rL, hpcL, hx28L, hregL, hmeL⟩ :=
        svp_c0_loop_spec (st := st) (c := c) hv hk2 hk12 (k - 1) 1 (0 : Int) (by omega) le_rfl (by omega) hpca6
          (by rw [hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide),
                  hua3.get_ne (by decide), hua2.get_eq (by decide)])
          (by rw [hua6.get_eq (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide),
                  hua3.get_eq (by decide), show signExtend12 (8#12) = word 8 from rfl, word_add_nat])
          (by rw [hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide),
                  hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_eq (by decide),
                  show s3.getReg .x0 = 0#64 from rfl]; rfl)
          hx30_a6 (hmem.lll.of_memEq hmema6_s) (fun idx hidx => (hmema6_s _).trans (hmem.c_ok idx hidx))
      have hsum0 : (0 : Int) + (∑ r : Fin k, if 1 ≤ r.val then c r.val * st.lam r ⟨0, by omega⟩ else 0) =
          svpCenterSum st flvl c := by
        rw [zero_add]; unfold svpCenterSum; apply Finset.sum_congr rfl; intro r _
        change (if 1 ≤ r.val then _ else _) = (if 0 < r.val then _ else _)
        split_ifs <;> [rfl; omega; omega; rfl]
      have hx28_S : sL.getReg .x28 = BitVec.ofInt 64 (svpCenterSum st flvl c) := by rw [hx28L, hsum0]
      have hmemL_s : ∀ a, sL.getMem a = s.getMem a := fun a => by rw [hmeL, hmema6_s]
      have hcL : CoreRegs s0 k outBase inBase sL :=
        ⟨(hregL .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hca6.1,
         (hregL .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hca6.2.1,
         (hregL .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hca6.2.2.1,
         (hregL .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hca6.2.2.2.1,
         (hregL .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hca6.2.2.2.2.1,
         (hregL .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hca6.2.2.2.2.2⟩
      have hx20L : sL.getReg .x20 = word 0 := by
        rw [hregL .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
            hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide),
            hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hx20_3]
      have hx23L : sL.getReg .x23 = word bestN.toNat := by
        rw [hregL .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
            hua6.get_ne (by decide), hua5.get_ne (by decide), hua4.get_ne (by decide),
            hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hx23_3]
      -- 906..913: load d[1], compute num = d[1] - 2*S, den = 2*d[1], blt x7, x0, 916
      obtain ⟨sb1, rb1, hpcb1, hub1⟩ := exec_slot_addr regions 289 hpcL (by decide) dec_906 dec_907 dec_908 (by decide)
        hcL.1 hcL.2.2.1 (by decide) (by decide) (by decide)
      obtain ⟨sb2, rb2, hpcb2, hub2⟩ := exec_ld (regions := regions) (addr := slotAddr s0 289) hpcb1 (by decide) dec_909
        (by rw [hub1.get_eq (by decide), add_sext_zero])
        (by have := hv.limb_inMem (slot := 289) (by unfold NUM_SLOTS; omega) (j := 0) (by decide); simpa using this)
        (by have := hv.limb_aligned 289 0; simpa using this)
        (by have := (hv.perm 289 (by unfold NUM_SLOTS; omega) 0 (by decide)).1; simpa using this)
      obtain ⟨sb3, rb3, hpcb3, hub3⟩ := exec_slli (regions := regions) hpcb2 (by decide) dec_910
      obtain ⟨sb4, rb4, hpcb4, hub4⟩ := exec_sub (regions := regions) hpcb3 (by decide) dec_911
      obtain ⟨sb5, rb5, hpcb5, hub5⟩ := exec_slli (regions := regions) hpcb4 (by decide) dec_912
      obtain ⟨sb6, rb6, hpcb6, hrgb6, hmeb6⟩ := exec_blt (regions := regions) (tgtIdx := 916) hpcb5 (by decide) dec_913 (by decide)
      have hmemb6_s : ∀ a, sb6.getMem a = s.getMem a := fun a => by
        rw [hmeb6, hub5.2, hub4.2, hub3.2, hub2.2, hub1.2, hmemL_s]
      have hcb6 := (((((hcL.of_regUpdate hub1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hub2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hub3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hub4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hub5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regEq hrgb6
      have hx20b6 : sb6.getReg .x20 = word 0 := by
        rw [hrgb6 .x20, hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide),
            hub2.get_ne (by decide), hub1.get_ne (by decide), hx20L]
      have hx23b6 : sb6.getReg .x23 = word bestN.toNat := by
        rw [hrgb6 .x23, hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide),
            hub2.get_ne (by decide), hub1.get_ne (by decide), hx23L]
      have hx6_b2 : sb2.getReg .x6 = BitVec.ofInt 64 (st.d 1) := by
        rw [hub2.get_eq (by decide), hub1.2, hmemL_s]
        have hd := hmem.lll.match_d 1 (by omega)
        rw [← hd]; exact readS20_low_limb_uncond s.getMem _
      set num : Int := st.d 1 - 2 * svpCenterSum st flvl c
      set den : Int := 2 * st.d 1
      have hnum_eq : 2 * (-svpCenterSum st flvl c) + st.d 1 = num := by dsimp only [num]; ring
      have hfull0_abs : -(2 : Int) ^ 59 ≤ svpCenterSum st flvl c ∧ svpCenterSum st flvl c ≤ (2 : Int) ^ 59 :=
        abs_le.mp hfull0
      have hnum_bnd : -(2 : Int) ^ 61 ≤ num ∧ num < (2 : Int) ^ 61 := by dsimp only [num]; omega
      have hden_bnd : 0 < den ∧ den ≤ (2 : Int) ^ 43 := by dsimp only [den]; omega
      have hx7_b5 : sb5.getReg .x7 = BitVec.ofInt 64 num := by
        rw [hub5.get_ne (by decide), hub4.get_eq (by decide), hub3.get_ne (by decide), hx6_b2,
            hub3.get_eq (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), hx28_S,
            bv64_ofInt_shl1, bv64_ofInt_sub]
      have hx6_b5 : sb5.getReg .x6 = BitVec.ofInt 64 den := by
        rw [hub5.get_eq (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hx6_b2, bv64_ofInt_shl1]
      have hslt_num : BitVec.slt (sb5.getReg .x7) (sb5.getReg .x0) = decide (num < 0) := by
        rw [hx7_b5, show sb5.getReg .x0 = BitVec.ofInt 64 0 from rfl]
        exact bv64_ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)
      -- Merge both branches (`num >= 0` vs `num < 0`) to `sd` at PC `965` with `x10 = BitVec.ofInt 64 (svpCenter st flvl c)`
      have hdiv_branch : ∃ sd, BoundedRuns regions RiscvArtifact.image sb6 sd 5 8 ∧
          sd.pc = pcAt 965 ∧ CoreRegs s0 k outBase inBase sd ∧
          sd.getReg .x20 = word 0 ∧ sd.getReg .x23 = word bestN.toNat ∧
          sd.getReg .x10 = BitVec.ofInt 64 (svpCenter st flvl c) ∧
          (∀ a, sd.getMem a = sb6.getMem a) := by
        by_cases hneg : num < 0
        · rw [if_pos (by rw [hslt_num, decide_eq_true hneg])] at hpcb6
          obtain ⟨sc1, rc1, hpcc1, huc1⟩ := exec_sub (regions := regions) hpcb6 (by decide) dec_916
          obtain ⟨sc2, rc2, hpcc2, huc2⟩ := exec_addi (regions := regions) hpcc1 (by decide) dec_917
          obtain ⟨sc3, rc3, hpcc3, huc3⟩ := exec_divu (regions := regions) hpcc2 (by decide) dec_918
          obtain ⟨sc4, rc4, hpcc4, huc4⟩ := exec_sub (regions := regions) hpcc3 (by decide) dec_919
          obtain ⟨sc5, rc5, hpcc5, huc5⟩ := exec_jal (regions := regions) (tgtIdx := 965) hpcc4 (by decide) dec_920 (by decide)
          have hx7_c2 : sc2.getReg .x7 = word (den - 1 - num).toNat := by
            rw [huc2.get_eq (by decide), huc1.get_eq (by decide), hrgb6 .x6, hx6_b5, hrgb6 .x7, hx7_b5,
                bv64_ofInt_sub, show signExtend12 (4095#12) = BitVec.ofInt 64 (-1) from rfl,
                bv64_ofInt_add, bv64_ofInt_nonneg_eq_word (by omega)]
            congr 1; omega
          have hx6_c2 : sc2.getReg .x6 = word den.toNat := by
            rw [huc2.get_ne (by decide), huc1.get_ne (by decide), hrgb6 .x6, hx6_b5, bv64_ofInt_nonneg_eq_word (by omega)]
          have hq_eq : -(((den - 1 - num).toNat / den.toNat : Nat) : Int) = num / den :=
            int_ediv_of_natDiv_neg hneg hden_bnd.1
          have hx10_c5 : sc5.getReg .x10 = BitVec.ofInt 64 (svpCenter st flvl c) := by
            rw [huc5.get_ne (by decide), huc4.get_eq (by decide), show sc3.getReg .x0 = BitVec.ofInt 64 0 from rfl,
                huc3.get_eq (by decide), hx7_c2, hx6_c2,
                rv64_divu_ofNat (by omega) (by omega) (by omega),
                bv64_ofInt_nat, bv64_ofInt_sub, zero_sub, hq_eq]
            unfold svpCenter rdivInt; dsimp only [flvl]
            change BitVec.ofInt 64 (num / den) = BitVec.ofInt 64 ((2 * (-svpCenterSum st flvl c) + st.d 1) / (2 * st.d 1))
            rw [hnum_eq]
          have hcc5 := ((((hcb6.of_regUpdate huc1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate huc2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate huc3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate huc4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate huc5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact ⟨sc5, (rc1.thenDo rc2 |>.thenDo rc3 |>.thenDo rc4 |>.thenDo rc5).mono (by omega) (by omega),
            hpcc5, hcc5,
            by rw [huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), huc1.get_ne (by decide), hx20b6],
            by rw [huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), huc1.get_ne (by decide), hx23b6],
            hx10_c5, fun a => by rw [huc5.2, huc4.2, huc3.2, huc2.2, huc1.2]⟩
        · rw [if_neg (by rw [hslt_num, decide_eq_false hneg]; decide)] at hpcb6
          obtain ⟨sc1, rc1, hpcc1, huc1⟩ := exec_divu (regions := regions) hpcb6 (by decide) dec_914
          obtain ⟨sc2, rc2, hpcc2, huc2⟩ := exec_jal (regions := regions) (tgtIdx := 965) hpcc1 (by decide) dec_915 (by decide)
          have hx7_b6 : sb6.getReg .x7 = word num.toNat := by
            rw [hrgb6 .x7, hx7_b5, bv64_ofInt_nonneg_eq_word (by omega)]
          have hx6_b6 : sb6.getReg .x6 = word den.toNat := by
            rw [hrgb6 .x6, hx6_b5, bv64_ofInt_nonneg_eq_word (by omega)]
          have hq_eq : ((num.toNat / den.toNat : Nat) : Int) = num / den :=
            int_ediv_of_natDiv_nonneg (by omega) hden_bnd.1
          have hx10_c2 : sc2.getReg .x10 = BitVec.ofInt 64 (svpCenter st flvl c) := by
            rw [huc2.get_ne (by decide), huc1.get_eq (by decide), hx7_b6, hx6_b6,
                rv64_divu_ofNat (by omega) (by omega) (by omega), bv64_ofInt_nat, hq_eq]
            unfold svpCenter rdivInt; dsimp only [flvl]
            change BitVec.ofInt 64 (num / den) = BitVec.ofInt 64 ((2 * (-svpCenterSum st flvl c) + st.d 1) / (2 * st.d 1))
            rw [hnum_eq]
          exact ⟨sc2, (rc1.thenDo rc2).mono (by omega) (by omega), hpcc2,
            (hcb6.of_regUpdate huc1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_regUpdate huc2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            by rw [huc2.get_ne (by decide), huc1.get_ne (by decide), hx20b6],
            by rw [huc2.get_ne (by decide), huc1.get_ne (by decide), hx23b6],
            hx10_c2, fun a => by rw [huc2.2, huc1.2]⟩
      obtain ⟨sd, rd, hpcd, hcd, hx20d, hx23d, hx10d, hmed⟩ := hdiv_branch
      have hmemd_s : ∀ a, sd.getMem a = s.getMem a := fun a => by rw [hmed, hmemb6_s]
      obtain ⟨sF, rF, hpcF, hcF, hx20F, hx23F, hmsF, hmemF⟩ :=
        svp_center_store_spec hv hk12 hlvl htop hpcd hcd hx20d hx23d hx10d (hmem.of_memEq hmemd_s)
      have rAll := r1.thenDo r2 |>.thenDo r3 |>.thenDo ra1 |>.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4
        |>.thenDo ra5 |>.thenDo ra6 |>.thenDo rL |>.thenDo rb1 |>.thenDo rb2 |>.thenDo rb3
        |>.thenDo rb4 |>.thenDo rb5 |>.thenDo rb6 |>.thenDo rd |>.thenDo rF
      exact ⟨sF, rAll.mono (by dsimp only [budget]; rw [if_pos rfl]; unfold C_SVP_ENTER_0; omega)
          (by dsimp only [budget]; rw [if_pos rfl]; unfold C_SVP_ENTER_0; omega),
        hpcF, hcF, hx20F, hx23F, (MemOnlyScratch.of_memEq hmemd_s).trans hmsF, hmemF⟩
    · -- General 10-limb path for `1 ≤ lvl < k - 1` (`921..964` -> `965` -> `985`)
      have hne0 : s2.getReg .x20 ≠ s2.getReg .x0 := by
        rw [hx20_2, show s2.getReg .x0 = word 0 from rfl]
        intro heq; have h := congrArg BitVec.toNat heq
        unfold word at h; simp only [BitVec.toNat_ofNat] at h
        rw [Nat.mod_eq_of_lt (by omega : lvl < 2 ^ 64)] at h; omega
      rw [if_pos hne0] at hpc3
      obtain ⟨_, hpartC, hfullC, hd_le, hd_pos, hcen_abs, _, _⟩ :=
        svp_center_intermediate_bounds hk12 hinv flvl hlvl_lt hbox
      -- 921..926: zeroN(301, 10) [1072]; x21 = lvl + 1
      obtain ⟨sa1, ra1, hpca1, hua1⟩ := exec_slot_addr regions 301 hpc3 (by decide) dec_921 dec_922 dec_923
        (by decide) hc3.1 hc3.2.2.1 (by decide) (by decide) (by decide)
      obtain ⟨sa2, ra2, hpca2, hua2⟩ := exec_addi (regions := regions) hpca1 (by decide) dec_924
      obtain ⟨sa3, ra3, hpca3, hua3⟩ := exec_jal (regions := regions) (tgtIdx := 1072) hpca2 (by decide) dec_925 (by decide)
      have hmema3_s : ∀ a, sa3.getMem a = s.getMem a := fun a => by rw [hua3.2, hua2.2, hua1.2, hmem3_s]
      have hca3 := ((hc3.of_regUpdate hua1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hua3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨sa4, ra4, hpca4, hlra4, hmsa4, _, _, h301_a4⟩ :=
        zeroN_spec hv (dstSlot := 301) (n := 10) (retIdx := 926) (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega) (by decide)
          hpca3 (hua3.get_eq (by decide))
          (by rw [hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_eq (by decide)])
          (by rw [hua3.get_ne (by decide), hua2.get_eq (by decide), show sa1.getReg .x0 = 0#64 from rfl]; rfl)
      obtain ⟨sa5, ra5, hpca5, hua5⟩ := exec_addi (regions := regions) hpca4 (by decide) dec_926
      have hca5 := (hca3.of_leaf hlra4).of_regUpdate hua5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx20_a5 : sa5.getReg .x20 = word lvl := by
        rw [hua5.get_ne (by decide), hlra4.2.2.2.2.2.2.1, hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hx20_3]
      have hx23_a5 : sa5.getReg .x23 = word bestN.toNat := by
        rw [hua5.get_ne (by decide), hlra4.2.2.2.2.2.2.2.2.2.1, hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hx23_3]
      have hx21_a5 : sa5.getReg .x21 = word (lvl + 1) := by
        rw [hua5.get_eq (by decide), hlra4.2.2.2.2.2.2.1, hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hx20_3, word_add_sext_one]
      have hmema5 : SVPMemInv s0 basis0 st sa5 bestV bestN c hi :=
        ((hmem.of_memEq hmema3_s).preserve_work_slot hv hk12 (by unfold isSVPWorkSlot; omega) hmsa4).of_memEq hua5.2
      have hms_s_a5 : MemOnlyScratch s0 s sa5 :=
        ((MemOnlyScratch.of_memEq hmema3_s).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hmsa4)).trans (MemOnlyScratch.of_memEq hua5.2)
      -- Loop (`927..945` -> `946`): `T0 += c[l] * lam[l][lvl]` for `l = lvl + 1 .. k - 1`
      have hcloop : ∀ (rem l : Nat) {sC : State}, l + rem = k → lvl < l →
          sC.pc = pcAt 927 → CoreRegs s0 k outBase inBase sC →
          sC.getReg .x20 = word lvl → sC.getReg .x23 = word bestN.toNat → sC.getReg .x21 = word l →
          SVPMemInv s0 basis0 st sC bestV bestN c hi →
          readSN 10 sC.getMem (slotAddr s0 301) =
            (∑ idx : Fin k, if lvl < idx.val ∧ idx.val < l then c idx.val * st.lam idx flvl else 0) →
          ∃ sL, BoundedRuns regions RiscvArtifact.image sC sL (195 * rem + 1) (219 * rem + 1) ∧
            sL.pc = pcAt 946 ∧ CoreRegs s0 k outBase inBase sL ∧
            sL.getReg .x20 = word lvl ∧ sL.getReg .x23 = word bestN.toNat ∧
            MemOnlyScratch s0 sC sL ∧ SVPMemInv s0 basis0 st sL bestV bestN c hi ∧
            readSN 10 sL.getMem (slotAddr s0 301) = svpCenterSum st flvl c := by
        intro rem
        induction rem with
        | zero =>
          intro l sC hlr _ hpcC hcC hx20C hx23C hx21C hmemC haccC
          obtain ⟨sb, rb, hpcb, hrgb, hmeb⟩ := exec_bge (regions := regions) (tgtIdx := 946) hpcC (by decide) dec_927 (by decide)
          have hge : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = false := by
            rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
          rw [if_pos hge] at hpcb
          have hfull : (∑ idx : Fin k, if lvl < idx.val ∧ idx.val < l then c idx.val * st.lam idx flvl else 0) =
              svpCenterSum st flvl c := by
            unfold svpCenterSum; apply Finset.sum_congr rfl; intro idx _
            have := idx.isLt; change (if lvl < idx.val ∧ idx.val < l then _ else _) = (if lvl < idx.val then _ else _)
            split_ifs <;> [rfl; omega; omega; rfl]
          exact ⟨sb, rb.mono (by omega) (by omega), hpcb, hcC.of_regEq hrgb,
            (hrgb .x20).trans hx20C, (hrgb .x23).trans hx23C, MemOnlyScratch.of_memEq hmeb,
            hmemC.of_memEq hmeb, (readSN_congr (fun _ _ => hmeb _)).trans (haccC.trans hfull)⟩
        | succ rem ih =>
          intro l sC hlr hl_gt hpcC hcC hx20C hx23C hx21C hmemC haccC
          have hlk : l < k := by omega
          let lfin : Fin k := ⟨l, hlk⟩
          obtain ⟨sb, rb, hpcb, hrgb, hmeb⟩ := exec_bge (regions := regions) (tgtIdx := 946) hpcC (by decide) dec_927 (by decide)
          have hlt : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = true := by
            rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [hlk]
          rw [if_neg (by rw [hlt]; decide)] at hpcb
          obtain ⟨sc, rc, hpcc, huc⟩ := exec_slot_addr regions 301 hpcb (by decide) dec_928 dec_929 dec_930
            (by decide) ((hrgb .x3).trans hcC.1) ((hrgb .x8).trans hcC.2.2.1) (by decide) (by decide) (by decide)
          obtain ⟨sd, rd, hpcd, hud⟩ := exec_mat144_addr regions (i := l) (j := lvl) hpcc (by decide)
            dec_931 dec_932 dec_933 dec_934 dec_935 (by decide) (by decide) (by decide) (by decide)
            (by rw [huc.get_ne (by decide), hrgb .x3, hcC.1])
            (by rw [huc.get_ne (by decide), hrgb .x4, hcC.2.1])
            (by rw [huc.get_ne (by decide), hrgb .x8, hcC.2.2.1])
            (by rw [huc.get_ne (by decide), hrgb .x21, hx21C])
            (by rw [huc.get_ne (by decide), hrgb .x20, hx20C])
          obtain ⟨se, re, hpce, hx5e, hrge, hmee⟩ := exec_word_addr regions (slot := 309) (v := l) hpcd (by decide) (by omega)
            dec_936 dec_937 dec_938 dec_939 dec_940 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by rw [hud.get_ne (by decide), huc.get_ne (by decide), hrgb .x3, hcC.1])
            (by rw [hud.get_ne (by decide), huc.get_ne (by decide), hrgb .x8, hcC.2.2.1])
            (by rw [hud.get_ne (by decide), huc.get_ne (by decide), hrgb .x21, hx21C])
          obtain ⟨sf, rf, hpcf, huf⟩ := exec_ld (regions := regions) (addr := slotAddr s0 309 + 8 * l) hpce (by decide) dec_941
            (by rw [hx5e, add_sext_zero])
            (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
            (hv.limb_aligned 309 l) (hv.perm 309 (by unfold NUM_SLOTS; omega) l (by unfold LIMBS; omega)).1
          obtain ⟨sg, rg, hpcg, hug⟩ := exec_addi (regions := regions) hpcf (by decide) dec_942
          obtain ⟨sh, rh, hpch, huh⟩ := exec_jal (regions := regions) (tgtIdx := 1106) hpcg (by decide) dec_943 (by decide)
          have hmemh_C : ∀ a, sh.getMem a = sC.getMem a := fun a => by rw [huh.2, hug.2, huf.2, hmee, hud.2, huc.2, hmeb]
          have hch := ((((((hcC.of_regEq hrgb).of_regUpdate huc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate hud (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regEqExcept2 hrge (by decide) (by decide))
            |>.of_regUpdate huf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate hug (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate huh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hc_abs : |c l| ≤ 12288 := inBoxAbove_c_abs_le hk12 hinv hbox lfin (by change lvl + 1 ≤ l; omega)
          have ha2h : sh.getReg .x12 = BitVec.ofInt 64 (c l) := by
            rw [huh.get_ne (by decide), hug.get_ne (by decide), huf.get_eq (by decide), hmee, hud.2, huc.2, hmeb]
            exact hmemC.c_ok l hlk
          obtain ⟨sj, rj, hpcj, hlrj, hmsj, hmodj⟩ :=
            mulN_i64_acc_spec hv (dstSlot := 301) (aSlot := 144 + 12 * l + lvl) (n := 10) (retIdx := 944) (c := c l)
              (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega) (by omega) (by unfold LIMBS; omega) (by decide)
              (by rw [abs_le] at hc_abs; omega) (by rw [abs_le] at hc_abs; omega)
              hpch (huh.get_eq (by decide))
              (by rw [huh.get_ne (by decide), hug.get_ne (by decide), huf.get_ne (by decide), hrge .x10 (by decide) (by decide), hud.get_ne (by decide), huc.get_eq (by decide)])
              (by rw [huh.get_ne (by decide), hug.get_ne (by decide), huf.get_ne (by decide), hrge .x11 (by decide) (by decide), hud.get_eq (by decide)])
              ha2h (by rw [huh.get_ne (by decide), hug.get_eq (by decide), show sf.getReg .x0 = 0#64 from rfl]; rfl)
          obtain ⟨sk, rk, hpck, huk⟩ := exec_addi (regions := regions) hpcj (by decide) dec_944
          obtain ⟨sm, rm, hpcm, hum⟩ := exec_jal (regions := regions) (tgtIdx := 927) hpck (by decide) dec_945 (by decide)
          have hmemm_j : ∀ a, sm.getMem a = sj.getMem a := fun a => by rw [hum.2, huk.2]
          have hcm := ((hch.of_leaf hlrj).of_regUpdate huk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            |>.of_regUpdate hum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hx20m : sm.getReg .x20 = word lvl := by
            rw [hum.get_ne (by decide), huk.get_ne (by decide), hlrj.2.2.2.2.2.2.1,
                huh.get_ne (by decide), hug.get_ne (by decide), huf.get_ne (by decide), hrge .x20 (by decide) (by decide),
                hud.get_ne (by decide), huc.get_ne (by decide), hrgb .x20, hx20C]
          have hx23m : sm.getReg .x23 = word bestN.toNat := by
            rw [hum.get_ne (by decide), huk.get_ne (by decide), hlrj.2.2.2.2.2.2.2.2.2.1,
                huh.get_ne (by decide), hug.get_ne (by decide), huf.get_ne (by decide), hrge .x23 (by decide) (by decide),
                hud.get_ne (by decide), huc.get_ne (by decide), hrgb .x23, hx23C]
          have hx21m : sm.getReg .x21 = word (l + 1) := by
            rw [hum.get_ne (by decide), huk.get_eq (by decide), hlrj.2.2.2.2.2.2.2.1,
                huh.get_ne (by decide), hug.get_ne (by decide), huf.get_ne (by decide), hrge .x21 (by decide) (by decide),
                hud.get_ne (by decide), huc.get_ne (by decide), hrgb .x21, hx21C, word_add_sext_one]
          have hlam_10 : readSN 10 sh.getMem (slotAddr s0 (144 + 12 * l + lvl)) = st.lam lfin flvl := by
            have hlam20 : readS20 sh.getMem (slotAddr s0 (144 + 12 * l + lvl)) = st.lam lfin flvl := by
              rw [readS20_congr (fun _ _ => hmemh_C _)]; exact hmemC.lll.match_lam lfin flvl (by change lvl < l; exact hl_gt)
            obtain ⟨_, _, _, hred, _, _, _⟩ := hinv.exists_gs
            have hlam_abs : |st.lam lfin flvl| ≤ (2 : Int) ^ 504 := by
              have h1 : 2 * |st.lam lfin flvl| ≤ st.d (lvl + 1) := hred lfin lfin.isLt flvl (by change lvl < l; exact hl_gt)
              have h2 : |st.lam lfin flvl| ≤ st.d (lvl + 1) := by have := abs_nonneg (st.lam lfin flvl); omega
              exact h2.trans hd_le
            have h504 : (2 : Int) ^ 504 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
            have ⟨hLlo, hLhi⟩ := abs_le.mp hlam_abs
            exact (readSN_eq_readS20 (n := 10) (by decide) (by decide) _ _
              (by rw [hlam20, show 64 * 10 - 1 = 639 from rfl]; exact (neg_le_neg (le_of_lt h504)).trans hLlo)
              (by rw [hlam20, show 64 * 10 - 1 = 639 from rfl]; exact lt_of_le_of_lt hLhi h504)).trans hlam20
          have hsum_step : (∑ idx : Fin k, if lvl < idx.val ∧ idx.val < l then c idx.val * st.lam idx flvl else 0) +
              c l * st.lam lfin flvl =
              ∑ idx : Fin k, if lvl < idx.val ∧ idx.val < l + 1 then c idx.val * st.lam idx flvl else 0 := by
            have hsplit : ∀ idx : Fin k, (if lvl < idx.val ∧ idx.val < l + 1 then c idx.val * st.lam idx flvl else 0) =
                (if lvl < idx.val ∧ idx.val < l then c idx.val * st.lam idx flvl else 0) +
                (if idx = lfin then c l * st.lam lfin flvl else 0) := by
              intro idx
              by_cases h1 : lvl < idx.val ∧ idx.val < l
              · rw [if_pos ⟨h1.1, by omega⟩, if_pos h1, if_neg (fun heq => by subst heq; dsimp only [lfin] at h1; omega), add_zero]
              · by_cases h2 : idx.val = l
                · have heq : idx = lfin := Fin.ext h2
                  rw [if_pos ⟨by omega, by omega⟩, if_neg h1, if_pos heq, zero_add, heq]
                · rw [if_neg (by omega), if_neg h1, if_neg (fun heq => h2 (congrArg Fin.val heq)), add_zero]
            simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hpart_abs := hpartC (l + 1)
          have h522 : (2 : Int) ^ 522 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
          have ⟨hpLo, hpHi⟩ := abs_le.mp hpart_abs
          have hacc_m : readSN 10 sm.getMem (slotAddr s0 301) =
              ∑ idx : Fin k, if lvl < idx.val ∧ idx.val < l + 1 then c idx.val * st.lam idx flvl else 0 := by
            rw [readSN_congr (fun _ _ => hmemm_j _), ← hsum_step]
            exact readSN_of_mulN_acc (n := 10) (by decide) hmodj
              ((readSN_congr (fun _ _ => hmemh_C _)).trans haccC) hlam_10
              (by rw [hsum_step, show 64 * 10 - 1 = 639 from rfl]; exact (neg_le_neg (le_of_lt h522)).trans hpLo)
              (by rw [hsum_step, show 64 * 10 - 1 = 639 from rfl]; exact lt_of_le_of_lt hpHi h522)
          obtain ⟨sL, rrest, hpcL, hcL, hx20L, hx23L, hmsL, hmemL, haccL⟩ :=
            ih (l + 1) (by omega) (by omega) hpcm hcm hx20m hx23m hx21m
              (((hmemC.of_memEq hmemh_C).preserve_work_slot hv hk12 (by unfold isSVPWorkSlot; omega) hmsj).of_memEq hmemm_j)
              hacc_m
          have hms_step : MemOnlyScratch s0 sC sm :=
            ((MemOnlyScratch.of_memEq hmemh_C).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hmsj)).trans (MemOnlyScratch.of_memEq hmemm_j)
          have rstep := rb.thenDo rc |>.thenDo rd |>.thenDo re |>.thenDo rf |>.thenDo rg |>.thenDo rh |>.thenDo rj |>.thenDo rk |>.thenDo rm
          exact ⟨sL, (rstep.thenDo rrest).mono (by omega) (by omega), hpcL, hcL, hx20L, hx23L, hms_step.trans hmsL, hmemL, haccL⟩
      obtain ⟨sL, rL, hpcL, hcL, hx20L, hx23L, hmsL, hmemL, haccL⟩ :=
        hcloop (k - (lvl + 1)) (lvl + 1) (by omega) (by omega) hpca5 hca5 hx20_a5 hx23_a5 hx21_a5 hmema5
          (by rw [readSN_congr (fun _ _ => hua5.2 _), h301_a4]; symm; apply Finset.sum_eq_zero; intro idx _; rw [if_neg (by omega)])
      -- 946..953: negN(301, 301, 10) [1090]
      obtain ⟨sn1, rn1, hpcn1, hun1⟩ := exec_slot_addr regions 301 hpcL (by decide) dec_946 dec_947 dec_948
        (by decide) hcL.1 hcL.2.2.1 (by decide) (by decide) (by decide)
      obtain ⟨sn2, rn2, hpcn2, hun2⟩ := exec_slot_addr regions 301 hpcn1 (by decide) dec_949 dec_950 dec_951
        (by decide) (by rw [hun1.get_ne (by decide), hcL.1]) (by rw [hun1.get_ne (by decide), hcL.2.2.1])
        (by decide) (by decide) (by decide)
      obtain ⟨sn3, rn3, hpcn3, hun3⟩ := exec_addi (regions := regions) hpcn2 (by decide) dec_952
      obtain ⟨sn4, rn4, hpcn4, hun4⟩ := exec_jal (regions := regions) (tgtIdx := 1090) hpcn3 (by decide) dec_953 (by decide)
      have hmemn4_L : ∀ a, sn4.getMem a = sL.getMem a := fun a => by rw [hun4.2, hun3.2, hun2.2, hun1.2]
      have hcn4 := (((hcL.of_regUpdate hun1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hun2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hun3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hun4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨sn5, rn5, hpcn5, hlrn5, hmsn5, hmodn5⟩ :=
        negN_spec hv (dstSlot := 301) (srcSlot := 301) (n := 10) (retIdx := 954)
          (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega) (by decide)
          hpcn4 (hun4.get_eq (by decide))
          (by rw [hun4.get_ne (by decide), hun3.get_ne (by decide), hun2.get_ne (by decide), hun1.get_eq (by decide)])
          (by rw [hun4.get_ne (by decide), hun3.get_ne (by decide), hun2.get_eq (by decide)])
          (by rw [hun4.get_ne (by decide), hun3.get_eq (by decide), show sn2.getReg .x0 = 0#64 from rfl]; rfl)
      have hcn5 := hcn4.of_leaf hlrn5
      have hx20n5 : sn5.getReg .x20 = word lvl := by
        rw [hlrn5.2.2.2.2.2.2.1, hun4.get_ne (by decide), hun3.get_ne (by decide), hun2.get_ne (by decide), hun1.get_ne (by decide), hx20L]
      have hx23n5 : sn5.getReg .x23 = word bestN.toNat := by
        rw [hlrn5.2.2.2.2.2.2.2.2.2.1, hun4.get_ne (by decide), hun3.get_ne (by decide), hun2.get_ne (by decide), hun1.get_ne (by decide), hx23L]
      have hmemn5 : SVPMemInv s0 basis0 st sn5 bestV bestN c hi :=
        (hmemL.of_memEq hmemn4_L).preserve_work_slot hv hk12 (by unfold isSVPWorkSlot; omega) hmsn5
      have hneg_eq : readSN 10 sn5.getMem (slotAddr s0 301) = -svpCenterSum st flvl c := by
        have h522 : (2 : Int) ^ 522 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
        have ⟨hfcLo, hfcHi⟩ := abs_le.mp hfullC
        exact readSN_of_negN (n := 10) (by decide) hmodn5 ((readSN_congr (fun _ _ => hmemn4_L _)).trans haccL)
          (by rw [show 64 * 10 - 1 = 639 from rfl]; exact (neg_le_neg (le_of_lt h522)).trans (neg_le_neg hfcHi))
          (by rw [show 64 * 10 - 1 = 639 from rfl]; exact lt_of_le_of_lt (neg_le.mp hfcLo) h522)
      -- 954..964: rdiv10_small(301, 288 + (lvl + 1), 302) [1145] -> returns PC `965`
      obtain ⟨sd1, rd1, hpcd1, hud1⟩ := exec_slot_addr regions 301 hpcn5 (by decide) dec_954 dec_955 dec_956
        (by decide) hcn5.1 hcn5.2.2.1 (by decide) (by decide) (by decide)
      obtain ⟨sd2, rd2, hpcd2, hud2⟩ := exec_addi (regions := regions) hpcd1 (by decide) dec_957
      obtain ⟨sd3, rd3, hpcd3, hud3⟩ := exec_slot_plus_reg regions (base := 288) (v := lvl + 1) hpcd2 (by decide)
        dec_958 dec_959 dec_960 (by decide) (by decide) (by decide) (by decide)
        (by rw [hud2.get_ne (by decide), hud1.get_ne (by decide), hcn5.1])
        (by rw [hud2.get_ne (by decide), hud1.get_ne (by decide), hcn5.2.2.1])
        (by rw [hud2.get_eq (by decide), hud1.get_ne (by decide), hx20n5, word_add_sext_one])
      obtain ⟨sd4, rd4, hpcd4, hud4⟩ := exec_slot_addr regions 302 hpcd3 (by decide) dec_961 dec_962 dec_963
        (by decide) (by rw [hud3.get_ne (by decide), hud2.get_ne (by decide), hud1.get_ne (by decide), hcn5.1])
        (by rw [hud3.get_ne (by decide), hud2.get_ne (by decide), hud1.get_ne (by decide), hcn5.2.2.1])
        (by decide) (by decide) (by decide)
      obtain ⟨sd5, rd5, hpcd5, hud5⟩ := exec_jal (regions := regions) (tgtIdx := 1145) hpcd4 (by decide) dec_964 (by decide)
      have hmemd5_n5 : ∀ a, sd5.getMem a = sn5.getMem a := fun a => by rw [hud5.2, hud4.2, hud3.2, hud2.2, hud1.2]
      have hcd5 := ((((hcn5.of_regUpdate hud1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hud2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hud3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hud4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hud5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have ha_d5 : readSN 10 sd5.getMem (slotAddr s0 301) = -svpCenterSum st flvl c :=
        (readSN_congr (fun _ _ => hmemd5_n5 _)).trans hneg_eq
      have hb_d5 : readSN 10 sd5.getMem (slotAddr s0 (288 + (lvl + 1))) = st.d (lvl + 1) := by
        have h20 : readS20 sd5.getMem (slotAddr s0 (288 + (lvl + 1))) = st.d (lvl + 1) := by
          rw [readS20_congr (fun _ _ => hmemd5_n5 _)]; exact hmemn5.lll.match_d (lvl + 1) (by omega)
        have h504 : (2 : Int) ^ 504 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
        have h639_pos : (0 : Int) < (2 : Int) ^ 639 := pow_pos (by decide) 639
        exact (readSN_eq_readS20 (n := 10) (by decide) (by decide) _ _
          (by rw [h20, show 64 * 10 - 1 = 639 from rfl]; exact le_trans (by omega) (le_of_lt hd_pos))
          (by rw [h20, show 64 * 10 - 1 = 639 from rfl]; exact lt_of_le_of_lt hd_le h504)).trans h20
      have h522_le : (2 : Int) ^ 522 ≤ (2 : Int) ^ 523 := pow_le_pow_right₀ (by decide) (by decide)
      have hcen_bounds := abs_le.mp hcen_abs
      obtain ⟨sd6, rd6, hpcd6, hlrd6, hmsd6, hx10_d6⟩ :=
        rdiv10_small_spec hv (aSlot := 301) (bSlot := 288 + (lvl + 1)) (tmpSlot := 302) (retIdx := 965)
          (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
          (by omega) (by decide) (by omega) (by decide)
          (by rw [hb_d5]; exact hd_pos) (by rw [hb_d5]; exact hd_le)
          (by rw [ha_d5, abs_neg]; exact hfullC.trans h522_le)
          (by rw [ha_d5, hb_d5]; change -((2 : Int) ^ 15) ≤ svpCenter st flvl c; omega)
          (by rw [ha_d5, hb_d5]; change svpCenter st flvl c < (2 : Int) ^ 15; omega)
          hpcd5 (hud5.get_eq (by decide))
          (by rw [hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hud1.get_eq (by decide)])
          (by rw [hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_eq (by decide)])
          (by rw [hud5.get_ne (by decide), hud4.get_eq (by decide)])
      have hx10_cen : sd6.getReg .x10 = BitVec.ofInt 64 (svpCenter st flvl c) := by
        rw [hx10_d6, ha_d5, hb_d5]; rfl
      have hcd6 := hcd5.of_leaf hlrd6
      have hx20d6 : sd6.getReg .x20 = word lvl := by
        rw [hlrd6.2.2.2.2.2.2.1, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide),
            hud2.get_ne (by decide), hud1.get_ne (by decide), hx20n5]
      have hx23d6 : sd6.getReg .x23 = word bestN.toNat := by
        rw [hlrd6.2.2.2.2.2.2.2.2.2.1, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide),
            hud2.get_ne (by decide), hud1.get_ne (by decide), hx23n5]
      have hmemd6 : SVPMemInv s0 basis0 st sd6 bestV bestN c hi :=
        (hmemn5.of_memEq hmemd5_n5).preserve_work_slots hv hk12
          (by intro sl hsl; simp at hsl; rcases hsl with rfl | rfl <;> unfold isSVPWorkSlot <;> omega) hmsd6
      obtain ⟨sF, rF, hpcF, hcF, hx20F, hx23F, hmsF, hmemF⟩ :=
        svp_center_store_spec hv hk12 hlvl htop hpcd6 hcd6 hx20d6 hx23d6 hx10_cen hmemd6
      have hmsAll : MemOnlyScratch s0 s sF :=
        ((((((hms_s_a5.trans hmsL).trans (MemOnlyScratch.of_memEq hmemn4_L)).trans
          (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hmsn5)).trans
          (MemOnlyScratch.of_memEq hmemd5_n5)).trans
          (MemOnlyScratch.of_slots (by intro sl hsl; simp at hsl; rcases hsl with rfl | rfl <;> unfold NUM_SLOTS <;> omega) hmsd6)).trans
          hmsF)
      have rAll := r1.thenDo r2 |>.thenDo r3 |>.thenDo ra1 |>.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo rL
        |>.thenDo rn1 |>.thenDo rn2 |>.thenDo rn3 |>.thenDo rn4 |>.thenDo rn5
        |>.thenDo rd1 |>.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rF
      exact ⟨sF, rAll.mono (by dsimp only [budget]; rw [if_neg hlvl0]; unfold C_SVP_ENTER; omega)
          (by dsimp only [budget]; rw [if_neg hlvl0]; unfold C_SVP_ENTER; omega),
        hpcF, hcF, hx20F, hx23F, hmsAll, hmemF⟩

-- ============================================================================
-- 4. Next-Step `svp_next_step_spec` (`1037..1055`) & Full DFS `svp_enter_spec`
-- ============================================================================

private theorem svp_next_step_spec {regions : MemoryRegions} {s0 k outBase inBase lvl : Nat}
    {basis0 : Basis k} {st : LLLState k} {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12) (hlvl : lvl < k)
    (hc_small : |c lvl| ≤ 100000) (hhi_small : |hi lvl| ≤ 100000)
    {s : State} (hpc : s.pc = pcAt 1037) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word lvl) (hx23 : s.getReg .x23 = word bestN.toNat)
    (hmem : SVPMemInv s0 basis0 st s bestV bestN c hi) :
    if c lvl < hi lvl then
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' 25 25 ∧
        s'.pc = pcAt 985 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word lvl ∧ s'.getReg .x23 = word bestN.toNat ∧
        MemOnlyScratch s0 s s' ∧
        SVPMemInv s0 basis0 st s' bestV bestN (fun i => if i = lvl then c lvl + 1 else c i) hi
    else
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' 25 25 ∧
        s'.pc = pcAt 1037 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word (lvl + 1) ∧ s'.getReg .x23 = word bestN.toNat ∧
        MemOnlyScratch s0 s s' ∧
        SVPMemInv s0 basis0 st s' bestV bestN c hi := by
  obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 1056) hpc (by decide) dec_1037 (by decide)
  have hlt_k : BitVec.slt (s.getReg .x20) (s.getReg .x9) = true := by
    rw [hx20, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [hlvl]
  rw [if_neg (by rw [hlt_k]; decide)] at hpc1
  have hc1 := hc.of_regEq hrg1
  have hx20_1 : s1.getReg .x20 = word lvl := (hrg1 .x20).trans hx20
  have hx23_1 : s1.getReg .x23 = word bestN.toNat := (hrg1 .x23).trans hx23
  obtain ⟨s2, r2, hpc2, hx5_2, hrg2, hme2⟩ := exec_word_addr regions (slot := 309) (v := lvl) hpc1 (by decide) (by omega)
    dec_1038 dec_1039 dec_1040 dec_1041 dec_1042 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc1.1 hc1.2.2.1 hx20_1
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_ld (regions := regions) (addr := slotAddr s0 309 + 8 * lvl) hpc2 (by decide) dec_1043
    (by rw [hx5_2, add_sext_zero])
    (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
    (hv.limb_aligned 309 lvl) (hv.perm 309 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).1
  have hc3 := (hc1.of_regEqExcept2 hrg2 (by decide) (by decide)).of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_3 : s3.getReg .x20 = word lvl := by rw [hu3.get_ne (by decide), hrg2 .x20 (by decide) (by decide), hx20_1]
  have hx23_3 : s3.getReg .x23 = word bestN.toNat := by rw [hu3.get_ne (by decide), hrg2 .x23 (by decide) (by decide), hx23_1]
  obtain ⟨s4, r4, hpc4, hx7_4, hrg4, hme4⟩ := exec_word_addr regions (slot := 310) (v := lvl) hpc3 (by decide) (by omega)
    dec_1044 dec_1045 dec_1046 dec_1047 dec_1048 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc3.1 hc3.2.2.1 hx20_3
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_ld (regions := regions) (addr := slotAddr s0 310 + 8 * lvl) hpc4 (by decide) dec_1049
    (by rw [hx7_4, add_sext_zero])
    (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
    (hv.limb_aligned 310 lvl) (hv.perm 310 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).1
  obtain ⟨s6, r6, hpc6, hrg6, hme6⟩ := exec_bge (regions := regions) (tgtIdx := 1054) hpc5 (by decide) dec_1050 (by decide)
  have hmem6_s : ∀ a, s6.getMem a = s.getMem a := fun a => by rw [hme6, hu5.2, hme4, hu3.2, hme2, hme1]
  have hc6 := ((hc3.of_regEqExcept2 hrg4 (by decide) (by decide)).of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regEq hrg6
  have hx20_6 : s6.getReg .x20 = word lvl := by
    rw [hrg6 .x20, hu5.get_ne (by decide), hrg4 .x20 (by decide) (by decide), hx20_3]
  have hx23_6 : s6.getReg .x23 = word bestN.toNat := by
    rw [hrg6 .x23, hu5.get_ne (by decide), hrg4 .x23 (by decide) (by decide), hx23_3]
  have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 (c lvl) := by
    rw [hu5.get_ne (by decide), hrg4 .x6 (by decide) (by decide), hu3.get_eq (by decide), hme2, hme1]
    exact hmem.c_ok lvl hlvl
  have hx28_5 : s5.getReg .x28 = BitVec.ofInt 64 (hi lvl) := by
    rw [hu5.get_eq (by decide), hme4, hu3.2, hme2, hme1]
    exact hmem.hi_ok lvl hlvl
  have hx5_6 : s6.getReg .x5 = word (slotAddr s0 309 + 8 * lvl) := by
    rw [hrg6 .x5, hu5.get_ne (by decide), hrg4 .x5 (by decide) (by decide), hu3.get_ne (by decide), hx5_2]
  have hslt : BitVec.slt (s5.getReg .x6) (s5.getReg .x28) = decide (c lvl < hi lvl) := by
    rw [hx6_5, hx28_5]; rw [abs_le] at hc_small hhi_small
    exact bv64_ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)
  split_ifs with hlt_ci
  · rw [if_neg (by rw [hslt, decide_eq_true hlt_ci]; decide)] at hpc6
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_1051
    obtain ⟨s8, r8, hpc8, hrg8, hsd8⟩ := exec_sd (regions := regions) (addr := slotAddr s0 309 + 8 * lvl) hpc7 (by decide) dec_1052
      (by rw [hu7.get_ne (by decide), hx5_6, add_sext_zero])
      (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 309 lvl) (hv.perm 309 (by unfold NUM_SLOTS; omega) lvl (by unfold LIMBS; omega)).2
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_jal (regions := regions) (tgtIdx := 985) hpc8 (by decide) dec_1053 (by decide)
    have hx6_7 : s7.getReg .x6 = BitVec.ofInt 64 (c lvl + 1) := by
      rw [hu7.get_eq (by decide), hrg6 .x6, hx6_5, bv64_ofInt_add_one]
    have hms8 : MemOnlySlot s0 309 s7 s8 := fun a ha => by rw [hsd8 a, if_neg (ha lvl (by unfold LIMBS; omega))]
    have rAll := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
    exact ⟨s9, rAll.mono (by omega) (by omega), hpc9,
      ((hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regEq hrg8).of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [hu9.get_ne (by decide), hrg8 .x20, hu7.get_ne (by decide), hx20_6],
      by rw [hu9.get_ne (by decide), hrg8 .x23, hu7.get_ne (by decide), hx23_6],
      ((MemOnlyScratch.of_memEq (fun a => by rw [hu7.2, hmem6_s])).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms8)).trans (MemOnlyScratch.of_memEq hu9.2),
      ((hmem.of_memEq (fun a => by rw [hu7.2, hmem6_s])).update_c_word hv hk12 hlvl (fun a => by rw [hsd8 a, hx6_7])).of_memEq hu9.2⟩
  · rw [if_pos (by rw [hslt, decide_eq_false hlt_ci])] at hpc6
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_1054
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_jal (regions := regions) (tgtIdx := 1037) hpc7 (by decide) dec_1055 (by decide)
    have hmem8_s : ∀ a, s8.getMem a = s.getMem a := fun a => by rw [hu8.2, hu7.2, hmem6_s]
    have rAll := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
    exact ⟨s8, rAll.mono (by omega) (by omega), hpc8,
      (hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [hu8.get_ne (by decide), hu7.get_eq (by decide), hx20_6, word_add_sext_one],
      by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hx23_6],
      MemOnlyScratch.of_memEq hmem8_s, hmem.of_memEq hmem8_s⟩

/-- Full DFS Subtree Induction (`867` -> `1037` with `x20 = word (lvl + 1)`). -/
theorem svp_enter_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} {st : LLLState k}
    (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hinv : LLLInv basis0 k st) :
    ∀ (lvl : Nat), lvl < k →
    ∀ {bestV : Fin k → Int} {bestN : Int} {c hi : Nat → Int} {s : State},
      InBoxAbove st (lvl + 1) c →
      s.pc = pcAt 867 → CoreRegs s0 k outBase inBase s →
      s.getReg .x20 = word lvl → s.getReg .x23 = word bestN.toNat →
      SVPMemInv s0 basis0 st s bestV bestN c hi →
      ∃ (bestV' : Fin k → Int) (bestN' : Int) (c' hi' : Nat → Int) (s' : State),
        BoundedRuns regions RiscvArtifact.image s s' (svpSubBudget k lvl) (svpSubBudget k lvl) ∧
        s'.pc = pcAt 1037 ∧ CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x20 = word (lvl + 1) ∧ s'.getReg .x23 = word bestN'.toNat ∧
        MemOnlyScratch s0 s s' ∧
        SVPMemInv s0 basis0 st s' bestV' bestN' c' hi' ∧
        (∀ i, lvl < i → c' i = c i ∧ hi' i = hi i) ∧
        bestN' ≤ bestN ∧
        ∀ cExt : Nat → Int,
          (∀ i, lvl < i → i < k → cExt i = c i) →
          InBox st cExt → linComb st cExt ≠ 0 →
          bestN' ≤ normSqZ (linComb st cExt) := by
  intro lvl
  induction lvl with
  | zero =>
    intro hlvl bestV bestN c hi s hbox hpc hc hx20 hx23 hmem
    let f0 : Fin k := ⟨0, hlvl⟩
    obtain ⟨s1, r1, hpc1, hc1, hx20_1, hx23_1, hms1, hmem1⟩ :=
      svp_center_spec hv hk1 hk12 hinv hlvl hbox hpc hc hx20 hx23 hmem
    set lo0 : Int := svpLo st f0 c
    set hi0 : Int := svpHi st f0 c
    have hlo_le_hi : lo0 ≤ hi0 := by
      dsimp only [lo0, hi0, f0]; unfold svpLo svpHi; dsimp only; split_ifs <;> omega
    have hiter : ∀ (rem : Nat) (cur : Int)
        {bv : Fin k → Int} {bn : Int} {cC hiC : Nat → Int} {sC : State},
        lo0 ≤ cur → cur ≤ hi0 → cur + (rem : Int) = hi0 →
        cC 0 = cur → hiC 0 = hi0 →
        (∀ i, 0 < i → cC i = c i ∧ hiC i = hi i) →
        sC.pc = pcAt 985 → CoreRegs s0 k outBase inBase sC →
        sC.getReg .x20 = word 0 → sC.getReg .x23 = word bn.toNat →
        SVPMemInv s0 basis0 st sC bv bn cC hiC →
        ∃ (bv' : Fin k → Int) (bn' : Int) (c' hi' : Nat → Int) (sF : State),
          BoundedRuns regions RiscvArtifact.image sC sF ((rem + 1) * C_SVP_LEAF) ((rem + 1) * C_SVP_LEAF) ∧
          sF.pc = pcAt 1037 ∧ CoreRegs s0 k outBase inBase sF ∧
          sF.getReg .x20 = word 1 ∧ sF.getReg .x23 = word bn'.toNat ∧
          MemOnlyScratch s0 sC sF ∧
          SVPMemInv s0 basis0 st sF bv' bn' c' hi' ∧
          (∀ i, 0 < i → c' i = c i ∧ hi' i = hi i) ∧
          bn' ≤ bn ∧
          ∀ cExt : Nat → Int,
            (∀ i, 0 < i → i < k → cExt i = c i) →
            cur ≤ cExt 0 → cExt 0 ≤ hi0 →
            InBox st cExt → linComb st cExt ≠ 0 → bn' ≤ normSqZ (linComb st cExt) := by
      intro rem
      induction rem with
      | zero =>
        intro cur bv bn cC hiC sC hlo_cur hcur_hi hrem hcC0 hhiC0 hgt0 hpcC hcC hx20C hx23C hmemC
        have hcur_eq_hi : cur = hi0 := by omega
        have hboxC : InBox st cC := by
          intro j _
          by_cases hj0 : j.val = 0
          · have hfj : j = f0 := Fin.ext hj0
            rw [hfj, svpLo_congr st f0 (fun l hl => (hgt0 l.val hl).1), svpHi_congr st f0 (fun l hl => (hgt0 l.val hl).1)]
            change lo0 ≤ cC 0 ∧ cC 0 ≤ hi0; rw [hcC0]; exact ⟨hlo_cur, hcur_hi⟩
          · have h1 := hbox j (by omega)
            rw [svpLo_congr st j (fun l hl => (hgt0 l.val (by change j.val < l.val at hl; omega)).1),
                svpHi_congr st j (fun l hl => (hgt0 l.val (by change j.val < l.val at hl; omega)).1),
                (hgt0 j.val (by omega)).1]
            exact h1
        have hcur_abs : |cC 0| ≤ 100000 := (inBoxAbove_c_abs_le hk12 hinv hboxC f0 (Nat.zero_le _)).trans (by omega)
        have hhi_abs : |hiC 0| ≤ 100000 := by rw [hhiC0, ← hcur_eq_hi, ← hcC0]; exact hcur_abs
        obtain ⟨sA, rA, hpcA, hrgA, hmeA⟩ := exec_beq (regions := regions) (tgtIdx := 988) hpcC (by decide) dec_985 (by decide)
        rw [if_pos (by rw [hx20C, show sC.getReg .x0 = word 0 from rfl])] at hpcA
        obtain ⟨bv1, bn1, sB, rB, hpcB, hcB, hx20B, hx23B, hmsB, hmemB, hbn_le1, hmin1⟩ :=
          svp_leaf_spec hv hk1 hk12 hinv hboxC hpcA (hcC.of_regEq hrgA)
            ((hrgA .x20).trans hx20C) ((hrgA .x23).trans hx23C) (hmemC.of_memEq hmeA)
        have hnext := svp_next_step_spec hv hk12 hlvl hcur_abs hhi_abs hpcB hcB hx20B hx23B hmemB
        rw [if_neg (by rw [hcC0, hhiC0]; omega)] at hnext
        obtain ⟨sF, rN, hpcF, hcF, hx20F, hx23F, hmsN, hmemF⟩ := hnext
        refine ⟨bv1, bn1, cC, hiC, sF, (rA.thenDo rB |>.thenDo rN).mono (by unfold C_SVP_LEAF; omega) (by unfold C_SVP_LEAF; omega),
          hpcF, hcF, hx20F, hx23F, ((MemOnlyScratch.of_memEq hmeA).trans hmsB).trans hmsN, hmemF, hgt0, hbn_le1, ?_⟩
        intro cExt hExt hle1 hle2 _ hne0
        have heq_vec : linComb st cExt = linComb st cC := by
          funext t; unfold linComb; apply Finset.sum_congr rfl; intro i _
          by_cases hi0' : i.val = 0
          · rw [hi0', hcC0, show cExt 0 = cur by omega]
          · rw [hExt i.val (by omega) i.isLt, (hgt0 i.val (by omega)).1]
        rw [heq_vec]; exact hmin1 (heq_vec ▸ hne0)
      | succ rem ih =>
        intro cur bv bn cC hiC sC hlo_cur hcur_hi hrem hcC0 hhiC0 hgt0 hpcC hcC hx20C hx23C hmemC
        have hboxC : InBox st cC := by
          intro j _
          by_cases hj0 : j.val = 0
          · have hfj : j = f0 := Fin.ext hj0
            rw [hfj, svpLo_congr st f0 (fun l hl => (hgt0 l.val hl).1), svpHi_congr st f0 (fun l hl => (hgt0 l.val hl).1)]
            change lo0 ≤ cC 0 ∧ cC 0 ≤ hi0; rw [hcC0]; exact ⟨hlo_cur, hcur_hi⟩
          · have h1 := hbox j (by omega)
            rw [svpLo_congr st j (fun l hl => (hgt0 l.val (by change j.val < l.val at hl; omega)).1),
                svpHi_congr st j (fun l hl => (hgt0 l.val (by change j.val < l.val at hl; omega)).1),
                (hgt0 j.val (by omega)).1]
            exact h1
        have hcur_abs : |cC 0| ≤ 100000 := (inBoxAbove_c_abs_le hk12 hinv hboxC f0 (Nat.zero_le _)).trans (by omega)
        have hhi_abs : |hiC 0| ≤ 100000 := by
          have hbox_hi : InBox st (fun i => if i = 0 then hi0 else cC i) := by
            intro j _
            by_cases hj0 : j.val = 0
            · have hfj : j = f0 := Fin.ext hj0
              rw [hfj, svpLo_congr st f0 (fun l hl => by
                  change (if l.val = 0 then hi0 else cC l.val) = c l.val
                  rw [if_neg (by change 0 < l.val at hl; omega), (hgt0 l.val hl).1]),
                svpHi_congr st f0 (fun l hl => by
                  change (if l.val = 0 then hi0 else cC l.val) = c l.val
                  rw [if_neg (by change 0 < l.val at hl; omega), (hgt0 l.val hl).1])]
              change lo0 ≤ (if 0 = 0 then hi0 else cC 0) ∧ (if 0 = 0 then hi0 else cC 0) ≤ hi0
              simp [hlo_le_hi]
            · have h1 := hbox j (by omega)
              rw [svpLo_congr st j (fun l hl => by
                  change (if l.val = 0 then hi0 else cC l.val) = c l.val
                  rw [if_neg (by change j.val < l.val at hl; omega), (hgt0 l.val (by change j.val < l.val at hl; omega)).1]),
                svpHi_congr st j (fun l hl => by
                  change (if l.val = 0 then hi0 else cC l.val) = c l.val
                  rw [if_neg (by change j.val < l.val at hl; omega), (hgt0 l.val (by change j.val < l.val at hl; omega)).1])]
              change svpLo st j c ≤ (if j.val = 0 then hi0 else cC j.val) ∧ (if j.val = 0 then hi0 else cC j.val) ≤ svpHi st j c
              rw [if_neg hj0, (hgt0 j.val (by omega)).1]
              exact h1
          have := inBoxAbove_c_abs_le hk12 hinv hbox_hi f0 (Nat.zero_le _)
          simp only [f0, ↓reduceIte] at this; rw [hhiC0]; omega
        obtain ⟨sA, rA, hpcA, hrgA, hmeA⟩ := exec_beq (regions := regions) (tgtIdx := 988) hpcC (by decide) dec_985 (by decide)
        rw [if_pos (by rw [hx20C, show sC.getReg .x0 = word 0 from rfl])] at hpcA
        obtain ⟨bv1, bn1, sB, rB, hpcB, hcB, hx20B, hx23B, hmsB, hmemB, hbn_le1, hmin1⟩ :=
          svp_leaf_spec hv hk1 hk12 hinv hboxC hpcA (hcC.of_regEq hrgA)
            ((hrgA .x20).trans hx20C) ((hrgA .x23).trans hx23C) (hmemC.of_memEq hmeA)
        have hnext := svp_next_step_spec hv hk12 hlvl hcur_abs hhi_abs hpcB hcB hx20B hx23B hmemB
        rw [if_pos (by rw [hcC0, hhiC0]; omega)] at hnext
        obtain ⟨sN, rN, hpcN, hcN, hx20N, hx23N, hmsN, hmemN⟩ := hnext
        obtain ⟨bv2, bn2, c2, hi2, sF, rRest, hpcF, hcF, hx20F, hx23F, hmsRest, hmemF, hgt2, hbn_le2, hmin2⟩ :=
          ih (cur + 1) (by omega) (by omega) (by omega) (by simp [hcC0]) hhiC0
            (fun i hi' => ⟨by rw [if_neg (by omega)]; exact (hgt0 i hi').1, (hgt0 i hi').2⟩)
            hpcN hcN hx20N hx23N hmemN
        have rstep := rA.thenDo rB |>.thenDo rN
        refine ⟨bv2, bn2, c2, hi2, sF,
          (rstep.thenDo rRest).mono (by unfold C_SVP_LEAF; omega) (by unfold C_SVP_LEAF; omega),
          hpcF, hcF, hx20F, hx23F,
          (((MemOnlyScratch.of_memEq hmeA).trans hmsB).trans hmsN).trans hmsRest,
          hmemF, hgt2, hbn_le2.trans hbn_le1, ?_⟩
        intro cExt hExt hle1 hle2 hboxExt hne0
        by_cases heq0 : cExt 0 = cur
        · have heq_vec : linComb st cExt = linComb st cC := by
            funext t; unfold linComb; apply Finset.sum_congr rfl; intro i _
            by_cases hi0' : i.val = 0
            · rw [hi0', hcC0, heq0]
            · rw [hExt i.val (by omega) i.isLt, (hgt0 i.val (by omega)).1]
          rw [heq_vec]; exact hbn_le2.trans (hmin1 (heq_vec ▸ hne0))
        · exact hmin2 cExt hExt (by omega) hle2 hboxExt hne0
    have hwidth : (hi0 - lo0).toNat + 1 = boxWidth k 0 := by
      dsimp only [lo0, hi0, f0]; unfold svpLo svpHi boxWidth; dsimp only
      split_ifs <;> omega
    obtain ⟨bv', bn', c', hi', sF, rIt, hpcF, hcF, hx20F, hx23F, hmsIt, hmemF, hgt', hbn', hmin⟩ :=
      hiter (hi0 - lo0).toNat lo0 le_rfl hlo_le_hi (by omega) (by simp) (by simp)
        (fun i hi' => ⟨by rw [if_neg (by omega)], by rw [if_neg (by omega)]⟩)
        hpc1 hc1 hx20_1 hx23_1 hmem1
    have hbud : C_SVP_ENTER_0 + ((hi0 - lo0).toNat + 1) * C_SVP_LEAF = svpSubBudget k 0 := by
      rw [hwidth]; rfl
    refine ⟨bv', bn', c', hi', sF, (r1.thenDo rIt).mono (by simpa [hbud] using le_rfl) (by simpa [hbud] using le_rfl),
      hpcF, hcF, hx20F, hx23F, hms1.trans hmsIt, hmemF, hgt', hbn', ?_⟩
    intro cExt hExt hboxExt hne0
    have h0b := hboxExt f0 (Nat.zero_le _)
    have hlo_ext : lo0 ≤ cExt 0 := by
      have := h0b.1; rwa [svpLo_congr st f0 (fun l hl => hExt l.val hl l.isLt)] at this
    have hhi_ext : cExt 0 ≤ hi0 := by
      have := h0b.2; rwa [svpHi_congr st f0 (fun l hl => hExt l.val hl l.isLt)] at this
    exact hmin cExt hExt hlo_ext hhi_ext hboxExt hne0
  | succ lvl ih =>
    intro hlvl bestV bestN c hi s hbox hpc hc hx20 hx23 hmem
    let flvl : Fin k := ⟨lvl + 1, hlvl⟩
    obtain ⟨s1, r1, hpc1, hc1, hx20_1, hx23_1, hms1, hmem1⟩ :=
      svp_center_spec hv hk1 hk12 hinv hlvl hbox hpc hc hx20 hx23 hmem
    set loL : Int := svpLo st flvl c
    set hiL : Int := svpHi st flvl c
    have hlo_le_hi : loL ≤ hiL := by
      dsimp only [loL, hiL, flvl]; unfold svpLo svpHi; dsimp only; split_ifs <;> omega
    have hiter : ∀ (rem : Nat) (cur : Int)
        {bv : Fin k → Int} {bn : Int} {cC hiC : Nat → Int} {sC : State},
        loL ≤ cur → cur ≤ hiL → cur + (rem : Int) = hiL →
        cC (lvl + 1) = cur → hiC (lvl + 1) = hiL →
        (∀ i, lvl + 1 < i → cC i = c i ∧ hiC i = hi i) →
        sC.pc = pcAt 985 → CoreRegs s0 k outBase inBase sC →
        sC.getReg .x20 = word (lvl + 1) → sC.getReg .x23 = word bn.toNat →
        SVPMemInv s0 basis0 st sC bv bn cC hiC →
        ∃ (bv' : Fin k → Int) (bn' : Int) (c' hi' : Nat → Int) (sF : State),
          BoundedRuns regions RiscvArtifact.image sC sF ((rem + 1) * (svpSubBudget k lvl + 100)) ((rem + 1) * (svpSubBudget k lvl + 100)) ∧
          sF.pc = pcAt 1037 ∧ CoreRegs s0 k outBase inBase sF ∧
          sF.getReg .x20 = word (lvl + 2) ∧ sF.getReg .x23 = word bn'.toNat ∧
          MemOnlyScratch s0 sC sF ∧
          SVPMemInv s0 basis0 st sF bv' bn' c' hi' ∧
          (∀ i, lvl + 1 < i → c' i = c i ∧ hi' i = hi i) ∧
          bn' ≤ bn ∧
          ∀ cExt : Nat → Int,
            (∀ i, lvl + 1 < i → i < k → cExt i = c i) →
            cur ≤ cExt (lvl + 1) → cExt (lvl + 1) ≤ hiL →
            InBox st cExt → linComb st cExt ≠ 0 → bn' ≤ normSqZ (linComb st cExt) := by
      intro rem
      induction rem with
      | zero =>
        intro cur bv bn cC hiC sC hlo_cur hcur_hi hrem hcCL hhiCL hgtL hpcC hcC hx20C hx23C hmemC
        have hcur_eq_hi : cur = hiL := by omega
        have hboxC : InBoxAbove st (lvl + 1) cC := by
          intro j hj
          by_cases hjeq : j.val = lvl + 1
          · have hfj : j = flvl := Fin.ext hjeq
            rw [hfj, svpLo_congr st flvl (fun l hl => (hgtL l.val hl).1), svpHi_congr st flvl (fun l hl => (hgtL l.val hl).1)]
            change loL ≤ cC (lvl + 1) ∧ cC (lvl + 1) ≤ hiL; rw [hcCL]; exact ⟨hlo_cur, hcur_hi⟩
          · have h1 := hbox j (by omega)
            rw [svpLo_congr st j (fun l hl => (hgtL l.val (by change j.val < l.val at hl; omega)).1),
                svpHi_congr st j (fun l hl => (hgtL l.val (by change j.val < l.val at hl; omega)).1),
                (hgtL j.val (by omega)).1]
            exact h1
        have hcur_abs : |cC (lvl + 1)| ≤ 100000 := (inBoxAbove_c_abs_le hk12 hinv hboxC flvl le_rfl).trans (by omega)
        have hhi_abs : |hiC (lvl + 1)| ≤ 100000 := by rw [hhiCL, ← hcur_eq_hi, ← hcCL]; exact hcur_abs
        -- 985..987: beq x20, x0, 988 (not taken); addi x20, x20, -1; jal 867
        obtain ⟨sA, rA, hpcA, hrgA, hmeA⟩ := exec_beq (regions := regions) (tgtIdx := 988) hpcC (by decide) dec_985 (by decide)
        have hne0 : sC.getReg .x20 ≠ sC.getReg .x0 := by
          rw [hx20C, show sC.getReg .x0 = word 0 from rfl]; intro heq
          have h := congrArg BitVec.toNat heq; unfold word at h; simp only [BitVec.toNat_ofNat] at h
          rw [Nat.mod_eq_of_lt (by omega : lvl + 1 < 2 ^ 64)] at h; omega
        rw [if_neg hne0] at hpcA
        obtain ⟨sB, rB, hpcB, huB⟩ := exec_addi (regions := regions) hpcA (by decide) dec_986
        obtain ⟨sD, rD, hpcD, huD⟩ := exec_jal (regions := regions) (tgtIdx := 867) hpcB (by decide) dec_987 (by decide)
        have hmemD_C : ∀ a, sD.getMem a = sC.getMem a := fun a => by rw [huD.2, huB.2, hmeA]
        have hcD := ((hcC.of_regEq hrgA).of_regUpdate huB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hx20D : sD.getReg .x20 = word lvl := by
          rw [huD.get_ne (by decide), huB.get_eq (by decide), hrgA .x20, hx20C,
              show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one (by omega)]
          simp
        have hx23D : sD.getReg .x23 = word bn.toNat := by
          rw [huD.get_ne (by decide), huB.get_ne (by decide), hrgA .x23, hx23C]
        obtain ⟨bv1, bn1, c1, hi1, sSub, rSub, hpcSub, hcSub, hx20Sub, hx23Sub, hmsSub, hmemSub, hgtSub, hbn_le1, hmin1⟩ :=
          ih (by omega) hboxC hpcD hcD hx20D hx23D (hmemC.of_memEq hmemD_C)
        have hc1_L : c1 (lvl + 1) = cur := (hgtSub (lvl + 1) (by omega)).1.trans hcCL
        have hhi1_L : hi1 (lvl + 1) = hiL := (hgtSub (lvl + 1) (by omega)).2.trans hhiCL
        have hnext := svp_next_step_spec hv hk12 hlvl (by rw [hc1_L, ← hcCL]; exact hcur_abs)
          (by rw [hhi1_L, ← hhiCL]; exact hhi_abs) hpcSub hcSub hx20Sub hx23Sub hmemSub
        rw [if_neg (by rw [hc1_L, hhi1_L]; omega)] at hnext
        obtain ⟨sF, rN, hpcF, hcF, hx20F, hx23F, hmsN, hmemF⟩ := hnext
        have rAll := rA.thenDo rB |>.thenDo rD |>.thenDo rSub |>.thenDo rN
        refine ⟨bv1, bn1, c1, hi1, sF, rAll.mono (by omega) (by omega), hpcF, hcF, hx20F, hx23F,
          ((MemOnlyScratch.of_memEq hmemD_C).trans hmsSub).trans hmsN, hmemF,
          fun i hi' => ⟨(hgtSub i (by omega)).1.trans (hgtL i hi').1, (hgtSub i (by omega)).2.trans (hgtL i hi').2⟩,
          hbn_le1, ?_⟩
        intro cExt hExt hle1 hle2 hboxExt hne0
        exact hmin1 cExt (fun i hi' hik => by
          by_cases heq : i = lvl + 1
          · rw [heq, hcCL]; omega
          · rw [hExt i (by omega) hik, (hgtL i (by omega)).1]) hboxExt hne0
      | succ rem ih_rem =>
        intro cur bv bn cC hiC sC hlo_cur hcur_hi hrem hcCL hhiCL hgtL hpcC hcC hx20C hx23C hmemC
        have hboxC : InBoxAbove st (lvl + 1) cC := by
          intro j hj
          by_cases hjeq : j.val = lvl + 1
          · have hfj : j = flvl := Fin.ext hjeq
            rw [hfj, svpLo_congr st flvl (fun l hl => (hgtL l.val hl).1), svpHi_congr st flvl (fun l hl => (hgtL l.val hl).1)]
            change loL ≤ cC (lvl + 1) ∧ cC (lvl + 1) ≤ hiL; rw [hcCL]; exact ⟨hlo_cur, hcur_hi⟩
          · have h1 := hbox j (by omega)
            rw [svpLo_congr st j (fun l hl => (hgtL l.val (by change j.val < l.val at hl; omega)).1),
                svpHi_congr st j (fun l hl => (hgtL l.val (by change j.val < l.val at hl; omega)).1),
                (hgtL j.val (by omega)).1]
            exact h1
        have hcur_abs : |cC (lvl + 1)| ≤ 100000 := (inBoxAbove_c_abs_le hk12 hinv hboxC flvl le_rfl).trans (by omega)
        have hhi_abs : |hiC (lvl + 1)| ≤ 100000 := by
          have hbox_hi : InBoxAbove st (lvl + 1) (fun i => if i = lvl + 1 then hiL else cC i) := by
            intro j hj
            by_cases hjeq : j.val = lvl + 1
            · have hfj : j = flvl := Fin.ext hjeq
              rw [hfj, svpLo_congr st flvl (fun l hl => by
                  change (if l.val = lvl + 1 then hiL else cC l.val) = c l.val
                  rw [if_neg (by change lvl + 1 < l.val at hl; omega), (hgtL l.val hl).1]),
                svpHi_congr st flvl (fun l hl => by
                  change (if l.val = lvl + 1 then hiL else cC l.val) = c l.val
                  rw [if_neg (by change lvl + 1 < l.val at hl; omega), (hgtL l.val hl).1])]
              change loL ≤ (if lvl + 1 = lvl + 1 then hiL else cC (lvl + 1)) ∧ (if lvl + 1 = lvl + 1 then hiL else cC (lvl + 1)) ≤ hiL
              simp [hlo_le_hi]
            · have h1 := hbox j (by omega)
              rw [svpLo_congr st j (fun l hl => by
                  change (if l.val = lvl + 1 then hiL else cC l.val) = c l.val
                  rw [if_neg (by change j.val < l.val at hl; omega), (hgtL l.val (by change j.val < l.val at hl; omega)).1]),
                svpHi_congr st j (fun l hl => by
                  change (if l.val = lvl + 1 then hiL else cC l.val) = c l.val
                  rw [if_neg (by change j.val < l.val at hl; omega), (hgtL l.val (by change j.val < l.val at hl; omega)).1])]
              change svpLo st j c ≤ (if j.val = lvl + 1 then hiL else cC j.val) ∧ (if j.val = lvl + 1 then hiL else cC j.val) ≤ svpHi st j c
              rw [if_neg hjeq, (hgtL j.val (by omega)).1]
              exact h1
          have := inBoxAbove_c_abs_le hk12 hinv hbox_hi flvl le_rfl
          simp only [flvl, ↓reduceIte] at this; rw [hhiCL]; omega
        obtain ⟨sA, rA, hpcA, hrgA, hmeA⟩ := exec_beq (regions := regions) (tgtIdx := 988) hpcC (by decide) dec_985 (by decide)
        have hne0 : sC.getReg .x20 ≠ sC.getReg .x0 := by
          rw [hx20C, show sC.getReg .x0 = word 0 from rfl]; intro heq
          have h := congrArg BitVec.toNat heq; unfold word at h; simp only [BitVec.toNat_ofNat] at h
          rw [Nat.mod_eq_of_lt (by omega : lvl + 1 < 2 ^ 64)] at h; omega
        rw [if_neg hne0] at hpcA
        obtain ⟨sB, rB, hpcB, huB⟩ := exec_addi (regions := regions) hpcA (by decide) dec_986
        obtain ⟨sD, rD, hpcD, huD⟩ := exec_jal (regions := regions) (tgtIdx := 867) hpcB (by decide) dec_987 (by decide)
        have hmemD_C : ∀ a, sD.getMem a = sC.getMem a := fun a => by rw [huD.2, huB.2, hmeA]
        have hcD := ((hcC.of_regEq hrgA).of_regUpdate huB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hx20D : sD.getReg .x20 = word lvl := by
          rw [huD.get_ne (by decide), huB.get_eq (by decide), hrgA .x20, hx20C,
              show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one (by omega)]
          simp
        have hx23D : sD.getReg .x23 = word bn.toNat := by
          rw [huD.get_ne (by decide), huB.get_ne (by decide), hrgA .x23, hx23C]
        obtain ⟨bv1, bn1, c1, hi1, sSub, rSub, hpcSub, hcSub, hx20Sub, hx23Sub, hmsSub, hmemSub, hgtSub, hbn_le1, hmin1⟩ :=
          ih (by omega) hboxC hpcD hcD hx20D hx23D (hmemC.of_memEq hmemD_C)
        have hc1_L : c1 (lvl + 1) = cur := (hgtSub (lvl + 1) (by omega)).1.trans hcCL
        have hhi1_L : hi1 (lvl + 1) = hiL := (hgtSub (lvl + 1) (by omega)).2.trans hhiCL
        have hnext := svp_next_step_spec hv hk12 hlvl (by rw [hc1_L, ← hcCL]; exact hcur_abs)
          (by rw [hhi1_L, ← hhiCL]; exact hhi_abs) hpcSub hcSub hx20Sub hx23Sub hmemSub
        rw [if_pos (by rw [hc1_L, hhi1_L]; omega)] at hnext
        obtain ⟨sN, rN, hpcN, hcN, hx20N, hx23N, hmsN, hmemN⟩ := hnext
        obtain ⟨bv2, bn2, c2, hi2, sF, rRest, hpcF, hcF, hx20F, hx23F, hmsRest, hmemF, hgt2, hbn_le2, hmin2⟩ :=
          ih_rem (cur + 1) (by omega) (by omega) (by omega) (by simp [hc1_L]) hhi1_L
            (fun i hi' => ⟨by rw [if_neg (by omega)]; exact (hgtSub i (by omega)).1.trans (hgtL i hi').1,
                           (hgtSub i (by omega)).2.trans (hgtL i hi').2⟩)
            hpcN hcN hx20N hx23N hmemN
        have rstep := rA.thenDo rB |>.thenDo rD |>.thenDo rSub |>.thenDo rN
        refine ⟨bv2, bn2, c2, hi2, sF,
          (rstep.thenDo rRest).mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) (by simp only [Nat.add_mul, Nat.one_mul]; omega),
          hpcF, hcF, hx20F, hx23F,
          (((MemOnlyScratch.of_memEq hmemD_C).trans hmsSub).trans hmsN).trans hmsRest,
          hmemF, hgt2, hbn_le2.trans hbn_le1, ?_⟩
        intro cExt hExt hle1 hle2 hboxExt hne0
        by_cases heqL : cExt (lvl + 1) = cur
        · exact hbn_le2.trans (hmin1 cExt (fun i hi' hik => by
            by_cases heq : i = lvl + 1
            · rw [heq, hcCL, heqL]
            · rw [hExt i (by omega) hik, (hgtL i (by omega)).1]) hboxExt hne0)
        · exact hmin2 cExt hExt (by omega) hle2 hboxExt hne0
    have hwidth : (hiL - loL).toNat + 1 = boxWidth k (lvl + 1) := by
      dsimp only [loL, hiL, flvl]; unfold svpLo svpHi boxWidth; dsimp only
      split_ifs <;> omega
    obtain ⟨bv', bn', c', hi', sF, rIt, hpcF, hcF, hx20F, hx23F, hmsIt, hmemF, hgt', hbn', hmin⟩ :=
      hiter (hiL - loL).toNat loL le_rfl hlo_le_hi (by omega) (by simp) (by simp)
        (fun i hi' => ⟨by rw [if_neg (by omega)], by rw [if_neg (by omega)]⟩)
        hpc1 hc1 hx20_1 hx23_1 hmem1
    have hbud : (if lvl + 1 = 0 then C_SVP_ENTER_0 else C_SVP_ENTER) +
        ((hiL - loL).toNat + 1) * (svpSubBudget k lvl + 100) = svpSubBudget k (lvl + 1) := by
      rw [if_neg (by omega), hwidth]; rfl
    refine ⟨bv', bn', c', hi', sF, (r1.thenDo rIt).mono (by rw [hbud]) (by rw [hbud]),
      hpcF, hcF, hx20F, hx23F, hms1.trans hmsIt, hmemF, hgt', hbn', ?_⟩
    intro cExt hExt hboxExt hne0
    have hLb := hboxExt flvl (Nat.zero_le _)
    have hlo_ext : loL ≤ cExt (lvl + 1) := by
      have := hLb.1; rwa [svpLo_congr st flvl (fun l hl => hExt l.val hl l.isLt)] at this
    have hhi_ext : cExt (lvl + 1) ≤ hiL := by
      have := hLb.2; rwa [svpHi_congr st flvl (fun l hl => hExt l.val hl l.isLt)] at this
    exact hmin cExt hExt hlo_ext hhi_ext hboxExt hne0

-- ============================================================================
-- 5. Initialization (`827..866`), Copy-Out (`1056..1071`), and Top-Level `svp_enum_spec`
-- ============================================================================

private theorem svp_init_R_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    {s : State} (hpc : s.pc = pcAt 827) (hc : CoreRegs s0 k outBase inBase s)
    (hlll : StateMatchesLLL s0 k s st) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 25 25 ∧
      s'.pc = pcAt 847 ∧ CoreRegs s0 k outBase inBase s' ∧
      MemOnlySlot s0 311 s s' ∧ StateMatchesLLL s0 k s' st ∧
      ∀ i < 12, s'.getMem (word (slotAddr s0 311 + 8 * i)) = word (R_val i) := by
  obtain ⟨s0', r0, hpc0, hu0⟩ := exec_slot_addr regions 311 hpc (by decide) dec_827 dec_828 dec_829
    (by decide) hc.1 hc.2.2.1 (by decide) (by decide) (by decide)
  have hx5_0 : s0'.getReg .x5 = word (slotAddr s0 311) := hu0.get_eq (by decide)
  have hsd_step : ∀ {idx j : Nat} {imm : BitVec 12} {v : Word} {sa : State},
      sa.pc = pcAt idx → idx + 1 < 2 ^ 40 → j < 12 →
      (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SD .x5 .x6 imm)) →
      signExtend12 imm = word (8 * j) →
      sa.getReg .x5 = word (slotAddr s0 311) → sa.getReg .x6 = v →
      ∃ sb, BoundedRuns regions RiscvArtifact.image sa sb 1 1 ∧ sb.pc = pcAt (idx + 1) ∧
        (∀ r, sb.getReg r = sa.getReg r) ∧
        MemOnlySlot s0 311 sa sb ∧
        sb.getMem (word (slotAddr s0 311 + 8 * j)) = v ∧
        ∀ i < 12, i ≠ j → sb.getMem (word (slotAddr s0 311 + 8 * i)) = sa.getMem (word (slotAddr s0 311 + 8 * i)) := by
    intro idx j imm v sa hpca hidx hj hd himm hx5a hx6a
    obtain ⟨sb, rb, hpcb, hrgb, hsdb⟩ := exec_sd (regions := regions) (addr := slotAddr s0 311 + 8 * j) hpca (by omega) hd
      (by rw [hx5a, himm, word_add_nat]) (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
      (hv.limb_aligned 311 j) (hv.perm 311 (by unfold NUM_SLOTS; omega) j (by unfold LIMBS; omega)).2
    refine ⟨sb, rb, hpcb, hrgb,
      fun a ha => by rw [hsdb a, if_neg (ha j (by unfold LIMBS; omega))],
      by rw [hsdb, if_pos rfl, hx6a],
      fun i hi hne => by
        rw [hsdb, if_neg (slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
          (by unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr hne))]⟩
  -- R_val = [1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 3]
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc0 (by decide) dec_830
  have hx6_1 : s1.getReg .x6 = word 1 := by rw [hu1.get_eq (by decide), show s0'.getReg .x0 = 0#64 from rfl]; decide
  have hx5_1 : s1.getReg .x5 = word (slotAddr s0 311) := by rw [hu1.get_ne (by decide), hx5_0]
  obtain ⟨s2, r2, hpc2, hrg2, hms2, hw0_2, ho2⟩ := hsd_step (j := 0) hpc1 (by decide) (by decide) dec_831 (by decide) hx5_1 hx6_1
  obtain ⟨s3, r3, hpc3, hrg3, hms3, hw1_3, ho3⟩ := hsd_step (j := 1) hpc2 (by decide) (by decide) dec_832 (by decide) ((hrg2 .x5).trans hx5_1) ((hrg2 .x6).trans hx6_1)
  obtain ⟨s4, r4, hpc4, hrg4, hms4, hw2_4, ho4⟩ := hsd_step (j := 2) hpc3 (by decide) (by decide) dec_833 (by decide) ((hrg3 .x5).trans ((hrg2 .x5).trans hx5_1)) ((hrg3 .x6).trans ((hrg2 .x6).trans hx6_1))
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_834
  have hx6_5 : s5.getReg .x6 = word 2 := by rw [hu5.get_eq (by decide), show s4.getReg .x0 = 0#64 from rfl]; decide
  have hx5_5 : s5.getReg .x5 = word (slotAddr s0 311) := by rw [hu5.get_ne (by decide), hrg4 .x5, hrg3 .x5, hrg2 .x5, hx5_1]
  obtain ⟨s6, r6, hpc6, hrg6, hms6, hw3_6, ho6⟩ := hsd_step (j := 3) hpc5 (by decide) (by decide) dec_835 (by decide) hx5_5 hx6_5
  obtain ⟨s7, r7, hpc7, hrg7, hms7, hw4_7, ho7⟩ := hsd_step (j := 4) hpc6 (by decide) (by decide) dec_836 (by decide) ((hrg6 .x5).trans hx5_5) ((hrg6 .x6).trans hx6_5)
  obtain ⟨s8, r8, hpc8, hrg8, hms8, hw5_8, ho8⟩ := hsd_step (j := 5) hpc7 (by decide) (by decide) dec_837 (by decide) ((hrg7 .x5).trans ((hrg6 .x5).trans hx5_5)) ((hrg7 .x6).trans ((hrg6 .x6).trans hx6_5))
  obtain ⟨s9, r9, hpc9, hu9⟩ := exec_addi (regions := regions) hpc8 (by decide) dec_838
  have hx6_9 : s9.getReg .x6 = word 3 := by rw [hu9.get_eq (by decide), show s8.getReg .x0 = 0#64 from rfl]; decide
  have hx5_9 : s9.getReg .x5 = word (slotAddr s0 311) := by rw [hu9.get_ne (by decide), hrg8 .x5, hrg7 .x5, hrg6 .x5, hx5_5]
  obtain ⟨s10, r10, hpc10, hrg10, hms10, hw6_10, ho10⟩ := hsd_step (j := 6) hpc9 (by decide) (by decide) dec_839 (by decide) hx5_9 hx6_9
  obtain ⟨s11, r11, hpc11, hrg11, hms11, hw7_11, ho11⟩ := hsd_step (j := 7) hpc10 (by decide) (by decide) dec_840 (by decide) ((hrg10 .x5).trans hx5_9) ((hrg10 .x6).trans hx6_9)
  obtain ⟨s12, r12, hpc12, hrg12, hms12, hw11_12, ho12⟩ := hsd_step (j := 11) hpc11 (by decide) (by decide) dec_841 (by decide) ((hrg11 .x5).trans ((hrg10 .x5).trans hx5_9)) ((hrg11 .x6).trans ((hrg10 .x6).trans hx6_9))
  obtain ⟨s13, r13, hpc13, hu13⟩ := exec_addi (regions := regions) hpc12 (by decide) dec_842
  have hx6_13 : s13.getReg .x6 = word 4 := by rw [hu13.get_eq (by decide), show s12.getReg .x0 = 0#64 from rfl]; decide
  have hx5_13 : s13.getReg .x5 = word (slotAddr s0 311) := by rw [hu13.get_ne (by decide), hrg12 .x5, hrg11 .x5, hrg10 .x5, hx5_9]
  obtain ⟨s14, r14, hpc14, hrg14, hms14, hw8_14, ho14⟩ := hsd_step (j := 8) hpc13 (by decide) (by decide) dec_843 (by decide) hx5_13 hx6_13
  obtain ⟨s15, r15, hpc15, hrg15, hms15, hw9_15, ho15⟩ := hsd_step (j := 9) hpc14 (by decide) (by decide) dec_844 (by decide) ((hrg14 .x5).trans hx5_13) ((hrg14 .x6).trans hx6_13)
  obtain ⟨s16, r16, hpc16, hu16⟩ := exec_addi (regions := regions) hpc15 (by decide) dec_845
  have hx6_16 : s16.getReg .x6 = word 5 := by rw [hu16.get_eq (by decide), show s15.getReg .x0 = 0#64 from rfl]; decide
  have hx5_16 : s16.getReg .x5 = word (slotAddr s0 311) := by rw [hu16.get_ne (by decide), hrg15 .x5, hrg14 .x5, hx5_13]
  obtain ⟨s17, r17, hpc17, hrg17, hms17, hw10_17, ho17⟩ := hsd_step (j := 10) hpc16 (by decide) (by decide) dec_846 (by decide) hx5_16 hx6_16
  have hmsAll : MemOnlySlot s0 311 s s17 :=
    ((((((((((((((((MemOnlySlot.of_eq hu0.2).trans (MemOnlySlot.of_eq hu1.2)).trans hms2).trans hms3).trans hms4).trans
      (MemOnlySlot.of_eq hu5.2)).trans hms6).trans hms7).trans hms8).trans
      (MemOnlySlot.of_eq hu9.2)).trans hms10).trans hms11).trans hms12).trans (MemOnlySlot.of_eq hu13.2)).trans hms14).trans hms15).trans
      (MemOnlySlot.of_eq hu16.2) |>.trans hms17
  have hc17 : CoreRegs s0 k outBase inBase s17 :=
    ((((((((((((((((hc.of_regUpdate hu0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regEq hrg2).of_regEq hrg3).of_regEq hrg4)
      |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regEq hrg6).of_regEq hrg7).of_regEq hrg8)
      |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regEq hrg10).of_regEq hrg11).of_regEq hrg12)
      |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regEq hrg14).of_regEq hrg15)
      |>.of_regUpdate hu16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.of_regEq hrg17
  have rAll := r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
    |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17
  refine ⟨s17, rAll.mono (by omega) (by omega), hpc17, hc17, hmsAll,
    hlll.preserve_temp_slot hv.inMem hk12 (by omega) (by unfold NUM_SLOTS; omega) hmsAll, ?_⟩
  intro i hi
  interval_cases i
  · rw [ho17 0 (by decide) (by decide), hu16.2, ho15 0 (by decide) (by decide), ho14 0 (by decide) (by decide), hu13.2,
        ho12 0 (by decide) (by decide), ho11 0 (by decide) (by decide), ho10 0 (by decide) (by decide), hu9.2,
        ho8 0 (by decide) (by decide), ho7 0 (by decide) (by decide), ho6 0 (by decide) (by decide), hu5.2,
        ho4 0 (by decide) (by decide), ho3 0 (by decide) (by decide), hw0_2]; rfl
  · rw [ho17 1 (by decide) (by decide), hu16.2, ho15 1 (by decide) (by decide), ho14 1 (by decide) (by decide), hu13.2,
        ho12 1 (by decide) (by decide), ho11 1 (by decide) (by decide), ho10 1 (by decide) (by decide), hu9.2,
        ho8 1 (by decide) (by decide), ho7 1 (by decide) (by decide), ho6 1 (by decide) (by decide), hu5.2,
        ho4 1 (by decide) (by decide), hw1_3]; rfl
  · rw [ho17 2 (by decide) (by decide), hu16.2, ho15 2 (by decide) (by decide), ho14 2 (by decide) (by decide), hu13.2,
        ho12 2 (by decide) (by decide), ho11 2 (by decide) (by decide), ho10 2 (by decide) (by decide), hu9.2,
        ho8 2 (by decide) (by decide), ho7 2 (by decide) (by decide), ho6 2 (by decide) (by decide), hu5.2, hw2_4]; rfl
  · rw [ho17 3 (by decide) (by decide), hu16.2, ho15 3 (by decide) (by decide), ho14 3 (by decide) (by decide), hu13.2,
        ho12 3 (by decide) (by decide), ho11 3 (by decide) (by decide), ho10 3 (by decide) (by decide), hu9.2,
        ho8 3 (by decide) (by decide), ho7 3 (by decide) (by decide), hw3_6]; rfl
  · rw [ho17 4 (by decide) (by decide), hu16.2, ho15 4 (by decide) (by decide), ho14 4 (by decide) (by decide), hu13.2,
        ho12 4 (by decide) (by decide), ho11 4 (by decide) (by decide), ho10 4 (by decide) (by decide), hu9.2,
        ho8 4 (by decide) (by decide), hw4_7]; rfl
  · rw [ho17 5 (by decide) (by decide), hu16.2, ho15 5 (by decide) (by decide), ho14 5 (by decide) (by decide), hu13.2,
        ho12 5 (by decide) (by decide), ho11 5 (by decide) (by decide), ho10 5 (by decide) (by decide), hu9.2, hw5_8]; rfl
  · rw [ho17 6 (by decide) (by decide), hu16.2, ho15 6 (by decide) (by decide), ho14 6 (by decide) (by decide), hu13.2,
        ho12 6 (by decide) (by decide), ho11 6 (by decide) (by decide), hw6_10]; rfl
  · rw [ho17 7 (by decide) (by decide), hu16.2, ho15 7 (by decide) (by decide), ho14 7 (by decide) (by decide), hu13.2,
        ho12 7 (by decide) (by decide), hw7_11]; rfl
  · rw [ho17 8 (by decide) (by decide), hu16.2, ho15 8 (by decide) (by decide), hw8_14]; rfl
  · rw [ho17 9 (by decide) (by decide), hu16.2, hw9_15]; rfl
  · exact hw10_17
  · rw [ho17 11 (by decide) (by decide), hu16.2, ho15 11 (by decide) (by decide), ho14 11 (by decide) (by decide),
        hu13.2, hw11_12]; rfl

/-- Top-level Reg64 Fast SVP Enumeration theorem (`825` -> `417`):
- For `1 ≤ k ≤ 6`: jumps immediately to `417`, returning `δ = 29/30` LLL `st.B 0` (`γ ≤ 1.517 < 1.5884`).
- For `7 ≤ k ≤ 12`: runs 64-bit-register exact SVP box DFS (`≤ 1.83 × 10^{12}` cycles, `0` extra slots),
  with Cohn-Elkies top-level radius `R[11] = 3` and `lvl=0` 64-bit `DIVU` fast path,
  certifying `HermiteShortVector 15884 10000 basis0 bestV`! -/
theorem svp_enum_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} {st : LLLState k}
    (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hdet : basis0.det ≠ 0) (hfit : EntriesFit 19 basis0)
    (hinv : LLLInv basis0 k st)
    {s : State} (hpc : s.pc = pcAt 825) (hc : CoreRegs s0 k outBase inBase s)
    (hmat : StateMatchesLLL s0 k s st) :
    ∃ (outV : Fin k → Int) (sF : State),
      BoundedRuns regions RiscvArtifact.image s sF 1830000000000 1830000000000 ∧
      sF.pc = pcAt 417 ∧ CoreRegs s0 k outBase inBase sF ∧
      MemOnlyScratch s0 s sF ∧
      (∀ t : Fin k, readS20 sF.getMem (slotAddr s0 t.val) = outV t) ∧
      HermiteShortVector 15884 10000 basis0 outV ∧
      (∀ t : Fin k, -(2 : Int) ^ 63 ≤ outV t ∧ outV t < (2 : Int) ^ 63) := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_825
  have hx5_1 : s1.getReg .x5 = word 7 := by rw [hu1.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; decide
  have hx9_1 : s1.getReg .x9 = word k := by rw [hu1.get_ne (by decide), hc.2.2.2.1]
  have hc1 := hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hrg2, hme2⟩ := exec_blt (regions := regions) (tgtIdx := 417) hpc1 (by decide) dec_826 (by decide)
  have hc2 := hc1.of_regEq hrg2
  have hmem2_s : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hme2, hu1.2]
  by_cases hk7 : k < 7
  · -- `1 ≤ k ≤ 6`: branch taken directly to `417`!
    have hlt7 : BitVec.slt (s1.getReg .x9) (s1.getReg .x5) = true := by
      rw [hx9_1, hx5_1, bv64_slt_word_iff (by omega) (by omega)]; simp [hk7]
    rw [if_pos hlt7] at hpc2
    obtain ⟨hshort, hfit64⟩ := lll_le6_quality hk1 (by omega) hdet hinv
    exact ⟨st.B ⟨0, hk1⟩, s2, (r1.thenDo r2).mono (by omega) (by omega), hpc2, hc2,
      MemOnlyScratch.of_memEq hmem2_s,
      fun t => by simpa [Nat.mul_zero, Nat.zero_add] using (hmat.of_memEq hmem2_s).match_B ⟨0, hk1⟩ t,
      hshort, hfit64⟩
  · -- `7 ≤ k ≤ 12`: run full reg64 SVP box enumeration!
    have hk7' : 7 ≤ k := by omega
    have hge7 : BitVec.slt (s1.getReg .x9) (s1.getReg .x5) = false := by
      rw [hx9_1, hx5_1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_neg (by rw [hge7]; decide)] at hpc2
    -- 1. Init R_SLOT (`827..846`)
    obtain ⟨s3, r3, hpc3, hc3, hms3, hlll3, hR3⟩ := svp_init_R_spec hv hk12 hpc2 hc2 (hmat.of_memEq hmem2_s)
    -- 2. Init BESTV_SLOT[0..k-1] (`304`) = low word of B[0][0..k-1] (`847..861`)
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_847
    have hc4 := hc3.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx21_4 : s4.getReg .x21 = word 0 := by rw [hu4.get_eq (by decide), show s3.getReg .x0 = 0#64 from rfl]; decide
    have hinit_bv : ∀ (rem t : Nat) {sC : State}, t + rem = k →
        sC.pc = pcAt 848 → CoreRegs s0 k outBase inBase sC → sC.getReg .x21 = word t →
        StateMatchesLLL s0 k sC st →
        (∀ i < 12, sC.getMem (word (slotAddr s0 311 + 8 * i)) = word (R_val i)) →
        (∀ t' : Fin k, t'.val < t → sC.getMem (word (slotAddr s0 304 + 8 * t'.val)) = BitVec.ofInt 64 (st.B ⟨0, hk1⟩ t')) →
        ∃ s', BoundedRuns regions RiscvArtifact.image sC s' (16 * rem + 1) (20 * rem + 1) ∧
          s'.pc = pcAt 862 ∧ CoreRegs s0 k outBase inBase s' ∧ MemOnlyScratch s0 sC s' ∧
          StateMatchesLLL s0 k s' st ∧
          (∀ i < 12, s'.getMem (word (slotAddr s0 311 + 8 * i)) = word (R_val i)) ∧
          (∀ t' : Fin k, s'.getMem (word (slotAddr s0 304 + 8 * t'.val)) = BitVec.ofInt 64 (st.B ⟨0, hk1⟩ t')) := by
      intro rem
      induction rem with
      | zero =>
        intro t sC htr hpcC hcC hx21C hlllC hRC hbvC
        obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 862) hpcC (by decide) dec_848 (by decide)
        have hge : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = false := by
          rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
        rw [if_pos hge] at hpca
        exact ⟨sa, ra.mono (by omega) (by omega), hpca, hcC.of_regEq hrga, MemOnlyScratch.of_memEq hmea,
          hlllC.of_memEq hmea, fun i hi => (hmea _).trans (hRC i hi),
          fun t' => (hmea _).trans (hbvC t' (by have := t'.isLt; omega))⟩
      | succ rem ih =>
        intro t sC htr hpcC hcC hx21C hlllC hRC hbvC
        have htk : t < k := by omega
        obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 862) hpcC (by decide) dec_848 (by decide)
        have hlt : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = true := by
          rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
        rw [if_neg (by rw [hlt]; decide)] at hpca
        obtain ⟨sb, rb, hpcb, hub⟩ := exec_mat0_addr regions (i := 0) (j := t) hpca (by decide)
          dec_849 dec_850 dec_851 dec_852 (by decide) (by decide) (by decide) (by decide)
          ((hrga .x3).trans hcC.1) ((hrga .x4).trans hcC.2.1) ((hrga .x8).trans hcC.2.2.1) rfl ((hrga .x21).trans hx21C)
        obtain ⟨sc, rc, hpcc, huc⟩ := exec_ld (regions := regions) (addr := slotAddr s0 (12 * 0 + t)) hpcb (by decide) dec_853
          (by rw [hub.get_eq (by decide), add_sext_zero])
          (by have := hv.limb_inMem (slot := 12 * 0 + t) (by unfold NUM_SLOTS; omega) (j := 0) (by decide); simpa using this)
          (by have := hv.limb_aligned (12 * 0 + t) 0; simpa using this)
          (by have := (hv.perm (12 * 0 + t) (by unfold NUM_SLOTS; omega) 0 (by decide)).1; simpa using this)
        obtain ⟨sd, rd, hpcd, hx7d, hrgd, hmed⟩ := exec_word_addr regions (slot := 304) (v := t) hpcc (by decide) (by omega)
          dec_854 dec_855 dec_856 dec_857 dec_858 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [huc.get_ne (by decide), hub.get_ne (by decide), hrga .x3, hcC.1])
          (by rw [huc.get_ne (by decide), hub.get_ne (by decide), hrga .x8, hcC.2.2.1])
          (by rw [huc.get_ne (by decide), hub.get_ne (by decide), hrga .x21, hx21C])
        obtain ⟨se, re, hpce, hrge, hsde⟩ := exec_sd (regions := regions) (addr := slotAddr s0 304 + 8 * t) hpcd (by decide) dec_859
          (by rw [hx7d, add_sext_zero])
          (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
          (hv.limb_aligned 304 t) (hv.perm 304 (by unfold NUM_SLOTS; omega) t (by unfold LIMBS; omega)).2
        obtain ⟨sf, rf, hpcf, huf⟩ := exec_addi (regions := regions) hpce (by decide) dec_860
        obtain ⟨sg, rg, hpcg, hug⟩ := exec_jal (regions := regions) (tgtIdx := 848) hpcf (by decide) dec_861 (by decide)
        have hmemd_C : ∀ a, sd.getMem a = sC.getMem a := fun a => by rw [hmed, huc.2, hub.2, hmea]
        have hmemg_e : ∀ a, sg.getMem a = se.getMem a := fun a => by rw [hug.2, huf.2]
        have hmse : MemOnlySlot s0 304 sC se := fun a ha => by
          rw [hsde a, if_neg (ha t (by unfold LIMBS; omega)), hmemd_C]
        have hx6d : sd.getReg .x6 = BitVec.ofInt 64 (st.B ⟨0, hk1⟩ ⟨t, htk⟩) := by
          rw [hrgd .x6 (by decide) (by decide), huc.get_eq (by decide), hub.2, hmea]
          have hB := hlllC.match_B ⟨0, hk1⟩ ⟨t, htk⟩
          rw [← hB]; exact readS20_low_limb_uncond sC.getMem _
        have hcg := ((((((hcC.of_regEq hrga).of_regUpdate hub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regEqExcept2 hrgd (by decide) (by decide)).of_regEq hrge)
          |>.of_regUpdate huf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hug (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hx21g : sg.getReg .x21 = word (t + 1) := by
          rw [hug.get_ne (by decide), huf.get_eq (by decide), hrge .x21, hrgd .x21 (by decide) (by decide),
              huc.get_ne (by decide), hub.get_ne (by decide), hrga .x21, hx21C, word_add_sext_one]
        obtain ⟨s', rrest, hpc', hc', hms', hlll', hR', hbv'⟩ :=
          ih (t + 1) (by omega) hpcg hcg hx21g
            ((hlllC.preserve_temp_slot hv.inMem hk12 (by omega) (by unfold NUM_SLOTS; omega) hmse).of_memEq hmemg_e)
            (fun i hi => by
              rw [hmemg_e, hmse _ (fun j hj => slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
                (by unfold LIMBS; omega) hj (Or.inl (by decide)))]; exact hRC i hi)
            (fun t' ht' => by
              rw [hmemg_e, hsde]
              by_cases heq : t'.val = t
              · have hft : t' = ⟨t, htk⟩ := Fin.ext heq
                rw [hft, if_pos rfl, hx6d]
              · rw [if_neg (slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
                  (by have := t'.isLt; unfold LIMBS; omega) (by unfold LIMBS; omega) (Or.inr heq)), hmemd_C]
                exact hbvC t' (by omega))
        have hms_step : MemOnlyScratch s0 sC sg :=
          (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hmse).trans (MemOnlyScratch.of_memEq hmemg_e)
        have rstep := ra.thenDo rb |>.thenDo rc |>.thenDo rd |>.thenDo re |>.thenDo rf |>.thenDo rg
        exact ⟨s', (rstep.thenDo rrest).mono (by omega) (by omega), hpc', hc', hms_step.trans hms', hlll', hR', hbv'⟩
    obtain ⟨s5, r5, hpc5, hc5, hms5, hlll5, hR5, hbv5⟩ :=
      hinit_bv k 0 (by omega) hpc4 hc4 hx21_4 (hlll3.of_memEq hu4.2) (fun i hi => (hu4.2 _).trans (hR3 i hi)) (fun _ h => by omega)
    -- 3. Init x23 = d[1] (`862..865`) and x20 = k - 1 (`866`)
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_slot_addr regions 289 hpc5 (by decide) dec_862 dec_863 dec_864
      (by decide) hc5.1 hc5.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_ld (regions := regions) (addr := slotAddr s0 289) hpc6 (by decide) dec_865
      (by rw [hu6.get_eq (by decide), add_sext_zero])
      (by have := hv.limb_inMem (slot := 289) (by unfold NUM_SLOTS; omega) (j := 0) (by decide); simpa using this)
      (by have := hv.limb_aligned 289 0; simpa using this)
      (by have := (hv.perm 289 (by unfold NUM_SLOTS; omega) 0 (by decide)).1; simpa using this)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_addi (regions := regions) hpc7 (by decide) dec_866
    have hmem10_5 : ∀ a, s10.getMem a = s5.getMem a := fun a => by rw [hu10.2, hu7.2, hu6.2]
    have hc10 := ((hc5.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx20_10 : s10.getReg .x20 = word (k - 1) := by
      rw [hu10.get_eq (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hc5.2.2.2.1,
          show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hk1]
    obtain ⟨bstar, mu, gs, _, _, _, _⟩ := hinv.exists_gs
    have hB0_norm : normSqZ (st.B ⟨0, hk1⟩) = st.d 1 := by
      have hQ : (normSqZ (st.B ⟨0, hk1⟩) : ℚ) = (st.d 1 : ℚ) := by
        rw [gs.normSq_eq ⟨0, hk1⟩, gs.d_eq ⟨0, hk1⟩, gs.d_zero, Int.cast_one, one_mul, Finset.sum_eq_single ⟨0, hk1⟩]
        · rw [gs.diag_one, one_pow, one_mul]
        · intro r _ hne
          have hgt : (⟨0, hk1⟩ : Fin k) < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
          rw [gs.upper_zero _ r hgt]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      exact_mod_cast hQ
    have hd1_pos : 0 < st.d 1 := gs.d_pos 1 hk1
    have hx23_10 : s10.getReg .x23 = word (st.d 1).toNat := by
      rw [hu10.get_ne (by decide), hu7.get_eq (by decide), hu6.2]
      have hd := hlll5.match_d 1 hk1
      rw [← hd, readS20_low_limb_uncond s5.getMem _, hd, bv64_ofInt_nonneg_eq_word (le_of_lt hd1_pos)]
    have hqual0 := lll_final_quality hk1 hk12 hdet hinv
    let c0 : Nat → Int := fun i => (s10.getMem (word (slotAddr s0 309 + 8 * i))).toInt
    let hi0 : Nat → Int := fun i => (s10.getMem (word (slotAddr s0 310 + 8 * i))).toInt
    have hmem10 : SVPMemInv s0 basis0 st s10 (st.B ⟨0, hk1⟩) (st.d 1) c0 hi0 :=
      { lll := hlll5.of_memEq hmem10_5
        R_ok := fun i hi => (hmem10_5 _).trans (hR5 i hi)
        bestV_ok := fun t => (hmem10_5 _).trans (hbv5 t)
        c_ok := fun i _ => by dsimp only [c0]; rw [BitVec.ofInt_toInt]
        hi_ok := fun i _ => by dsimp only [hi0]; rw [BitVec.ofInt_toInt]
        best_ne0 := hqual0.1.1
        best_lat := hqual0.1.2.1
        best_norm := hB0_norm.symm
        best_pos := hd1_pos
        best_le_B0 := fun _ => by rw [hB0_norm] }
    -- 4. Run full DFS `svp_enter_spec (k - 1)` (`867` -> `1037` with `x20 = word k`)
    have hbox0 : InBoxAbove st ((k - 1) + 1) c0 := fun j hj => by have := j.isLt; omega
    obtain ⟨bestV, bestN, cF, hiF, s11, rDFS, hpc11, hc11, hx20_11, _, hmsDFS, hmem11, _, _, hminDFS⟩ :=
      svp_enter_spec hv hk1 hk12 hinv (k - 1) (by omega) hbox0 hpc10 hc10 hx20_10 hx23_10 hmem10
    -- 5. At `1037` (`svp_next`): `x20 = word k` -> `BGE x20 x9 -> 1056` taken!
    obtain ⟨s12, r12, hpc12, hrg12, hme12⟩ := exec_bge (regions := regions) (tgtIdx := 1056) hpc11 (by decide) dec_1037 (by decide)
    have hge_done : BitVec.slt (s11.getReg .x20) (s11.getReg .x9) = false := by
      rw [hx20_11, show k - 1 + 1 = k by omega, hc11.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp
    rw [if_pos hge_done] at hpc12
    -- 6. Copy `BESTV_SLOT[0..k-1]` (`304`) -> `B[0][0..k-1]` via `set_i64` (`1056..1070`) and jump to `417` (`1071`)
    have hbestV_fit64 := coord_fit64_of_le_B0 hk1 hk12 hinv (hmem11.best_norm ▸ hmem11.best_le_B0 hk1)
    obtain ⟨s13, r13, hpc13, hu13⟩ := exec_addi (regions := regions) hpc12 (by decide) dec_1056
    have hc13 := (hc11.of_regEq hrg12).of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx21_13 : s13.getReg .x21 = word 0 := by rw [hu13.get_eq (by decide), show s12.getReg .x0 = 0#64 from rfl]; decide
    have hcopy_out : ∀ (rem t : Nat) {sC : State}, t + rem = k →
        sC.pc = pcAt 1057 → CoreRegs s0 k outBase inBase sC → sC.getReg .x21 = word t →
        (∀ t' : Fin k, sC.getMem (word (slotAddr s0 304 + 8 * t'.val)) = BitVec.ofInt 64 (bestV t')) →
        (∀ t' : Fin k, t'.val < t → readS20 sC.getMem (slotAddr s0 t'.val) = bestV t') →
        ∃ s', BoundedRuns regions RiscvArtifact.image sC s' (100 * rem + 1) (105 * rem + 1) ∧
          s'.pc = pcAt 1071 ∧ CoreRegs s0 k outBase inBase s' ∧ MemOnlyScratch s0 sC s' ∧
          (∀ t' : Fin k, readS20 s'.getMem (slotAddr s0 t'.val) = bestV t') := by
      intro rem
      induction rem with
      | zero =>
        intro t sC htr hpcC hcC hx21C _ hprevC
        obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 1071) hpcC (by decide) dec_1057 (by decide)
        have hge : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = false := by
          rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
        rw [if_pos hge] at hpca
        exact ⟨sa, ra.mono (by omega) (by omega), hpca, hcC.of_regEq hrga, MemOnlyScratch.of_memEq hmea,
          fun t' => (readS20_congr (fun _ _ => hmea _)).trans (hprevC t' (by have := t'.isLt; omega))⟩
      | succ rem ih =>
        intro t sC htr hpcC hcC hx21C hbvC hprevC
        have htk : t < k := by omega
        obtain ⟨sa, ra, hpca, hrga, hmea⟩ := exec_bge (regions := regions) (tgtIdx := 1071) hpcC (by decide) dec_1057 (by decide)
        have hlt : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = true := by
          rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
        rw [if_neg (by rw [hlt]; decide)] at hpca
        obtain ⟨sb, rb, hpcb, hub⟩ := exec_mat0_addr regions (i := 0) (j := t) hpca (by decide)
          dec_1058 dec_1059 dec_1060 dec_1061 (by decide) (by decide) (by decide) (by decide)
          ((hrga .x3).trans hcC.1) ((hrga .x4).trans hcC.2.1) ((hrga .x8).trans hcC.2.2.1) rfl ((hrga .x21).trans hx21C)
        obtain ⟨sc, rc, hpcc, hx5c, hrgc, hmec⟩ := exec_word_addr regions (slot := 304) (v := t) hpcb (by decide) (by omega)
          dec_1062 dec_1063 dec_1064 dec_1065 dec_1066 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [hub.get_ne (by decide), hrga .x3, hcC.1])
          (by rw [hub.get_ne (by decide), hrga .x8, hcC.2.2.1])
          (by rw [hub.get_ne (by decide), hrga .x21, hx21C])
        obtain ⟨sd, rd, hpcd, hud⟩ := exec_ld (regions := regions) (addr := slotAddr s0 304 + 8 * t) hpcc (by decide) dec_1067
          (by rw [hx5c, add_sext_zero])
          (hv.limb_inMem (by unfold NUM_SLOTS; omega) (by unfold LIMBS; omega))
          (hv.limb_aligned 304 t) (hv.perm 304 (by unfold NUM_SLOTS; omega) t (by unfold LIMBS; omega)).1
        obtain ⟨se, re, hpce, hue⟩ := exec_jal (regions := regions) (tgtIdx := 534) hpcd (by decide) dec_1068 (by decide)
        have hmeme_C : ∀ a, se.getMem a = sC.getMem a := fun a => by rw [hue.2, hud.2, hmec, hub.2, hmea]
        have hce := ((((hcC.of_regEq hrga).of_regUpdate hub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regEqExcept2 hrgc (by decide) (by decide))
          |>.of_regUpdate hud (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hue (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have ha1e : se.getReg .x11 = BitVec.ofInt 64 (bestV ⟨t, htk⟩) := by
          rw [hue.get_ne (by decide), hud.get_eq (by decide), hmec, hub.2, hmea]; exact hbvC ⟨t, htk⟩
        obtain ⟨sf, rf, hpcf, hlrf, hmsf, hset⟩ :=
          set_i64_spec hv (dstSlot := 12 * 0 + t) (retIdx := 1069) (v := BitVec.ofInt 64 (bestV ⟨t, htk⟩))
            (by unfold NUM_SLOTS; omega) (by decide) hpce (hue.get_eq (by decide)) hce.1
            (by rw [hue.get_ne (by decide), hud.get_ne (by decide), hrgc .x10 (by decide) (by decide), hub.get_eq (by decide)])
            ha1e
        obtain ⟨sg, rg, hpcg, hug⟩ := exec_addi (regions := regions) hpcf (by decide) dec_1069
        obtain ⟨sh, rh, hpch, huh⟩ := exec_jal (regions := regions) (tgtIdx := 1057) hpcg (by decide) dec_1070 (by decide)
        have hmemh_f : ∀ a, sh.getMem a = sf.getMem a := fun a => by rw [huh.2, hug.2]
        have hch := ((hce.of_leaf hlrf).of_regUpdate hug (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate huh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hx21h : sh.getReg .x21 = word (t + 1) := by
          rw [huh.get_ne (by decide), hug.get_eq (by decide), hlrf.2.2.2.2.2.2.2.1,
              hue.get_ne (by decide), hud.get_ne (by decide), hrgc .x21 (by decide) (by decide),
              hub.get_ne (by decide), hrga .x21, hx21C, word_add_sext_one]
        obtain ⟨s', rrest, hpc', hc', hms', hprev'⟩ :=
          ih (t + 1) (by omega) hpch hch hx21h
            (fun t' => by
              rw [hmemh_f, hmsf _ (fun j hj => slot_addr_ne hv.inMem (by unfold NUM_SLOTS; omega) (by unfold NUM_SLOTS; omega)
                (by have := t'.isLt; unfold LIMBS; omega) hj (Or.inl (by omega))), hmeme_C]; exact hbvC t')
            (fun t' ht' => by
              rw [readS20_congr (fun _ _ => hmemh_f _)]
              by_cases heq : t'.val = t
              · have hft : t' = ⟨t, htk⟩ := Fin.ext heq
                rw [hft]; simpa [Nat.mul_zero, Nat.zero_add] using hset.trans
                  (bv64_ofInt_toInt_small (hbestV_fit64 ⟨t, htk⟩).1 (hbestV_fit64 ⟨t, htk⟩).2)
              · rw [hmsf.readS20_other hv.inMem (by unfold NUM_SLOTS; omega) (by have := t'.isLt; unfold NUM_SLOTS; omega) (by omega),
                    readS20_congr (fun _ _ => hmeme_C _)]; exact hprevC t' (by omega))
        have hms_step : MemOnlyScratch s0 sC sh :=
          ((MemOnlyScratch.of_memEq hmeme_C).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hmsf)).trans (MemOnlyScratch.of_memEq hmemh_f)
        have rstep := ra.thenDo rb |>.thenDo rc |>.thenDo rd |>.thenDo re |>.thenDo rf |>.thenDo rg |>.thenDo rh
        exact ⟨s', (rstep.thenDo rrest).mono (by omega) (by omega), hpc', hc', hms_step.trans hms', hprev'⟩
    obtain ⟨s14, r14, hpc14, hc14, hms14, hout14⟩ :=
      hcopy_out k 0 (by omega) hpc13 hc13 hx21_13
        (fun t' => ((hu13.2 _).trans (hme12 _)).trans (hmem11.bestV_ok t'))
        (fun _ h => by omega)
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_jal (regions := regions) (tgtIdx := 417) hpc14 (by decide) dec_1071 (by decide)
    -- 7. Invoke Cohn-Elkies + box completeness theorem `svp_best_quality`!
    obtain ⟨hshort, hfit64⟩ := svp_best_quality hk7' hk12 hdet hfit hinv bestV
      hmem11.best_lat hmem11.best_ne0 (hmem11.best_norm ▸ hmem11.best_le_B0 hk1)
      (fun cExt hboxExt hne0 => hmem11.best_norm ▸ hminDFS cExt (fun i hi hik => by omega) hboxExt hne0)
    have hbudget := svpSubBudget_le k hk7' hk12
    have hmsAll : MemOnlyScratch s0 s s15 :=
      ((((((((MemOnlyScratch.of_memEq hmem2_s).trans (MemOnlyScratch.of_slot (by unfold NUM_SLOTS; omega) hms3))
        |>.trans (MemOnlyScratch.of_memEq hu4.2))
        |>.trans hms5)
        |>.trans (MemOnlyScratch.of_memEq hmem10_5))
        |>.trans hmsDFS)
        |>.trans (MemOnlyScratch.of_memEq hme12))
        |>.trans (MemOnlyScratch.of_memEq hu13.2))
        |>.trans hms14 |>.trans (MemOnlyScratch.of_memEq hu15.2)
    have rAll := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r10 |>.thenDo rDFS |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15
    exact ⟨bestV, s15, rAll.mono (by omega) (by omega), hpc15,
      hc14.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hmsAll, fun t => (readS20_congr (fun _ _ => hu15.2 _)).trans (hout14 t), hshort, hfit64⟩

end HermiteSVP.LLL12
