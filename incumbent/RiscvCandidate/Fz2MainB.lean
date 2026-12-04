import RiscvCandidate.Fz2MainA

/-!
Mid fused later-row path, main part B: values of the masked four-limb loads and of the dispatch test.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem m4lo_le1 (L : Nat) (hL : L ≤ 1) (w0 w1 : BitVec 64) :
    m4lo (BitVec.ofNat 64 L) w0 w1 = if L = 0 then 0#64 else w0 := by
  unfold m4lo
  interval_cases L
  · rw [show (0 : BitVec 64) - (if BitVec.ult 0 (BitVec.ofNat 64 0) = true then 1 else 0) = 0#64 by decide,
      show (if (BitVec.ofNat 64 0).ult (signExtend12 2) = true then (1 : BitVec 64) else 0) +
        signExtend12 (BitVec.ofInt 12 (-1)) = 0#64 by decide]; simp
  · rw [show (0 : BitVec 64) - (if BitVec.ult 0 (BitVec.ofNat 64 1) = true then 1 else 0) = BitVec.allOnes 64 by decide,
      show (if (BitVec.ofNat 64 1).ult (signExtend12 2) = true then (1 : BitVec 64) else 0) +
        signExtend12 (BitVec.ofInt 12 (-1)) = 0#64 by decide, BitVec.and_allOnes]; simp

theorem m4lo_ge2 (L : Nat) (h2 : 2 ≤ L) (h4 : L ≤ 4) (w0 w1 : BitVec 64) (hw : w0.toNat < 2 ^ 32) :
    m4lo (BitVec.ofNat 64 L) w0 w1 = w0 + w1 <<< (32 : BitVec 6).toNat := by
  unfold m4lo
  have e1 : (0 : BitVec 64) - (if BitVec.ult 0 (BitVec.ofNat 64 L) = true then 1 else 0) = BitVec.allOnes 64 := by
    interval_cases L <;> decide
  have e2 : (if (BitVec.ofNat 64 L).ult (signExtend12 2) = true then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by interval_cases L <;> decide
  rw [e1, e2, BitVec.and_allOnes, BitVec.and_allOnes, or32 _ _ hw]

theorem m4hi_le2 (L : Nat) (hL : L ≤ 2) (w2 w3 : BitVec 64) : m4hi (BitVec.ofNat 64 L) w2 w3 = 0#64 := by
  unfold m4hi
  have e1 : (if (BitVec.ofNat 64 L).ult (signExtend12 3) = true then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = 0#64 := by interval_cases L <;> decide
  have e2 : (0 : BitVec 64) - BitVec.ofNat 64 L >>> (2 : BitVec 6).toNat = 0#64 := by interval_cases L <;> decide
  rw [e1, e2]; simp

theorem m4hi_3 (w2 w3 : BitVec 64) : m4hi (BitVec.ofNat 64 3) w2 w3 = w2 := by
  unfold m4hi
  rw [show (if (BitVec.ofNat 64 3).ult (signExtend12 3) = true then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide,
    show (0 : BitVec 64) - BitVec.ofNat 64 3 >>> (2 : BitVec 6).toNat = 0#64 by decide, BitVec.and_allOnes]; simp

theorem m4hi_4 (w2 w3 : BitVec 64) (hw : w2.toNat < 2 ^ 32) :
    m4hi (BitVec.ofNat 64 4) w2 w3 = w2 + w3 <<< (32 : BitVec 6).toNat := by
  unfold m4hi
  rw [show (if (BitVec.ofNat 64 4).ult (signExtend12 3) = true then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide,
    show (0 : BitVec 64) - BitVec.ofNat 64 4 >>> (2 : BitVec 6).toNat = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.and_allOnes, or32 _ _ hw]

/-- A stored integer of at most four limbs, read by the masked four-word load as two 64-bit words. -/
theorem mload4_value (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (h4 : digits.length ≤ 4) :
    m4lo (BitVec.ofNat 64 digits.length) (s.getMem (P + 16#64)) (s.getMem (P + 24#64)) =
      BitVec.ofNat 64 (limbValue digits % 2 ^ 64) ∧
    m4hi (BitVec.ofNat 64 digits.length) (s.getMem (P + 32#64)) (s.getMem (P + 40#64)) =
      BitVec.ofNat 64 (limbValue digits / 2 ^ 64) ∧ limbValue digits < 2 ^ 128 := by
  obtain ⟨_, _, _, valid, _, _, limbs⟩ := st
  match digits, h4, valid, limbs with
  | [], _, _, _ =>
    refine ⟨?_, ?_, by simp [limbValue]⟩
    · rw [m4lo_le1 _ (by simp)]; simp [limbValue]
    · rw [m4hi_le2 _ (by simp)]; simp [limbValue]
  | [d0], _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    refine ⟨?_, ?_, by simp [limbValue]; omega⟩
    · rw [m0, m4lo_le1 _ (by simp), if_neg (by simp)]; congr 1; simp only [limbValue, limbBase]; omega
    · rw [m4hi_le2 _ (by simp)]; first | (simp [limbValue]; done) | (simp only [limbValue, limbBase]; congr 1; omega)
  | [d0, d1], _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have m1 : s.getMem (P + 24#64) = BitVec.ofNat 64 d1 := limbs ⟨1, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    refine ⟨?_, ?_, by simp [limbValue, limbBase]; omega⟩
    · rw [m0, m1, m4lo_ge2 _ (by simp) (by simp) _ _ (by rw [BitVec.toNat_ofNat]; omega), pair_val d0 d1 v0 v1]
      first | (simp only [limbValue, limbBase]; congr 1; omega) | (simp [limbValue, limbBase]; done)
    · rw [m4hi_le2 _ (by simp)]; first | (simp only [limbValue, limbBase]; congr 1; omega) | (simp [limbValue, limbBase]; done)
  | [d0, d1, d2], _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have m1 : s.getMem (P + 24#64) = BitVec.ofNat 64 d1 := limbs ⟨1, by simp⟩
    have m2 : s.getMem (P + 32#64) = BitVec.ofNat 64 d2 := limbs ⟨2, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    refine ⟨?_, ?_, by simp [limbValue, limbBase]; omega⟩
    · rw [m0, m1, m4lo_ge2 _ (by simp) (by simp) _ _ (by rw [BitVec.toNat_ofNat]; omega), pair_val d0 d1 v0 v1]
      first | (simp only [limbValue, limbBase]; congr 1; omega) | (simp [limbValue, limbBase]; done)
    · rw [m2, show BitVec.ofNat 64 [d0, d1, d2].length = BitVec.ofNat 64 3 from rfl, m4hi_3]
      first | (simp only [limbValue, limbBase]; congr 1; omega) | (simp [limbValue, limbBase]; done)
  | [d0, d1, d2, d3], _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have m1 : s.getMem (P + 24#64) = BitVec.ofNat 64 d1 := limbs ⟨1, by simp⟩
    have m2 : s.getMem (P + 32#64) = BitVec.ofNat 64 d2 := limbs ⟨2, by simp⟩
    have m3 : s.getMem (P + 40#64) = BitVec.ofNat 64 d3 := limbs ⟨3, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    refine ⟨?_, ?_, by simp [limbValue, limbBase]; omega⟩
    · rw [m0, m1, m4lo_ge2 _ (by simp) (by simp) _ _ (by rw [BitVec.toNat_ofNat]; omega), pair_val d0 d1 v0 v1]
      first | (simp only [limbValue, limbBase]; congr 1; omega) | (simp [limbValue, limbBase]; done)
    · rw [m2, m3, show BitVec.ofNat 64 [d0, d1, d2, d3].length = BitVec.ofNat 64 4 from rfl,
        m4hi_4 _ _ (by rw [BitVec.toNat_ofNat]; omega), pair_val d2 d3 v2 v3]
      first | (simp only [limbValue, limbBase]; congr 1; omega) | (simp [limbValue, limbBase]; done)

theorem okBit4_val (L : Nat) (hL : L < 2 ^ 64) : okBit4 (BitVec.ofNat 64 L) = if L < 5 then 1#64 else 0#64 := by
  unfold okBit4
  have : signExtend12 (5 : BitVec 12) = 5#64 := by decide
  rw [this]; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  by_cases h : L < 5 <;> simp [h]

end HermiteSVP.RiscvCandidate.Fz
