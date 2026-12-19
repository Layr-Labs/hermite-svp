import Submission.SignExtend
import Submission.Claim

namespace HermiteSVP.FirstColumn

open Riscv RiscvCandidate RiscvZkvm.Rv64

theorem inputBytes_le {p k : Nat} (hk : k ≤ 512) (hp : p ≤ 512) :
    inputBytes p k ≤ 6291464 := by
  have hiw := inputLimbs_le hp
  have hsquare : k * k ≤ 512 * 512 := Nat.mul_le_mul hk hk
  have hmul : k * k * inputLimbs p ≤ (512 * 512) * 3 := Nat.mul_le_mul hsquare hiw
  unfold inputBytes
  omega

theorem outputBytes_le {p k : Nat} (hk : k ≤ 512) (hp : p ≤ 512) :
    outputBytes p k (2^149) 1 ≤ 20480 := by
  have how := outputLimbs_le hp
  have hmul : k * outputLimbs p (2^149) 1 ≤ 512 * 5 := Nat.mul_le_mul hk how
  unfold outputBytes
  rw [Nat.mul_assoc]
  omega

theorem src_upper {p k i t : Nat} (hk : 0 < k) (hi : i < k)
    (ht : t < inputLimbs p) : src p k i t + 8 ≤ riscvDimensionOutputBase p k := by
  have hki : k * i + 1 ≤ k * k := by
    have h := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega)
    have hid : k * (i + 1) = k * i + k := by ring
    rw [hid] at h
    omega
  have hidx : (k * i) * inputLimbs p + t + 1 ≤ (k * k) * inputLimbs p := by
    calc
      (k * i) * inputLimbs p + t + 1 ≤ (k * i) * inputLimbs p + inputLimbs p := by omega
      _ = (k * i + 1) * inputLimbs p := by ring
      _ ≤ (k * k) * inputLimbs p := Nat.mul_le_mul_right _ hki
  unfold src riscvDimensionOutputBase inputBytes
  omega

theorem dst_upper {p k a b i u : Nat} (hi : i < k)
    (hu : u < outputLimbs p a b) :
    dst p k a b i u + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k a b := by
  have hidx : i * outputLimbs p a b + u + 1 ≤ k * outputLimbs p a b := by
    calc
      i * outputLimbs p a b + u + 1 ≤ i * outputLimbs p a b + outputLimbs p a b := by omega
      _ = (i + 1) * outputLimbs p a b := by ring
      _ ≤ k * outputLimbs p a b := Nat.mul_le_mul_right _ (by omega)
  unfold dst outputBytes
  rw [Nat.mul_assoc]
  have heq : 8 * (i * outputLimbs p a b + u + 1) ≤ 8 * (k * outputLimbs p a b) :=
    Nat.mul_le_mul_left 8 hidx
  omega

theorem src_lt {p k i t : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (ht : t < inputLimbs p) : src p k i t < 2^64 := by
  have h := src_upper hk hi ht
  have hb : inputBytes p k ≤ 6291464 := inputBytes_le (k := k) (p := p) (by omega) hp
  unfold src at h ⊢
  unfold riscvDimensionOutputBase at h
  unfold DIMENSION_INPUT_BASE at h ⊢
  omega

theorem dst_lt {p k i u : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (hu : u < outputLimbs p (2^149) 1) : dst p k (2^149) 1 i u < 2^64 := by
  have h := dst_upper hi hu
  have hiB : inputBytes p k ≤ 6291464 := inputBytes_le (k := k) (p := p) (by omega) hp
  have hoB : outputBytes p k (2^149) 1 ≤ 20480 := outputBytes_le (k := k) (p := p) (by omega) hp
  unfold dst at h ⊢
  unfold riscvDimensionOutputBase at h ⊢
  unfold DIMENSION_INPUT_BASE at h ⊢
  omega

theorem src_ne_dst {p k i i' t u : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (hi' : i' < k) (ht : t < inputLimbs p)
    (hu : u < outputLimbs p (2^149) 1) : src p k i t ≠ dst p k (2^149) 1 i' u := by
  have hsrc := src_upper hk hi ht
  have hdst : riscvDimensionOutputBase p k ≤ dst p k (2^149) 1 i' u := by
    unfold dst; omega
  omega

theorem dst_ne_dst {p k a b i i' u u' : Nat} (hi : i < k) (hi' : i' < k)
    (hu : u < outputLimbs p a b) (hu' : u' < outputLimbs p a b)
    (h : (i, u) ≠ (i', u')) : dst p k a b i u ≠ dst p k a b i' u' := by
  unfold dst
  have hidx : i * outputLimbs p a b + u ≠ i' * outputLimbs p a b + u' := by
    intro heq
    apply h
    have hii : i = i' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hm : (i + 1) * outputLimbs p a b ≤ i' * outputLimbs p a b :=
          Nat.mul_le_mul_right _ (by omega)
        have hid : (i + 1) * outputLimbs p a b = i * outputLimbs p a b + outputLimbs p a b := by ring
        omega
      · have hm : (i' + 1) * outputLimbs p a b ≤ i * outputLimbs p a b :=
          Nat.mul_le_mul_right _ (by omega)
        have hid : (i' + 1) * outputLimbs p a b = i' * outputLimbs p a b + outputLimbs p a b := by ring
        omega
    subst hii
    have : u = u' := by omega
    simp [this]
  omega

theorem source_permitted {p k i t : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (S a b : Nat) (hi : i < k) (ht : t < inputLimbs p) :
    (dimensionRegions p k program S a b).permits program (word (src p k i t)).toNat 8 false = true := by
  have haddr := src_lt hk hkp hp hi ht
  have hupper := src_upper hk hi ht
  have hcontains : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (src p k i t) 8 = true := by
    simp only [regionContains, decide_eq_true_eq]
    constructor
    · unfold src; omega
    · exact hupper
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, hcontains]

theorem destination_permitted {p k i u : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (S a b : Nat) (hi : i < k) (hu : u < outputLimbs p a b)
    (hb : outputBytes p k a b ≤ 8 * 512 * 5) :
    (dimensionRegions p k program S a b).permits program (word (dst p k a b i u)).toNat 8 true = true := by
  have haddr : dst p k a b i u < 2^64 := by
    have h := dst_upper (a := a) (b := b) hi hu
    have hiB : inputBytes p k ≤ 6291464 := inputBytes_le (by omega) hp
    unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE at *
    omega
  have hupper := dst_upper (a := a) (b := b) hi hu
  have hcontains : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
      (dst p k a b i u) 8 = true := by
    simp only [regionContains, decide_eq_true_eq]
    constructor
    · unfold dst; omega
    · exact hupper
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, hcontains]

theorem fixedSpace_le {p k : Nat} (hk : k ≤ 512) (hp : p ≤ 512) :
    fixedSpaceBits p k program (2^149) 1 ≤ spaceBound := by
  have hi := inputBytes_le hk hp
  have ho := outputBytes_le hk hp
  unfold fixedSpaceBits spaceBound
  rw [program_byteSize]
  simp only [WORD_BITS]
  omega

theorem layoutValid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512) :
    DimensionLayoutValid p k program spaceBound (2^149) 1 := by
  have hi := inputBytes_le (show k ≤ 512 by omega) hp
  have ho := outputBytes_le (show k ≤ 512 by omega) hp
  have hfixed := fixedSpace_le (show k ≤ 512 by omega) hp
  refine ⟨?_, hfixed, ?_⟩
  · rw [program_byteSize]
    unfold Riscv.MAX_PROGRAM_BYTES
    omega
  · rw [program_dataBase]
    have hdiv : (spaceBound - fixedSpaceBits p k program (2^149) 1) / 8 ≤ spaceBound / 8 :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    have hspace : spaceBound / 8 = 6312324 := by decide
    rw [hspace] at hdiv
    show riscvDimensionOutputBase p k + outputBytes p k (2^149) 1 +
      (spaceBound - fixedSpaceBits p k program (2^149) 1) / 8 ≤ 2^64
    unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE at *
    omega

end HermiteSVP.FirstColumn
