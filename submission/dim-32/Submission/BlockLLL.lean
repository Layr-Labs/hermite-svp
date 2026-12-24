import Submission.BlockLLLDefs
import Submission.GenBareiss
import Submission.BigIntOps3
import Submission.Labels
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Verified Windowed Bareiss `99/100`-LLL (`sr_row`, 1002..1060; `block_lll`, 1061..1208)

Direct window-parameterized port of `GenLLL.lean` for `dim-33` DP-Tree AEPS:
- `L = 30` (1919 signed bits per `L`-limb word, 3839 per `2*L`-limb word)
- `k ≤ 33`, `M0 = 2^55` (`gsSqQ ≤ 2^55`, `rowSqQ ≤ 9 * 2^55` between `sr_row` calls)
- `tb = sb + 512`, `aepsHdr = sb + 256..511`
- `sr_row` (`1002..1060`) is factored as a standalone subroutine saving `ra` at `sb + 376`
  (`H_SR_RA`) and reading `i` from `sb + 384` (`H_SR_I`), called by both `block_lll` (`1069`)
  and `aeps_exec` (`2786`).
- `block_lll` (`1061..1208`) runs `99/100`-LLL on window `[a, c)` loaded from `sb + 264`
  (`H_CUR_A`) and `sb + 272` (`H_CUR_C`), preserving rows `< a` and `≥ c`, `T_ZERO(28..29)`,
  `T_ONE(30)`, `eBase`, `nBase`, `euBuf`, and all `aepsHdr` slots except `{376, 384}`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Elementary row update `B[i] := B[i] - q * B[j]` (`a ≤ i < c`, `j < i`) is
window-unimodular on `[a, c)` for the transposed column-major matrix `(Matrix.of B)ᵀ`. -/
private theorem unimodularOnWindow_rowUpdate {k a c i j : Nat}
    (B : Fin k → Fin k → Int) (hai : a ≤ i) (hic : i < c) (hck : c ≤ k) (hji : j < i) (q : Int) :
    HermiteSVP.Compose.UnimodularOnWindow (Matrix.of B)ᵀ
      (Matrix.of (rowUpdate B ⟨i, by omega⟩ ⟨j, by omega⟩ q))ᵀ a c := by
  let fi : Fin k := ⟨i, by omega⟩
  let fj : Fin k := ⟨j, by omega⟩
  have hne : fj ≠ fi := by intro h; have := congrArg Fin.val h; dsimp [fi, fj] at this; omega
  refine ⟨Matrix.transvection fj fi (-q), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro col hcol row
    have hci : col ≠ fi := by intro h; subst h; exact hcol ⟨hai, hic⟩
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, hci, hci.symm]
  · intro col _ hcolc row hrowc
    have hrc : row ≠ col := by intro h; subst h; omega
    have hrj : row ≠ fj := by intro h; have := congrArg Fin.val h; dsimp [fj] at this; omega
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, hrc, hrc.symm, hrj, hrj.symm]
  · rw [Matrix.det_transvection_of_ne fj fi hne]; rfl
  · ext r col
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, rowUpdate, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    by_cases hci : col = fi
    · subst hci
      have hterm : ∑ t : Fin k, (if fj = t ∧ fi = fi then B t r * -q else 0) = B fj r * -q := by
        simp [Finset.sum_ite_eq]
      rw [hterm, if_pos rfl]; ring
    · have hterm : ∑ t : Fin k, (if fj = t ∧ fi = col then B t r * -q else 0) = 0 := by
        simp [Ne.symm hci]
      rw [hterm, if_neg hci, add_zero]

/-- Adjacent row swap `(i - 1, i)` inside `[a, c)` (`a < i < c`) is window-unimodular on `[a, c)`. -/
private theorem unimodularOnWindow_rowSwap {k a c i : Nat}
    (B : Fin k → Fin k → Int) (hai : a < i) (hic : i < c) (hck : c ≤ k) :
    HermiteSVP.Compose.UnimodularOnWindow (Matrix.of B)ᵀ
      (Matrix.of (rowSwap B ⟨i - 1, by omega⟩ ⟨i, by omega⟩))ᵀ a c := by
  let f1 : Fin k := ⟨i - 1, by omega⟩
  let f2 : Fin k := ⟨i, by omega⟩
  have hne : f1 ≠ f2 := by intro h; have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
  let U : Matrix (Fin k) (Fin k) Int :=
    Matrix.of fun row col => if row = Equiv.swap f1 f2 col then (1 : Int) else 0
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro col hcol row
    have hc1 : col ≠ f1 := by intro h; subst h; exact hcol ⟨by dsimp [f1]; omega, by dsimp [f1]; omega⟩
    have hc2 : col ≠ f2 := by intro h; subst h; exact hcol ⟨by dsimp [f2]; omega, by dsimp [f2]; omega⟩
    simp only [U, Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne hc1 hc2]
  · intro col _ hcolc row hrowc
    have hsw_lt : (Equiv.swap f1 f2 col).val < c := by
      by_cases h1 : col = f1
      · rw [h1, Equiv.swap_apply_left]; exact hic
      · by_cases h2 : col = f2
        · rw [h2, Equiv.swap_apply_right]; dsimp [f1]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hcolc
    have hrne : row ≠ Equiv.swap f1 f2 col := by intro h; subst h; omega
    simp only [U, Matrix.of_apply, if_neg hrne]
  · have hU_eq : U = (Matrix.of (rowSwap (fun r col : Fin k => if r = col then (1 : Int) else 0) f1 f2))ᵀ := by
      ext row col
      simp only [U, Matrix.transpose_apply, Matrix.of_apply, rowSwap, eq_comm]
    have hI_eq : Matrix.of (fun r col : Fin k => if r = col then (1 : Int) else 0) = (1 : Matrix (Fin k) (Fin k) Int) := by
      ext r col; simp [Matrix.one_apply]
    rw [hU_eq, Matrix.det_transpose, det_rowSwap _ hne, hI_eq, Matrix.det_one]
    rfl
  · ext r col
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, U, rowSwap,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, f1, f2]

private theorem blll_rdivMod_to_srRowMod {bBase mBase k L sb tb a : Nat}
    (h : RdivMod (tb + 4 * (8 * L)) L sb tb a) : SrRowMod bBase mBase k L sb tb a := by
  simp only [RdivMod, SdivHdr, SrRowMod, SrRowHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h <;> omega

private theorem blll_bareissMod_to_srRowMod {bBase mBase k L sb tb a : Nat}
    (h : BareissMod mBase k L sb tb a) : SrRowMod bBase mBase k L sb tb a := by
  simp only [BareissMod, SrRowMod, SrRowHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h|h|h <;> omega

private theorem blll_bareissMod_to_blockLLLMod {bBase mBase k L sb tb a : Nat}
    (h : BareissMod mBase k L sb tb a) : BlockLLLMod bBase mBase k L sb tb a :=
  srRowMod_to_blockLLLMod (blll_bareissMod_to_srRowMod h)

private theorem blll_mulsMod_to_blockLLLMod {bBase mBase k L sb tb dst a : Nat}
    (hdst : tb ≤ dst ∧ dst + 16 * L ≤ tb + 16 * (8 * L))
    (h : InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨ InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) :
    BlockLLLMod bBase mBase k L sb tb a := by
  simp only [MulsHdr, BlockLLLMod, BlockLLLHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h <;> omega

private theorem blll_bAddr_le_end {bBase k r c : Nat} (hr : r < k) (hc : c < k) :
    bAddr bBase k r c + 8 ≤ bBase + 8 * (k * k) := by
  have h1 : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h2 := Nat.mul_le_mul_left 8 h1
  have h3 : bAddr bBase k r c = bBase + 8 * (r * k + c) := by unfold bAddr; ring
  omega

private theorem blll_not_bareissMod_b {bBase mBase k L sb tb r c : Nat}
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hr : r < k) (hc : c < k) :
    ¬BareissMod mBase k L sb tb (bAddr bBase k r c) := by
  intro h
  have hrc := blll_bAddr_le_end (bBase := bBase) hr hc
  have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
  simp only [BareissMod, BareissHdr, InRange] at h
  rcases h with h | h | h | h | h
  · rcases hb_m with h1 | h1 <;> omega
  · rcases hb_tb with h2 | h2 <;> omega
  · rcases hb_tb with h2 | h2 <;> omega
  · rcases hb_tb with h2 | h2 <;> omega
  · rcases hb_hdr with h3 | h3 <;> omega

private theorem blll_triAddr_disj_slot {mBase k L tb r c slot w : Nat}
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hr : r < k) (hc : c ≤ r) (hw : slot * 8 + w ≤ 45 * 8) :
    triAddr mBase L r c + 8 * L ≤ tb + slot * (8 * L) ∨
      tb + slot * (8 * L) + w * L ≤ triAddr mBase L r c := by
  have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
  have hge := triAddr_ge mBase L r c
  rcases hm_tb with h | h
  · left; exact (hle.trans h).trans (Nat.le_add_right _ _)
  · right
    have hmul : slot * (8 * L) + w * L ≤ 45 * (8 * L) := by
      have : (slot * 8 + w) * L ≤ (45 * 8) * L := Nat.mul_le_mul_right L hw
      linarith
    have h1 : tb + slot * (8 * L) + w * L ≤ tb + 45 * (8 * L) := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left hmul tb
    exact h1.trans (h.trans hge)

private theorem blll_triAddr_disj_hdr {mBase k L sb r c : Nat}
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (hr : r < k) (hc : c ≤ r) :
    triAddr mBase L r c + 8 * L ≤ sb ∨ sb + 512 ≤ triAddr mBase L r c := by
  have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
  have hge := triAddr_ge mBase L r c
  rcases hm_hdr with h | h
  · exact Or.inl (hle.trans h)
  · exact Or.inr (h.trans hge)

private theorem blll_getS_sub_of_mod {s s' : State} {dst pa pb M : Nat}
    (hM : 0 < M)
    (hmod : ((getU s' dst M : Int) - ((getU s pa M : Int) - (getU s pb M : Int))) % (2 ^ (64 * M) : Int) = 0)
    (hlo : -(2 ^ (64 * M - 1) : Int) ≤ getS s pa M - getS s pb M)
    (hhi : getS s pa M - getS s pb M < 2 ^ (64 * M - 1)) :
    getS s' dst M = getS s pa M - getS s pb M := by
  have hpow : (2 ^ (64 * M) : Int) = 2 * 2 ^ (64 * M - 1) := by
    have hm1 : 64 * M = (64 * M - 1) + 1 := by omega
    conv_lhs => rw [hm1, pow_succ]
    ring
  have hmod_s : ∀ st a, (getS st a M - (getU st a M : Int)) % (2 ^ (64 * M) : Int) = 0 := fun st a => by
    unfold getS; dsimp only; split_ifs
    · simp
    · push_cast; rw [show (getU st a M : Int) - (2 ^ (64 * M) : Int) - (getU st a M : Int) = -(2 ^ (64 * M) : Int) by ring]; simp
  have hdiff : (getS s' dst M - (getS s pa M - getS s pb M)) % (2 ^ (64 * M) : Int) = 0 := by
    have h1 := hmod_s s' dst; have h2 := hmod_s s pa; have h3 := hmod_s s pb
    have heq : getS s' dst M - (getS s pa M - getS s pb M) =
        (getS s' dst M - (getU s' dst M : Int)) - ((getS s pa M - (getU s pa M : Int)) - (getS s pb M - (getU s pb M : Int))) +
        ((getU s' dst M : Int) - ((getU s pa M : Int) - (getU s pb M : Int))) := by ring
    rw [heq, Int.add_emod, Int.sub_emod, h1, Int.sub_emod (getS s pa M - _), h2, h3, hmod]; simp
  have hdst_lo : -(2 ^ (64 * M - 1) : Int) ≤ getS s' dst M := by
    unfold getS; dsimp only; split_ifs with h
    · have h1 : (0 : Int) ≤ 2 ^ (64 * M - 1) := by positivity
      have h2 : (0 : Int) ≤ (getU s' dst M : Int) := Int.natCast_nonneg _
      omega
    · have hlt : (getU s' dst M : Int) < (2 ^ (64 * M) : Int) := by exact_mod_cast getU_lt s' dst M
      have hge : (2 ^ (64 * M - 1) : Int) ≤ (getU s' dst M : Int) := by exact_mod_cast Nat.le_of_not_lt h
      push_cast; omega
  have hdst_hi : getS s' dst M < 2 ^ (64 * M - 1) := by
    unfold getS; dsimp only; split_ifs with h
    · exact_mod_cast h
    · have hlt : (getU s' dst M : Int) < (2 ^ (64 * M) : Int) := by exact_mod_cast getU_lt s' dst M
      push_cast; omega
  have hdv : (2 ^ (64 * M) : Int) ∣ getS s' dst M - (getS s pa M - getS s pb M) := Int.dvd_of_emod_eq_zero hdiff
  rcases hdv with ⟨q, hq⟩
  have hp_pos : (0 : Int) < 2 ^ (64 * M) := by positivity
  have hlt : |getS s' dst M - (getS s pa M - getS s pb M)| < 2 ^ (64 * M) := by
    rw [abs_lt]; omega
  rw [hq, abs_mul, abs_of_pos hp_pos] at hlt
  have hq0 : q = 0 := by
    by_contra hne
    have h1 : (1 : Int) ≤ |q| := Int.one_le_abs hne
    have h2 : (2 ^ (64 * M) : Int) ≤ (2 ^ (64 * M) : Int) * |q| := le_mul_of_one_le_right hp_pos.le h1
    omega
  rw [hq0, mul_zero] at hq; omega

private theorem blll_getS_mul_small_eq {s s' : State} {dst pa L2 : Nat} {m : BitVec 64}
    (hLpos : 0 < L2)
    (hu : getU s' dst L2 = (getU s pa L2 * m.toNat) % 2 ^ (64 * L2))
    (hlo : -(2 ^ (64 * L2 - 1) : Int) ≤ getS s pa L2 * (m.toNat : Int))
    (hhi : getS s pa L2 * (m.toNat : Int) < 2 ^ (64 * L2 - 1)) :
    getS s' dst L2 = getS s pa L2 * (m.toNat : Int) := by
  have ha : (getU s pa L2 : Int) % (2 ^ (64 * L2) : Int) = getS s pa L2 % (2 ^ (64 * L2) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have h1 : (getU s' dst L2 : Int) = ((getU s pa L2 : Int) * (m.toNat : Int)) % (2 ^ (64 * L2) : Int) := by
    exact_mod_cast hu
  have hmod : (getU s' dst L2 : Int) % (2 ^ (64 * L2) : Int) =
      (getS s pa L2 * (m.toNat : Int)) % (2 ^ (64 * L2) : Int) := by
    rw [h1, Int.emod_emod, Int.mul_emod, ha, ← Int.mul_emod]
  exact getS_eq_val_of_getU hLpos hlo hhi (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)

private theorem blll_add_4095_eq {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq h2, bv64_toNat_eq (by omega),
      show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
  omega

private theorem blll_add_4094_eq {n : Nat} (h1 : 2 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (4094 : BitVec 12) = BitVec.ofNat 64 (n - 2) := by
  have hse : signExtend12 (4094 : BitVec 12) = BitVec.ofInt 64 (-2) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq h2, bv64_toNat_eq (by omega),
      show (BitVec.ofInt 64 (-2)).toNat = 2 ^ 64 - 2 by decide]
  omega

private theorem blll_blt_neg1_zero_true : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide

private theorem blll_blt_nat_zero_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_false_iff_not, not_lt,
    bv64_toNat_eq (by omega : n < 2 ^ 64), show (0#64 : BitVec 64).toNat = 0 by decide]
  split_ifs <;> omega

private theorem blll_bge_false_nat {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_true_eq, bv64_toNat_eq (by omega : a < 2 ^ 64),
    bv64_toNat_eq (by omega : b < 2 ^ 64)]
  split_ifs <;> omega

private theorem blll_bge_true_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_false_iff_not, not_lt, bv64_toNat_eq (by omega : a < 2 ^ 64),
    bv64_toNat_eq (by omega : b < 2 ^ 64)]
  split_ifs <;> omega

private theorem blll_bAddr_word {regions : MemoryRegions} {bBase k r c : Nat} {w : Bool}
    (hb : BufOk regions bBase (k * k) w) (hr : r < k) (hc : c < k) :
    bAddr bBase k r c + 8 ≤ MEMORY_BYTES ∧ bAddr bBase k r c % 8 = 0 ∧
    regions.permits image (bAddr bBase k r c) 8 w = true := by
  have hi : r * k + c < k * k := by nlinarith
  have hw := hb.word hi
  have heq : bBase + 8 * (r * k + c) = bAddr bBase k r c := by unfold bAddr; ring
  rwa [heq] at hw

/-- An adjacent Lovász swap `rowSwap B (i-1) i` never increases any principal minor `bD G m`. -/
private theorem blll_bD_rowSwap_le {k i : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hi1 : 1 ≤ i) (hik : i < k)
    (hfail : (100 : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (99 : Int) * bD (gramMat B) i ^ 2 - (100 : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2) :
    ∀ m, m ≤ k → bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) m ≤ bD (gramMat B) m := by
  intro m hm
  by_cases hmi : m = i
  · subst m
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
    have hphi_lt := lll_swap_decreases_phi B hdet hi1 hik (delta_num := 99) (delta_den := 100) (by decide) hfail
    have hphi_le : lllPhi (gramMat B') ≤ lllPhi (gramMat B) := by
      have hpos := lllPhi_pos B hdet
      change (100 : Int) * lllPhi (gramMat B') < (99 : Int) * lllPhi (gramMat B) at hphi_lt
      linarith
    have hi_mem : i ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hi1, hik⟩
    have hprod_eq : ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B') t =
        ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) t :=
      Finset.prod_congr rfl fun t ht => by
        have ht_ne : t ≠ i := (Finset.mem_erase.mp ht).1
        have ht_le : t ≤ k := (Finset.mem_Ico.mp (Finset.mem_erase.mp ht).2).2.le
        exact bD_rowSwap_adj_ne B hi1 hik ht_le ht_ne
    have hprod_pos : 0 < ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) t :=
      Finset.prod_pos fun t ht => bD_gram_pos B hdet (Finset.mem_Ico.mp (Finset.mem_erase.mp ht).2).2.le
    have hfac1 : lllPhi (gramMat B') = bD (gramMat B') i * ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B') t :=
      (Finset.mul_prod_erase (Finset.Ico 1 k) (bD (gramMat B')) hi_mem).symm
    have hfac2 : lllPhi (gramMat B) = bD (gramMat B) i * ∏ t ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) t :=
      (Finset.mul_prod_erase (Finset.Ico 1 k) (bD (gramMat B)) hi_mem).symm
    rw [hfac1, hfac2, hprod_eq] at hphi_le
    nlinarith
  · exact (bD_rowSwap_adj_ne B hi1 hik hm hmi).le

/-- Row norm bound for row `i` during `sr_row` (`k ≤ 33, M0 = 2^59`) from the weighted
scaled energy bound `gsMuQ^2 * (gsSqQ * W l) ≤ (50/37)^(i-1-l) * Dj`, paying `1 / W_min` once. -/
private theorem blll_sr_window_row_le {k i j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk33 : k ≤ 33) (hik : i < k) (hji : j < i)
    {Dj W_min : ℚ} {W : Nat → ℚ}
    (hDj : 0 ≤ Dj) (hW_min_pos : 0 < W_min) (hW_ge : ∀ l, l < i → W_min ≤ W l)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hmu_hi : ∀ l (hl : l ≤ j),
      gsMuQ B i l hik (by omega) ^ 2 * (gsSqQ B l (by omega) * W l) ≤
        ((50 : ℚ) / 37) ^ (i - 1 - l) * Dj)
    (hred_hi : ∀ l, j < l → l < i →
      2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1))
    (hrow_cap : ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) * Dj + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) :
    rowSqQ B i hik ≤ (2 : ℚ) ^ 125 := by
  rw [rowSqQ_eq_bStar_sum B hdet hik]
  have hsum : ∑ l : Fin i, gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ l : Fin i, (if l.val ≤ j then (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj
                    else (1 / 4 : ℚ) * (2 : ℚ) ^ 59) :=
    Finset.sum_le_sum fun l _ => by
      by_cases hle : l.val ≤ j
      · simp only [hle, ite_true]
        have h1 := hmu_hi l.val hle
        have h3 : gsMuQ B i l.val hik (by omega) ^ 2 * (gsSqQ B l.val (by omega) * W_min) ≤
            gsMuQ B i l.val hik (by omega) ^ 2 * (gsSqQ B l.val (by omega) * W l.val) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hW_ge l.val l.isLt) (bStar_props B hdet l.val (by omega)).2.1.le)
            (sq_nonneg _)
        have h4 : gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) * W_min ≤
            ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj := by
          have := h3.trans h1
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / W_min by positivity)
        have hcancel : (1 / W_min) * (gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) * W_min) =
            gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) := by field_simp
        rw [hcancel] at h5
        linarith
      · simp only [hle, ite_false]
        have hbd_pos : (0 : ℚ) < bD (gramMat B) (l.val + 1) := by
          exact_mod_cast bD_gram_pos B hdet (by omega)
        have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l.val < k) hik l.isLt.le
        have hredQ : (2 : ℚ) * |(minorB (gramMat B) l.val i l.val : ℚ)| ≤ (bD (gramMat B) (l.val + 1) : ℚ) := by
          exact_mod_cast hred_hi l.val (by omega) l.isLt
        have hsq := pow_le_pow_left₀ (by positivity) hredQ 2
        rw [mul_pow, sq_abs, hm_eq, mul_pow] at hsq
        have hmu_sq : gsMuQ B i l.val hik (by omega) ^ 2 ≤ 1 / 4 := by
          have hp2 : 0 < (bD (gramMat B) (l.val + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
          nlinarith
        exact mul_le_mul hmu_sq (hgs l.val (by omega)) (bStar_props B hdet l.val (by omega)).2.1.le (by norm_num)
  have hgeom : ∑ l : Fin i, ((50 : ℚ) / 37) ^ (i - 1 - l.val) =
      (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) := by
    have hbij : ∑ l : Fin i, ((50 : ℚ) / 37) ^ (i - 1 - l.val) =
        ∑ t ∈ Finset.range i, ((50 : ℚ) / 37) ^ t := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => ((50 : ℚ) / 37) ^ t) i]
      refine Finset.sum_bij (fun l _ => ⟨i - 1 - l.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro l1 _ l2 _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro t _; exact ⟨⟨i - 1 - t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    rw [hbij]
    clear * -
    induction i with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpart : ∑ l : Fin i, (if l.val ≤ j then (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj
                              else (1 / 4 : ℚ) * (2 : ℚ) ^ 59) ≤
      ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) * Dj + (32 / 4 : ℚ) * (2 : ℚ) ^ 59 := by
    rw [Finset.sum_ite]
    have hc2 : (Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j)).card ≤ 32 := by
      calc _ ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_filter_le _ _
        _ = i := by simp
        _ ≤ 32 := by omega
    have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j),
        (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj ≤
        ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) * Dj := by
      have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j),
            (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj ≤
          ∑ l : Fin i, (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj :=
        Finset.sum_le_univ_sum_of_nonneg fun l =>
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)) hDj
      have hfac : ∑ l : Fin i, (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj =
          (∑ l : Fin i, ((50 : ℚ) / 37) ^ (i - 1 - l.val)) * (1 / W_min) * Dj := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hfac, hgeom] at hsub
      exact hsub
    have h2 : ∑ _l ∈ Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j), (1 / 4 : ℚ) * (2 : ℚ) ^ 59 ≤
        (32 / 4 : ℚ) * (2 : ℚ) ^ 59 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc2Q : ((Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j)).card : ℚ) ≤ 32 := by exact_mod_cast hc2
      nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 59]
    exact add_le_add h1 h2
  have hgs_i := hgs i hik
  linarith

/-- Tight exact-prefix-sum row norm bound for row `i` during `sr_row`: sums only over `l ≤ j`
so the geometric factor is `(50/37)^(i - 1 - j) * (((50/37)^(j + 1) - 1) / (13/37))` with `D (j + 1)`. -/
private theorem blll_sr_window_tight_row_le {k i j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk33 : k ≤ 33) (hik : i < k) (hji : j < i)
    {Dj W_min : ℚ} {W : Nat → ℚ}
    (hDj : 0 ≤ Dj) (hW_min_pos : 0 < W_min) (hW_ge : ∀ l, l < i → W_min ≤ W l)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hmu_hi : ∀ l (hl : l ≤ j),
      gsMuQ B i l hik (by omega) ^ 2 * (gsSqQ B l (by omega) * W l) ≤
        ((50 : ℚ) / 37) ^ (i - 1 - l) * Dj)
    (hred_hi : ∀ l, j < l → l < i →
      2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1))
    (hrow_cap : (((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37))) *
        (1 / W_min) * Dj + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) :
    rowSqQ B i hik ≤ (2 : ℚ) ^ 125 := by
  rw [rowSqQ_eq_bStar_sum B hdet hik]
  have hsum : ∑ l : Fin i, gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ l : Fin i, (if l.val ≤ j then (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj
                    else (1 / 4 : ℚ) * (2 : ℚ) ^ 59) :=
    Finset.sum_le_sum fun l _ => by
      by_cases hle : l.val ≤ j
      · simp only [hle, ite_true]
        have h1 := hmu_hi l.val hle
        have h3 : gsMuQ B i l.val hik (by omega) ^ 2 * (gsSqQ B l.val (by omega) * W_min) ≤
            gsMuQ B i l.val hik (by omega) ^ 2 * (gsSqQ B l.val (by omega) * W l.val) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hW_ge l.val l.isLt) (bStar_props B hdet l.val (by omega)).2.1.le)
            (sq_nonneg _)
        have h4 : gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) * W_min ≤
            ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj := by linarith [h3.trans h1]
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / W_min by positivity)
        have hcancel : (1 / W_min) * (gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) * W_min) =
            gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) := by field_simp
        rw [hcancel] at h5
        linarith
      · simp only [hle, ite_false]
        have hbd_pos : (0 : ℚ) < bD (gramMat B) (l.val + 1) := by
          exact_mod_cast bD_gram_pos B hdet (by omega)
        have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l.val < k) hik l.isLt.le
        have hredQ : (2 : ℚ) * |(minorB (gramMat B) l.val i l.val : ℚ)| ≤ (bD (gramMat B) (l.val + 1) : ℚ) := by
          exact_mod_cast hred_hi l.val (by omega) l.isLt
        have hsq := pow_le_pow_left₀ (by positivity) hredQ 2
        rw [mul_pow, sq_abs, hm_eq, mul_pow] at hsq
        have hmu_sq : gsMuQ B i l.val hik (by omega) ^ 2 ≤ 1 / 4 := by
          have hp2 : 0 < (bD (gramMat B) (l.val + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
          nlinarith
        exact mul_le_mul hmu_sq (hgs l.val (by omega)) (bStar_props B hdet l.val (by omega)).2.1.le (by norm_num)
  have hgeom_j : ∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j), ((50 : ℚ) / 37) ^ (i - 1 - l.val) =
      ((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) := by
    have hbij : ∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j), ((50 : ℚ) / 37) ^ (i - 1 - l.val) =
        ∑ t ∈ Finset.range (j + 1), ((50 : ℚ) / 37) ^ (i - 1 - j) * ((50 : ℚ) / 37) ^ t := by
      refine Finset.sum_bij (fun l _ => j - l.val) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hl ⊢; omega
      · intro l1 hl1 l2 hl2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
        exact Fin.ext (by omega)
      · intro t ht; simp only [Finset.mem_range] at ht
        exact ⟨⟨j - t, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp; omega⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [← pow_add, show i - 1 - j + (j - l.val) = i - 1 - l.val by omega]
    rw [hbij, ← Finset.mul_sum]
    congr 1
    clear * -
    induction (j + 1) with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hpart : ∑ l : Fin i, (if l.val ≤ j then (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj
                              else (1 / 4 : ℚ) * (2 : ℚ) ^ 59) ≤
      (((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37))) *
        (1 / W_min) * Dj + (32 / 4 : ℚ) * (2 : ℚ) ^ 59 := by
    rw [Finset.sum_ite]
    have hc2 : (Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j)).card ≤ 32 := by
      calc _ ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_filter_le _ _
        _ = i := by simp
        _ ≤ 32 := by omega
    have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j),
        (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj =
        (((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37))) *
          (1 / W_min) * Dj := by
      have hfac : ∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j),
          (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1 - l.val) * Dj =
          (∑ l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j), ((50 : ℚ) / 37) ^ (i - 1 - l.val)) *
            (1 / W_min) * Dj := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hfac, hgeom_j]
    have h2 : ∑ _l ∈ Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j), (1 / 4 : ℚ) * (2 : ℚ) ^ 59 ≤
        (32 / 4 : ℚ) * (2 : ℚ) ^ 59 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc2Q : ((Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j)).card : ℚ) ≤ 32 := by exact_mod_cast hc2
      nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 59]
    linarith
  have hgs_i := hgs i hik
  linarith

/-- Generalized row norm bound for row `i` during `sr_row` under the direct `|μ|` invariant
with an arbitrary uniform `gsSqQ` cap `M_gs ≥ 0`. -/
private theorem blll_sr_direct_row_le_M {k i rem : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hik : i < k) (hrem_le : rem ≤ i)
    {M_gs M_mu : ℚ} (hM_gs : 0 ≤ M_gs) (hM_mu : 0 ≤ M_mu)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs)
    (hinv : ∀ l (hl : l < rem),
      |gsMuQ B i l hik (by omega)| ≤ ((3 : ℚ) / 2) ^ (i - rem) * (M_mu + 1 / 2) - 1 / 2)
    (hred_hi : ∀ l, rem ≤ l → l < i →
      2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1))
    (hcap : M_gs * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)) ^ 2) ≤ (2 : ℚ) ^ 122) :
    rowSqQ B i hik ≤ (2 : ℚ) ^ 122 := by
  let U : ℚ := ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)
  have h1_le_pow : (1 : ℚ) ≤ ((3 : ℚ) / 2) ^ i := one_le_pow₀ (by norm_num)
  have hhalf_le_U : (1 : ℚ) / 2 ≤ U := by
    have : (1 : ℚ) * (1 / 2) ≤ ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) :=
      mul_le_mul h1_le_pow (by linarith) (by norm_num) (pow_nonneg (by norm_num) _)
    dsimp only [U]; linarith
  rw [rowSqQ_eq_bStar_sum B hdet hik]
  have hsum : ∑ l : Fin i, gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin i, U ^ 2 * M_gs :=
    Finset.sum_le_sum fun l _ => by
      have habs : |gsMuQ B i l.val hik (by omega)| ≤ U := by
        by_cases hl : l.val < rem
        · have hpow : ((3 : ℚ) / 2) ^ (i - rem) ≤ ((3 : ℚ) / 2) ^ i :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hmul : ((3 : ℚ) / 2) ^ (i - rem) * (M_mu + 1 / 2) ≤ U :=
            mul_le_mul_of_nonneg_right hpow (by linarith)
          linarith [hinv l.val hl]
        · have hbd_pos : (0 : ℚ) < bD (gramMat B) (l.val + 1) := by
            exact_mod_cast bD_gram_pos B hdet (by omega)
          have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l.val < k) hik l.isLt.le
          have hredQ : (2 : ℚ) * |(minorB (gramMat B) l.val i l.val : ℚ)| ≤ (bD (gramMat B) (l.val + 1) : ℚ) := by
            exact_mod_cast hred_hi l.val (by omega) l.isLt
          rw [hm_eq, abs_mul, abs_of_pos hbd_pos] at hredQ
          have hhalf : |gsMuQ B i l.val hik (by omega)| ≤ 1 / 2 := by nlinarith
          exact hhalf.trans hhalf_le_U
      have hmu_sq : gsMuQ B i l.val hik (by omega) ^ 2 ≤ U ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul hmu_sq (hgs l.val (by omega))
        (bStar_props B hdet l.val (by omega)).2.1.le (sq_nonneg U)
  have hsum_val : ∑ _l : Fin i, U ^ 2 * M_gs = (i : ℚ) * (U ^ 2 * M_gs) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_val] at hsum
  have hgs_i := hgs i hik
  have htot : M_gs + (i : ℚ) * (U ^ 2 * M_gs) = M_gs * (1 + (i : ℚ) * U ^ 2) := by ring
  dsimp only [U] at htot hsum
  linarith

/-- Row norm bound for row `i` during `sr_row` under the direct `|μ|` invariant. -/
private theorem blll_sr_direct_row_le {k i rem : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hik : i < k) (hrem_le : rem ≤ i)
    {M_mu : ℚ} (hM_mu : 0 ≤ M_mu)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hinv : ∀ l (hl : l < rem),
      |gsMuQ B i l hik (by omega)| ≤ ((3 : ℚ) / 2) ^ (i - rem) * (M_mu + 1 / 2) - 1 / 2)
    (hred_hi : ∀ l, rem ≤ l → l < i →
      2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1))
    (hcap : (2 : ℚ) ^ 59 * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)) ^ 2) ≤ (2 : ℚ) ^ 122) :
    rowSqQ B i hik ≤ (2 : ℚ) ^ 122 := by
  let U : ℚ := ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)
  have h1_le_pow : (1 : ℚ) ≤ ((3 : ℚ) / 2) ^ i := one_le_pow₀ (by norm_num)
  have hhalf_le_U : (1 : ℚ) / 2 ≤ U := by
    have : (1 : ℚ) * (1 / 2) ≤ ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) :=
      mul_le_mul h1_le_pow (by linarith) (by norm_num) (pow_nonneg (by norm_num) _)
    dsimp only [U]; linarith
  rw [rowSqQ_eq_bStar_sum B hdet hik]
  have hsum : ∑ l : Fin i, gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin i, U ^ 2 * (2 : ℚ) ^ 59 :=
    Finset.sum_le_sum fun l _ => by
      have habs : |gsMuQ B i l.val hik (by omega)| ≤ U := by
        by_cases hl : l.val < rem
        · have hpow : ((3 : ℚ) / 2) ^ (i - rem) ≤ ((3 : ℚ) / 2) ^ i :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hmul : ((3 : ℚ) / 2) ^ (i - rem) * (M_mu + 1 / 2) ≤ U :=
            mul_le_mul_of_nonneg_right hpow (by linarith)
          linarith [hinv l.val hl]
        · have hbd_pos : (0 : ℚ) < bD (gramMat B) (l.val + 1) := by
            exact_mod_cast bD_gram_pos B hdet (by omega)
          have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l.val < k) hik l.isLt.le
          have hredQ : (2 : ℚ) * |(minorB (gramMat B) l.val i l.val : ℚ)| ≤ (bD (gramMat B) (l.val + 1) : ℚ) := by
            exact_mod_cast hred_hi l.val (by omega) l.isLt
          rw [hm_eq, abs_mul, abs_of_pos hbd_pos] at hredQ
          have hhalf : |gsMuQ B i l.val hik (by omega)| ≤ 1 / 2 := by nlinarith
          exact hhalf.trans hhalf_le_U
      have hmu_sq : gsMuQ B i l.val hik (by omega) ^ 2 ≤ U ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul hmu_sq (hgs l.val (by omega))
        (bStar_props B hdet l.val (by omega)).2.1.le (sq_nonneg U)
  have hsum_val : ∑ _l : Fin i, U ^ 2 * (2 : ℚ) ^ 59 = (i : ℚ) * (U ^ 2 * (2 : ℚ) ^ 59) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_val] at hsum
  have hgs_i := hgs i hik
  have htot : (2 : ℚ) ^ 59 + (i : ℚ) * (U ^ 2 * (2 : ℚ) ^ 59) = (2 : ℚ) ^ 59 * (1 + (i : ℚ) * U ^ 2) := by ring
  dsimp only [U] at htot hsum
  linarith

/-- One step of the direct `|μ|`-tracking invariant in `sr_row_loop`. -/
private theorem blll_sr_direct_step {k i j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hji : j < i) (hik : i < k)
    (hred_p : ∀ r (hr : r < i), ∀ l, l < r →
      2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1))
    {M_mu : ℚ} (hM_mu : 0 ≤ M_mu)
    (hinv : ∀ l (hl : l < j + 1),
      |gsMuQ B i l hik (by omega)| ≤ ((3 : ℚ) / 2) ^ (i - (j + 1)) * (M_mu + 1 / 2) - 1 / 2)
    (hq_cap : ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) < (2 : ℚ) ^ 60)
    (q : Int)
    (hq_close : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1)) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    |q| < 2 ^ 60 ∧
    (∀ l (hl : l < j),
      |gsMuQ B' i l hik (by omega)| ≤ ((3 : ℚ) / 2) ^ (i - j) * (M_mu + 1 / 2) - 1 / 2) ∧
    2 * |minorB (gramMat B') j i j| ≤ bD (gramMat B') (j + 1) := by
  intro B'
  have hD_pos : (0 : ℚ) < bD (gramMat B) (j + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hm_j := minorB_eq_bD_mul_gsMuQ B hdet (by omega : j < k) hik hji.le
  have hcloseQ : (2 : ℚ) * |(minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ)| ≤
      (bD (gramMat B) (j + 1) : ℚ) := by exact_mod_cast hq_close
  have hdiff_eq : (minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ) =
      (bD (gramMat B) (j + 1) : ℚ) * (gsMuQ B i j hik (by omega) - (q : ℚ)) := by
    rw [hm_j]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos hD_pos] at hcloseQ
  have hmu_q : |gsMuQ B i j hik (by omega) - (q : ℚ)| ≤ 1 / 2 := by nlinarith
  let P : ℚ := ((3 : ℚ) / 2) ^ (i - (j + 1)) * (M_mu + 1 / 2)
  have hq_le_P : |(q : ℚ)| ≤ P := by
    let μ : ℚ := gsMuQ B i j hik (by omega)
    have hmu_q' : |μ - (q : ℚ)| ≤ 1 / 2 := hmu_q
    have hinv_j : |μ| ≤ P - 1 / 2 := hinv j (by omega)
    have htri : |(q : ℚ)| ≤ |μ| + |μ - (q : ℚ)| := by
      have hq_eq : (q : ℚ) = μ - (μ - (q : ℚ)) := by ring
      calc |(q : ℚ)| = |μ - (μ - (q : ℚ))| := congrArg abs hq_eq
        _ ≤ |μ| + |μ - (q : ℚ)| := abs_sub μ (μ - (q : ℚ))
    linarith
  have hq_lt60 : |q| < 2 ^ 60 := by
    have hpow : ((3 : ℚ) / 2) ^ (i - (j + 1)) ≤ ((3 : ℚ) / 2) ^ i :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hP_le : P ≤ ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    have hqQ : |(q : ℚ)| < (2 : ℚ) ^ 60 := lt_of_le_of_lt (hq_le_P.trans hP_le) hq_cap
    exact_mod_cast hqQ
  have hinv' : ∀ l (hl : l < j),
      |gsMuQ B' i l hik (by omega)| ≤ ((3 : ℚ) / 2) ^ (i - j) * (M_mu + 1 / 2) - 1 / 2 := by
    intro l hl
    have hupd := (gsMuQ_rowUpdate B hdet hji hik (by omega : l < k) q).2.1 hl
    have hDl_pos : (0 : ℚ) < bD (gramMat B) (l + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hm_jl := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l < k) (by omega : j < k) hl.le
    have hred_jl : (2 : ℚ) * |(minorB (gramMat B) l j l : ℚ)| ≤ (bD (gramMat B) (l + 1) : ℚ) := by
      exact_mod_cast hred_p j hji l hl
    rw [hm_jl, abs_mul, abs_of_pos hDl_pos] at hred_jl
    have hmu_jl : |gsMuQ B j l (by omega) (by omega)| ≤ 1 / 2 := by nlinarith
    have htri : |gsMuQ B' i l hik (by omega)| ≤
        |gsMuQ B i l hik (by omega)| + |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| := by
      rw [hupd, ← abs_mul]; exact abs_sub _ _
    have hmul : |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| ≤ P * (1 / 2) :=
      mul_le_mul hq_le_P hmu_jl (abs_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith))
    have hpow_succ : ((3 : ℚ) / 2) ^ (i - j) * (M_mu + 1 / 2) = (3 : ℚ) / 2 * P := by
      have hij_eq : i - j = (i - (j + 1)) + 1 := by omega
      rw [hij_eq, pow_succ']; dsimp only [P]; ring
    dsimp only [P] at hmul hpow_succ
    linarith [hinv l (by omega)]
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowUpdate B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q]; exact hdet
  have hred_j : 2 * |minorB (gramMat B') j i j| ≤ bD (gramMat B') (j + 1) := by
    have hmu_j' : gsMuQ B' i j hik (by omega) = gsMuQ B i j hik (by omega) - (q : ℚ) :=
      (gsMuQ_rowUpdate B hdet hji hik (by omega) q).2.2.1 rfl
    have hm_j' := minorB_eq_bD_mul_gsMuQ B' hdet' (by omega : j < k) hik hji.le
    have hbD_eq : bD (gramMat B') (j + 1) = bD (gramMat B) (j + 1) := bD_rowUpdate_eq B hji hik q (by omega)
    have hQ : (2 : ℚ) * |(minorB (gramMat B') j i j : ℚ)| ≤ (bD (gramMat B') (j + 1) : ℚ) := by
      rw [hm_j', hmu_j', hbD_eq, abs_mul, abs_of_pos hD_pos]
      nlinarith
    exact_mod_cast hQ
  exact ⟨hq_lt60, hinv', hred_j⟩

private theorem blll_rdW_toInt_of_getS {s : State} {addr L : Nat} {q : Int}
    (hLpos : 0 < L) (hS : getS s addr L = q) (hq : |q| < 2 ^ 63) :
    rdW s addr = BitVec.ofInt 64 q := by
  have hmod : (getU s addr L : Int) % (2 ^ 64 : Int) = q % (2 ^ 64 : Int) := by
    have hdvd : (2 ^ 64 : Int) ∣ (2 ^ (64 * L) : Int) := pow_dvd_pow 2 (by omega)
    have hq_mod : (getU s addr L : Int) % (2 ^ (64 * L) : Int) = q % (2 ^ (64 * L) : Int) := by
      unfold getS at hS; dsimp only at hS
      split_ifs at hS
      · rw [hS]
      · rw [← hS]; simp [Int.sub_emod]
    have h1 := congrArg (· % (2 ^ 64 : Int)) hq_mod
    rw [Int.emod_emod_of_dvd _ hdvd, Int.emod_emod_of_dvd _ hdvd] at h1
    exact h1
  have hsplit : getU s addr L % 2 ^ 64 = (rdW s addr).toNat := by
    have hrest : getU s addr L = (rdW s addr).toNat + (∑ t ∈ Finset.range (L - 1), (rdW s (addr + 8 * (1 + t))).toNat * 2 ^ (64 * t)) * 2 ^ 64 := by
      have : ∀ m, getU s addr (1 + m) = (rdW s addr).toNat + (∑ t ∈ Finset.range m, (rdW s (addr + 8 * (1 + t))).toNat * 2 ^ (64 * t)) * 2 ^ 64 := by
        intro m; induction m with
        | zero => simp [getU_succ, getU_zero]
        | succ m' ih =>
          rw [show 1 + (m' + 1) = (1 + m') + 1 by omega, getU_succ, ih, Finset.sum_range_succ,
              show 64 * (1 + m') = 64 * m' + 64 by omega, Nat.pow_add]; ring
      simpa [show 1 + (L - 1) = L by omega] using this (L - 1)
    rw [hrest, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rdW s addr).isLt]
  apply BitVec.eq_of_toNat_eq
  rw [← hsplit]
  have htoN : (BitVec.ofInt 64 q).toNat = (q % (2 ^ 64 : Int)).toNat := by
    rw [BitVec.toNat_ofInt]; norm_num
  rw [htoN]
  have h1 : ((getU s addr L % 2 ^ 64 : Nat) : Int) = q % (2 ^ 64 : Int) := by
    simpa [Int.natCast_emod] using hmod
  rw [← Int.ofNat_inj, Int.ofNat_toNat]
  rw [max_eq_left (Int.emod_nonneg _ (by norm_num))]
  exact h1

private theorem blll_getU_low_zero_iff_of_getS2L {s : State} {addr L : Nat} {q : Int}
    (hLpos : 0 < L) (hS : getS s addr (2 * L) = q)
    (hq : |q| < 2 ^ (64 * L - 1)) :
    getU s addr L = 0 ↔ q = 0 := by
  have htrunc := getS_trunc_eq hLpos hS (by linarith [abs_lt.mp hq]) (abs_lt.mp hq).2
  have hlt := getU_lt s addr L
  unfold getS at htrunc; dsimp only at htrunc
  constructor
  · intro h0; rw [h0] at htrunc; simp at htrunc; exact htrunc.symm
  · intro hq0; subst hq0; split_ifs at htrunc <;> omega

private theorem blll_minorB_rowUpdate_lt {k : Nat} (B : Fin k → Fin k → Int) {i j b a : Nat}
    (hbi : b < i) (hai : a < i) (hjk : j < k) (hik : i < k) (q : Int) :
    minorB (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, hjk⟩ q)) b a b =
      minorB (gramMat B) b a b := by
  have hb : b ≤ k ∧ a < k ∧ b < k := ⟨by omega, by omega, by omega⟩
  simp only [minorB, hb, and_self, dite_true]
  congr 1; ext r c
  simp only [borderSub, Matrix.of_apply, gramMat]
  have h1 : (if h : r.val < b then (⟨r.val, by omega⟩ : Fin k) else ⟨a, by omega⟩) ≠ ⟨i, hik⟩ := by
    split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
  have h2 : (if h : c.val < b then (⟨c.val, by omega⟩ : Fin k) else ⟨b, by omega⟩) ≠ ⟨i, hik⟩ := by
    split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
  simp [rowUpdate, h1, h2]

/-- Row-update loop `sr_upd` (`1043..1053`): `B[i][c] := B[i][c] - q * B[j][c]` for `c = t..k-1`. -/
private theorem blll_upd_loop {regions : MemoryRegions} {bBase k i j : Nat} {q : Int}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hi : i < k) (hj : j < k) (hji : j < i) (hk : k < 2 ^ 20)
    (hres_fit : ∀ c (hc : c < k),
      |B0 ⟨i, hi⟩ ⟨c, hc⟩ - q * B0 ⟨j, hj⟩ ⟨c, hc⟩| < 2 ^ 63) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      readB s bBase k = (fun r c =>
        if r.val = i ∧ c.val < t then B0 ⟨i, hi⟩ c - q * B0 ⟨j, hj⟩ c else B0 r c) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1043) →
      s.getReg .x7 = BitVec.ofNat 64 (bBase + i * (8 * k)) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x28 = BitVec.ofNat 64 (bBase + j * (8 * k)) →
      s.getReg .x29 = BitVec.ofNat 64 t →
      s.getReg .x31 = BitVec.ofInt 64 q →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * 13) (2 + rem * 13) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1054) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf bBase (bBase + 8 * (k * k)) ∧
        readB sf bBase k = rowUpdate B0 ⟨i, hi⟩ ⟨j, hj⟩ q := by
  have hb_lt := hb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hB hpc hx7 hx8 hx28 hx29 hx31
    have ht_eq : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1043) (target := 1054) (by omega) hpc dec_1043 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, blll_bge_true_nat le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (44 : BitVec 13) = BitVec.ofNat 13 44 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1043) (target := 1054) (off := 44) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, ?_⟩
    funext r c
    have hread : readB s1 bBase k r c = readB s bBase k r c := by simp [readB, rdW, MachineState.getMem, hm1]
    rw [hread, hB]; simp [rowUpdate, c.isLt, show (r = ⟨i, hi⟩) ↔ r.val = i from ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩]
  | succ rem ih =>
    intro t s hsum hB hpc hx7 hx8 hx28 hx29 hx31
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1043) (target := 1044) (by omega) hpc dec_1043 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, blll_bge_false_nat ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1043))
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1044) (rd := .x30) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpc1 dec_1044 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x29).trans hx29, slli3_eq_mul8 (by omega)]) (by decide)
    have hx7_2 := (hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)
    have hx28_2 := (hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)
    have hai : bBase + i * (8 * k) + 8 * t = bAddr bBase k i t := by unfold bAddr; ring
    have haj : bBase + j * (8 * k) + 8 * t = bAddr bBase k j t := by unfold bAddr; ring
    have hwi := blll_bAddr_word hb hi ht_lt
    have hwir := blll_bAddr_word hb.toRead hi ht_lt
    have hwjr := blll_bAddr_word hb.toRead hj ht_lt
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1045) (rd := .x10) (val := BitVec.ofNat 64 (bAddr bBase k i t)) (by omega) hpc2 dec_1045 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx7_2, hx30_2, bv64_add, hai]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1046) (addr := bAddr bBase k i t) (by omega) hpc3 dec_1046 (by rw [hx10_3, sext12_zero, BitVec.add_zero]) hwir.1 hwir.2.1 hwir.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1047) (rd := .x12) (val := BitVec.ofNat 64 (bAddr bBase k j t)) (by omega) hpc4 dec_1047 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans hx28_2), (hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans hx30_2), bv64_add, haj]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 1048) (addr := bAddr bBase k j t) (by omega) hpc5 dec_1048 (by rw [hx12_5, sext12_zero, BitVec.add_zero]) hwjr.1 hwjr.2.1 hwjr.2.2 (by decide)
    have hms5 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hms6 : s6.mem = s.mem := hm6.trans hms5
    have hbi_v : (rdW s3 (bAddr bBase k i t)).toInt = B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ := by
      have h1 : rdW s3 (bAddr bBase k i t) = rdW s (bAddr bBase k i t) := by simp [rdW, MachineState.getMem, hm3, hm2, hm1]
      rw [h1]; change readB s bBase k ⟨i, hi⟩ ⟨t, ht_lt⟩ = _; rw [hB]; simp
    have hbj_v : (rdW s5 (bAddr bBase k j t)).toInt = B0 ⟨j, hj⟩ ⟨t, ht_lt⟩ := by
      have h1 : rdW s5 (bAddr bBase k j t) = rdW s (bAddr bBase k j t) := by simp [rdW, MachineState.getMem, hms5]
      rw [h1]; change readB s bBase k ⟨j, hj⟩ ⟨t, ht_lt⟩ = _; rw [hB]; simp [show j ≠ i by omega]
    have hmul_val : BitVec.ofInt 64 q * rdW s5 (bAddr bBase k j t) = BitVec.ofInt 64 (q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩) := by
      have hbj_eq : rdW s5 (bAddr bBase k j t) = BitVec.ofInt 64 (B0 ⟨j, hj⟩ ⟨t, ht_lt⟩) := by
        rw [← hbj_v, BitVec.ofInt_toInt]
      rw [hbj_eq, ← BitVec.ofInt_mul]
    have hsub_val : rdW s3 (bAddr bBase k i t) - BitVec.ofInt 64 (q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩) =
        BitVec.ofInt 64 (B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩) := by
      have hbi_eq : rdW s3 (bAddr bBase k i t) = BitVec.ofInt 64 (B0 ⟨i, hi⟩ ⟨t, ht_lt⟩) := by
        rw [← hbi_v, BitVec.ofInt_toInt]
      rw [hbi_eq]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]; omega
    have hx31_6 := (hr6 .x31 (by decide)).trans ((hr5 .x31 (by decide)).trans ((hr4 .x31 (by decide)).trans ((hr3 .x31 (by decide)).trans ((hr2 .x31 (by decide)).trans ((hr1 .x31).trans hx31)))))
    obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1049) (rd := .x12) (val := BitVec.ofInt 64 (q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩)) (by omega) hpc6 dec_1049 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx31_6, hx12_6, hmul_val]) (by decide)
    have hx11_7 := (hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4))
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 1050) (rd := .x11) (val := BitVec.ofInt 64 (B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩)) (by omega) hpc7 dec_1050 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_7, hx12_7, hsub_val]) (by decide)
    have hx10_8 := (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3))))
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8) (idx := 1051) (addr := bAddr bBase k i t) (by omega) hpc8 dec_1051 (by rw [hx10_8, sext12_zero, BitVec.add_zero]) hwi.1 hwi.2.1 hwi.2.2
    have hx29_9 := (hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29))))))))
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 1052) (rd := .x29) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpc9 dec_1052 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_9, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (regions := regions) (s := s10) (idx := 1053) (target := 1043) (by omega) hpc10 dec_1053 (pc_jal_bwd (off := 2097112) (by decide) (by decide) (by omega) (by decide))
    have hms8 : s8.mem = s.mem := hm8.trans (hm7.trans hms6)
    have hkeep : ∀ r, r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 ∧ r ≠ .x30 → s11.getReg r = s.getReg r := fun r hn =>
      (hr11 r).trans ((hr10 r hn.2.2.2.1).trans ((hr9 r).trans ((hr8 r hn.2.1).trans ((hr7 r hn.2.2.1).trans ((hr6 r hn.2.2.1).trans ((hr5 r hn.2.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.1).trans ((hr2 r hn.2.2.2.2).trans (hr1 r))))))))))
    have hmem_s11 : MemOnlyIn s s11 bBase (bBase + 8 * (k * k)) := fun a ha hn => by
      rw [show rdW s11 a = rdW s9 a by simp [rdW, MachineState.getMem, hm11, hm10]]
      have hdisj : a ≠ bAddr bBase k i t := by
        have hi_lt : i * k + t < k * k := by nlinarith
        have hba : bAddr bBase k i t = bBase + 8 * (i * k + t) := by unfold bAddr; ring
        have h8 : 8 * (i * k + t) + 8 ≤ 8 * (k * k) := Nat.mul_le_mul_left 8 hi_lt
        rcases hn with hn | hn <;> omega
      rw [hfr9 a ha hdisj]; simp [rdW, MachineState.getMem, hms8]
    have hB11 : readB s11 bBase k = (fun r c =>
        if r.val = i ∧ c.val < t + 1 then B0 ⟨i, hi⟩ c - q * B0 ⟨j, hj⟩ c else B0 r c) := by
      funext r c
      have hrc_lt : bAddr bBase k r.val c.val + 8 ≤ bBase + 8 * (k * k) := by
        have h1 : r.val * k + c.val + 1 ≤ k * k := by nlinarith [r.isLt, c.isLt]
        have h2 : 8 * (r.val * k + c.val + 1) ≤ 8 * (k * k) := Nat.mul_le_mul_left 8 h1
        have h3 : bAddr bBase k r.val c.val = bBase + 8 * (r.val * k + c.val) := by unfold bAddr; ring
        omega
      by_cases heq : r.val = i ∧ c.val = t
      · rcases heq with ⟨hr', hc'⟩
        have hr_eq : r = ⟨i, hi⟩ := Fin.ext hr'
        have hc_eq : c = ⟨t, ht_lt⟩ := Fin.ext hc'
        subst hr_eq; subst hc_eq
        simp only [readB, show rdW s11 (bAddr bBase k i t) = rdW s9 (bAddr bBase k i t) by simp [rdW, MachineState.getMem, hm11, hm10],
          hwr9, hx11_8, BitVec.toInt_ofInt]
        have hf := hres_fit t ht_lt
        have hmod : (B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩).bmod (2 ^ 64) =
            B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩ := by
          let v := B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩
          have hv : -(2 ^ 63 : Int) < v ∧ v < 2 ^ 63 := abs_lt.mp hf
          change v.bmod (2 ^ 64) = v
          unfold Int.bmod; dsimp only
          have hm : v % (2 ^ 64 : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
            split_ifs with hnn
            · exact Int.emod_eq_of_lt hnn (by omega)
            · have h1 : (v + 1 * (2 ^ 64 : Int)) % (2 ^ 64 : Int) = v % (2 ^ 64 : Int) :=
                Int.add_mul_emod_self_right v 1 (2 ^ 64)
              rw [one_mul] at h1
              rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by norm_num, hm]
          split_ifs <;> omega
        simp only [Nat.lt_succ_self, and_self, ite_true]; exact hmod
      · have hne : bAddr bBase k r.val c.val ≠ bAddr bBase k i t := by
          have h1 : r.val * k + c.val ≠ i * k + t := by
            intro h
            have hc_eq : c.val = t := by
              have hmod := congrArg (· % k) h
              rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt,
                  Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht_lt] at hmod
              exact hmod
            have hr_eq : r.val = i := by nlinarith
            exact heq ⟨hr_eq, hc_eq⟩
          have ha1 : bAddr bBase k r.val c.val = bBase + 8 * (r.val * k + c.val) := by unfold bAddr; ring
          have ha2 : bAddr bBase k i t = bBase + 8 * (i * k + t) := by unfold bAddr; ring
          omega
        have heqw : rdW s11 (bAddr bBase k r.val c.val) = rdW s (bAddr bBase k r.val c.val) := by
          rw [show rdW s11 (bAddr bBase k r.val c.val) = rdW s9 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hm11, hm10],
              hfr9 (bAddr bBase k r.val c.val) (by omega) hne]
          simp [rdW, MachineState.getMem, hms8]
        change (rdW s11 (bAddr bBase k r.val c.val)).toInt = _
        rw [heqw]; change readB s bBase k r c = _; rw [hB]
        have hiff : (r.val = i ∧ c.val < t) ↔ (r.val = i ∧ c.val < t + 1) := by omega
        simp [hiff]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hBf⟩ :=
      ih (t + 1) s11 (by omega) hB11 hpc11
        ((hkeep .x7 (by decide)).trans hx7)
        ((hkeep .x8 (by decide)).trans hx8)
        ((hkeep .x28 (by decide)).trans hx28)
        ((hr11 .x29).trans hx29_10)
        ((hkeep .x31 (by decide)).trans hx31)
    have r_step := GuardedRunsLe.of_exact ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
    refine ⟨sf, (r_step.thenDo rf).mono (by simp only [instructionCycles, Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      hmem_s11.trans hmemf, hBf⟩

/-- Row-swap loop `blll_sw` (`1184..1193`): swaps `B[i]` and `B[i-1]` for `c = t..k-1`. -/
private theorem blll_sw_loop {regions : MemoryRegions} {bBase k i : Nat} {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hi1 : 1 ≤ i) (hik : i < k) (hk : k < 2 ^ 20) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      readB s bBase k = (fun r c =>
        if c.val < t then rowSwap B0 ⟨i - 1, by omega⟩ ⟨i, hik⟩ r c else B0 r c) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1184) →
      s.getReg .x7 = BitVec.ofNat 64 (bBase + i * (8 * k)) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x28 = BitVec.ofNat 64 (bBase + (i - 1) * (8 * k)) →
      s.getReg .x29 = BitVec.ofNat 64 t →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * 10) (2 + rem * 10) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1194) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf bBase (bBase + 8 * (k * k)) ∧
        readB sf bBase k = rowSwap B0 ⟨i - 1, by omega⟩ ⟨i, hik⟩ := by
  have hb_lt := hb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hB hpc hx7 hx8 hx28 hx29
    have ht_eq : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1184) (target := 1194) (by omega) hpc dec_1184 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, blll_bge_true_nat le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1184) (target := 1194) (off := 40) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, ?_⟩
    funext r c
    have hread : readB s1 bBase k r c = readB s bBase k r c := by simp [readB, rdW, MachineState.getMem, hm1]
    rw [hread, hB]; dsimp only; rw [ite_eq_left c.isLt]
  | succ rem ih =>
    intro t s hsum hB hpc hx7 hx8 hx28 hx29
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1184) (target := 1185) (by omega) hpc dec_1184 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, blll_bge_false_nat ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1184))
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1185) (rd := .x30) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpc1 dec_1185 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x29).trans hx29, slli3_eq_mul8 (by omega)]) (by decide)
    have hai : bBase + i * (8 * k) + 8 * t = bAddr bBase k i t := by unfold bAddr; ring
    have haj : bBase + (i - 1) * (8 * k) + 8 * t = bAddr bBase k (i - 1) t := by unfold bAddr; ring
    have hwi := blll_bAddr_word hb hik ht_lt
    have hwj := blll_bAddr_word hb (by omega : i - 1 < k) ht_lt
    have hwir := blll_bAddr_word hb.toRead hik ht_lt
    have hwjr := blll_bAddr_word hb.toRead (by omega : i - 1 < k) ht_lt
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1186) (rd := .x10) (val := BitVec.ofNat 64 (bAddr bBase k i t)) (by omega) hpc2 dec_1186 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7), hx30_2, bv64_add, hai]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1187) (rd := .x11) (val := BitVec.ofNat 64 (bAddr bBase k (i - 1) t)) (by omega) hpc3 dec_1187 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)), (hr3 .x30 (by decide)).trans hx30_2, bv64_add, haj]) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 1188) (addr := bAddr bBase k i t) (by omega) hpc4 dec_1188 (by rw [(hr4 .x10 (by decide)).trans hx10_3, sext12_zero, BitVec.add_zero]) hwir.1 hwir.2.1 hwir.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx13_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 1189) (addr := bAddr bBase k (i - 1) t) (by omega) hpc5 dec_1189 (by rw [(hr5 .x11 (by decide)).trans hx11_4, sext12_zero, BitVec.add_zero]) hwjr.1 hwjr.2.1 hwjr.2.2 (by decide)
    have hms6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hx10_6 := (hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3))
    have hx11_6 := (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6) (idx := 1190) (addr := bAddr bBase k i t) (by omega) hpc6 dec_1190 (by rw [hx10_6, sext12_zero, BitVec.add_zero]) hwi.1 hwi.2.1 hwi.2.2
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 1191) (addr := bAddr bBase k (i - 1) t) (by omega) hpc7 dec_1191 (by rw [(hr7 .x11).trans hx11_6, sext12_zero, BitVec.add_zero]) hwj.1 hwj.2.1 hwj.2.2
    have hx29_8 := (hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 1192) (rd := .x29) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpc8 dec_1192 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_8, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (s := s9) (idx := 1193) (target := 1184) (by omega) hpc9 dec_1193 (pc_jal_bwd (off := 2097116) (by decide) (by decide) (by omega) (by decide))
    have hdisj_ij : bAddr bBase k (i - 1) t + 8 ≤ bAddr bBase k i t := by
      have hsub : (i - 1) * k + k = i * k := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hi1]
      have hmul : (i - 1) * (8 * k) + 8 * k = i * (8 * k) := by
        calc (i - 1) * (8 * k) + 8 * k = 8 * ((i - 1) * k + k) := by ring
          _ = 8 * (i * k) := by rw [hsub]
          _ = i * (8 * k) := by ring
      have h8k : 8 ≤ 8 * k := by omega
      unfold bAddr; omega
    have hkeep : ∀ r, r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x29 ∧ r ≠ .x30 → s10.getReg r = s.getReg r := fun r hn =>
      (hr10 r).trans ((hr9 r hn.2.2.2.2.1).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r hn.2.2.2.1).trans ((hr5 r hn.2.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.1).trans ((hr2 r hn.2.2.2.2.2).trans (hr1 r)))))))))
    have hmem_s10 : MemOnlyIn s s10 bBase (bBase + 8 * (k * k)) := fun a ha hn => by
      have hi1' : i * k + t + 1 ≤ k * k := by
        have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hik
        omega
      have hj1' : (i - 1) * k + t + 1 ≤ k * k := by
        have : (i - 1) * k + k ≤ k * k := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k (by omega)
        omega
      have h8i : 8 * (i * k + t + 1) ≤ 8 * (k * k) := Nat.mul_le_mul_left 8 hi1'
      have h8j : 8 * ((i - 1) * k + t + 1) ≤ 8 * (k * k) := Nat.mul_le_mul_left 8 hj1'
      have hai' : bAddr bBase k i t = bBase + 8 * (i * k + t) := by unfold bAddr; ring
      have haj' : bAddr bBase k (i - 1) t = bBase + 8 * ((i - 1) * k + t) := by unfold bAddr; ring
      have hne_i : a ≠ bAddr bBase k i t := by rcases hn with hn | hn <;> omega
      have hne_j : a ≠ bAddr bBase k (i - 1) t := by rcases hn with hn | hn <;> omega
      rw [show rdW s10 a = rdW s8 a by simp [rdW, MachineState.getMem, hm10, hm9],
          hfr8 a ha hne_j, hfr7 a ha hne_i]
      simp [rdW, MachineState.getMem, hms6]
    have hB10 : readB s10 bBase k = (fun r c =>
        if c.val < t + 1 then rowSwap B0 ⟨i - 1, by omega⟩ ⟨i, hik⟩ r c else B0 r c) := by
      funext r c
      have hrc_lt : bAddr bBase k r.val c.val + 8 ≤ bBase + 8 * (k * k) := by
        have h1 : r.val * k + c.val + 1 ≤ k * k := by
          have : r.val * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k r.isLt
          omega
        have h2 : 8 * (r.val * k + c.val + 1) ≤ 8 * (k * k) := Nat.mul_le_mul_left 8 h1
        have h3 : bAddr bBase k r.val c.val = bBase + 8 * (r.val * k + c.val) := by unfold bAddr; ring
        omega
      by_cases hc : c.val = t
      · have hc_eq : c = ⟨t, ht_lt⟩ := Fin.ext hc
        subst hc_eq
        dsimp only at hrc_lt
        by_cases hri : r.val = i
        · have hr_eq : r = ⟨i, hik⟩ := Fin.ext hri
          subst r
          have hbi_lt : bAddr bBase k i t < 2 ^ 64 := by
            have h1 : i * k + t + 1 ≤ k * k := by
              have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hik
              omega
            have h2 := Nat.mul_le_mul_left 8 h1
            have h3 : bAddr bBase k i t = bBase + 8 * (i * k + t) := by unfold bAddr; ring
            omega
          have hv : rdW s10 (bAddr bBase k i t) = rdW s (bAddr bBase k (i - 1) t) := by
            rw [show rdW s10 (bAddr bBase k i t) = rdW s8 (bAddr bBase k i t) by simp [rdW, MachineState.getMem, hm10, hm9],
                hfr8 (bAddr bBase k i t) hbi_lt (by omega), hwr7, hx13_6]
            simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]
          change (rdW s10 (bAddr bBase k i t)).toInt = _
          rw [hv]; change readB s bBase k ⟨i - 1, by omega⟩ ⟨t, ht_lt⟩ = _
          rw [hB]; simp [rowSwap, show (⟨i, hik⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega]
        · by_cases hrj : r.val = i - 1
          · have hr_eq : r = ⟨i - 1, by omega⟩ := Fin.ext hrj
            have hv : rdW s10 (bAddr bBase k (i - 1) t) = rdW s (bAddr bBase k i t) := by
              rw [show rdW s10 (bAddr bBase k (i - 1) t) = rdW s8 (bAddr bBase k (i - 1) t) by simp [rdW, MachineState.getMem, hm10, hm9],
                  hwr8, (hr7 .x12).trans ((hr6 .x12 (by decide)).trans hx12_5)]
              simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]
            change (rdW s10 (bAddr bBase k r.val t)).toInt = _
            rw [hrj, hv]; change readB s bBase k ⟨i, hik⟩ ⟨t, ht_lt⟩ = _
            rw [hB]; simp [rowSwap, hr_eq]
          · have hne1 : bAddr bBase k r.val t ≠ bAddr bBase k i t := by
              rcases Nat.lt_or_gt_of_ne hri with h | h
              · have hm1' : r.val * (8 * k) + 8 * k ≤ i * (8 * k) := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (8 * k) h
                unfold bAddr; omega
              · have hm1' : i * (8 * k) + 8 * k ≤ r.val * (8 * k) := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (8 * k) h
                unfold bAddr; omega
            have hne2 : bAddr bBase k r.val t ≠ bAddr bBase k (i - 1) t := by
              rcases Nat.lt_or_gt_of_ne hrj with h | h
              · have hm1' : r.val * (8 * k) + 8 * k ≤ (i - 1) * (8 * k) := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (8 * k) h
                unfold bAddr; omega
              · have hm1' : (i - 1) * (8 * k) + 8 * k ≤ r.val * (8 * k) := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (8 * k) h
                unfold bAddr; omega
            have hv : rdW s10 (bAddr bBase k r.val t) = rdW s (bAddr bBase k r.val t) := by
              rw [show rdW s10 (bAddr bBase k r.val t) = rdW s8 (bAddr bBase k r.val t) by simp [rdW, MachineState.getMem, hm10, hm9],
                  hfr8 (bAddr bBase k r.val t) (by omega) hne2, hfr7 (bAddr bBase k r.val t) (by omega) hne1]; simp [rdW, MachineState.getMem, hms6]
            change (rdW s10 (bAddr bBase k r.val t)).toInt = _
            rw [hv]; change readB s bBase k r ⟨t, ht_lt⟩ = _; rw [hB]
            have hne1_f : r ≠ ⟨i - 1, by omega⟩ := fun h => hrj (congrArg Fin.val h)
            have hne2_f : r ≠ ⟨i, hik⟩ := fun h => hri (congrArg Fin.val h)
            simp [rowSwap, hne1_f, hne2_f, Equiv.swap_apply_of_ne_of_ne hne1_f hne2_f,
                  Nat.lt_succ_self t]
      · have hne1 : bAddr bBase k r.val c.val ≠ bAddr bBase k i t := by
          have h1 : r.val * k + c.val ≠ i * k + t := fun h => hc (by
            have hmod := congrArg (· % k) h
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt,
                Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht_lt] at hmod
            exact hmod)
          have ha1 : bAddr bBase k r.val c.val = bBase + 8 * (r.val * k + c.val) := by unfold bAddr; ring
          have ha2 : bAddr bBase k i t = bBase + 8 * (i * k + t) := by unfold bAddr; ring
          omega
        have hne2 : bAddr bBase k r.val c.val ≠ bAddr bBase k (i - 1) t := by
          have h1 : r.val * k + c.val ≠ (i - 1) * k + t := fun h => hc (by
            have hmod := congrArg (· % k) h
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt,
                Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht_lt] at hmod
            exact hmod)
          have ha1 : bAddr bBase k r.val c.val = bBase + 8 * (r.val * k + c.val) := by unfold bAddr; ring
          have ha2 : bAddr bBase k (i - 1) t = bBase + 8 * ((i - 1) * k + t) := by unfold bAddr; ring
          omega
        have hv : rdW s10 (bAddr bBase k r.val c.val) = rdW s (bAddr bBase k r.val c.val) := by
          rw [show rdW s10 (bAddr bBase k r.val c.val) = rdW s8 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hm10, hm9],
              hfr8 (bAddr bBase k r.val c.val) (by omega) hne2, hfr7 (bAddr bBase k r.val c.val) (by omega) hne1]; simp [rdW, MachineState.getMem, hms6]
        change (rdW s10 (bAddr bBase k r.val c.val)).toInt = _
        rw [hv]; change readB s bBase k r c = _; rw [hB]
        have hiff : c.val < t ↔ c.val < t + 1 := by omega
        simp [hiff]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hBf⟩ :=
      ih (t + 1) s10 (by omega) hB10 hpc10
        ((hkeep .x7 (by decide)).trans hx7)
        ((hkeep .x8 (by decide)).trans hx8)
        ((hkeep .x28 (by decide)).trans hx28)
        ((hr10 .x29).trans hx29_9)
    have r_step := GuardedRunsLe.of_exact (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)
    refine ⟨sf, (r_step.thenDo rf).mono (by simp only [instructionCycles, Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      hmem_s10.trans hmemf, hBf⟩

/-- Non-zero row update + Bareiss refresh block (`1032..1054`) extracted from `sr_row_loop`. -/
private theorem sr_row_upd_bar {regions : MemoryRegions} {bBase mBase k L sb tb i j : Nat}
    {B : Fin k → Fin k → Int} {q : Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (h384 : BufOk regions (sb + 384) 1 false)
    (hL30 : L = 30) (hji : j < i) (hik : i < k) (hk33 : k ≤ 33)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hq_lt60 : |q| < 2 ^ 62)
    (hres_fit : ∀ c (hc : c < k),
      |B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, by omega⟩ ⟨c, hc⟩| < 2 ^ 63)
    (hB'_det : (Matrix.of (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)).det ≠ 0)
    (hB'_bd : BlllBdBounds (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q))
    (hB'_rows122 : ∀ r (hr : r < k), rowSqQ (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) r hr ≤ (2 : ℚ) ^ 125)
    {u1 : State}
    (hpcu1 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 1032))
    (hx8 : u1.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : u1.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : u1.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : u1.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : u1.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : u1.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : u1.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx27 : u1.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h384_v : rdW u1 (sb + 384) = BitVec.ofNat 64 i)
    (h72 : rdW u1 (sb + 72) = BitVec.ofNat 64 j)
    (htone : getS u1 (tb + 30 * (8 * L)) L = 1)
    (hq_val : getS u1 (tb + 4 * (8 * L)) (2 * L) = q)
    (hB : readB u1 bBase k = B) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    ∃ bar : State,
      GuardedRunsLe regions u1 bar (21 + (2 + 13 * k) + cBlllBareiss k L) (21 + (2 + 13 * k) + cBlllBareiss k L) ∧
      bar.pc = BitVec.ofNat 64 (4096 + 4 * 1055) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = u1.getReg r) ∧
      MemExcept u1 bar (SrRowMod bBase mBase k L sb tb) ∧
      rdW bar (sb + 384) = BitVec.ofNat 64 i ∧
      rdW bar (sb + 72) = BitVec.ofNat 64 j ∧
      getS bar (tb + 30 * (8 * L)) L = 1 ∧
      readB bar bBase k = B' ∧
      (∀ r c, r < k → c ≤ r → getS bar (triAddr mBase L r c) L = minorB (gramMat B') c r c) := by
  intro B'
  have hjk : j < k := by omega
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64 := by have := h_bars.lt_pow64; omega
  have h384r := h384.word (show 0 < 1 by decide)
  have h72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1032) (rd := .x5) (val := 4#64) (by omega) hpcu1 dec_1032 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx5_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1033) (rd := .x5) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcu2 dec_1033 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u2, (hru2 .x18 (by decide)).trans hx18, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx5_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1034) (rd := .x5) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcu3 dec_1034 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans hx22), hx5_u3, bv64_add]) (by decide)
  have hq0r := h_tq.toRead.word (show 0 < 2 * L by omega)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx31_u5, hru5⟩ := step_ld_ex (regions := regions) (s := u4) (idx := 1035) (addr := tb + 4 * (8 * L)) (by omega) hpcu4 dec_1035 (by rw [hx5_u4, sext12_zero, BitVec.add_zero]) hq0r.1 hq0r.2.1 hq0r.2.2 (by decide)
  have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
  have hq_word : u5.getReg .x31 = BitVec.ofInt 64 q := by
    rw [hx31_u5, show rdW u4 (tb + 4 * (8 * L)) = rdW u1 (tb + 4 * (8 * L)) by simp [rdW, MachineState.getMem, hmu4_u1]]
    exact blll_rdW_toInt_of_getS (by omega : 0 < 2 * L) hq_val (by have : (2 : Int) ^ 62 < 2 ^ 63 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num); omega)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx5_u6, hru6⟩ := step_ld_ex (regions := regions) (s := u5) (idx := 1036) (addr := sb + 384) (by omega) hpcu5 dec_1036 (by rw [(hru5 .x21 (by decide)).trans ((hru4 .x21 (by decide)).trans ((hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans hx21))), show (384 : BitVec 12) = BitVec.ofNat 12 384 from rfl, bv64_add_sext12_nat (off := 384) (by decide)]) h384r.1 h384r.2.1 h384r.2.2 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx6_u7, hru7⟩ := step_ld_ex (regions := regions) (s := u6) (idx := 1037) (addr := sb + 72) (by omega) hpcu6 dec_1037 (by rw [(hru6 .x21 (by decide)).trans ((hru5 .x21 (by decide)).trans ((hru4 .x21 (by decide)).trans ((hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans hx21)))), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
  have hx5_u7 : u7.getReg .x5 = BitVec.ofNat 64 i := (hru7 .x5 (by decide)).trans (hx5_u6.trans (by simp [rdW, MachineState.getMem, hmu5, hmu4, hmu3, hmu2]; exact h384_v))
  have hx6_u7' : u7.getReg .x6 = BitVec.ofNat 64 j := hx6_u7.trans (by simp [rdW, MachineState.getMem, hmu6, hmu5, hmu4, hmu3, hmu2]; exact h72)
  have hcs_u7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u7.getReg r = u1.getReg r := fun r hr _ => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hru7 r hn.2.1).trans ((hru6 r hn.1).trans ((hru5 r hn.2.2).trans ((hru4 r hn.1).trans ((hru3 r hn.1).trans (hru2 r hn.1)))))
  obtain ⟨u8, ru8, hpcu8, hmu8, hx7_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1038) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpcu7 dec_1038 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u7, (hcs_u7 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx7_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 1039) (rd := .x7) (val := BitVec.ofNat 64 (bBase + i * (8 * k))) (by omega) hpcu8 dec_1039 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru8 .x19 (by decide)).trans ((hcs_u7 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19), hx7_u8, bv64_add]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx28_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 1040) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k))) (by omega) hpcu9 dec_1040 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x6 (by decide)).trans ((hru8 .x6 (by decide)).trans hx6_u7'), (hru9 .x27 (by decide)).trans ((hru8 .x27 (by decide)).trans ((hcs_u7 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx28_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 1041) (rd := .x28) (val := BitVec.ofNat 64 (bBase + j * (8 * k))) (by omega) hpcu10 dec_1041 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru10 .x19 (by decide)).trans ((hru9 .x19 (by decide)).trans ((hru8 .x19 (by decide)).trans ((hcs_u7 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))), hx28_u10, bv64_add]) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx29_u12, hru12⟩ := step_alu_ex (regions := regions) (s := u11) (idx := 1042) (rd := .x29) (val := 0#64) (by omega) hpcu11 dec_1042 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hmu7_u1 : u7.mem = u1.mem := hmu7.trans (hmu6.trans (hmu5.trans hmu4_u1))
  have hmu12_u1 : u12.mem = u1.mem := (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans hmu8)))).trans hmu7_u1
  have hB_u12 : readB u12 bBase k = B := by
    have : readB u12 bBase k = readB u1 bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmu12_u1]
    exact this.trans hB
  obtain ⟨up, rup, hpc_up, hreg_up, hmem_up, hB_up⟩ :=
    blll_upd_loop (B0 := B) hb hik hjk hji hk20 hres_fit k 0 u12 (by omega)
      (by rw [hB_u12]; funext r c; simp) hpcu12
      ((hru12 .x7 (by decide)).trans ((hru11 .x7 (by decide)).trans ((hru10 .x7 (by decide)).trans hx7_u9)))
      ((hru12 .x8 (by decide)).trans ((hru11 .x8 (by decide)).trans ((hru10 .x8 (by decide)).trans ((hru9 .x8 (by decide)).trans ((hru8 .x8 (by decide)).trans ((hcs_u7 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))))))
      ((hru12 .x28 (by decide)).trans hx28_u11) hx29_u12
      ((hru12 .x31 (by decide)).trans ((hru11 .x31 (by decide)).trans ((hru10 .x31 (by decide)).trans ((hru9 .x31 (by decide)).trans ((hru8 .x31 (by decide)).trans ((hru7 .x31 (by decide)).trans ((hru6 .x31 (by decide)).trans hq_word)))))))
  have hcs_up : ∀ r, IsCalleeSaved r → r ≠ .x1 → up.getReg r = u1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_up r hr h1).trans ((hru12 r hn.2.2).trans ((hru11 r hn.2.1).trans ((hru10 r hn.2.1).trans ((hru9 r hn.1).trans ((hru8 r hn.1).trans (hcs_u7 r hr h1))))))
  obtain ⟨bc, rbc, hpcbc, hmbc, hx1_bc, hrbc⟩ := step_jal_ex (regions := regions) (s := up) (idx := 1054) (target := lbl_bareiss_gs) (by omega) hpc_up dec_1054 (pc_jal_bwd (off := 2096028) (by decide) (by decide) (by omega) (by simp [lbl_bareiss_gs])) (by decide)
  have hB_bc : readB bc bBase k = B' := by
    have : readB bc bBase k = readB up bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmbc]
    exact this.trans hB_up
  have hbnds := blll_bareiss_bounds B' hB'_det hk33 hB'_bd hB'_rows122
  have htone_bc : getS bc (tb + 30 * (8 * L)) L = 1 := by
    have ht30 := h_tone.lt_pow64
    rw [show getS bc (tb + 30 * (8 * L)) L = getS u1 (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
      have hlt_l : tb + 30 * (8 * L) + 8 * l + 8 ≤ tb + 45 * (8 * L) := by rw [hL30]; omega
      rw [show rdW bc (tb + 30 * (8 * L) + 8 * l) = rdW up (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmbc],
          hmem_up.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simp [rdW, MachineState.getMem, hmu12_u1]]
    exact htone
  obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, hM_bar⟩ :=
    run_bareiss_gs hb.toRead hm h_ta h_tb h_tq (h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      h_sa h_sb h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL2 hL49 hk20 (by omega)
      (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hb_m
      (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL30] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (by rw [hB_bc]; exact hB'_det) htone_bc
      (by rw [hB_bc, hL30]; exact hbnds.1) (by rw [hB_bc, hL30]; exact hbnds.2)
      hpcbc hx1_bc
      ((hrbc .x8 (by decide)).trans ((hcs_up .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))
      ((hrbc .x9 (by decide)).trans ((hcs_up .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))
      ((hrbc .x18 (by decide)).trans ((hcs_up .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))
      ((hrbc .x19 (by decide)).trans ((hcs_up .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))
      ((hrbc .x21 (by decide)).trans ((hcs_up .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
      ((hrbc .x22 (by decide)).trans ((hcs_up .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))
      ((hrbc .x24 (by decide)).trans ((hcs_up .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24))
      ((hrbc .x27 (by decide)).trans ((hcs_up .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27))
  have hmem_bar_u1 : MemExcept u1 bar (SrRowMod bBase mBase k L sb tb) :=
    (MemExcept.of_mem_eq hmu12_u1 _).trans
      ((MemExcept.of_memOnlyIn hmem_up fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
        ((MemExcept.of_mem_eq hmbc _).trans (hmem_bar.mono fun _ ha => blll_bareissMod_to_srRowMod ha)))
  have hnot_bar_384 : ¬BareissMod mBase k L sb tb (sb + 384) := by
    simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hnot_bar_72 : ¬BareissMod mBase k L sb tb (sb + 72) := by
    simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hnot_bar_30 : ∀ l, l < L → ¬BareissMod mBase k L sb tb (tb + 30 * (8 * L) + 8 * l) := by
    intro l hl; simp only [BareissMod, BareissHdr, InRange]; rcases hm_tb with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hbar_def : 20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
      bmISum k 0 k * (32 + 8 * L) +
      bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) = cBlllBareiss k L := rfl
  have r_upd_p := (((GuardedRunsLe.of_exact ((((((((((ru2.thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)).thenDo rup).thenDo (GuardedRunsLe.of_exact rbc)).thenDo rbar
  have ht30 := h_tone.lt_pow64
  have h384_lt := h384.lt_pow64
  refine ⟨bar, r_upd_p.mono (by rw [hbar_def]; omega) (by simp only [instructionCycles]; rw [hbar_def]; omega),
    hpc_bar, fun r hr h1 => (hreg_bar r hr).trans ((hrbc r h1).trans (hcs_up r hr h1)),
    hmem_bar_u1,
    by rw [hmem_bar (sb + 384) (by omega) hnot_bar_384,
           show rdW bc (sb + 384) = rdW up (sb + 384) by simp [rdW, MachineState.getMem, hmbc],
           hmem_up.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           show rdW u12 (sb + 384) = rdW u1 (sb + 384) by simp [rdW, MachineState.getMem, hmu12_u1]]; exact h384_v,
    by rw [hmem_bar (sb + 72) (by omega) hnot_bar_72,
           show rdW bc (sb + 72) = rdW up (sb + 72) by simp [rdW, MachineState.getMem, hmbc],
           hmem_up.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           show rdW u12 (sb + 72) = rdW u1 (sb + 72) by simp [rdW, MachineState.getMem, hmu12_u1]]; exact h72,
    by rw [show getS bar (tb + 30 * (8 * L)) L = getS bc (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_bar _ (by omega) (hnot_bar_30 l hl), htone_bc],
    by funext r c
       have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
       have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
       change (rdW bar _).toInt = _
       rw [hmem_bar _ (by omega) (blll_not_bareissMod_b hb_m hb_tb hb_hdr r.isLt c.isLt)]
       exact congrFun (congrFun hB_bc r) c,
    by intro r c hr hc; rw [hM_bar r c hr hc, hB_bc]⟩

/-- Size-reduction inner loop `sr_lp` (`1006..1058`) for row `i` (`i < k`) from `j` down to `0`.
Note: only modifies row `i` of `B`, preserves `sb + 64`, `sb + 264`, `sb + 272`, `sb + 384`, `sb + 376`. -/
private theorem sr_row_loop {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (h384 : BufOk regions (sb + 384) 1 false)
    (hL30 : L = 30) (hik : i < k) (hk33 : k ≤ 33)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    {Inv : Nat → (Fin k → Fin k → Int) → Prop}
    (hInv_row : ∀ (rem : Nat) (B : Fin k → Fin k → Int),
      rem ≤ i → (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
      (∀ l, rem ≤ l → l < i → 2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) →
      Inv rem B → rowSqQ B i hik ≤ (2 : ℚ) ^ 125)
    (hInv_step : ∀ (j : Nat) (B : Fin k → Fin k → Int) (q : Int),
      (hji : j < i) → (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
      (∀ r (hr : r < i), ∀ l, l < r → 2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      Inv (j + 1) B →
      2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1) →
      |q| < 2 ^ 62 ∧ Inv j (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ∧
        2 * |minorB (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) j i j| ≤
          bD (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) (j + 1)) :
    ∀ (rem : Nat) (s : State),
      (hrem_le : rem ≤ i) →
      let B := readB s bBase k
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1006) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 384) = BitVec.ofNat 64 i →
      rdW s (sb + 72) = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      getS s (tb + 30 * (8 * L)) L = 1 →
      SameRowLat B0 B →
      (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2 →
      (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
      BlllBdBounds B →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ r (hr : r < k), r ≠ i → rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      Inv rem B →
      (∀ l, rem ≤ l → l < i → 2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) →
      (∀ r c, r < k → c ≤ r → getS s (triAddr mBase L r c) L = minorB (gramMat B) c r c) →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * cBlllSrStep k L) (2 + rem * cBlllSrStep k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1059) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (SrRowMod bBase mBase k L sb tb) ∧
        getS sf (tb + 30 * (8 * L)) L = 1 ∧
        (∀ r : Fin k, r.val ≠ i → ∀ c : Fin k, readB sf bBase k r c = B r c) ∧
        SameRowLat B0 (readB sf bBase k) ∧
        (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
        lllPhi (gramMat (readB sf bBase k)) = lllPhi (gramMat B) ∧
        (∀ r (hr : r ≤ i), ∀ l, l < r →
          2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
        (∀ r (hr : r < i), ∀ l, l < r →
          minorB (gramMat (readB sf bBase k)) l r l = minorB (gramMat B) l r l) ∧
        (∀ m (hm : m ≤ k), bD (gramMat (readB sf bBase k)) m = bD (gramMat B) m) ∧
        (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
        (∀ r c, r < k → c ≤ r →
          getS sf (triAddr mBase L r c) L = minorB (gramMat (readB sf bBase k)) c r c) ∧
        (∀ a c, a ≤ i → i < c → c ≤ k →
          HermiteSVP.Compose.UnimodularOnWindow (Matrix.of B)ᵀ (Matrix.of (readB sf bBase k))ᵀ a c) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 45 * (8 * L) ≤ 2 ^ 64 := by have := h_t2num.lt_pow64; omega
  have h384r := h384.word (show 0 < 1 by decide)
  have h72r := hhdr.toRead.word (show 9 < 32 by decide)
  have h72w := hhdr.word (show 9 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  intro rem
  induction rem with
  | zero =>
    intro s _ B hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h384_v h72 htone hlat hdsq hdet hgs _ hred_p hrows_ne _ hred_hi hM
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1006) (addr := sb + 72) (by omega) hpc dec_1006 (by rw [hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1007) (target := 1059) (by omega) hpc1 dec_1007 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1, show rdW s (sb + 72) = BitVec.ofInt 64 (-1) by simpa using h72, getReg_x0, blll_blt_neg1_zero_true]; simp only [ite_true, hpc1]
          rw [show (208 : BitVec 13) = BitVec.ofNat 13 208 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1007) (target := 1059) (off := 208) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    have hBeq : readB s2 bBase k = B := by funext r c; simp [B, readB, rdW, MachineState.getMem, hmeq]
    have hred_all : ∀ r (hr : r ≤ i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1) := by
      intro r hr l hl
      by_cases hri : r = i
      · subst r; exact hred_hi l (by omega) hl
      · exact hred_p r (by omega) l hl
    have hrow_i : rowSqQ B i hik ≤ (2 : ℚ) ^ 108 := by
      have hr := rowSqQ_le_of_size_red B hdet (by norm_num : (0 : ℚ) ≤ 2 ^ 59) hgs hik
        (fun l hl => hred_hi l (by omega) hl)
      have hi32 : (i : ℚ) ≤ 32 := by exact_mod_cast (by omega : i ≤ 32)
      have hfac : (1 + (i : ℚ) / 4) ≤ 9 := by linarith
      calc rowSqQ B i hik ≤ (1 + (i : ℚ) / 4) * (2 : ℚ) ^ 59 := hr
        _ ≤ 9 * (2 : ℚ) ^ 59 := mul_le_mul_of_nonneg_right hfac (pow_nonneg (by norm_num) 59)
        _ ≤ (2 : ℚ) ^ 108 := by norm_num
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega),
      hpc2, fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _,
      by rw [show getS s2 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], htone],
      fun r _ c => by rw [hBeq],
      by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rw [hBeq],
      by rwa [hBeq],
      fun _ _ _ _ => by rw [hBeq],
      fun _ _ => by rw [hBeq],
      fun r hr => by
        rw [hBeq]
        by_cases hri : r = i
        · subst r; exact hrow_i
        · exact hrows_ne r hr hri,
      fun r c hr hc => by
        rw [show getS s2 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hBeq]
        exact hM r c hr hc,
      fun a c _ _ _ => by rw [hBeq]; exact HermiteSVP.Compose.UnimodularOnWindow.refl _ a c⟩
  | succ rem ih =>
    intro s hrem_le B hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h384_v h72 htone hlat hdsq hdet hgs hbd hred_p hrows_ne hinv hred_hi hM
    let j := rem
    have hji : j < i := by omega
    have hjk : j < k := by omega
    have h72j : rdW s (sb + 72) = BitVec.ofNat 64 j := by simpa [j] using h72
    -- 1006..1007: check j >= 0
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1006) (addr := sb + 72) (by omega) hpc dec_1006 (by rw [hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1007) (target := 1008) (by omega) hpc1 dec_1007 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1, h72j, getReg_x0, blll_blt_nat_zero_false (by omega)]; simp only [Bool.false_eq_true, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1007))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    have h21_2 := (hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_2 := (hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h24_2 := (hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
    have h18_2 := (hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_2 := (hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    have hm2_eq : s2.mem = s.mem := hm2.trans hm1
    -- 1008..1025: bi_round_div(T_Q, M[i][j], M[j][j])
    obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 1008) (addr := sb + 384) (by omega) hpc2 dec_1008 (by rw [h21_2, show (384 : BitVec 12) = BitVec.ofNat 12 384 from rfl, bv64_add_sext12_nat (off := 384) (by decide)]) h384r.1 h384r.2.1 h384r.2.2 (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1009) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpca1 dec_1009 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a1, show rdW s2 (sb + 384) = rdW s (sb + 384) by simp [rdW, MachineState.getMem, hm2_eq], h384_v, sext12_one]) (by decide)
    have h384_a1 : a1.getReg .x5 = BitVec.ofNat 64 i := hx5_a1.trans (by simp [rdW, MachineState.getMem, hm2_eq]; exact h384_v)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1010) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpca2 dec_1010 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x5 (by decide)).trans h384_a1, hx28_a2]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1011) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca3 dec_1011 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3]) (by decide)
    have h6_a4 : a4.getReg .x6 = BitVec.ofNat 64 j := (hra4 .x6 (by decide)).trans ((hra3 .x6 (by decide)).trans ((hra2 .x6 (by decide)).trans ((hra1 .x6 (by decide)).trans ((hr2 .x6).trans (hx6_1.trans h72j)))))
    obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1012) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpca4 dec_1012 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, h6_a4]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1013) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i j * (8 * L))) (by omega) hpca5 dec_1013 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans h18_2)))), bv64_triIdx_mul8L (by omega) hji.le (by omega)]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1014) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i j)) (by omega) hpca6 dec_1014 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans h24_2))))), hx28_a6, bv64_add]; rfl) (by decide)
    have hcs_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra7 r hn.2.1).trans ((hra6 r hn.2.2).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.2.2).trans ((hra2 r hn.2.2).trans ((hra1 r hn.1).trans (hcs2 r hr h1)))))))
    obtain ⟨a8, ra8, hpca8, hma8, hx6_a8, hra8⟩ := step_ld_ex (regions := regions) (s := a7) (idx := 1015) (addr := sb + 72) (by omega) hpca7 dec_1015 (by rw [(hcs_a7 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    have hma7_s : a7.mem = s.mem := (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))).trans hm2_eq
    have hx6_a8' : a8.getReg .x6 = BitVec.ofNat 64 j := hx6_a8.trans (by simp [rdW, MachineState.getMem, hma7_s]; exact h72j)
    obtain ⟨a9, ra9, hpca9, hma9, hx28_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1016) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpca8 dec_1016 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_a8', sext12_one]) (by decide)
    obtain ⟨a10, ra10, hpca10, hma10, hx28_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1017) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpca9 dec_1017 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra9 .x6 (by decide)).trans hx6_a8', hx28_a9]) (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx28_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 1018) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca10 dec_1018 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a10]) (by decide)
    obtain ⟨a12, ra12, hpca12, hma12, hx28_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 1019) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpca11 dec_1019 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a11, (hra11 .x6 (by decide)).trans ((hra10 .x6 (by decide)).trans ((hra9 .x6 (by decide)).trans hx6_a8'))]) (by decide)
    obtain ⟨a13, ra13, hpca13, hma13, hx28_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := 1020) (rd := .x28) (val := BitVec.ofNat 64 (triIdx j j * (8 * L))) (by omega) hpca12 dec_1020 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a12, (hra12 .x18 (by decide)).trans ((hra11 .x18 (by decide)).trans ((hra10 .x18 (by decide)).trans ((hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hcs_a7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
    obtain ⟨a14, ra14, hpca14, hma14, hx12_a14, hra14⟩ := step_alu_ex (regions := regions) (s := a13) (idx := 1021) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpca13 dec_1021 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra13 .x24 (by decide)).trans ((hra12 .x24 (by decide)).trans ((hra11 .x24 (by decide)).trans ((hra10 .x24 (by decide)).trans ((hra9 .x24 (by decide)).trans ((hra8 .x24 (by decide)).trans ((hcs_a7 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)))))), hx28_a13, bv64_add]; rfl) (by decide)
    obtain ⟨a15, ra15, hpca15, hma15, hx10_a15, hra15⟩ := step_alu_ex (regions := regions) (s := a14) (idx := 1022) (rd := .x10) (val := 4#64) (by omega) hpca14 dec_1022 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a16, ra16, hpca16, hma16, hx10_a16, hra16⟩ := step_alu_ex (regions := regions) (s := a15) (idx := 1023) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpca15 dec_1023 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a15, (hra15 .x18 (by decide)).trans ((hra14 .x18 (by decide)).trans ((hra13 .x18 (by decide)).trans ((hra12 .x18 (by decide)).trans ((hra11 .x18 (by decide)).trans ((hra10 .x18 (by decide)).trans ((hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hcs_a7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))))))), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a17, ra17, hpca17, hma17, hx10_a17, hra17⟩ := step_alu_ex (regions := regions) (s := a16) (idx := 1024) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpca16 dec_1024 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra16 .x22 (by decide)).trans ((hra15 .x22 (by decide)).trans ((hra14 .x22 (by decide)).trans ((hra13 .x22 (by decide)).trans ((hra12 .x22 (by decide)).trans ((hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans ((hcs_a7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))))))), hx10_a16, bv64_add]) (by decide)
    obtain ⟨a18, ra18, hpca18, hma18, hx1_a18, hra18⟩ := step_jal_ex (regions := regions) (s := a17) (idx := 1025) (target := lbl_bi_round_div) (by omega) hpca17 dec_1025 (pc_jal_bwd (off := 2095220) (by decide) (by decide) (by omega) (by simp [lbl_bi_round_div])) (by decide)
    have hma18_s : a18.mem = s.mem := (hma18.trans (hma17.trans (hma16.trans (hma15.trans (hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans hma8)))))))))).trans hma7_s
    have hcs_a18 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a18.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra18 r h1).trans ((hra17 r hn.2.1).trans ((hra16 r hn.2.1).trans ((hra15 r hn.2.1).trans ((hra14 r hn.2.2.1).trans ((hra13 r hn.2.2.2).trans ((hra12 r hn.2.2.2).trans ((hra11 r hn.2.2.2).trans ((hra10 r hn.2.2.2).trans ((hra9 r hn.2.2.2).trans ((hra8 r hn.1).trans (hcs_a7 r hr h1)))))))))))
    have hM_ij_eq : getS a18 (triAddr mBase L i j) L = minorB (gramMat B) j i j := by
      rw [show getS a18 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma18_s]]; exact hM i j hik hji.le
    have hM_jj_eq : getS a18 (triAddr mBase L j j) L = bD (gramMat B) (j + 1) := by
      rw [show getS a18 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma18_s], hM j j hjk le_rfl, minorB_diag (gramMat B) hjk]
    have hD_pos : 0 < bD (gramMat B) (j + 1) := bD_gram_pos B hdet (by omega)
    have hB_rows_122 : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 125 := fun r hr => by
      by_cases hri : r = i
      · subst r
        exact hInv_row (rem + 1) B hrem_le hdet hgs hred_hi hinv
      · exact (hrows_ne r hr hri).trans (by norm_num)
    have hbnds_B := blll_bareiss_bounds B hdet hk33 hbd hB_rows_122
    have hnum_bnd : |minorB (gramMat B) j i j| < 2 ^ (64 * L - 1) := by rw [hL30]; exact hbnds_B.2 j i j (by omega) hik hjk
    have hden_bnd : bD (gramMat B) (j + 1) < 2 ^ (64 * L - 1) := by
      have := hbnds_B.2 j j j (by omega) hjk hjk
      rw [minorB_diag (gramMat B) hjk, abs_of_pos hD_pos] at this
      rw [hL30]; exact this
    have hx10_a18 : a18.getReg .x10 = BitVec.ofNat 64 (tb + 4 * (8 * L)) := (hra18 .x10 (by decide)).trans hx10_a17
    have hx11_a18 : a18.getReg .x11 = BitVec.ofNat 64 (triAddr mBase L i j) :=
      (hra18 .x11 (by decide)).trans ((hra17 .x11 (by decide)).trans ((hra16 .x11 (by decide)).trans ((hra15 .x11 (by decide)).trans ((hra14 .x11 (by decide)).trans ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7))))))))))
    have hx12_a18 : a18.getReg .x12 = BitVec.ofNat 64 (triAddr mBase L j j) :=
      (hra18 .x12 (by decide)).trans ((hra17 .x12 (by decide)).trans ((hra16 .x12 (by decide)).trans ((hra15 .x12 (by decide)).trans hx12_a14)))
    obtain ⟨rd, rrd, hpc_rd, hreg_rd, hmem_rd, hq_rd⟩ :=
      run_bi_round_div h_tq (triAddr_buf hm hik hji.le).toRead (triAddr_buf hm hjk le_rfl).toRead
        h_tr h_tsc h_tse h_tsf h_tdent h_t2num hhdr (by omega) hL49 (by omega)
        (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (Or.inl (by omega))
        (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (blll_triAddr_disj_slot (slot := 0) (w := 45 * 8) hm_tb hik hji.le (by decide) |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (blll_triAddr_disj_hdr hm_hdr hik hji.le |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (blll_triAddr_disj_slot (slot := 0) (w := 45 * 8) hm_tb hjk le_rfl (by decide) |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (blll_triAddr_disj_slot (slot := 4) (w := 16) hm_tb hjk le_rfl (by decide) |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (blll_triAddr_disj_hdr hm_hdr hjk le_rfl |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by rw [hM_jj_eq]; exact hD_pos)
        hpca18 hx1_a18 hx10_a18 hx11_a18 hx12_a18
        ((hcs_a18 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_a18 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_a18 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_a18 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    let q := (2 * minorB (gramMat B) j i j + bD (gramMat B) (j + 1)) / (2 * bD (gramMat B) (j + 1))
    have hq_val : getS rd (tb + 4 * (8 * L)) (2 * L) = q := by
      simpa only [q, hM_ij_eq, hM_jj_eq] using hq_rd
    have hq_close : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1) := by
      have hrem_nn : 0 ≤ (2 * minorB (gramMat B) j i j + bD (gramMat B) (j + 1)) % (2 * bD (gramMat B) (j + 1)) :=
        Int.emod_nonneg _ (by omega)
      have hrem_lt : (2 * minorB (gramMat B) j i j + bD (gramMat B) (j + 1)) % (2 * bD (gramMat B) (j + 1)) < 2 * bD (gramMat B) (j + 1) :=
        Int.emod_lt_of_pos _ (by omega)
      have hdiv_eq : (2 * minorB (gramMat B) j i j + bD (gramMat B) (j + 1)) % (2 * bD (gramMat B) (j + 1)) +
          (2 * bD (gramMat B) (j + 1)) * q = 2 * minorB (gramMat B) j i j + bD (gramMat B) (j + 1) :=
        Int.emod_add_mul_ediv _ _
      have hmul_comm : (2 * bD (gramMat B) (j + 1)) * q = 2 * (q * bD (gramMat B) (j + 1)) := by ring
      by_cases hneg : minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1) < 0
      · rw [abs_of_neg hneg]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, hjk⟩ q
    obtain ⟨hq_lt60, hB'_inv, hB'_red_j⟩ := hInv_step j B q hji hdet hgs hred_p hinv hq_close
    -- 1026..1030: bi_is_zero(T_Q, L)
    have hcs_rd : ∀ r, IsCalleeSaved r → r ≠ .x1 → rd.getReg r = s.getReg r := fun r hr h1 =>
      (hreg_rd r hr).trans (hcs_a18 r hr h1)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := rd) (idx := 1026) (rd := .x10) (val := 4#64) (by omega) hpc_rd dec_1026 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1027) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcb1 dec_1027 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b1, (hrb1 .x18 (by decide)).trans ((hcs_rd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1028) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcb2 dec_1028 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_rd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_b2, bv64_add]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1029) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcb3 dec_1029 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hcs_rd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx1_b5, hrb5⟩ := step_jal_ex (regions := regions) (s := b4) (idx := 1030) (target := lbl_bi_is_zero) (by omega) hpcb4 dec_1030 (pc_jal_bwd (off := 2093708) (by decide) (by decide) (by omega) (by simp [lbl_bi_is_zero])) (by decide)
    have hmb5_rd : b5.mem = rd.mem := hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
    have h_tq_L : BufOk regions (tb + 4 * (8 * L)) L false := by
      simpa using (h_tq.sub (off := 0) (n := L) (by omega)).toRead
    obtain ⟨iz, riz, hpc_iz, hiz_mem, hreg_iz, hx10_iz⟩ :=
      run_bi_is_zero (regions := regions) (hpa := h_tq_L)
        (by omega) (by omega) hpcb5 hx1_b5
        ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))
        ((hrb5 .x11 (by decide)).trans hx11_b4)
    have hcs_iz : ∀ r, IsCalleeSaved r → r ≠ .x1 → iz.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_iz r hn.1 hn.2.1).trans ((hrb5 r h1).trans ((hrb4 r hn.2.2).trans ((hrb3 r hn.2.1).trans ((hrb2 r hn.2.1).trans ((hrb1 r hn.2.1).trans (hcs_rd r hr h1))))))
    have hq_zero_iff : getU b5 (tb + 4 * (8 * L)) L = 0 ↔ q = 0 :=
      blll_getU_low_zero_iff_of_getS2L hLpos
        (by rw [show getS b5 _ (2 * L) = getS rd _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb5_rd]]; exact hq_val)
        (by rw [hL30]; have : (2 : Int) ^ 60 < 2 ^ 1919 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num); omega)
    have hmem_rd_s : MemExcept s rd (SrRowMod bBase mBase k L sb tb) :=
      (MemExcept.of_mem_eq hma18_s _).trans (hmem_rd.mono fun _ ha => blll_rdivMod_to_srRowMod ha)
    have hnot_rdiv_hdr : ∀ a, a = sb + 72 ∨ a = sb + 384 → ¬RdivMod (tb + 4 * (8 * L)) L sb tb a := by
      intro a ha; simp only [RdivMod, SdivHdr, InRange]
      rcases htb_hdr with h|h <;> rcases ha with rfl|rfl <;> omega
    have hnot_rdiv_30 : ∀ l, l < L → ¬RdivMod (tb + 4 * (8 * L)) L sb tb (tb + 30 * (8 * L) + 8 * l) := by
      intro l hl; simp only [RdivMod, SdivHdr, InRange]; rcases htb_hdr with h|h <;> omega
    have hnot_rdiv_b : ∀ r c, r < k → c < k → ¬RdivMod (tb + 4 * (8 * L)) L sb tb (bAddr bBase k r c) := by
      intro r c hr hc
      have hrc := blll_bAddr_le_end (bBase := bBase) hr hc
      have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
      simp only [RdivMod, SdivHdr, InRange]
      rcases hb_tb with h1|h1 <;> rcases hb_hdr with h2|h2 <;> omega
    have hnot_rdiv_m : ∀ r c l, r < k → c ≤ r → l < L →
        ¬RdivMod (tb + 4 * (8 * L)) L sb tb (triAddr mBase L r c + 8 * l) := by
      intro r c l hr hc hl
      have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
      have hge := triAddr_ge mBase L r c
      simp only [RdivMod, SdivHdr, InRange]
      rcases hm_tb with h1|h1 <;> rcases hm_hdr with h2|h2 <;> omega
    have hB'_det : (Matrix.of B').det = (Matrix.of B).det :=
      det_rowUpdate B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q
    have hB'_gs : ∀ t (ht : t < k), gsSqQ B' t ht ≤ (2 : ℚ) ^ 59 := fun t ht => by
      rw [gsSqQ_rowUpdate_eq B hdet hji hik ht q]; exact hgs t ht
    have hB'_bd : BlllBdBounds B' :=
      hbd.of_bD_le fun m hm => (bD_rowUpdate_eq B hji hik q hm).le
    have hB'_rows_ne : ∀ r (hr : r < k), r ≠ i → rowSqQ B' r hr ≤ (2 : ℚ) ^ 108 := fun r hr hne => by
      have heq : rowSqQ B' r hr = rowSqQ B r hr := by
        simp only [rowSqQ, gsDot, B', rowUpdate, show (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ from fun h => hne (congrArg Fin.val h), ite_false]
      rw [heq]; exact hrows_ne r hr hne
    have hB'_red_p : ∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B') l r l| ≤ bD (gramMat B') (l + 1) := fun r hr l hl => by
      rw [blll_minorB_rowUpdate_lt B (by omega) hr hjk hik q, bD_rowUpdate_eq B hji hik q (by omega)]
      exact hred_p r hr l hl
    have hB'_m_eq : ∀ r (hr : r < i), ∀ l, l < r →
        minorB (gramMat B') l r l = minorB (gramMat B) l r l := fun r hr l hl =>
      blll_minorB_rowUpdate_lt B (by omega) hr hjk hik q
    have hB'_bD_eq : ∀ m (hm : m ≤ k), bD (gramMat B') m = bD (gramMat B) m := fun m hm =>
      bD_rowUpdate_eq B hji hik q hm
    have hB'_red_hi : ∀ l, rem ≤ l → l < i →
        2 * |minorB (gramMat B') l i l| ≤ bD (gramMat B') (l + 1) := fun l hl1 hl2 => by
      by_cases hlj : l = j
      · subst l; exact hB'_red_j
      · have hgt : j < l := by omega
        rw [minorB_rowUpdate_gt B hgt hl2 hik q, bD_rowUpdate_eq B hji hik q (by omega)]
        exact hred_hi l (by omega) hl2
    have hB'_lat : SameRowLat B0 B' :=
      sameRowLat_trans hlat (sameRowLat_rowUpdate B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q)
    have hB'_rows_i_ne : ∀ r : Fin k, r.val ≠ i → ∀ c : Fin k, B' r c = B r c := fun r hr c => by
      simp [B', rowUpdate, show r ≠ ⟨i, hik⟩ from fun h => hr (congrArg Fin.val h)]
    have h384_lt : sb + 384 + 8 ≤ 2 ^ 64 := by have := h384.lt_pow64; omega
    have hcs_pre_eq : rdW iz (sb + 384) = BitVec.ofNat 64 i ∧ rdW iz (sb + 72) = BitVec.ofNat 64 j ∧
        getS iz (tb + 30 * (8 * L)) L = 1 ∧ readB iz bBase k = B := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show rdW iz (sb + 384) = rdW rd (sb + 384) by simp [rdW, MachineState.getMem, hiz_mem, hmb5_rd],
            hmem_rd (sb + 384) (by omega) (hnot_rdiv_hdr _ (Or.inr rfl))]
        simpa [rdW, MachineState.getMem, hma18_s] using h384_v
      · rw [show rdW iz (sb + 72) = rdW rd (sb + 72) by simp [rdW, MachineState.getMem, hiz_mem, hmb5_rd],
            hmem_rd (sb + 72) (by omega) (hnot_rdiv_hdr _ (Or.inl rfl))]
        simpa [rdW, MachineState.getMem, hma18_s] using h72j
      · rw [show getS iz (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
            rw [show rdW iz (tb + 30 * (8 * L) + 8 * l) = rdW rd (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hiz_mem, hmb5_rd],
                hmem_rd (tb + 30 * (8 * L) + 8 * l) (by have := h_tone.lt_pow64; omega) (hnot_rdiv_30 l hl)]
            simp [rdW, MachineState.getMem, hma18_s], htone]
      · funext r c
        have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
        have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
        change (rdW iz (bAddr bBase k r.val c.val)).toInt = (rdW s (bAddr bBase k r.val c.val)).toInt
        rw [show rdW iz (bAddr bBase k r.val c.val) = rdW rd (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hiz_mem, hmb5_rd],
            hmem_rd (bAddr bBase k r.val c.val) (by omega) (hnot_rdiv_b r.val c.val r.isLt c.isLt)]
        simp [rdW, MachineState.getMem, hma18_s]
    have r_pre := (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo (((((((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15).thenDo ra16).thenDo ra17).thenDo ra18))).thenDo rrd).thenDo
      (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).thenDo riz
    have hiz_rd : iz.mem = rd.mem := hiz_mem.trans hmb5_rd
    -- 1031: branch q == 0 -> skip update (1055); else 1032..1054
    have hafter : ∃ ua : State,
        GuardedRunsLe regions iz ua (22 + (2 + 13 * k) + cBlllBareiss k L) (22 + (2 + 13 * k) + cBlllBareiss k L) ∧
        ua.pc = BitVec.ofNat 64 (4096 + 4 * 1055) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → ua.getReg r = s.getReg r) ∧
        MemExcept s ua (SrRowMod bBase mBase k L sb tb) ∧
        rdW ua (sb + 384) = BitVec.ofNat 64 i ∧
        rdW ua (sb + 72) = BitVec.ofNat 64 j ∧
        getS ua (tb + 30 * (8 * L)) L = 1 ∧
        readB ua bBase k = B' ∧
        (∀ r c, r < k → c ≤ r → getS ua (triAddr mBase L r c) L = minorB (gramMat B') c r c) := by
      by_cases hqz : q = 0
      · have hB'_eq : B' = B := by funext r c; simp [B', rowUpdate, hqz]; rintro rfl; rfl
        have hne0 : iz.getReg .x10 = 1#64 := by
          rw [hx10_iz, ite_eq_left (hq_zero_iff.mpr hqz)]
        obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1031) (target := 1055) (by omega) hpc_iz dec_1031 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hne0, getReg_x0]; simp only [bne_iff_ne, ne_eq, show (1#64 : BitVec 64) ≠ 0#64 by decide, not_false_eq_true, ite_true, hpc_iz]
              rw [show (96 : BitVec 13) = BitVec.ofNat 13 96 from rfl]
              exact congrArg iz.setPC (pc_branch_fwd (idx := 1031) (target := 1055) (off := 96) (by decide) (by decide)))
        refine ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega), hpcu1,
          fun r hr h1 => (hru1 r).trans (hcs_iz r hr h1),
          hmem_rd_s.trans (MemExcept.of_mem_eq (hmu1.trans hiz_rd) _),
          by simp [rdW, MachineState.getMem, hmu1]; exact hcs_pre_eq.1,
          by simp [rdW, MachineState.getMem, hmu1]; exact hcs_pre_eq.2.1,
          by rw [show getS u1 _ L = getS iz _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu1], hcs_pre_eq.2.2.1],
          by rw [show readB u1 bBase k = readB iz bBase k by funext r c; simp [readB, rdW, MachineState.getMem, hmu1], hcs_pre_eq.2.2.2, hB'_eq],
          fun r c hr hc => by
            rw [hB'_eq, show getS u1 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l hl => by
              have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
              have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
                have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
              rw [show rdW u1 (triAddr mBase L r c + 8 * l) = rdW rd (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmu1, hiz_rd, hmb5_rd],
                  hmem_rd (triAddr mBase L r c + 8 * l) (by omega) (hnot_rdiv_m r c l hr hc hl)]
              simp [rdW, MachineState.getMem, hma18_s]]
            exact hM r c hr hc⟩
      · have hne0 : iz.getReg .x10 = 0#64 := by
          rw [hx10_iz, ite_eq_right (fun h => hqz (hq_zero_iff.mp h))]
        obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1031) (target := 1032) (by omega) hpc_iz dec_1031 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hne0, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpc_iz]; exact congrArg iz.setPC (pc_add4 1031))
        have hrow_i_B' : rowSqQ B' i hik ≤ (2 : ℚ) ^ 125 :=
          hInv_row rem B' (by omega) (by rwa [hB'_det]) hB'_gs hB'_red_hi hB'_inv
        have hres_fit : ∀ c (hc : c < k),
            |B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, hjk⟩ ⟨c, hc⟩| < 2 ^ 63 := fun c hc => by
          have hb' := blll_entry_lt_2p63 B' hik hc hrow_i_B'
          have heq : B' ⟨i, hik⟩ ⟨c, hc⟩ = B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, hjk⟩ ⟨c, hc⟩ := by
            simp [B', rowUpdate]
          rwa [heq] at hb'
        have hB'_rows122 : ∀ r (hr : r < k), rowSqQ B' r hr ≤ (2 : ℚ) ^ 125 := fun r hr => by
          by_cases hri : r = i
          · subst hri; exact hrow_i_B'
          · exact (hB'_rows_ne r hr hri).trans (by norm_num)
        have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = s.getReg r := fun r hr h1 =>
          (hru1 r).trans (hcs_iz r hr h1)
        obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, h384_bar, h72_bar, htone_bar, hB_bar, hM_bar⟩ :=
          sr_row_upd_bar (B := B) (q := q) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tone
            h_tdm h_dm1 h_mim h_mjm h_bars hhdr h384 hL30 hji hik hk33 hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr
            hq_lt60 hres_fit (by rw [hB'_det]; exact hdet) hB'_bd hB'_rows122 hpcu1
            ((hcs_u1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
            ((hcs_u1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
            ((hcs_u1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
            ((hcs_u1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
            ((hcs_u1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
            ((hcs_u1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
            ((hcs_u1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
            ((hcs_u1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
            (by rw [show rdW u1 (sb + 384) = rdW iz (sb + 384) by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.1)
            (by rw [show rdW u1 (sb + 72) = rdW iz (sb + 72) by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.1)
            (by rw [show getS u1 _ L = getS iz _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.2.1)
            (by rw [show getS u1 _ (2 * L) = getS rd _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu1, hiz_rd, hmb5_rd]]; exact hq_val)
            (by rw [show readB u1 bBase k = readB iz bBase k by funext r c; simp [readB, rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.2.2)
        refine ⟨bar, ((GuardedRunsLe.of_exact ru1).thenDo rbar).mono (by omega) (by omega),
          hpc_bar, fun r hr h1 => (hreg_bar r hr h1).trans (hcs_u1 r hr h1),
          hmem_rd_s.trans ((MemExcept.of_mem_eq (hmu1.trans hiz_rd) _).trans hmem_bar),
          h384_bar, h72_bar, htone_bar, hB_bar, hM_bar⟩
    obtain ⟨ua, rua, hpcua, hcsua, hmemua, h384ua, h72ua, htoneua, hBua, hMua⟩ := hafter
    -- 1055..1058: j := j - 1; j sr_lp (1006)
    have h21_ua := (hcsua .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨d1, rd1, hpcd1, hmd1, hx6_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := ua) (idx := 1055) (addr := sb + 72) (by omega) hpcua dec_1055 (by rw [h21_ua, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    obtain ⟨d2, rd2, hpcd2, hmd2, hx6_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1056) (rd := .x6) (val := if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1)) (by omega) hpcd1 dec_1056 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx6_d1, h72ua]; by_cases hj0 : j = 0
          · subst hj0; rw [ite_eq_left rfl]; exact congrArg (fun v => (d1.setReg .x6 v).setPC (d1.pc + 4)) (by decide)
          · rw [ite_eq_right hj0]; exact congrArg (fun v => (d1.setReg .x6 v).setPC (d1.pc + 4)) (blll_add_4095_eq (by omega) (by omega))) (by decide)
    obtain ⟨d3, rd3, hpcd3, hwrd3, hfrd3, hrd3⟩ := step_sd_ex (regions := regions) (s := d2) (idx := 1057) (addr := sb + 72) (by omega) hpcd2 dec_1057 (by rw [(hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_ua), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72w.1 h72w.2.1 h72w.2.2
    obtain ⟨d4, rd4, hpcd4, hmd4, hrd4⟩ := step_j_ex (regions := regions) (s := d3) (idx := 1058) (target := 1006) (by omega) hpcd3 dec_1058 (pc_jal_bwd (off := 2096944) (by decide) (by decide) (by omega) (by decide))
    have hcs_d4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d4.getReg r = s.getReg r := fun r hr h1 => by
      have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrd4 r).trans ((hrd3 r).trans ((hrd2 r h6).trans ((hrd1 r h6).trans (hcsua r hr h1))))
    have hmem_d4_ua : MemExcept ua d4 (fun a => a = sb + 72) := fun a ha hn => by
      rw [show rdW d4 a = rdW d3 a by simp [rdW, MachineState.getMem, hmd4], hfrd3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmd2, hmd1]
    have hBd4 : readB d4 bBase k = B' := by
      funext r c
      have hrc_lt := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hrc_ge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      change (rdW d4 _).toInt = _
      rw [hmem_d4_ua _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
      exact congrFun (congrFun hBua r) c
    obtain ⟨sf, rf, hpcf, hregf, hmemf, htonef, hrows_eqf, hlatf, hdsqf, hdetf, hgsf, hphif, hredf, hm_eqf, hbD_eqf, hrowsf, hMf, hunimf⟩ :=
      ih d4 (by omega) hpcd4
        ((hcs_d4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_d4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_d4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_d4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_d4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_d4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_d4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs_d4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_d4_ua _ (by omega) (by omega)).trans h384ua)
        (by rw [show rdW d4 (sb + 72) = rdW d3 (sb + 72) by simp [rdW, MachineState.getMem, hmd4], hwrd3, hx6_d2])
        (by rw [show getS d4 (tb + 30 * (8 * L)) L = getS ua (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_d4_ua _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htoneua])
        (by rwa [hBd4]) (by rwa [hBd4, hB'_det]) (by rwa [hBd4, hB'_det])
        (by rwa [hBd4]) (by rw [hBd4]; exact hB'_bd) (by rwa [hBd4]) (by rwa [hBd4])
        (by rw [hBd4]; exact hB'_inv) (by rw [hBd4]; exact hB'_red_hi)
        (fun r c hr hc => by
          have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
          have hge := triAddr_ge mBase L r c
          have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
            have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
          rw [show getS d4 (triAddr mBase L r c) L = getS ua (triAddr mBase L r c) L from getS_congr fun l hl => hmem_d4_ua _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)), hBd4]
          exact hMua r c hr hc)
    have r_dn := GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4)
    have hstep_c : cBlllSrStep k L = 80 + (290 + 240 * L + 128 * L * (76 + 40 * L)) + (4 + 8 * L) + (2 + 13 * k) + cBlllBareiss k L := rfl
    refine ⟨sf, (((r_pre.thenDo rua).thenDo r_dn).thenDo rf).mono
        (by rw [Nat.add_mul, one_mul, hstep_c]; omega)
        (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul, hstep_c]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_d4 r hr h1),
      (hmemua.trans (hmem_d4_ua.mono fun a ha => by subst ha; simp only [SrRowMod, SrRowHdr, true_or, or_true])).trans hmemf,
      htonef,
      fun r hr c => (hrows_eqf r hr c).trans (by rw [hBd4]; exact hB'_rows_i_ne r hr c),
      hlatf, hdsqf, hdetf, hgsf, hphif.trans (by rw [hBd4]; exact lllPhi_rowUpdate B hji hik q),
      hredf,
      fun r hr l hl => (hm_eqf r hr l hl).trans (by rw [hBd4]; exact hB'_m_eq r hr l hl),
      fun m hm => (hbD_eqf m hm).trans (by rw [hBd4]; exact hB'_bD_eq m hm),
      hrowsf, hMf,
      fun a c hai hic hck =>
        (unimodularOnWindow_rowUpdate B hai hic hck hji q).trans
          (by have h := hunimf a c hai hic hck; rw [hBd4] at h; exact h)⟩

/-- Standalone verified `sr_row` (`1002..1060`): size-reduces row `i = sb[384]` against all
rows `0..i-1`, saving `ra` at `sb + 376`. Called by both `block_lll` (`1069`) and `aeps_exec` (`2786`). -/
theorem run_sr_row {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb i ret : Nat}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (h376 : BufOk regions (sb + 376) 1 true)
    (h384 : BufOk regions (sb + 384) 1 false)
    (hL30 : L = 30) (hik : i < k) (hk33 : k ≤ 33) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sr_row))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h384_v : rdW s (sb + 384) = BitVec.ofNat 64 i)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hlat : SameRowLat B0 (readB s bBase k))
    (hdsq : (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 59)
    (hbd : BlllBdBounds (readB s bBase k))
    (hred_p : ∀ r (hr : r < i), ∀ l, l < r →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hcert : SrRowCert (readB s bBase k) i hik)
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108)
    (hM : ∀ r c, r < k → c ≤ r →
      getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) :
    ∃ sf : State, GuardedRunsLe regions s sf (cSrRow k L) (cSrRow k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => SrRowMod bBase mBase k L sb tb a ∨ a = sb + 376) ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      (∀ r : Fin k, r.val ≠ i → ∀ c : Fin k, readB sf bBase k r c = readB s bBase k r c) ∧
      SameRowLat B0 (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
      lllPhi (gramMat (readB sf bBase k)) = lllPhi (gramMat (readB s bBase k)) ∧
      (∀ r (hr : r ≤ i), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ r (hr : r < i), ∀ l, l < r →
        minorB (gramMat (readB sf bBase k)) l r l = minorB (gramMat (readB s bBase k)) l r l) ∧
      (∀ m (hm : m ≤ k), bD (gramMat (readB sf bBase k)) m = bD (gramMat (readB s bBase k)) m) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
      (∀ r c, r < k → c ≤ r →
        getS sf (triAddr mBase L r c) L = minorB (gramMat (readB sf bBase k)) c r c) ∧
      (∀ a c, a ≤ i → i < c → c ≤ k →
        HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h376w := h376.word (show 0 < 1 by decide)
  have h376r := h376.toRead.word (show 0 < 1 by decide)
  have h384r := h384.word (show 0 < 1 by decide)
  have h72w := hhdr.word (show 9 < 32 by decide)
  -- 1002..1005: save ra at sb+376, set sb+72 := i - 1
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1002) (addr := sb + 376) (by omega) hpc dec_1002 (by rw [hx21, show (376 : BitVec 12) = BitVec.ofNat 12 376 from rfl, bv64_add_sext12_nat (off := 376) (by decide)]) h376w.1 h376w.2.1 h376w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1003) (addr := sb + 384) (by omega) hpc1 dec_1003 (by rw [(hr1 .x21).trans hx21, show (384 : BitVec 12) = BitVec.ofNat 12 384 from rfl, bv64_add_sext12_nat (off := 384) (by decide)]) h384r.1 h384r.2.1 h384r.2.2 (by decide)
  have h384_lt := h384.lt_pow64
  have h384_s2 : s2.getReg .x5 = BitVec.ofNat 64 i := hx5_2.trans (by rw [hfr1 (sb + 384) (by omega) (by omega)]; exact h384_v)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1004) (rd := .x5) (val := if i = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (i - 1)) (by omega) hpc2 dec_1004 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h384_s2]; by_cases hi0 : i = 0
        · subst hi0; rw [ite_eq_left rfl]; exact congrArg (fun v => (s2.setReg .x5 v).setPC (s2.pc + 4)) (by decide)
        · rw [ite_eq_right hi0]; exact congrArg (fun v => (s2.setReg .x5 v).setPC (s2.pc + 4)) (blll_add_4095_eq (by omega) (by omega))) (by decide)
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 1005) (addr := sb + 72) (by omega) hpc3 dec_1005 (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21)), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72w.1 h72w.2.1 h72w.2.2
  have hcs4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s4.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hr4 r).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r)))
  have hmem_s4 : MemExcept s s4 (fun a => a = sb + 72 ∨ a = sb + 376) := fun a ha hn => by
    rw [hfr4 a ha (by omega)]; simp [rdW, MachineState.getMem, hm3, hm2]; exact hfr1 a ha (by omega)
  have hB4 : readB s4 bBase k = readB s bBase k := by
    funext r c
    have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW s4 _).toInt = (rdW s _).toInt
    exact congrArg BitVec.toInt (hmem_s4 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)))
  have hM4 : ∀ r c, r < k → c ≤ r → getS s4 (triAddr mBase L r c) L = minorB (gramMat (readB s4 bBase k)) c r c := by
    intro r c hr hc
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hge := triAddr_ge mBase L r c
    have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
      have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
    rw [show getS s4 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l hl => hmem_s4 _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)), hB4]
    exact hM r c hr hc
  have hlp :
      ∃ lp : State, GuardedRunsLe regions s4 lp (2 + i * cBlllSrStep k L) (2 + i * cBlllSrStep k L) ∧
        lp.pc = BitVec.ofNat 64 (4096 + 4 * 1059) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → lp.getReg r = s4.getReg r) ∧
        MemExcept s4 lp (SrRowMod bBase mBase k L sb tb) ∧
        getS lp (tb + 30 * (8 * L)) L = 1 ∧
        (∀ r : Fin k, r.val ≠ i → ∀ c : Fin k, readB lp bBase k r c = readB s4 bBase k r c) ∧
        SameRowLat B0 (readB lp bBase k) ∧
        (Matrix.of (readB lp bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (Matrix.of (readB lp bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB lp bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
        lllPhi (gramMat (readB lp bBase k)) = lllPhi (gramMat (readB s4 bBase k)) ∧
        (∀ r (hr : r ≤ i), ∀ l, l < r →
          2 * |minorB (gramMat (readB lp bBase k)) l r l| ≤ bD (gramMat (readB lp bBase k)) (l + 1)) ∧
        (∀ r (hr : r < i), ∀ l, l < r →
          minorB (gramMat (readB lp bBase k)) l r l = minorB (gramMat (readB s4 bBase k)) l r l) ∧
        (∀ m (hm : m ≤ k), bD (gramMat (readB lp bBase k)) m = bD (gramMat (readB s4 bBase k)) m) ∧
        (∀ r (hr : r < k), rowSqQ (readB lp bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
        (∀ r c, r < k → c ≤ r →
          getS lp (triAddr mBase L r c) L = minorB (gramMat (readB lp bBase k)) c r c) ∧
        (∀ a c, a ≤ i → i < c → c ≤ k →
          HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s4 bBase k))ᵀ (Matrix.of (readB lp bBase k))ᵀ a c) := by
    rcases hcert with hwin | hdir | hwinT | hdirM
    · obtain ⟨W_min, M_gs, M_row, C_lo, W, D, hC_lo, hW_min_pos, hM_gs_nn, hW_ge, hW_le1,
        hgs_m, hD_init, hrow_i0, hD_step, hlow_fn, hratio_fn⟩ := hwin
      let InvW : Nat → (Fin k → Fin k → Int) → Prop := fun rem B =>
        (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
        (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo j * (gsSqQ B j (by omega) * W j)) ∧
        (∀ j (hji : j < i), ∀ l (hl : l < j),
          gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) ∧
        (∀ l, l < rem → (hlk : l < k) →
          gsMuQ B i l hik hlk ^ 2 * (gsSqQ B l hlk * W l) ≤
            ((50 : ℚ) / 37) ^ (i - 1 - l) * D rem)
      have hInv_row : ∀ (rem : Nat) (B : Fin k → Fin k → Int),
          rem ≤ i → (Matrix.of B).det ≠ 0 →
          (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
          (∀ l, rem ≤ l → l < i → 2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) →
          InvW rem B → rowSqQ B i hik ≤ (2 : ℚ) ^ 125 := by
        intro rem B hrem_le hdetB hgsB hred_hi hinv
        by_cases hrem0 : rem = 0
        · subst hrem0
          have hr := rowSqQ_le_of_size_red B hdetB (by norm_num : (0 : ℚ) ≤ 2 ^ 59) hgsB hik
            (fun l hl => hred_hi l (by omega) hl)
          have hi32 : (i : ℚ) ≤ 32 := by exact_mod_cast (by omega : i ≤ 32)
          have hfac : (1 + (i : ℚ) / 4) ≤ 9 := by linarith
          calc rowSqQ B i hik ≤ (1 + (i : ℚ) / 4) * (2 : ℚ) ^ 59 := hr
            _ ≤ 9 * (2 : ℚ) ^ 59 := mul_le_mul_of_nonneg_right hfac (pow_nonneg (by norm_num) 59)
            _ ≤ (2 : ℚ) ^ 125 := by norm_num
        · have hDs_r := hD_step (rem - 1) (by omega)
          have hrem_eq : rem - 1 + 1 = rem := by omega
          rw [hrem_eq] at hDs_r
          have hDj_le : D rem ≤ D (rem - 1) := by linarith [hDs_r.1, hDs_r.2.1, hM_gs_nn]
          have hrow_cap_r : ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) * D rem + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125 := by
            have hgeom_nn : 0 ≤ (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) :=
              div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)
            have hfac_nn : 0 ≤ ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) :=
              mul_nonneg hgeom_nn (by positivity)
            have hmul := mul_le_mul_of_nonneg_left hDj_le hfac_nn
            linarith [hDs_r.2.2.2]
          exact blll_sr_window_row_le B hdetB hk33 hik (by omega : rem - 1 < i)
            hDs_r.1 hW_min_pos hW_ge hgsB
            (fun l hl => hinv.2.2.2 l (by omega) (by omega))
            (fun l hl1 hl2 => hred_hi l (by omega) hl2)
            hrow_cap_r
      have hInv_step : ∀ (j : Nat) (B : Fin k → Fin k → Int) (q : Int),
          (hji : j < i) → (Matrix.of B).det ≠ 0 →
          (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
          (∀ r (hr : r < i), ∀ l, l < r → 2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
          InvW (j + 1) B →
          2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1) →
          |q| < 2 ^ 62 ∧ InvW j (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ∧
            2 * |minorB (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) j i j| ≤
              bD (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) (j + 1) := by
        intro j B q hji hdetB _ hred_pB hinv hq_close
        have hDs := hD_step j hji
        have hstep_m := lll_sr_mu_step_window B hdetB hji hik (hC_lo j hji) hM_gs_nn hDs.1
          (fun l hl => lt_of_lt_of_le hW_min_pos (hW_ge l hl)) hW_le1
          hinv.1 hred_pB (hinv.2.1 j hji) (hinv.2.2.1 j hji) (fun l hl => hinv.2.2.2 l (by omega) (by omega)) q hq_close
        have hq_lt60 : |q| < 2 ^ 62 := by
          have hq2_le : (q : ℚ) ^ 2 < ((2 : ℚ) ^ 62) ^ 2 := by linarith [hstep_m.1, hDs.2.2.1]
          have habsQ : |(q : ℚ)| < (2 : ℚ) ^ 62 := by
            by_contra hge; push Not at hge
            have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ (2 : ℚ) ^ 62) hge 2
            rw [sq_abs] at hsq; linarith
          exact_mod_cast habsQ
        refine ⟨hq_lt60, ⟨?_, ?_, ?_, ?_⟩, hstep_m.2.2⟩
        · intro t ht; rw [gsSqQ_rowUpdate_eq B hdetB hji hik ht q]; exact hinv.1 t ht
        · intro t hti; rw [gsSqQ_rowUpdate_eq B hdetB hji hik (by omega) q]; exact hinv.2.1 t hti
        · intro t hti l hl
          rw [gsSqQ_rowUpdate_eq B hdetB hji hik (by omega) q,
              gsSqQ_rowUpdate_eq B hdetB hji hik (by omega) q]
          exact hinv.2.2.1 t hti l hl
        · intro l hl _
          have hm := hstep_m.2.1 l hl
          have hpow_nn : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) := pow_nonneg (by norm_num) _
          have hmul := mul_le_mul_of_nonneg_left hDs.2.1 hpow_nn
          exact hm.trans hmul
      have hmu_init4 : ∀ l (hl : l < i),
          gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * (gsSqQ (readB s4 bBase k) l (by omega) * W l) ≤
            ((50 : ℚ) / 37) ^ (i - 1 - l) * D i := by
        intro l hl
        have hdet4 : (Matrix.of (readB s4 bBase k)).det ≠ 0 := by rw [hB4]; exact hdet
        have hr := rowSqQ_eq_bStar_sum (readB s4 bBase k) hdet4 hik
        have hsingle : gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) l (by omega) ≤
            rowSqQ (readB s4 bBase k) i hik := by
          let f : Fin i → ℚ := fun t => gsMuQ (readB s4 bBase k) i t.val hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) t.val (by omega)
          have h1 : f ⟨l, hl⟩ ≤ ∑ t : Fin i, f t :=
            Finset.single_le_sum (fun (t : Fin i) _ => mul_nonneg (sq_nonneg _) (bStar_props (readB s4 bBase k) hdet4 t.val (by omega)).2.1.le)
              (Finset.mem_univ _)
          have hgs_nn : 0 ≤ gsSqQ (readB s4 bBase k) i hik := (bStar_props (readB s4 bBase k) hdet4 i hik).2.1.le
          rw [hr]
          have h1' : gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) l (by omega) ≤ ∑ t : Fin i, f t := h1
          linarith
        have hw_le : gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * (gsSqQ (readB s4 bBase k) l (by omega) * W l) ≤
            gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) l (by omega) := by
          have h1 : gsSqQ (readB s4 bBase k) l (by omega) * W l ≤ gsSqQ (readB s4 bBase k) l (by omega) * 1 :=
            mul_le_mul_of_nonneg_left (hW_le1 l hl) (bStar_props (readB s4 bBase k) hdet4 l (by omega)).2.1.le
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (gsMuQ (readB s4 bBase k) i l hik (by omega)))
          linarith
        have hrow : rowSqQ (readB s4 bBase k) i hik ≤ D i := by
          rw [hB4]; exact hrow_i0.trans hD_init
        have hpow_ge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) := one_le_pow₀ (by norm_num)
        have hDi_nn : 0 ≤ D i := by
          have h0 : 0 ≤ rowSqQ (readB s4 bBase k) i hik := by
            rw [hr]
            exact add_nonneg
              (bStar_props (readB s4 bBase k) hdet4 i hik).2.1.le
              (Finset.sum_nonneg fun (t : Fin i) _ =>
                mul_nonneg (sq_nonneg _) (bStar_props (readB s4 bBase k) hdet4 t.val (by omega)).2.1.le)
          exact h0.trans hrow
        have hmul : 1 * D i ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) * D i := mul_le_mul_of_nonneg_right hpow_ge1 hDi_nn
        linarith
      exact sr_row_loop (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
        h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num hhdr h384 hL30 hik hk33
        hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr (Inv := InvW) hInv_row hInv_step i s4 le_rfl hpc4
        ((hcs4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_s4 _ (by omega) (by omega)).trans h384_v)
        (hwr4.trans hx5_3)
        (by rw [show getS s4 _ L = getS s _ L from getS_congr fun l hl => hmem_s4 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
        (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4])
        (fun r hr _ => by rw [hB4]; exact hrows0 r hr)
        ⟨fun t ht => by rw [hB4]; exact hgs_m t ht,
         fun j hji => by rw [hB4]; exact hlow_fn j hji,
         fun j hji l hl => by rw [hB4]; exact hratio_fn j hji l hl,
         fun l hl _ => hmu_init4 l hl⟩
        (fun l hl1 hl2 => by omega) hM4
    · obtain ⟨M_mu, hM_mu, hmu_init, hq_cap, hrow_cap⟩ := hdir
      let InvD : Nat → (Fin k → Fin k → Int) → Prop := fun rem B =>
        ∀ l, l < rem → (hlk : l < k) →
          |gsMuQ B i l hik hlk| ≤ ((3 : ℚ) / 2) ^ (i - rem) * (M_mu + 1 / 2) - 1 / 2
      exact sr_row_loop (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
        h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num hhdr h384 hL30 hik hk33
        hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr (Inv := InvD)
        (fun rem B hrem_le hdetB hgsB hred_hi hinv =>
          (blll_sr_direct_row_le B hdetB hik hrem_le hM_mu hgsB (fun l hl => hinv l hl (by omega)) hred_hi hrow_cap).trans (by norm_num))
        (fun j B q hji hdetB _ hred_pB hinv hq_close =>
          let hst := blll_sr_direct_step B hdetB hji hik hred_pB hM_mu (fun l hl => hinv l hl (by omega)) hq_cap q hq_close
          ⟨hst.1.trans (pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by decide : 60 < 62)),
           fun l hl _ => hst.2.1 l hl, hst.2.2⟩)
        i s4 le_rfl hpc4
        ((hcs4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_s4 _ (by omega) (by omega)).trans h384_v)
        (hwr4.trans hx5_3)
        (by rw [show getS s4 _ L = getS s _ L from getS_congr fun l hl => hmem_s4 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
        (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4])
        (fun r hr _ => by rw [hB4]; exact hrows0 r hr)
        (fun l hl _ => by
          rw [hB4, Nat.sub_self, pow_zero, one_mul]
          linarith [hmu_init l hl])
        (fun l hl1 hl2 => by omega) hM4
    · obtain ⟨W_min, M_gs, M_row, C_lo, W, D, hC_lo, hW_min_pos, hM_gs_nn, hW_ge, hW_le1,
        hgs_m, hD_init, hrow_i0, hD_step, hlow_fn, hratio_fn⟩ := hwinT
      let InvW : Nat → (Fin k → Fin k → Int) → Prop := fun rem B =>
        (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
        (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo j * (gsSqQ B j (by omega) * W j)) ∧
        (∀ j (hji : j < i), ∀ l (hl : l < j),
          gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) ∧
        (∀ l, l < rem → (hlk : l < k) →
          gsMuQ B i l hik hlk ^ 2 * (gsSqQ B l hlk * W l) ≤
            ((50 : ℚ) / 37) ^ (i - 1 - l) * D rem)
      have hInv_row : ∀ (rem : Nat) (B : Fin k → Fin k → Int),
          rem ≤ i → (Matrix.of B).det ≠ 0 →
          (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
          (∀ l, rem ≤ l → l < i → 2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) →
          InvW rem B → rowSqQ B i hik ≤ (2 : ℚ) ^ 125 := by
        intro rem B hrem_le hdetB hgsB hred_hi hinv
        by_cases hrem0 : rem = 0
        · subst hrem0
          have hr := rowSqQ_le_of_size_red B hdetB (by norm_num : (0 : ℚ) ≤ 2 ^ 59) hgsB hik
            (fun l hl => hred_hi l (by omega) hl)
          have hi32 : (i : ℚ) ≤ 32 := by exact_mod_cast (by omega : i ≤ 32)
          have hfac : (1 + (i : ℚ) / 4) ≤ 9 := by linarith
          calc rowSqQ B i hik ≤ (1 + (i : ℚ) / 4) * (2 : ℚ) ^ 59 := hr
            _ ≤ 9 * (2 : ℚ) ^ 59 := mul_le_mul_of_nonneg_right hfac (pow_nonneg (by norm_num) 59)
            _ ≤ (2 : ℚ) ^ 125 := by norm_num
        · have hDs_r := hD_step (rem - 1) (by omega)
          have hrem_eq : rem - 1 + 1 = rem := by omega
          exact blll_sr_window_tight_row_le B hdetB hk33 hik (by omega : rem - 1 < i)
            (hrem_eq ▸ hDs_r.1) hW_min_pos hW_ge hgsB
            (fun l hl => hinv.2.2.2 l (by omega) (by omega))
            (fun l hl1 hl2 => hred_hi l (by omega) hl2)
            (by simpa only [hrem_eq] using hDs_r.2.2.2)
      have hInv_step : ∀ (j : Nat) (B : Fin k → Fin k → Int) (q : Int),
          (hji : j < i) → (Matrix.of B).det ≠ 0 →
          (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
          (∀ r (hr : r < i), ∀ l, l < r → 2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
          InvW (j + 1) B →
          2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1) →
          |q| < 2 ^ 62 ∧ InvW j (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ∧
            2 * |minorB (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) j i j| ≤
              bD (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) (j + 1) := by
        intro j B q hji hdetB _ hred_pB hinv hq_close
        have hDs := hD_step j hji
        have hstep_m := lll_sr_mu_step_window B hdetB hji hik (hC_lo j hji) hM_gs_nn hDs.1
          (fun l hl => lt_of_lt_of_le hW_min_pos (hW_ge l hl)) hW_le1
          hinv.1 hred_pB (hinv.2.1 j hji) (hinv.2.2.1 j hji) (fun l hl => hinv.2.2.2 l (by omega) (by omega)) q hq_close
        have hq_lt60 : |q| < 2 ^ 62 := by
          have hq2_le : (q : ℚ) ^ 2 < ((2 : ℚ) ^ 62) ^ 2 := by linarith [hstep_m.1, hDs.2.2.1]
          have habsQ : |(q : ℚ)| < (2 : ℚ) ^ 62 := by
            by_contra hge; push Not at hge
            have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ (2 : ℚ) ^ 62) hge 2
            rw [sq_abs] at hsq; linarith
          exact_mod_cast habsQ
        refine ⟨hq_lt60, ⟨?_, ?_, ?_, ?_⟩, hstep_m.2.2⟩
        · intro t ht; rw [gsSqQ_rowUpdate_eq B hdetB hji hik ht q]; exact hinv.1 t ht
        · intro t hti; rw [gsSqQ_rowUpdate_eq B hdetB hji hik (by omega) q]; exact hinv.2.1 t hti
        · intro t hti l hl
          rw [gsSqQ_rowUpdate_eq B hdetB hji hik (by omega) q,
              gsSqQ_rowUpdate_eq B hdetB hji hik (by omega) q]
          exact hinv.2.2.1 t hti l hl
        · intro l hl _
          have hm := hstep_m.2.1 l hl
          have hpow_nn : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) := pow_nonneg (by norm_num) _
          exact hm.trans (mul_le_mul_of_nonneg_left hDs.2.1 hpow_nn)
      have hmu_init4 : ∀ l (hl : l < i),
          gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * (gsSqQ (readB s4 bBase k) l (by omega) * W l) ≤
            ((50 : ℚ) / 37) ^ (i - 1 - l) * D i := by
        intro l hl
        have hdet4 : (Matrix.of (readB s4 bBase k)).det ≠ 0 := by rw [hB4]; exact hdet
        have hr := rowSqQ_eq_bStar_sum (readB s4 bBase k) hdet4 hik
        have hsingle : gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) l (by omega) ≤
            rowSqQ (readB s4 bBase k) i hik := by
          let f : Fin i → ℚ := fun t => gsMuQ (readB s4 bBase k) i t.val hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) t.val (by omega)
          have h1 : f ⟨l, hl⟩ ≤ ∑ t : Fin i, f t :=
            Finset.single_le_sum (fun (t : Fin i) _ => mul_nonneg (sq_nonneg _) (bStar_props (readB s4 bBase k) hdet4 t.val (by omega)).2.1.le)
              (Finset.mem_univ _)
          have hgs_nn : 0 ≤ gsSqQ (readB s4 bBase k) i hik := (bStar_props (readB s4 bBase k) hdet4 i hik).2.1.le
          rw [hr]; linarith
        have hw_le : gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * (gsSqQ (readB s4 bBase k) l (by omega) * W l) ≤
            gsMuQ (readB s4 bBase k) i l hik (by omega) ^ 2 * gsSqQ (readB s4 bBase k) l (by omega) := by
          have h1 : gsSqQ (readB s4 bBase k) l (by omega) * W l ≤ gsSqQ (readB s4 bBase k) l (by omega) * 1 :=
            mul_le_mul_of_nonneg_left (hW_le1 l hl) (bStar_props (readB s4 bBase k) hdet4 l (by omega)).2.1.le
          linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (gsMuQ (readB s4 bBase k) i l hik (by omega)))]
        have hrow : rowSqQ (readB s4 bBase k) i hik ≤ D i := by rw [hB4]; exact hrow_i0.trans hD_init
        have hpow_ge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) := one_le_pow₀ (by norm_num)
        have hDi_nn : 0 ≤ D i := by
          have h0 : 0 ≤ rowSqQ (readB s4 bBase k) i hik := by
            rw [hr]
            exact add_nonneg (bStar_props (readB s4 bBase k) hdet4 i hik).2.1.le
              (Finset.sum_nonneg fun (t : Fin i) _ =>
                mul_nonneg (sq_nonneg _) (bStar_props (readB s4 bBase k) hdet4 t.val (by omega)).2.1.le)
          exact h0.trans hrow
        linarith [mul_le_mul_of_nonneg_right hpow_ge1 hDi_nn]
      exact sr_row_loop (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
        h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num hhdr h384 hL30 hik hk33
        hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr (Inv := InvW) hInv_row hInv_step i s4 le_rfl hpc4
        ((hcs4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_s4 _ (by omega) (by omega)).trans h384_v)
        (hwr4.trans hx5_3)
        (by rw [show getS s4 _ L = getS s _ L from getS_congr fun l hl => hmem_s4 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
        (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4])
        (fun r hr _ => by rw [hB4]; exact hrows0 r hr)
        ⟨fun t ht => by rw [hB4]; exact hgs_m t ht,
         fun j hji => by rw [hB4]; exact hlow_fn j hji,
         fun j hji l hl => by rw [hB4]; exact hratio_fn j hji l hl,
         fun l hl _ => hmu_init4 l hl⟩
        (fun l hl1 hl2 => by omega) hM4
    · obtain ⟨M_gs, M_mu, hM_gs, hM_mu, hgs_m, hmu_init, hq_cap, hrow_cap⟩ := hdirM
      let InvDM : Nat → (Fin k → Fin k → Int) → Prop := fun rem B =>
        (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
        (∀ l, l < rem → (hlk : l < k) →
          |gsMuQ B i l hik hlk| ≤ ((3 : ℚ) / 2) ^ (i - rem) * (M_mu + 1 / 2) - 1 / 2)
      exact sr_row_loop (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
        h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num hhdr h384 hL30 hik hk33
        hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr (Inv := InvDM)
        (fun rem B hrem_le hdetB _ hred_hi hinv =>
          (blll_sr_direct_row_le_M B hdetB hik hrem_le hM_gs hM_mu hinv.1 (fun l hl => hinv.2 l hl (by omega)) hred_hi hrow_cap).trans (by norm_num))
        (fun j B q hji hdetB _ hred_pB hinv hq_close =>
          let hst := blll_sr_direct_step B hdetB hji hik hred_pB hM_mu (fun l hl => hinv.2 l hl (by omega)) hq_cap q hq_close
          ⟨hst.1.trans (pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by decide : 60 < 62)),
           ⟨fun t ht => by rw [gsSqQ_rowUpdate_eq B hdetB hji hik ht q]; exact hinv.1 t ht,
            fun l hl _ => hst.2.1 l hl⟩, hst.2.2⟩)
        i s4 le_rfl hpc4
        ((hcs4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_s4 _ (by omega) (by omega)).trans h384_v)
        (hwr4.trans hx5_3)
        (by rw [show getS s4 _ L = getS s _ L from getS_congr fun l hl => hmem_s4 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
        (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4]) (by rwa [hB4])
        (fun r hr _ => by rw [hB4]; exact hrows0 r hr)
        ⟨fun t ht => by rw [hB4]; exact hgs_m t ht,
         fun l hl _ => by
           rw [hB4, Nat.sub_self, pow_zero, one_mul]
           linarith [hmu_init l hl]⟩
        (fun l hl1 hl2 => by omega) hM4
  obtain ⟨lp, rlp, hpclp, hcslp, hmemlp, htonelp, hrows_eqlp, hlatlp, hdsqlp, hdetlp, hgslp, hphilp, hredlp, hm_eqlp, hbD_eqlp, hrowslp, hMlp, hunimlp⟩ := hlp
  -- 1059..1060: restore ra from sb+376 and return
  have h376_lp : rdW lp (sb + 376) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmemlp (sb + 376) (by omega) (by
      intro h
      simp only [SrRowMod, SrRowHdr, SdivHdr, BareissHdr, InRange, hL30] at h hb_hdr hm_hdr htb_hdr
      rcases h with h | h | h | h | h | h | h
      · rcases hb_hdr with h1 | h1 <;> omega
      · rcases hm_hdr with h2 | h2 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases h with h | h | h | h | h | h <;> first | omega | (rcases h with h | h | h | h <;> omega))]
    rw [hfr4 (sb + 376) (by omega) (by omega), show rdW s3 (sb + 376) = rdW s1 (sb + 376) by simp [rdW, MachineState.getMem, hm3, hm2], hwr1, hra]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := lp) (idx := 1059) (addr := sb + 376) (by omega) hpclp dec_1059 (by rw [(hcslp .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (376 : BitVec 12) = BitVec.ofNat 12 376 from rfl, bv64_add_sext12_nat (off := 376) (by decide)]) h376r.1 h376r.2.1 h376r.2.2 (by decide)
  have hra_e1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans h376_lp
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 1060) (target := ret) (by omega) hpce1 dec_1060 hra_e1 hret
  have hBe2 : readB e2 bBase k = readB lp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hme2, hme1]
  have hmem_s4_mod : MemExcept s s4 (fun a => SrRowMod bBase mBase k L sb tb a ∨ a = sb + 376) :=
    hmem_s4.mono fun a ha => by rcases ha with rfl | rfl <;> simp only [SrRowMod, SrRowHdr, true_or, or_true]
  refine ⟨e2, (((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).thenDo rlp).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono
      (by have : i * cBlllSrStep k L ≤ k * cBlllSrStep k L := Nat.mul_le_mul_right _ hik.le; simp only [cSrRow]; omega)
      (by have : i * cBlllSrStep k L ≤ k * cBlllSrStep k L := Nat.mul_le_mul_right _ hik.le; simp only [instructionCycles, cSrRow]; omega),
    hpce2, fun r hr => if h1 : r = .x1 then h1 ▸ (hre2 .x1).trans (hra_e1.trans hra.symm)
      else (hre2 r).trans ((hre1 r h1).trans ((hcslp r hr h1).trans (hcs4 r hr h1))),
    (hmem_s4_mod.trans (hmemlp.mono fun _ h => Or.inl h)).trans (MemExcept.of_mem_eq (hme2.trans hme1) _),
    by rw [show getS e2 _ L = getS lp _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme2, hme1], htonelp],
    fun r hr c => by rw [hBe2, hrows_eqlp r hr c, hB4],
    by rw [hBe2]; exact hlatlp, by rw [hBe2]; exact hdsqlp, by rw [hBe2]; exact hdetlp,
    by rw [hBe2]; exact hgslp, by rw [hBe2, hphilp, hB4],
    by rw [hBe2]; exact hredlp,
    fun r hr l hl => by rw [hBe2, hm_eqlp r hr l hl, hB4],
    fun m hm => by rw [hBe2, hbD_eqlp m hm, hB4],
    by rw [hBe2]; exact hrowslp,
    fun r c hr hc => by
      rw [show getS e2 (triAddr mBase L r c) L = getS lp (triAddr mBase L r c) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme2, hme1], hBe2]
      exact hMlp r c hr hc,
    fun a c hai hic hck => by rw [hBe2, ← hB4]; exact hunimlp a c hai hic hck⟩

/-- Bounds for all intermediate `2 * L`-limb signed values in `blll_lov_step` (`L = 30`, `k ≤ 33`). -/
private theorem blll_lov_bounds {k i : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk33 : k ≤ 33) (hi1 : 1 ≤ i) (hik : i < k)
    (hbd : BlllBdBounds B)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) :
    let G := gramMat B
    let lhs := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
    let rhs1 := (99 : Int) * (bD G i * bD G i)
    let rhs2 := (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1))
    |bD G (i + 1) * bD G (i - 1)| < 2 ^ 3700 ∧
    |lhs| < 2 ^ 3839 ∧
    |bD G i * bD G i| < 2 ^ 3700 ∧
    |rhs1| < 2 ^ 3839 ∧
    |minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)| < 2 ^ 3700 ∧
    |rhs2| < 2 ^ 3839 ∧
    |rhs1 - rhs2| < 2 ^ 3839 := by
  intro G lhs rhs1 rhs2
  have hbd_le : ∀ t, t ≤ k → (bD G t : ℚ) ≤ (2 : ℚ) ^ 1848 := fun t ht =>
    hbd.le_33 ht (by omega)
  have hbd_im1_le : (bD G (i - 1) : ℚ) ≤ (2 : ℚ) ^ 1736 :=
    hbd.1 (i - 1) (by omega) (by omega)
  have hbd_nn : ∀ t, t ≤ k → 0 ≤ bD G t := fun t ht => (bD_gram_pos B hdet ht).le
  have hb_i1 : bD G (i + 1) ≤ 2 ^ 1848 := Int.cast_le.mp (show ((bD G (i + 1) : Int) : ℚ) ≤ ((2 ^ 1848 : Int) : ℚ) by rw [Int.cast_pow, Int.cast_ofNat]; exact hbd_le (i + 1) (by omega))
  have hb_im1 : bD G (i - 1) ≤ 2 ^ 1848 := Int.cast_le.mp (show ((bD G (i - 1) : Int) : ℚ) ≤ ((2 ^ 1848 : Int) : ℚ) by rw [Int.cast_pow, Int.cast_ofNat]; exact hbd_le (i - 1) (by omega))
  have hb_i : bD G i ≤ 2 ^ 1848 := Int.cast_le.mp (show ((bD G i : Int) : ℚ) ≤ ((2 ^ 1848 : Int) : ℚ) by rw [Int.cast_pow, Int.cast_ofNat]; exact hbd_le i (by omega))
  have hpow3630_3700 : (2 : Int) ^ 1848 * 2 ^ 1848 < 2 ^ 3700 := by
    rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h1 : |bD G (i + 1) * bD G (i - 1)| < 2 ^ 3700 := by
    rw [abs_of_nonneg (mul_nonneg (hbd_nn _ (by omega)) (hbd_nn _ (by omega)))]
    exact lt_of_le_of_lt (mul_le_mul hb_i1 hb_im1 (hbd_nn _ (by omega)) (pow_nonneg (by norm_num) _)) hpow3630_3700
  have h2 : |bD G i * bD G i| < 2 ^ 3700 := by
    rw [abs_of_nonneg (mul_nonneg (hbd_nn _ (by omega)) (hbd_nn _ (by omega)))]
    exact lt_of_le_of_lt (mul_le_mul hb_i hb_i (hbd_nn _ (by omega)) (pow_nonneg (by norm_num) _)) hpow3630_3700
  have hm_sq : (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 1736) ^ 2 * (2 : ℚ) ^ 108 * (2 : ℚ) ^ 108 := by
    have hms := minorB_sq_le B hdet (by omega : i - 1 ≤ k) hik (by omega : i - 1 < k)
    have hbd2 := pow_le_pow_left₀ (by exact_mod_cast hbd_nn (i - 1) (by omega)) hbd_im1_le 2
    exact hms.trans (mul_le_mul (mul_le_mul hbd2 (hrows i hik) (rowSqQ_nonneg B hik) (by positivity)) (hrows (i - 1) (by omega)) (rowSqQ_nonneg B (by omega)) (by positivity))
  have hm_le : minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) < 2 ^ 3700 := by
    have hQ : ((minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) : Int) : ℚ) < (2 : ℚ) ^ 3700 := by
      have : ((minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) : Int) : ℚ) = (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 := by
        push_cast; ring
      have hcap : ((2 : ℚ) ^ 1736) ^ 2 * (2 : ℚ) ^ 108 * (2 : ℚ) ^ 108 < (2 : ℚ) ^ 3700 := by
        have hrew : ((2 : ℚ) ^ 1736) ^ 2 * (2 : ℚ) ^ 108 * (2 : ℚ) ^ 108 = (2 : ℚ) ^ 3688 := by
          rw [← pow_mul, ← pow_add, ← pow_add]
        rw [hrew]; exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by norm_num)
      rw [this]; exact hm_sq.trans_lt hcap
    exact_mod_cast hQ
  have h3 : |minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)| < 2 ^ 3700 := by
    rw [abs_of_nonneg (mul_self_nonneg _)]; exact hm_le
  have h100_le : ∀ x : Int, |x| < 2 ^ 3700 → |(100 : Int) * x| < 2 ^ 3707 := fun x hx => by
    rw [abs_mul, show |(100 : Int)| = 100 by decide]
    have hmul : (100 : Int) * |x| < 128 * 2 ^ 3700 := by
      have h1 : (100 : Int) * |x| ≤ 100 * 2 ^ 3700 := mul_le_mul_of_nonneg_left hx.le (by norm_num)
      have h2 : (100 : Int) * 2 ^ 3700 < 128 * 2 ^ 3700 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 3700)
      exact h1.trans_lt h2
    have : (128 : Int) * 2 ^ 3700 = 2 ^ 3707 := by
      rw [show (128 : Int) = 2 ^ 7 by norm_num, ← pow_add]
    exact hmul.trans_eq this
  have hcap_lt : (2 : Int) ^ 3707 < 2 ^ 3839 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  refine ⟨h1, ?_, h2, ?_, h3, ?_, ?_⟩
  · dsimp only [lhs]; exact (h100_le _ h1).trans hcap_lt
  · dsimp only [rhs1]
    have hr99 : |(99 : Int) * (bD G i * bD G i)| ≤ |(100 : Int) * (bD G i * bD G i)| := by
      rw [abs_mul (99 : Int), abs_mul (100 : Int), show |(99 : Int)| = 99 by decide, show |(100 : Int)| = 100 by decide]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    exact (hr99.trans_lt (h100_le _ h2)).trans hcap_lt
  · dsimp only [rhs2]; exact (h100_le _ h3).trans hcap_lt
  · have htr := abs_sub rhs1 rhs2
    have hr1 : |rhs1| < 2 ^ 3707 := by
      dsimp only [rhs1]
      have hr99 : |(99 : Int) * (bD G i * bD G i)| ≤ |(100 : Int) * (bD G i * bD G i)| := by
        rw [abs_mul (99 : Int), abs_mul (100 : Int), show |(99 : Int)| = 99 by decide, show |(100 : Int)| = 100 by decide]
        exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      exact hr99.trans_lt (h100_le _ h2)
    have hr2 : |rhs2| < 2 ^ 3707 := by dsimp only [rhs2]; exact h100_le _ h3
    have h3708 : (2 : Int) ^ 3707 + 2 ^ 3707 = 2 ^ 3708 := by rw [← two_mul, ← pow_succ']
    have h3708_lt : (2 : Int) ^ 3708 < 2 ^ 3839 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    exact (htr.trans_lt (add_lt_add hr1 hr2)).trans (by rw [h3708]; exact h3708_lt)

/-- Part 1 of `blll_lov_step` (`1073..1139`): computes `T_LOV1(36..37) = 100 * d_{i+1} * d_{i-1}`
and `T_LOV2(38..39) = 99 * d_i^2`, exiting at `pc = 1140`. -/
private theorem blll_lov_part1 {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL30 : L = 30) (hi1 : 1 ≤ i) (hik : i < k) (hk33 : k ≤ 33)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1073))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 99)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (h64 : rdW s (sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hbd : BlllBdBounds (readB s bBase k))
    (hrows : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108)
    (hM : ∀ r c, r < k → c ≤ r →
      getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) :
    let B := readB s bBase k
    let G := gramMat B
    ∃ t4 : State,
      GuardedRunsLe regions s t4 (cBlllLov1 L) (cBlllLov1 L) ∧
      t4.pc = BitVec.ofNat 64 (4096 + 4 * 1140) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = s.getReg r) ∧
      MemExcept s t4 (BlockLLLMod bBase mBase k L sb tb) ∧
      rdW t4 (sb + 64) = BitVec.ofNat 64 i ∧
      getS t4 (tb + 30 * (8 * L)) L = 1 ∧
      readB t4 bBase k = B ∧
      (∀ r c, r < k → c ≤ r → getS t4 (triAddr mBase L r c) L = minorB G c r c) ∧
      getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) ∧
      getS t4 (tb + 38 * (8 * L)) (2 * L) = (99 : Int) * (bD G i * bD G i) := by
  let B := readB s bBase k
  let G := gramMat B
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have htb_lt : tb + 40 * (8 * L) ≤ 2 ^ 64 := by have := h_lllr.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hk20 : k < 2 ^ 20 := by omega
  have hbnds := blll_lov_bounds B hdet hk33 hi1 hik hbd hrows
  -- 1073..1096: T_DM(31) := (i == 1 ? 1 : M[i-2][i-2]) = bD G (i-1)
  have h_dm : ∃ sd : State, GuardedRunsLe regions s sd (24 + 8 * L) (24 + 8 * L) ∧
      sd.pc = BitVec.ofNat 64 (4096 + 4 * 1097) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r) ∧
      MemOnlyIn s sd (tb + 31 * (8 * L)) (tb + 32 * (8 * L)) ∧
      getS sd (tb + 31 * (8 * L)) L = bD G (i - 1) := by
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1073) (rd := .x6) (val := 1#64) (by omega) hpc dec_1073 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)
    by_cases hi_eq1 : i = 1
    · subst i
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1074) (target := 1075) (by omega) hpc2 dec_1074 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans hx5, hx6_2]; simp [hpc2, pc_add4])
      obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1075) (rd := .x10) (val := 31#64) (by omega) hpca1 dec_1075 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1076) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca2 dec_1076 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a2, (hra2 .x18 (by decide)).trans ((hra1 .x18).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1077) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca3 dec_1077 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), hx10_a3, bv64_add]) (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1078) (rd := .x11) (val := 30#64) (by omega) hpca4 dec_1078 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1079) (rd := .x11) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpca5 dec_1079 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1080) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpca6 dec_1080 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))), hx11_a6, bv64_add]) (by decide)
      obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1081) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_1081 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1082) (target := lbl_bi_copy) (by omega) hpca8 dec_1082 (pc_jal_bwd (off := 2093220) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hma9_s : a9.mem = s.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hm2))))))))
      obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
        run_bi_copy h_tdm h_tone (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca9 hx1_a9
          ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4)))))
          ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7))
          ((hra9 .x12 (by decide)).trans hx12_a8)
      obtain ⟨ej, rej, hpcej, hmej, hrej⟩ := step_j_ex (regions := regions) (s := cp) (idx := 1083) (target := 1097) (by omega) hpc_cp dec_1083 (pc_jal_fwd (off := 56) (by decide) (by decide))
      refine ⟨ej, ((GuardedRunsLe.of_exact (((((((((r2.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9)).thenDo (rcp.thenDo (GuardedRunsLe.of_exact rej))).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcej, fun r hr h1 => by
          have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrej r).trans ((hreg_cp r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2).trans ((hra7 r hn.2.2.1).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r).trans (hcs2 r hr h1))))))))))),
        (MemOnlyIn.of_mem_eq hma9_s _ _).trans ((hmem_cp.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hmej _ _)),
        by rw [show getS ej _ L = getS cp _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmej], hS_cp,
               show getS a9 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_s], htone]; simp [bD_zero]⟩
    · have hi2 : 2 ≤ i := by omega
      have hne1 : BitVec.ofNat 64 i ≠ 1#64 := fun h => hi_eq1 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1074) (target := 1084) (by omega) hpc2 dec_1074 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans hx5, hx6_2]; simp only [bne_iff_ne, ne_eq, hne1, not_false_eq_true, ite_true, hpc2]
            rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
            exact congrArg s2.setPC (pc_branch_fwd (idx := 1074) (target := 1084) (off := 40) (by decide) (by decide)))
      obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_ld_ex (regions := regions) (s := a1) (idx := 1084) (addr := sb + 64) (by omega) hpca1 dec_1084 (by rw [(hra1 .x21).trans ((hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1085) (rd := .x5) (val := BitVec.ofNat 64 (i - 2)) (by omega) hpca2 dec_1085 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a2, show rdW a1 (sb + 64) = rdW s (sb + 64) by simp [rdW, MachineState.getMem, hma1, hm2], h64, blll_add_4094_eq hi2 (by omega)]) (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1086) (rd := .x28) (val := BitVec.ofNat 64 (i - 2) + 1#64) (by omega) hpca3 dec_1086 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a3, sext12_one]) (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1087) (rd := .x28) (val := BitVec.ofNat 64 (i - 2) * (BitVec.ofNat 64 (i - 2) + 1#64)) (by omega) hpca4 dec_1087 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x5 (by decide)).trans hx5_a3, hx28_a4]) (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1088) (rd := .x28) (val := (BitVec.ofNat 64 (i - 2) * (BitVec.ofNat 64 (i - 2) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca5 dec_1088 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5]) (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1089) (rd := .x28) (val := (BitVec.ofNat 64 (i - 2) * (BitVec.ofNat 64 (i - 2) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 2)) (by omega) hpca6 dec_1089 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x5 (by decide)).trans ((hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans hx5_a3))]) (by decide)
      obtain ⟨a8, ra8, hpca8, hma8, hx28_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1090) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (i - 2) (i - 2) * (8 * L))) (by omega) hpca7 dec_1090 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a7, (hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
      obtain ⟨a9, ra9, hpca9, hma9, hx11_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1091) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (i - 2) (i - 2))) (by omega) hpca8 dec_1091 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x24 (by decide)).trans ((hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24).trans ((hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)))))))), hx28_a8, bv64_add]; rfl) (by decide)
      have hcs_a9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a9.getReg r = s.getReg r := fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hra9 r hn.2.1).trans ((hra8 r hn.2.2).trans ((hra7 r hn.2.2).trans ((hra6 r hn.2.2).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans ((hra1 r).trans (hcs2 r hr h1)))))))))
      obtain ⟨a10, ra10, hpca10, hma10, hx10_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1092) (rd := .x10) (val := 31#64) (by omega) hpca9 dec_1092 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨a11, ra11, hpca11, hma11, hx10_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 1093) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca10 dec_1093 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a10, (hra10 .x18 (by decide)).trans ((hcs_a9 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨a12, ra12, hpca12, hma12, hx10_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 1094) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca11 dec_1094 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hcs_a9 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a11, bv64_add]) (by decide)
      obtain ⟨a13, ra13, hpca13, hma13, hx12_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := 1095) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca12 dec_1095 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra12 .x9 (by decide)).trans ((hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hcs_a9 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨a14, ra14, hpca14, hma14, hx1_a14, hra14⟩ := step_jal_ex (regions := regions) (s := a13) (idx := 1096) (target := lbl_bi_copy) (by omega) hpca13 dec_1096 (pc_jal_bwd (off := 2093164) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hma14_s : a14.mem = s.mem := hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hm2)))))))))))))
      obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
        run_bi_copy h_tdm (triAddr_buf hm (show i - 2 < k by omega) le_rfl).toRead
          (hm_tb.elim (fun h => Or.inr (Or.inr (by have := triAddr_le_end (mBase := mBase) (L := L) (show i - 2 < k by omega) le_rfl; omega)))
                      (fun h => Or.inr (Or.inl (by have := triAddr_ge mBase L (i - 2) (i - 2); omega))))
          (by omega) (by omega) hpca14 hx1_a14
          ((hra14 .x10 (by decide)).trans ((hra13 .x10 (by decide)).trans hx10_a12))
          ((hra14 .x11 (by decide)).trans ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans hx11_a9)))))
          ((hra14 .x12 (by decide)).trans hx12_a13)
      refine ⟨cp, (GuardedRunsLe.of_exact ((((((((((((((r2.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14)).thenDo rcp |>.mono (by omega) (by simp only [instructionCycles]; omega),
        hpc_cp, fun r hr h1 => by
          have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hreg_cp r hn.1).trans ((hra14 r h1).trans ((hra13 r hn.2.2).trans ((hra12 r hn.2.1).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.1).trans (hcs_a9 r hr h1)))))),
        (MemOnlyIn.of_mem_eq hma14_s _ _).trans (hmem_cp.mono le_rfl (by omega)),
        by rw [hS_cp, show getS a14 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma14_s],
               hM (i - 2) (i - 2) (by omega) le_rfl, minorB_diag G (by omega : i - 2 < k), show i - 2 + 1 = i - 1 by omega]⟩
  obtain ⟨sd, rsd, hpcsd, hcssd, hmemsd, hdm_sd⟩ := h_dm
  have h21_sd := (hcssd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_sd := (hcssd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h24_sd := (hcssd .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  have h25_sd := (hcssd .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25
  have h26_sd := (hcssd .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26
  have h18_sd := (hcssd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sd := (hcssd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h64_sd : rdW sd (sb + 64) = BitVec.ofNat 64 i := by
    rw [hmemsd _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega))]; exact h64
  have hM_sd : ∀ r c, r < k → c ≤ r → getS sd (triAddr mBase L r c) L = minorB G c r c := fun r c hr hc => by
    have htm := triIdx_lt hr hc
    have hrc : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by
      have : (triIdx r c + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ htm
      unfold triAddr; nlinarith
    rw [show getS sd _ L = getS s _ L from getS_congr fun l hl => hmemsd _ (by omega)
      (hm_tb.elim (fun h => Or.inl (by have := triAddr_le_end (mBase := mBase) (L := L) hr hc; omega))
                  (fun h => Or.inr (by have := triAddr_ge mBase L r c; omega)))]
    exact hM r c hr hc
  -- 1097..1109: T_A(0..1) := M[i][i] * T_DM(31) = bD G (i+1) * bD G (i-1)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := sd) (idx := 1097) (addr := sb + 64) (by omega) hpcsd dec_1097 (by rw [h21_sd, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1098) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcm1 dec_1098 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h64_sd, sext12_one]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1099) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcm2 dec_1099 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans (hx5_m1.trans h64_sd), hx28_m2]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1100) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcm3 dec_1100 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1101) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 i) (by omega) hpcm4 dec_1101 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans ((hrm2 .x5 (by decide)).trans (hx5_m1.trans h64_sd)))]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1102) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i i * (8 * L))) (by omega) hpcm5 dec_1102 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_sd)))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1103) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i i)) (by omega) hpcm6 dec_1103 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans h24_sd))))), hx28_m6, bv64_add]; rfl) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1104) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm7 dec_1104 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_sd)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1105) (rd := .x12) (val := 31#64) (by omega) hpcm8 dec_1105 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx12_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1106) (rd := .x12) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpcm9 dec_1106 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m9, (hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_sd)))))))), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx12_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1107) (rd := .x12) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpcm10 dec_1107 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_sd))))))))), hx12_m10, bv64_add]) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1108) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm11 dec_1108 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans h9_sd)))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx1_m13, hrm13⟩ := step_jal_ex (regions := regions) (s := m12) (idx := 1109) (target := lbl_bi_mul_s) (by omega) hpcm12 dec_1109 (pc_jal_bwd (off := 2093792) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm13_sd : m13.mem = sd.mem := hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))
  obtain ⟨t1, rt1, hpct1, hregt1, hmemt1, hS_t1⟩ :=
    run_bi_mul_s h_ta (triAddr_buf hm hik le_rfl).toRead h_tdm.toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      ((blll_triAddr_disj_slot (slot := 9) (w := 8) hm_tb hik le_rfl (by decide)).symm)
      (Or.inl (by omega))
      (Or.inl (by omega))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (blll_triAddr_disj_hdr hm_hdr hik le_rfl |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcm13 hx1_m13
      ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans hx10_m8)))))
      ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))
      ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans hx12_m11))
      ((hrm13 .x13 (by decide)).trans hx13_m12)
      ((hrm13 .x18 (by decide)).trans ((hrm12 .x18 (by decide)).trans ((hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_sd)))))))))))))
      ((hrm13 .x21 (by decide)).trans ((hrm12 .x21 (by decide)).trans ((hrm11 .x21 (by decide)).trans ((hrm10 .x21 (by decide)).trans ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans h21_sd)))))))))))))
      ((hrm13 .x22 (by decide)).trans ((hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_sd)))))))))))))
  have hTA_t1 : getS t1 tb (2 * L) = bD G (i + 1) * bD G (i - 1) := by
    have hmul : getS m13 (triAddr mBase L i i) L * getS m13 (tb + 31 * (8 * L)) L = bD G (i + 1) * bD G (i - 1) := by
      rw [show getS m13 (triAddr mBase L i i) L = getS sd (triAddr mBase L i i) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_sd],
          show getS m13 (tb + 31 * (8 * L)) L = getS sd (tb + 31 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_sd],
          hM_sd i i hik le_rfl, minorB_diag G hik, hdm_sd]
    have hb1 := hbnds.1; rw [hL30] at hS_t1 hmul ⊢
    rw [hS_t1, hmul]
  have hcs_t1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt1 r hr).trans ((hrm13 r h1).trans ((hrm12 r hn.2.2.2.2.1).trans ((hrm11 r hn.2.2.2.1).trans ((hrm10 r hn.2.2.2.1).trans ((hrm9 r hn.2.2.2.1).trans ((hrm8 r hn.2.1).trans ((hrm7 r hn.2.2.1).trans ((hrm6 r hn.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2).trans ((hrm2 r hn.2.2.2.2.2).trans ((hrm1 r hn.1).trans (hcssd r hr h1))))))))))))))
  have hmem_t1_sd : MemExcept sd t1 (BlockLLLMod bBase mBase k L sb tb) :=
    (MemExcept.of_mem_eq hmm13_sd _).trans (hmemt1.mono fun _ ha => blll_mulsMod_to_blockLLLMod (by omega) ha)
  -- 1110..1116: T_LOV1(36..37) := 100 * T_TA(0..1)
  have h18_t1 := (hcs_t1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h22_t1 := (hcs_t1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h26_t1 := (hcs_t1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26
  have h9_t1 := (hcs_t1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨s10, rs10, hpcs10, hms10, hx10_s10, hrs10⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1110) (rd := .x10) (val := 36#64) (by omega) hpct1 dec_1110 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s11, rs11, hpcs11, hms11, hx10_s11, hrs11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 1111) (rd := .x10) (val := BitVec.ofNat 64 (36 * (8 * L))) (by omega) hpcs10 dec_1111 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_s10, (hrs10 .x18 (by decide)).trans h18_t1, show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s12, rs12, hpcs12, hms12, hx10_s12, hrs12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 1112) (rd := .x10) (val := BitVec.ofNat 64 (tb + 36 * (8 * L))) (by omega) hpcs11 dec_1112 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs11 .x22 (by decide)).trans ((hrs10 .x22 (by decide)).trans h22_t1), hx10_s11, bv64_add]) (by decide)
  obtain ⟨s13, rs13, hpcs13, hms13, hx11_s13, hrs13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 1113) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcs12 dec_1113 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs12 .x22 (by decide)).trans ((hrs11 .x22 (by decide)).trans ((hrs10 .x22 (by decide)).trans h22_t1)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s14, rs14, hpcs14, hms14, hx12_s14, hrs14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 1114) (rd := .x12) (val := BitVec.ofNat 64 100) (by omega) hpcs13 dec_1114 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs13 .x26 (by decide)).trans ((hrs12 .x26 (by decide)).trans ((hrs11 .x26 (by decide)).trans ((hrs10 .x26 (by decide)).trans h26_t1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s15, rs15, hpcs15, hms15, hx13_s15, hrs15⟩ := step_alu_ex (regions := regions) (s := s14) (idx := 1115) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcs14 dec_1115 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs14 .x9 (by decide)).trans ((hrs13 .x9 (by decide)).trans ((hrs12 .x9 (by decide)).trans ((hrs11 .x9 (by decide)).trans ((hrs10 .x9 (by decide)).trans h9_t1)))), hL30]; exact congrArg (fun v => (s14.setReg .x13 v).setPC (s14.pc + 4)) (by decide)) (by decide)
  obtain ⟨s16, rs16, hpcs16, hms16, hx1_s16, hrs16⟩ := step_jal_ex (regions := regions) (s := s15) (idx := 1116) (target := lbl_bi_mul_small) (by omega) hpcs15 dec_1116 (pc_jal_bwd (off := 2095716) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hms16_t1 : s16.mem = t1.mem := hms16.trans (hms15.trans (hms14.trans (hms13.trans (hms12.trans (hms11.trans hms10)))))
  obtain ⟨t2, rt2, hpct2, hregt2, hmemt2, hu_t2⟩ :=
    run_bi_mul_small h_llld h_ta.toRead (Or.inr (by omega)) (by omega) (by omega) hpcs16 hx1_s16
      ((hrs16 .x10 (by decide)).trans ((hrs15 .x10 (by decide)).trans ((hrs14 .x10 (by decide)).trans ((hrs13 .x10 (by decide)).trans hx10_s12))))
      ((hrs16 .x11 (by decide)).trans ((hrs15 .x11 (by decide)).trans ((hrs14 .x11 (by decide)).trans hx11_s13)))
      ((hrs16 .x12 (by decide)).trans ((hrs15 .x12 (by decide)).trans hx12_s14))
      ((hrs16 .x13 (by decide)).trans hx13_s15)
  have hLLLD_t2 : getS t2 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by
    have ht1_eq : getS s16 tb (2 * L) = bD G (i + 1) * bD G (i - 1) := by
      rw [show getS s16 tb (2 * L) = getS t1 tb (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms16_t1], hTA_t1]
    have hm100 : (BitVec.ofNat 64 100).toNat = 100 := by decide
    have hval := blll_getS_mul_small_eq (by omega : 0 < 2 * L) hu_t2
      (by rw [ht1_eq, hm100, hL30]; have := hbnds.2.1; rw [abs_lt] at this; norm_num at this ⊢; dsimp only [G]; linarith)
      (by rw [ht1_eq, hm100, hL30]; have := hbnds.2.1; rw [abs_lt] at this; norm_num at this ⊢; dsimp only [G]; linarith)
    rw [ht1_eq, hm100] at hval; simpa [mul_comm] using hval
  have hcs_t2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt2 r hn.1).trans ((hrs16 r h1).trans ((hrs15 r hn.2.2.2.2).trans ((hrs14 r hn.2.2.2.1).trans ((hrs13 r hn.2.2.1).trans ((hrs12 r hn.2.1).trans ((hrs11 r hn.2.1).trans ((hrs10 r hn.2.1).trans (hcs_t1 r hr h1))))))))
  have hmem_t2_sd : MemExcept sd t2 (BlockLLLMod bBase mBase k L sb tb) :=
    hmem_t1_sd.trans ((MemExcept.of_mem_eq hms16_t1 _).trans (MemExcept.of_memOnlyIn hmemt2 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))))
  -- 1117..1130: T_TB(2..3) := M[i-1][i-1] * M[i-1][i-1] = bD G i * bD G i
  have h21_t2 := (hcs_t2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_t2 := (hcs_t2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h24_t2 := (hcs_t2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  have h25_t2 := (hcs_t2 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25
  have h18_t2 := (hcs_t2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_t2 := (hcs_t2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h64_t2 : rdW t2 (sb + 64) = BitVec.ofNat 64 i := by
    rw [hmemt2 (sb + 64) (by omega) (by rcases htb_hdr with h|h <;> omega),
        show rdW s16 (sb + 64) = rdW t1 (sb + 64) by simp [rdW, MachineState.getMem, hms16_t1],
        hmemt1 (sb + 64) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h|h <;> omega),
        show rdW m13 (sb + 64) = rdW sd (sb + 64) by simp [rdW, MachineState.getMem, hmm13_sd]]
    exact h64_sd
  obtain ⟨q1, rq1, hpcq1, hmq1, hx5_q1, hrq1⟩ := step_ld_ex (regions := regions) (s := t2) (idx := 1117) (addr := sb + 64) (by omega) hpct2 dec_1117 (by rw [h21_t2, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx5_q2, hrq2⟩ := step_alu_ex (regions := regions) (s := q1) (idx := 1118) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcq1 dec_1118 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_q1, h64_t2, blll_add_4095_eq hi1 (by omega)]) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx28_q3, hrq3⟩ := step_alu_ex (regions := regions) (s := q2) (idx := 1119) (rd := .x28) (val := BitVec.ofNat 64 (i - 1) + 1#64) (by omega) hpcq2 dec_1119 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_q2, sext12_one]) (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx28_q4, hrq4⟩ := step_alu_ex (regions := regions) (s := q3) (idx := 1120) (rd := .x28) (val := BitVec.ofNat 64 (i - 1) * (BitVec.ofNat 64 (i - 1) + 1#64)) (by omega) hpcq3 dec_1120 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq3 .x5 (by decide)).trans hx5_q2, hx28_q3]) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx28_q5, hrq5⟩ := step_alu_ex (regions := regions) (s := q4) (idx := 1121) (rd := .x28) (val := (BitVec.ofNat 64 (i - 1) * (BitVec.ofNat 64 (i - 1) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcq4 dec_1121 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_q4]) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx28_q6, hrq6⟩ := step_alu_ex (regions := regions) (s := q5) (idx := 1122) (rd := .x28) (val := (BitVec.ofNat 64 (i - 1) * (BitVec.ofNat 64 (i - 1) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 1)) (by omega) hpcq5 dec_1122 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_q5, (hrq5 .x5 (by decide)).trans ((hrq4 .x5 (by decide)).trans ((hrq3 .x5 (by decide)).trans hx5_q2))]) (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx28_q7, hrq7⟩ := step_alu_ex (regions := regions) (s := q6) (idx := 1123) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (i - 1) (i - 1) * (8 * L))) (by omega) hpcq6 dec_1123 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_q6, (hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans h18_t2))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx11_q8, hrq8⟩ := step_alu_ex (regions := regions) (s := q7) (idx := 1124) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (i - 1) (i - 1))) (by omega) hpcq7 dec_1124 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq7 .x24 (by decide)).trans ((hrq6 .x24 (by decide)).trans ((hrq5 .x24 (by decide)).trans ((hrq4 .x24 (by decide)).trans ((hrq3 .x24 (by decide)).trans ((hrq2 .x24 (by decide)).trans ((hrq1 .x24 (by decide)).trans h24_t2)))))), hx28_q7, bv64_add]; rfl) (by decide)
  obtain ⟨q9, rq9, hpcq9, hmq9, hx10_q9, hrq9⟩ := step_alu_ex (regions := regions) (s := q8) (idx := 1125) (rd := .x10) (val := 2#64) (by omega) hpcq8 dec_1125 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨q10, rq10, hpcq10, hmq10, hx10_q10, hrq10⟩ := step_alu_ex (regions := regions) (s := q9) (idx := 1126) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcq9 dec_1126 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_q9, (hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans ((hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans h18_t2)))))))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨q11, rq11, hpcq11, hmq11, hx10_q11, hrq11⟩ := step_alu_ex (regions := regions) (s := q10) (idx := 1127) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcq10 dec_1127 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq10 .x22 (by decide)).trans ((hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans h22_t2))))))))), hx10_q10, bv64_add]) (by decide)
  obtain ⟨q12, rq12, hpcq12, hmq12, hx12_q12, hrq12⟩ := step_alu_ex (regions := regions) (s := q11) (idx := 1128) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L (i - 1) (i - 1))) (by omega) hpcq11 dec_1128 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq11 .x11 (by decide)).trans ((hrq10 .x11 (by decide)).trans ((hrq9 .x11 (by decide)).trans hx11_q8)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q13, rq13, hpcq13, hmq13, hx13_q13, hrq13⟩ := step_alu_ex (regions := regions) (s := q12) (idx := 1129) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcq12 dec_1129 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq12 .x9 (by decide)).trans ((hrq11 .x9 (by decide)).trans ((hrq10 .x9 (by decide)).trans ((hrq9 .x9 (by decide)).trans ((hrq8 .x9 (by decide)).trans ((hrq7 .x9 (by decide)).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans h9_t2))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q14, rq14, hpcq14, hmq14, hx1_q14, hrq14⟩ := step_jal_ex (regions := regions) (s := q13) (idx := 1130) (target := lbl_bi_mul_s) (by omega) hpcq13 dec_1130 (pc_jal_bwd (off := 2093708) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmq14_t2 : q14.mem = t2.mem := hmq14.trans (hmq13.trans (hmq12.trans (hmq11.trans (hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))))))
  have hM_t2 : ∀ r c, r < k → c ≤ r → getS t2 (triAddr mBase L r c) L = minorB G c r c := fun r c hr hc => by
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hge := triAddr_ge mBase L r c
    rw [show getS t2 (triAddr mBase L r c) L = getS t1 (triAddr mBase L r c) L from getS_congr fun l hl => by
          rw [hmemt2 (triAddr mBase L r c + 8 * l) (by omega)
                (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
          simp [rdW, MachineState.getMem, hms16_t1],
        show getS t1 _ L = getS sd _ L from getS_congr fun l hl => by
          rw [show rdW t1 _ = rdW m13 _ from hmemt1 _ (by omega) (by
            rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;>
            rcases hm_tb with h1 | h1 <;> rcases hm_hdr with h2 | h2 <;> omega)]
          simp [rdW, MachineState.getMem, hmm13_sd]]
    exact hM_sd r c hr hc
  obtain ⟨t3, rt3, hpct3, hregt3, hmemt3, hS_t3⟩ :=
    run_bi_mul_s h_tb (triAddr_buf hm (show i - 1 < k by omega) le_rfl).toRead (triAddr_buf hm (show i - 1 < k by omega) le_rfl).toRead
      h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      ((blll_triAddr_disj_slot (slot := 9) (w := 8) hm_tb (show i - 1 < k by omega) le_rfl (by decide)).symm)
      ((blll_triAddr_disj_slot (slot := 10) (w := 8) hm_tb (show i - 1 < k by omega) le_rfl (by decide)).symm)
      ((blll_triAddr_disj_slot (slot := 9) (w := 8) hm_tb (show i - 1 < k by omega) le_rfl (by decide)).symm)
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (blll_triAddr_disj_hdr hm_hdr (show i - 1 < k by omega) le_rfl |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (blll_triAddr_disj_hdr hm_hdr (show i - 1 < k by omega) le_rfl |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcq14 hx1_q14
      ((hrq14 .x10 (by decide)).trans ((hrq13 .x10 (by decide)).trans ((hrq12 .x10 (by decide)).trans hx10_q11)))
      ((hrq14 .x11 (by decide)).trans ((hrq13 .x11 (by decide)).trans ((hrq12 .x11 (by decide)).trans ((hrq11 .x11 (by decide)).trans ((hrq10 .x11 (by decide)).trans ((hrq9 .x11 (by decide)).trans hx11_q8))))))
      ((hrq14 .x12 (by decide)).trans ((hrq13 .x12 (by decide)).trans hx12_q12))
      ((hrq14 .x13 (by decide)).trans hx13_q13)
      ((hrq14 .x18 (by decide)).trans ((hrq13 .x18 (by decide)).trans ((hrq12 .x18 (by decide)).trans ((hrq11 .x18 (by decide)).trans ((hrq10 .x18 (by decide)).trans ((hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans ((hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans h18_t2))))))))))))))
      ((hrq14 .x21 (by decide)).trans ((hrq13 .x21 (by decide)).trans ((hrq12 .x21 (by decide)).trans ((hrq11 .x21 (by decide)).trans ((hrq10 .x21 (by decide)).trans ((hrq9 .x21 (by decide)).trans ((hrq8 .x21 (by decide)).trans ((hrq7 .x21 (by decide)).trans ((hrq6 .x21 (by decide)).trans ((hrq5 .x21 (by decide)).trans ((hrq4 .x21 (by decide)).trans ((hrq3 .x21 (by decide)).trans ((hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans h21_t2))))))))))))))
      ((hrq14 .x22 (by decide)).trans ((hrq13 .x22 (by decide)).trans ((hrq12 .x22 (by decide)).trans ((hrq11 .x22 (by decide)).trans ((hrq10 .x22 (by decide)).trans ((hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans h22_t2))))))))))))))
  have hTB_t3 : getS t3 (tb + 2 * (8 * L)) (2 * L) = bD G i * bD G i := by
    have hmul : getS q14 (triAddr mBase L (i - 1) (i - 1)) L * getS q14 (triAddr mBase L (i - 1) (i - 1)) L = bD G i * bD G i := by
      rw [show getS q14 _ L = getS t2 _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmq14_t2],
          hM_t2 (i - 1) (i - 1) (by omega) le_rfl, minorB_diag G (by omega : i - 1 < k), show i - 1 + 1 = i by omega]
    rw [hS_t3, hmul]
  have hcs_t3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t3.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt3 r hr).trans ((hrq14 r h1).trans ((hrq13 r hn.2.2.2.2.1).trans ((hrq12 r hn.2.2.2.1).trans ((hrq11 r hn.2.1).trans ((hrq10 r hn.2.1).trans ((hrq9 r hn.2.1).trans ((hrq8 r hn.2.2.1).trans ((hrq7 r hn.2.2.2.2.2).trans ((hrq6 r hn.2.2.2.2.2).trans ((hrq5 r hn.2.2.2.2.2).trans ((hrq4 r hn.2.2.2.2.2).trans ((hrq3 r hn.2.2.2.2.2).trans ((hrq2 r hn.1).trans ((hrq1 r hn.1).trans (hcs_t2 r hr h1)))))))))))))))
  have hmem_t3_sd : MemExcept sd t3 (BlockLLLMod bBase mBase k L sb tb) :=
    hmem_t2_sd.trans ((MemExcept.of_mem_eq hmq14_t2 _).trans (hmemt3.mono fun _ ha => blll_mulsMod_to_blockLLLMod (by omega) ha))
  -- 1131..1139: T_LOV2(38..39) := 99 * T_TB(2..3)
  have h18_t3 := (hcs_t3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h22_t3 := (hcs_t3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h25_t3 := (hcs_t3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25
  have h9_t3 := (hcs_t3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨p1, rp1, hpcp1, hmp1, hx10_p1, hrp1⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1131) (rd := .x10) (val := 38#64) (by omega) hpct3 dec_1131 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx10_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 1132) (rd := .x10) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcp1 dec_1132 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_p1, (hrp1 .x18 (by decide)).trans h18_t3, show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx10_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 1133) (rd := .x10) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcp2 dec_1133 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans h22_t3), hx10_p2, bv64_add]) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 1134) (rd := .x11) (val := 2#64) (by omega) hpcp3 dec_1134 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx11_p5, hrp5⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 1135) (rd := .x11) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcp4 dec_1135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_p4, (hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans h18_t3))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx11_p6, hrp6⟩ := step_alu_ex (regions := regions) (s := p5) (idx := 1136) (rd := .x11) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcp5 dec_1136 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans h22_t3)))), hx11_p5, bv64_add]) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx12_p7, hrp7⟩ := step_alu_ex (regions := regions) (s := p6) (idx := 1137) (rd := .x12) (val := BitVec.ofNat 64 99) (by omega) hpcp6 dec_1137 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp6 .x25 (by decide)).trans ((hrp5 .x25 (by decide)).trans ((hrp4 .x25 (by decide)).trans ((hrp3 .x25 (by decide)).trans ((hrp2 .x25 (by decide)).trans ((hrp1 .x25 (by decide)).trans h25_t3))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx13_p8, hrp8⟩ := step_alu_ex (regions := regions) (s := p7) (idx := 1138) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcp7 dec_1138 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans h9_t3)))))), hL30]; exact congrArg (fun v => (p7.setReg .x13 v).setPC (p7.pc + 4)) (by decide)) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx1_p9, hrp9⟩ := step_jal_ex (regions := regions) (s := p8) (idx := 1139) (target := lbl_bi_mul_small) (by omega) hpcp8 dec_1139 (pc_jal_bwd (off := 2095624) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hmp9_t3 : p9.mem = t3.mem := hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))))
  obtain ⟨t4, rt4, hpct4, hregt4, hmemt4, hu_t4⟩ :=
    run_bi_mul_small h_lllr h_tb.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcp9 hx1_p9
      ((hrp9 .x10 (by decide)).trans ((hrp8 .x10 (by decide)).trans ((hrp7 .x10 (by decide)).trans ((hrp6 .x10 (by decide)).trans ((hrp5 .x10 (by decide)).trans ((hrp4 .x10 (by decide)).trans hx10_p3))))))
      ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans hx11_p6)))
      ((hrp9 .x12 (by decide)).trans ((hrp8 .x12 (by decide)).trans hx12_p7))
      ((hrp9 .x13 (by decide)).trans hx13_p8)
  have hLLLR_t4 : getS t4 (tb + 38 * (8 * L)) (2 * L) = (99 : Int) * (bD G i * bD G i) := by
    have ht3_eq : getS p9 (tb + 2 * (8 * L)) (2 * L) = bD G i * bD G i := by
      rw [show getS p9 _ (2 * L) = getS t3 _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmp9_t3], hTB_t3]
    have hm99 : (BitVec.ofNat 64 99).toNat = 99 := by decide
    have hval := blll_getS_mul_small_eq (by omega : 0 < 2 * L) hu_t4
      (by rw [ht3_eq, hm99, hL30]; have := hbnds.2.2.2.1; rw [abs_lt] at this; norm_num at this ⊢; dsimp only [G]; linarith)
      (by rw [ht3_eq, hm99, hL30]; have := hbnds.2.2.2.1; rw [abs_lt] at this; norm_num at this ⊢; dsimp only [G]; linarith)
    rw [ht3_eq, hm99] at hval; simpa [mul_comm] using hval
  have hcs_t4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt4 r hn.1).trans ((hrp9 r h1).trans ((hrp8 r hn.2.2.2.2).trans ((hrp7 r hn.2.2.2.1).trans ((hrp6 r hn.2.2.1).trans ((hrp5 r hn.2.2.1).trans ((hrp4 r hn.2.2.1).trans ((hrp3 r hn.2.1).trans ((hrp2 r hn.2.1).trans ((hrp1 r hn.2.1).trans (hcs_t3 r hr h1))))))))))
  have hmem_t4_sd : MemExcept sd t4 (BlockLLLMod bBase mBase k L sb tb) :=
    hmem_t3_sd.trans ((MemExcept.of_mem_eq hmp9_t3 _).trans (MemExcept.of_memOnlyIn hmemt4 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  have hmem_t4_s : MemExcept s t4 (BlockLLLMod bBase mBase k L sb tb) :=
    (MemExcept.of_memOnlyIn hmemsd fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))).trans hmem_t4_sd
  have hLLLD_t4 : getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by
    rw [show getS t4 (tb + 36 * (8 * L)) (2 * L) = getS t2 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      rw [hmemt4 (tb + 36 * (8 * L) + 8 * l) (by omega) (Or.inl (by omega)),
          show rdW p9 (tb + 36 * (8 * L) + 8 * l) = rdW t3 (tb + 36 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmp9_t3],
          hmemt3 (tb + 36 * (8 * L) + 8 * l) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h|h <;> omega),
          show rdW q14 (tb + 36 * (8 * L) + 8 * l) = rdW t2 (tb + 36 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmq14_t2]], hLLLD_t2]
  have r_p1 :=
    ((rsd.thenDo ((GuardedRunsLe.of_exact ((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13)).thenDo rt1)).thenDo
      ((GuardedRunsLe.of_exact ((((((rs10.thenDo rs11).thenDo rs12).thenDo rs13).thenDo rs14).thenDo rs15).thenDo rs16)).thenDo rt2)).thenDo
      (((GuardedRunsLe.of_exact (((((((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo rq10).thenDo rq11).thenDo rq12).thenDo rq13).thenDo rq14)).thenDo rt3).thenDo
        ((GuardedRunsLe.of_exact ((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9)).thenDo rt4))
  refine ⟨t4, r_p1.mono (by simp only [cBlllLov1]; omega) (by simp only [instructionCycles, cBlllLov1]; omega),
    hpct4, hcs_t4, hmem_t4_s,
    by rw [hmemt4 (sb + 64) (by omega) (by rcases htb_hdr with h|h <;> omega),
           show rdW p9 (sb + 64) = rdW t3 (sb + 64) by simp [rdW, MachineState.getMem, hmp9_t3],
           hmemt3 (sb + 64) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h|h <;> omega),
           show rdW q14 (sb + 64) = rdW t2 (sb + 64) by simp [rdW, MachineState.getMem, hmq14_t2],
           h64_t2],
    by rw [show getS t4 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_t4_s (tb + 30 * (8 * L) + 8 * l) (by have := h_tone.lt_pow64; omega) (by
          rintro (h|h|h|h|h|h|h)
          · simp only [InRange] at h; rcases hb_tb with h1|h1 <;> omega
          · simp only [InRange] at h; rcases hm_tb with h1|h1 <;> omega
          · simp only [InRange] at h; omega
          · simp only [InRange] at h; omega
          · simp only [InRange] at h; omega
          · simp only [InRange] at h; omega
          · simp only [BlockLLLHdr, BareissHdr, InRange, hL30] at h htb_hdr; rcases htb_hdr with h1|h1 <;> omega), htone],
    by funext r c
       have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
       have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
       change (rdW t4 (bAddr bBase k r.val c.val)).toInt = (rdW s (bAddr bBase k r.val c.val)).toInt
       rw [hmemt4 (bAddr bBase k r.val c.val) (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
           show rdW p9 (bAddr bBase k r.val c.val) = rdW t3 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmp9_t3],
           hmemt3 (bAddr bBase k r.val c.val) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h|h <;> rcases hb_hdr with h2|h2 <;> omega),
           show rdW q14 (bAddr bBase k r.val c.val) = rdW t2 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmq14_t2],
           hmemt2 (bAddr bBase k r.val c.val) (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
           show rdW s16 (bAddr bBase k r.val c.val) = rdW t1 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hms16_t1],
           hmemt1 (bAddr bBase k r.val c.val) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h|h <;> rcases hb_hdr with h2|h2 <;> omega),
           show rdW m13 (bAddr bBase k r.val c.val) = rdW sd (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmm13_sd],
           hmemsd (bAddr bBase k r.val c.val) (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))],
    fun r c hr hc => by
      have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
      have hge := triAddr_ge mBase L r c
      rw [show getS t4 (triAddr mBase L r c) L = getS t3 (triAddr mBase L r c) L from getS_congr fun l hl => by
            rw [hmemt4 (triAddr mBase L r c + 8 * l) (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                show rdW p9 (triAddr mBase L r c + 8 * l) = rdW t3 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmp9_t3]],
          show getS t3 (triAddr mBase L r c) L = getS t2 (triAddr mBase L r c) L from getS_congr fun l hl => by
            rw [hmemt3 (triAddr mBase L r c + 8 * l) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hm_tb with h|h <;> rcases hm_hdr with h'|h' <;> omega),
                show rdW q14 (triAddr mBase L r c + 8 * l) = rdW t2 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmq14_t2]]]
      exact hM_t2 r c hr hc,
    hLLLD_t4, hLLLR_t4⟩

/-- Part 2 of `blll_lov_step` (`1140..1175`): computes `T_TB = 100 * M[i][i-1]^2`,
`T_LOV2 = T_LOV2 - T_TB`, and `bi_cmp_s(36, 38, 2*L)`, exiting at `pc = 1176`. -/
private theorem blll_lov_part2 {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL30 : L = 30) (hi1 : 1 ≤ i) (hik : i < k) (hk33 : k ≤ 33)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    {t4 : State}
    (hpct4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 1140))
    (hx9 : t4.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : t4.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : t4.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : t4.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : t4.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx26 : t4.getReg .x26 = BitVec.ofNat 64 100)
    (h64_t4 : rdW t4 (sb + 64) = BitVec.ofNat 64 i)
    (htone_t4 : getS t4 (tb + 30 * (8 * L)) L = 1)
    {B : Fin k → Fin k → Int}
    (hB_t4 : readB t4 bBase k = B)
    (hdet : (Matrix.of B).det ≠ 0)
    (hbd : BlllBdBounds B)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108)
    (hM_t4 : ∀ r c, r < k → c ≤ r → getS t4 (triAddr mBase L r c) L = minorB (gramMat B) c r c)
    (hLLLD_t4 : getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)))
    (hLLLR1 : getS t4 (tb + 38 * (8 * L)) (2 * L) = (99 : Int) * (bD (gramMat B) i * bD (gramMat B) i)) :
    let G := gramMat B
    let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
    let rhsV : Int := (99 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
    ∃ cmp : State,
      GuardedRunsLe regions t4 cmp (cBlllLov2 L) (cBlllLov2 L) ∧
      cmp.pc = BitVec.ofNat 64 (4096 + 4 * 1176) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = t4.getReg r) ∧
      MemExcept t4 cmp (BlockLLLMod bBase mBase k L sb tb) ∧
      cmp.getReg .x10 = (if lhsV < rhsV then BitVec.ofInt 64 (-1) else if lhsV > rhsV then 1#64 else 0#64) ∧
      rdW cmp (sb + 64) = BitVec.ofNat 64 i ∧
      getS cmp (tb + 30 * (8 * L)) L = 1 ∧
      readB cmp bBase k = B ∧
      (∀ r c, r < k → c ≤ r → getS cmp (triAddr mBase L r c) L = minorB G c r c) := by
  let G := gramMat B
  let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
  let rhsV : Int := (99 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 40 * (8 * L) ≤ 2 ^ 64 := by have := h_lllr.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hk20 : k < 2 ^ 20 := by omega
  have hbnds := blll_lov_bounds B hdet hk33 hi1 hik hbd hrows
  -- 1140..1151: T_TA(0..1) := M[i][i-1] * M[i][i-1]
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := t4) (idx := 1140) (addr := sb + 64) (by omega) hpct4 dec_1140 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx6_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1141) (rd := .x6) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcu1 dec_1141 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u1, h64_t4, blll_add_4095_eq hi1 (by omega)]) (by decide)
  have hx5_u2 : u2.getReg .x5 = BitVec.ofNat 64 i := (hru2 .x5 (by decide)).trans (hx5_u1.trans h64_t4)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1142) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcu2 dec_1142 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u2, sext12_one]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1143) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcu3 dec_1143 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru3 .x5 (by decide)).trans hx5_u2, hx28_u3]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx28_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1144) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcu4 dec_1144 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u4]) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx28_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1145) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 1)) (by omega) hpcu5 dec_1145 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u5, (hru5 .x6 (by decide)).trans ((hru4 .x6 (by decide)).trans ((hru3 .x6 (by decide)).trans hx6_u2))]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx28_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1146) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i (i - 1) * (8 * L))) (by omega) hpcu6 dec_1146 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u6, (hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx11_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1147) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i (i - 1))) (by omega) hpcu7 dec_1147 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru7 .x24 (by decide)).trans ((hru6 .x24 (by decide)).trans ((hru5 .x24 (by decide)).trans ((hru4 .x24 (by decide)).trans ((hru3 .x24 (by decide)).trans ((hru2 .x24 (by decide)).trans ((hru1 .x24 (by decide)).trans hx24)))))), hx28_u7, bv64_add]; rfl) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx10_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 1148) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcu8 dec_1148 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru8 .x22 (by decide)).trans ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hx22))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx12_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 1149) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L i (i - 1))) (by omega) hpcu9 dec_1149 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x11 (by decide)).trans hx11_u8, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx13_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 1150) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcu10 dec_1150 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru10 .x9 (by decide)).trans ((hru9 .x9 (by decide)).trans ((hru8 .x9 (by decide)).trans ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hx9))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx1_u12, hru12⟩ := step_jal_ex (regions := regions) (s := u11) (idx := 1151) (target := lbl_bi_mul_s) (by omega) hpcu11 dec_1151 (pc_jal_bwd (off := 2093624) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmu12_t4 : u12.mem = t4.mem := hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))))
  obtain ⟨t5, rt5, hpct5, hregt5, hmemt5, hS_t5⟩ :=
    run_bi_mul_s h_ta (triAddr_buf hm hik (by omega)).toRead (triAddr_buf hm hik (by omega)).toRead
      h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      ((blll_triAddr_disj_slot (slot := 9) (w := 8) hm_tb hik (by omega) (by decide)).symm)
      ((blll_triAddr_disj_slot (slot := 10) (w := 8) hm_tb hik (by omega) (by decide)).symm)
      ((blll_triAddr_disj_slot (slot := 9) (w := 8) hm_tb hik (by omega) (by decide)).symm)
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (blll_triAddr_disj_hdr (c := i - 1) hm_hdr hik (by omega) |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (blll_triAddr_disj_hdr (c := i - 1) hm_hdr hik (by omega) |>.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcu12 hx1_u12
      ((hru12 .x10 (by decide)).trans ((hru11 .x10 (by decide)).trans ((hru10 .x10 (by decide)).trans hx10_u9)))
      ((hru12 .x11 (by decide)).trans ((hru11 .x11 (by decide)).trans ((hru10 .x11 (by decide)).trans ((hru9 .x11 (by decide)).trans hx11_u8))))
      ((hru12 .x12 (by decide)).trans ((hru11 .x12 (by decide)).trans hx12_u10))
      ((hru12 .x13 (by decide)).trans hx13_u11)
      ((hru12 .x18 (by decide)).trans ((hru11 .x18 (by decide)).trans ((hru10 .x18 (by decide)).trans ((hru9 .x18 (by decide)).trans ((hru8 .x18 (by decide)).trans ((hru7 .x18 (by decide)).trans ((hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hx18))))))))))))
      ((hru12 .x21 (by decide)).trans ((hru11 .x21 (by decide)).trans ((hru10 .x21 (by decide)).trans ((hru9 .x21 (by decide)).trans ((hru8 .x21 (by decide)).trans ((hru7 .x21 (by decide)).trans ((hru6 .x21 (by decide)).trans ((hru5 .x21 (by decide)).trans ((hru4 .x21 (by decide)).trans ((hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans ((hru1 .x21 (by decide)).trans hx21))))))))))))
      ((hru12 .x22 (by decide)).trans ((hru11 .x22 (by decide)).trans ((hru10 .x22 (by decide)).trans ((hru9 .x22 (by decide)).trans ((hru8 .x22 (by decide)).trans ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hx22))))))))))))
  have hTA_t5 : getS t5 tb (2 * L) = minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := by
    have hmul : getS u12 (triAddr mBase L i (i - 1)) L * getS u12 (triAddr mBase L i (i - 1)) L = minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := by
      rw [show getS u12 _ L = getS t4 _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu12_t4],
          hM_t4 i (i - 1) hik (by omega)]
    have hb3 := hbnds.2.2.2.2.1; rw [hL30] at hS_t5 hmul ⊢
    rw [hS_t5, hmul]
  have hcs_t5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt5 r hr).trans ((hru12 r h1).trans ((hru11 r hn.2.2.2.2.2.1).trans ((hru10 r hn.2.2.2.2.1).trans ((hru9 r hn.2.2.1).trans ((hru8 r hn.2.2.2.1).trans ((hru7 r hn.2.2.2.2.2.2).trans ((hru6 r hn.2.2.2.2.2.2).trans ((hru5 r hn.2.2.2.2.2.2).trans ((hru4 r hn.2.2.2.2.2.2).trans ((hru3 r hn.2.2.2.2.2.2).trans ((hru2 r hn.2.1).trans (hru1 r hn.1))))))))))))
  -- 1152..1158: T_TB(2..3) := 100 * T_TA(0..1)
  have h18_t5 := (hcs_t5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h22_t5 := (hcs_t5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h26_t5 := (hcs_t5 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26
  have h9_t5 := (hcs_t5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 1152) (rd := .x10) (val := 2#64) (by omega) hpct5 dec_1152 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨v2, rv2, hpcv2, hmv2, hx10_v2, hrv2⟩ := step_alu_ex (regions := regions) (s := v1) (idx := 1153) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcv1 dec_1153 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_v1, (hrv1 .x18 (by decide)).trans h18_t5, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨v3, rv3, hpcv3, hmv3, hx10_v3, hrv3⟩ := step_alu_ex (regions := regions) (s := v2) (idx := 1154) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcv2 dec_1154 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans h22_t5), hx10_v2, bv64_add]) (by decide)
  obtain ⟨v4, rv4, hpcv4, hmv4, hx11_v4, hrv4⟩ := step_alu_ex (regions := regions) (s := v3) (idx := 1155) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcv3 dec_1155 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans h22_t5)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx12_v5, hrv5⟩ := step_alu_ex (regions := regions) (s := v4) (idx := 1156) (rd := .x12) (val := BitVec.ofNat 64 100) (by omega) hpcv4 dec_1156 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv4 .x26 (by decide)).trans ((hrv3 .x26 (by decide)).trans ((hrv2 .x26 (by decide)).trans ((hrv1 .x26 (by decide)).trans h26_t5))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨v6, rv6, hpcv6, hmv6, hx13_v6, hrv6⟩ := step_alu_ex (regions := regions) (s := v5) (idx := 1157) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcv5 dec_1157 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv5 .x9 (by decide)).trans ((hrv4 .x9 (by decide)).trans ((hrv3 .x9 (by decide)).trans ((hrv2 .x9 (by decide)).trans ((hrv1 .x9 (by decide)).trans h9_t5)))), hL30]; exact congrArg (fun v => (v5.setReg .x13 v).setPC (v5.pc + 4)) (by decide)) (by decide)
  obtain ⟨v7, rv7, hpcv7, hmv7, hx1_v7, hrv7⟩ := step_jal_ex (regions := regions) (s := v6) (idx := 1158) (target := lbl_bi_mul_small) (by omega) hpcv6 dec_1158 (pc_jal_bwd (off := 2095548) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hmv7_t5 : v7.mem = t5.mem := hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))))
  obtain ⟨t6, rt6, hpct6, hregt6, hmemt6, hu_t6⟩ :=
    run_bi_mul_small h_tb h_ta.toRead (Or.inr (by omega)) (by omega) (by omega) hpcv7 hx1_v7
      ((hrv7 .x10 (by decide)).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans ((hrv4 .x10 (by decide)).trans hx10_v3))))
      ((hrv7 .x11 (by decide)).trans ((hrv6 .x11 (by decide)).trans ((hrv5 .x11 (by decide)).trans hx11_v4)))
      ((hrv7 .x12 (by decide)).trans ((hrv6 .x12 (by decide)).trans hx12_v5))
      ((hrv7 .x13 (by decide)).trans hx13_v6)
  have hTB_t6 : getS t6 (tb + 2 * (8 * L)) (2 * L) = (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)) := by
    have ht5_eq : getS v7 tb (2 * L) = minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := by
      rw [show getS v7 tb (2 * L) = getS t5 tb (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5], hTA_t5]
    have hm100 : (BitVec.ofNat 64 100).toNat = 100 := by decide
    have hval := blll_getS_mul_small_eq (by omega : 0 < 2 * L) hu_t6
      (by rw [ht5_eq, hm100, hL30]; have := hbnds.2.2.2.2.2.1; rw [abs_lt] at this; norm_num at this ⊢; linarith)
      (by rw [ht5_eq, hm100, hL30]; have := hbnds.2.2.2.2.2.1; rw [abs_lt] at this; norm_num at this ⊢; linarith)
    rw [ht5_eq, hm100] at hval; norm_num at hval ⊢; linarith
  have hcs_t6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t6.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt6 r hn.1).trans ((hrv7 r h1).trans ((hrv6 r hn.2.2.2.2).trans ((hrv5 r hn.2.2.2.1).trans ((hrv4 r hn.2.2.1).trans ((hrv3 r hn.2.1).trans ((hrv2 r hn.2.1).trans ((hrv1 r hn.2.1).trans (hcs_t5 r hr h1))))))))
  -- 1159..1167: T_LOV2(38..39) := T_LOV2(38..39) - T_TB(2..3)
  have h18_t6 := (hcs_t6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h22_t6 := (hcs_t6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h9_t6 := (hcs_t6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 1159) (rd := .x10) (val := 38#64) (by omega) hpct6 dec_1159 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx10_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1160) (rd := .x10) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcw1 dec_1160 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_w1, (hrw1 .x18 (by decide)).trans h18_t6, show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨w3, rw3, hpcw3, hmw3, hx10_w3, hrw3⟩ := step_alu_ex (regions := regions) (s := w2) (idx := 1161) (rd := .x10) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcw2 dec_1161 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans h22_t6), hx10_w2, bv64_add]) (by decide)
  obtain ⟨w4, rw4, hpcw4, hmw4, hx11_w4, hrw4⟩ := step_alu_ex (regions := regions) (s := w3) (idx := 1162) (rd := .x11) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcw3 dec_1162 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_w3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨w5, rw5, hpcw5, hmw5, hx12_w5, hrw5⟩ := step_alu_ex (regions := regions) (s := w4) (idx := 1163) (rd := .x12) (val := 2#64) (by omega) hpcw4 dec_1163 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w6, rw6, hpcw6, hmw6, hx12_w6, hrw6⟩ := step_alu_ex (regions := regions) (s := w5) (idx := 1164) (rd := .x12) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcw5 dec_1164 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_w5, (hrw5 .x18 (by decide)).trans ((hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans h18_t6)))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨w7, rw7, hpcw7, hmw7, hx12_w7, hrw7⟩ := step_alu_ex (regions := regions) (s := w6) (idx := 1165) (rd := .x12) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcw6 dec_1165 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw6 .x22 (by decide)).trans ((hrw5 .x22 (by decide)).trans ((hrw4 .x22 (by decide)).trans ((hrw3 .x22 (by decide)).trans ((hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans h22_t6))))), hx12_w6, bv64_add]) (by decide)
  obtain ⟨w8, rw8, hpcw8, hmw8, hx13_w8, hrw8⟩ := step_alu_ex (regions := regions) (s := w7) (idx := 1166) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcw7 dec_1166 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw7 .x9 (by decide)).trans ((hrw6 .x9 (by decide)).trans ((hrw5 .x9 (by decide)).trans ((hrw4 .x9 (by decide)).trans ((hrw3 .x9 (by decide)).trans ((hrw2 .x9 (by decide)).trans ((hrw1 .x9 (by decide)).trans h9_t6)))))), hL30]; exact congrArg (fun v => (w7.setReg .x13 v).setPC (w7.pc + 4)) (by decide)) (by decide)
  obtain ⟨w9, rw9, hpcw9, hmw9, hx1_w9, hrw9⟩ := step_jal_ex (regions := regions) (s := w8) (idx := 1167) (target := lbl_bi_sub) (by omega) hpcw8 dec_1167 (pc_jal_bwd (off := 2093088) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hmw9_t6 : w9.mem = t6.mem := hmw9.trans (hmw8.trans (hmw7.trans (hmw6.trans (hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1)))))))
  obtain ⟨t7, rt7, hpct7, hregt7, hmemt7, hsub_t7⟩ :=
    run_bi_sub h_lllr h_lllr.toRead h_tb.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcw9 hx1_w9
      ((hrw9 .x10 (by decide)).trans ((hrw8 .x10 (by decide)).trans ((hrw7 .x10 (by decide)).trans ((hrw6 .x10 (by decide)).trans ((hrw5 .x10 (by decide)).trans ((hrw4 .x10 (by decide)).trans hx10_w3))))))
      ((hrw9 .x11 (by decide)).trans ((hrw8 .x11 (by decide)).trans ((hrw7 .x11 (by decide)).trans ((hrw6 .x11 (by decide)).trans ((hrw5 .x11 (by decide)).trans hx11_w4)))))
      ((hrw9 .x12 (by decide)).trans ((hrw8 .x12 (by decide)).trans hx12_w7))
      ((hrw9 .x13 (by decide)).trans hx13_w8)
  have hLLLR_w9 : getS w9 (tb + 38 * (8 * L)) (2 * L) = (99 : Int) * (bD G i * bD G i) := by
    rw [show getS w9 (tb + 38 * (8 * L)) (2 * L) = getS t4 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      rw [show rdW w9 (tb + 38 * (8 * L) + 8 * l) = rdW t6 (tb + 38 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmw9_t6],
          hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 (tb + 38 * (8 * L) + 8 * l) = rdW t5 (tb + 38 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 (tb + 38 * (8 * L) + 8 * l) (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 (tb + 38 * (8 * L) + 8 * l) = rdW t4 (tb + 38 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmu12_t4]], hLLLR1]
  have hTB_w9 : getS w9 (tb + 2 * (8 * L)) (2 * L) = (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)) := by
    rw [show getS w9 _ (2 * L) = getS t6 _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw9_t6], hTB_t6]
  have hLLLR_t7 : getS t7 (tb + 38 * (8 * L)) (2 * L) = rhsV := by
    have hval := blll_getS_sub_of_mod (by omega : 0 < 2 * L) hsub_t7
      (by rw [hLLLR_w9, hTB_w9, hL30]; have := hbnds.2.2.2.2.2.2; rw [abs_lt] at this; norm_num at this ⊢; linarith)
      (by rw [hLLLR_w9, hTB_w9, hL30]; have := hbnds.2.2.2.2.2.2; rw [abs_lt] at this; norm_num at this ⊢; linarith)
    rw [hLLLR_w9, hTB_w9] at hval; norm_num at hval ⊢; dsimp only [rhsV]; linarith
  have hLLLD_t7 : getS t7 (tb + 36 * (8 * L)) (2 * L) = lhsV := by
    rw [show getS t7 (tb + 36 * (8 * L)) (2 * L) = getS t4 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      rw [hmemt7.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW w9 (tb + 36 * (8 * L) + 8 * l) = rdW t6 (tb + 36 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmw9_t6],
          hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 (tb + 36 * (8 * L) + 8 * l) = rdW t5 (tb + 36 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 (tb + 36 * (8 * L) + 8 * l) (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 (tb + 36 * (8 * L) + 8 * l) = rdW t4 (tb + 36 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmu12_t4]], hLLLD_t4]
  have hcs_t7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t7.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt7 r hn.1).trans ((hrw9 r h1).trans ((hrw8 r hn.2.2.2.2).trans ((hrw7 r hn.2.2.2.1).trans ((hrw6 r hn.2.2.2.1).trans ((hrw5 r hn.2.2.2.1).trans ((hrw4 r hn.2.2.1).trans ((hrw3 r hn.2.1).trans ((hrw2 r hn.2.1).trans ((hrw1 r hn.2.1).trans (hcs_t6 r hr h1))))))))))
  -- 1168..1175: bi_cmp_s(36, 38, 2 * L)
  have h18_t7 := (hcs_t7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h22_t7 := (hcs_t7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h9_t7 := (hcs_t7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := t7) (idx := 1168) (rd := .x10) (val := 36#64) (by omega) hpct7 dec_1168 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1169) (rd := .x10) (val := BitVec.ofNat 64 (36 * (8 * L))) (by omega) hpcc1 dec_1169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans h18_t7, show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1170) (rd := .x10) (val := BitVec.ofNat 64 (tb + 36 * (8 * L))) (by omega) hpcc2 dec_1170 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_t7), hx10_c2, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1171) (rd := .x11) (val := 38#64) (by omega) hpcc3 dec_1171 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1172) (rd := .x11) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcc4 dec_1172 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_t7))), show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1173) (rd := .x11) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcc5 dec_1173 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_t7)))), hx11_c5, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1174) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcc6 dec_1174 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans h9_t7))))), hL30]; exact congrArg (fun v => (c6.setReg .x12 v).setPC (c6.pc + 4)) (by decide)) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (regions := regions) (s := c7) (idx := 1175) (target := lbl_bi_cmp_s) (by omega) hpcc7 dec_1175 (pc_jal_bwd (off := 2093176) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmc_eq : c8.mem = t7.mem := hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
  obtain ⟨cmp, rcmp, hpccmp, hmemcmp, hregcmp, hx10_cmp⟩ :=
    run_bi_cmp_s h_llld.toRead h_lllr.toRead (by omega) (by omega) (by omega) hpcc8 hx1_c8
      ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))
      ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6))
      ((hrc8 .x12 (by decide)).trans hx12_c7)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.1).trans ((hrc8 r h1).trans ((hrc7 r hn.2.2.2).trans ((hrc6 r hn.2.2.1).trans ((hrc5 r hn.2.2.1).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.1).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.2.1).trans (hcs_t7 r hr h1)))))))))
  have hx10_cmp' : cmp.getReg .x10 = (if lhsV < rhsV then BitVec.ofInt 64 (-1) else if lhsV > rhsV then 1#64 else 0#64) := by
    rw [hx10_cmp,
        show getS c8 (tb + 36 * (8 * L)) (2 * L) = getS t7 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc_eq],
        show getS c8 (tb + 38 * (8 * L)) (2 * L) = getS t7 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc_eq],
        hLLLD_t7, hLLLR_t7]
  have hmem_cmp_t4 : MemExcept t4 cmp (BlockLLLMod bBase mBase k L sb tb) :=
    ((MemExcept.of_mem_eq hmu12_t4 _).trans (hmemt5.mono fun _ ha => blll_mulsMod_to_blockLLLMod (by omega) ha)).trans
      ((MemExcept.of_mem_eq hmv7_t5 _).trans ((MemExcept.of_memOnlyIn hmemt6 fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((MemExcept.of_mem_eq hmw9_t6 _).trans ((MemExcept.of_memOnlyIn hmemt7 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))).trans (MemExcept.of_mem_eq (hmemcmp.trans hmc_eq) _)))))
  have h64_cmp : rdW cmp (sb + 64) = BitVec.ofNat 64 i := by
    rw [show rdW cmp (sb + 64) = rdW t7 (sb + 64) by simp [rdW, MachineState.getMem, hmemcmp, hmc_eq],
        hmemt7.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW w9 (sb + 64) = rdW t6 (sb + 64) by simp [rdW, MachineState.getMem, hmw9_t6],
        hmemt6.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW v7 (sb + 64) = rdW t5 (sb + 64) by simp [rdW, MachineState.getMem, hmv7_t5],
        hmemt5 (sb + 64) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h|h <;> omega),
        show rdW u12 (sb + 64) = rdW t4 (sb + 64) by simp [rdW, MachineState.getMem, hmu12_t4]]
    exact h64_t4
  have htone_cmp : getS cmp (tb + 30 * (8 * L)) L = 1 := by
    have htone_lt := h_tone.lt_pow64
    rw [show getS cmp (tb + 30 * (8 * L)) L = getS t4 (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_cmp_t4 (tb + 30 * (8 * L) + 8 * l) (by omega) (by simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange]; rcases hb_tb with h|h <;> rcases hm_tb with h'|h' <;> rcases htb_hdr with h''|h'' <;> omega), htone_t4]
  have hB_cmp : readB cmp bBase k = B := by
    funext r c
    have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW cmp (bAddr bBase k r.val c.val)).toInt = _
    rw [show rdW cmp (bAddr bBase k r.val c.val) = rdW t7 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmemcmp, hmc_eq],
        hmemt7.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW w9 (bAddr bBase k r.val c.val) = rdW t6 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmw9_t6],
        hmemt6.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW v7 (bAddr bBase k r.val c.val) = rdW t5 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmv7_t5],
        hmemt5 (bAddr bBase k r.val c.val) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h|h <;> rcases hb_hdr with h'|h' <;> omega),
        show rdW u12 (bAddr bBase k r.val c.val) = rdW t4 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmu12_t4]]
    exact congrFun (congrFun hB_t4 r) c
  have hM_cmp : ∀ r c, r < k → c ≤ r → getS cmp (triAddr mBase L r c) L = minorB G c r c := fun r c hr hc => by
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hge := triAddr_ge mBase L r c
    have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
      rwa [show k * (k + 1) / 2 * (8 * L) = 8 * (k * (k + 1) / 2 * L) by ring]
    rw [show getS cmp (triAddr mBase L r c) L = getS t4 (triAddr mBase L r c) L from getS_congr fun l hl => by
      rw [show rdW cmp (triAddr mBase L r c + 8 * l) = rdW t7 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmemcmp, hmc_eq],
          hmemt7.rdW_eq (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
          show rdW w9 (triAddr mBase L r c + 8 * l) = rdW t6 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmw9_t6],
          hmemt6.rdW_eq (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
          show rdW v7 (triAddr mBase L r c + 8 * l) = rdW t5 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 (triAddr mBase L r c + 8 * l) (by omega) (by rintro (h'|h'|h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hm_tb with h|h <;> rcases hm_hdr with h'|h' <;> omega),
          show rdW u12 (triAddr mBase L r c + 8 * l) = rdW t4 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmu12_t4]]]
    exact hM_t4 r c hr hc
  have r_p2 :=
    ((((GuardedRunsLe.of_exact (((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)).thenDo rt5).thenDo
      ((GuardedRunsLe.of_exact ((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7)).thenDo rt6)).thenDo
      (((GuardedRunsLe.of_exact ((((((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6).thenDo rw7).thenDo rw8).thenDo rw9)).thenDo rt7).thenDo
        ((GuardedRunsLe.of_exact (((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8)).thenDo rcmp)))
  exact ⟨cmp, r_p2.mono (by simp only [cBlllLov2]; omega) (by simp only [instructionCycles, cBlllLov2]; omega),
    hpccmp, hcs_cmp, hmem_cmp_t4, hx10_cmp', h64_cmp, htone_cmp, hB_cmp, hM_cmp⟩

/-- Lovász test + swap/Bareiss/increment step (`1073..1206`) for window `[a, c)` with `a < i < c`. -/
private theorem blll_lov_step {regions : MemoryRegions} {bBase mBase k L sb tb a c i : Nat}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (h264 : BufOk regions (sb + 264) 1 false)
    (hL30 : L = 30) (hai : a < i) (hic : i < c) (hck : c ≤ k) (hk33 : k ≤ 33)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1073))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 99)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h64 : rdW s (sb + 64) = BitVec.ofNat 64 i)
    (h264_v : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hlat : SameRowLat B0 (readB s bBase k))
    (hdsq : (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 59)
    (hbd : BlllBdBounds (readB s bBase k))
    (hred : ∀ r (hr : r ≤ i), ∀ l, l < r →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hlov : ∀ t, a + 1 ≤ t → t < i →
      (99 : Int) * bD (gramMat (readB s bBase k)) t ^ 2 -
        (100 : Int) * minorB (gramMat (readB s bBase k)) (t - 1) t (t - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat (readB s bBase k)) (t + 1) * bD (gramMat (readB s bBase k)) (t - 1)))
    (hrows : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108)
    (hM : ∀ r c, r < k → c ≤ r →
      getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) :
    ∃ (sf : State) (swapped : Bool) (i' : Nat),
      GuardedRunsLe regions s sf (cBlllLov k L) (cBlllLov k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1065) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (BlockLLLMod bBase mBase k L sb tb) ∧
      a + 1 ≤ i' ∧ i' ≤ c ∧
      rdW sf (sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sf bBase k r col = readB s bBase k r col) ∧
      SameRowLat B0 (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
      BlllBdBounds (readB sf bBase k) ∧
      (∀ r (hr : r < i'), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ t, a + 1 ≤ t → t < i' →
        (99 : Int) * bD (gramMat (readB sf bBase k)) t ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (t + 1) * bD (gramMat (readB sf bBase k)) (t - 1))) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
      (∀ r c, r < k → c ≤ r →
        getS sf (triAddr mBase L r c) L = minorB (gramMat (readB sf bBase k)) c r c) ∧
      (if swapped then
          i' = max (a + 1) (i - 1) ∧
          (100 : Int) * lllPhi (gramMat (readB sf bBase k)) < (99 : Int) * lllPhi (gramMat (readB s bBase k)) ∧
          readB sf bBase k = rowSwap (readB s bBase k) ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ∧
          (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤
            max (gsSqQ (readB s bBase k) (i - 1) (by omega)) (gsSqQ (readB s bBase k) t ht))
       else
          i' = i + 1 ∧ readB sf bBase k = readB s bBase k) := by
  have hi1 : 1 ≤ i := by omega
  have hik : i < k := by omega
  let B := readB s bBase k
  let G := gramMat B
  let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
  let rhsV : Int := (99 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have h264r := h264.word (show 0 < 1 by decide)
  have hk20 : k < 2 ^ 20 := by omega
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  obtain ⟨t4, rt4_p1, hpct4, hcs_t4, hmem_t4_s, h64_t4, htone_t4, hB_t4, hM_t4, hLLLD_t4, hLLLR1⟩ :=
    blll_lov_part1 hb hm h_ta h_tb h_sa h_sb h_tone h_tdm h_llld h_lllr hhdr hL30 hi1 hik hk33
      hb_tb hb_hdr hm_tb hm_hdr htb_hdr hpc hx5 hx9 hx18 hx21 hx22 hx24 hx25 hx26 h64 htone hdet hbd hrows hM
  obtain ⟨cmp, rcmp_p2, hpccmp, hcs_cmp_t4, hmem_cmp_t4, hx10_cmp', h64_cmp, htone_cmp, hB_cmp, hM_cmp⟩ :=
    blll_lov_part2 hb hm h_ta h_tb h_sa h_sb h_tone h_llld h_lllr hhdr hL30 hi1 hik hk33
      hb_tb hb_hdr hm_tb hm_hdr htb_hdr hpct4
      ((hcs_t4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_t4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_t4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_t4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_t4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs_t4 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      h64_t4 htone_t4 hB_t4 hdet hbd hrows hM_t4 hLLLD_t4 hLLLR1
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 =>
    (hcs_cmp_t4 r hr h1).trans (hcs_t4 r hr h1)
  have hmem_cmp_s : MemExcept s cmp (BlockLLLMod bBase mBase k L sb tb) := hmem_t4_s.trans hmem_cmp_t4
  have r_pre_all := rt4_p1.thenDo rcmp_p2
  have h21_cmp := (hcs_cmp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h264_cmp : rdW cmp (sb + 264) = BitVec.ofNat 64 a := by
    rw [hmem_cmp_s (sb + 264) (by have := h264.lt_pow64; omega) (by simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange]; rcases hb_hdr with h|h <;> rcases hm_hdr with h'|h' <;> rcases htb_hdr with h''|h'' <;> omega)]
    exact h264_v
  by_cases hfail : lhsV < rhsV
  · -- Swap branch: 1176..1193, bareiss_gs (1194), 1195..1202
    have hslt_t : (cmp.getReg .x10).slt 0#64 = true := by rw [hx10_cmp', ite_eq_left hfail]; decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1176) (target := 1177) (by omega) hpccmp dec_1176 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_t]; simp only [not_true_eq_false, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1176))
    have hcs_b1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b1.getReg r = s.getReg r := fun r hr h1 => (hrb1 r).trans (hcs_cmp r hr h1)
    obtain ⟨x1, rx1, hpcx1, hmx1, hx5_x1, hrx1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1177) (addr := sb + 64) (by omega) hpcb1 dec_1177 (by rw [(hcs_b1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    have h64_x1 : x1.getReg .x5 = BitVec.ofNat 64 i := hx5_x1.trans (by simp [rdW, MachineState.getMem, hmb1]; exact h64_cmp)
    obtain ⟨x2, rx2, hpcx2, hmx2, hx6_x2, hrx2⟩ := step_alu_ex (regions := regions) (s := x1) (idx := 1178) (rd := .x6) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcx1 dec_1178 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h64_x1, blll_add_4095_eq hi1 (by omega)]) (by decide)
    obtain ⟨x3, rx3, hpcx3, hmx3, hx7_x3, hrx3⟩ := step_alu_ex (regions := regions) (s := x2) (idx := 1179) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpcx2 dec_1179 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx2 .x5 (by decide)).trans h64_x1, (hrx2 .x27 (by decide)).trans ((hrx1 .x27 (by decide)).trans ((hcs_b1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨x4, rx4, hpcx4, hmx4, hx7_x4, hrx4⟩ := step_alu_ex (regions := regions) (s := x3) (idx := 1180) (rd := .x7) (val := BitVec.ofNat 64 (bBase + i * (8 * k))) (by omega) hpcx3 dec_1180 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx3 .x19 (by decide)).trans ((hrx2 .x19 (by decide)).trans ((hrx1 .x19 (by decide)).trans ((hcs_b1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))), hx7_x3, bv64_add]) (by decide)
    obtain ⟨x5, rx5, hpcx5, hmx5, hx28_x5, hrx5⟩ := step_alu_ex (regions := regions) (s := x4) (idx := 1181) (rd := .x28) (val := BitVec.ofNat 64 ((i - 1) * (8 * k))) (by omega) hpcx4 dec_1181 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx4 .x6 (by decide)).trans ((hrx3 .x6 (by decide)).trans hx6_x2), (hrx4 .x27 (by decide)).trans ((hrx3 .x27 (by decide)).trans ((hrx2 .x27 (by decide)).trans ((hrx1 .x27 (by decide)).trans ((hcs_b1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨x6, rx6, hpcx6, hmx6, hx28_x6, hrx6⟩ := step_alu_ex (regions := regions) (s := x5) (idx := 1182) (rd := .x28) (val := BitVec.ofNat 64 (bBase + (i - 1) * (8 * k))) (by omega) hpcx5 dec_1182 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx5 .x19 (by decide)).trans ((hrx4 .x19 (by decide)).trans ((hrx3 .x19 (by decide)).trans ((hrx2 .x19 (by decide)).trans ((hrx1 .x19 (by decide)).trans ((hcs_b1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))))), hx28_x5, bv64_add]) (by decide)
    obtain ⟨x7, rx7, hpcx7, hmx7, hx29_x7, hrx7⟩ := step_alu_ex (regions := regions) (s := x6) (idx := 1183) (rd := .x29) (val := 0#64) (by omega) hpcx6 dec_1183 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hmx7_cmp : x7.mem = cmp.mem := hmx7.trans (hmx6.trans (hmx5.trans (hmx4.trans (hmx3.trans (hmx2.trans (hmx1.trans hmb1))))))
    obtain ⟨sw, rsw, hpcsw, hregsw, hmemsw, hBsw⟩ :=
      blll_sw_loop (B0 := B) hb hi1 hik hk20 k 0 x7 (by omega)
        (by have : readB x7 bBase k = readB cmp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmx7_cmp]
            rw [this, hB_cmp]; funext r c; simp only [Nat.not_lt_zero, ite_false]; rfl) hpcx7
        ((hrx7 .x7 (by decide)).trans ((hrx6 .x7 (by decide)).trans ((hrx5 .x7 (by decide)).trans hx7_x4)))
        ((hrx7 .x8 (by decide)).trans ((hrx6 .x8 (by decide)).trans ((hrx5 .x8 (by decide)).trans ((hrx4 .x8 (by decide)).trans ((hrx3 .x8 (by decide)).trans ((hrx2 .x8 (by decide)).trans ((hrx1 .x8 (by decide)).trans ((hcs_b1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))))))))
        ((hrx7 .x28 (by decide)).trans hx28_x6) hx29_x7
    have hcs_sw : ∀ r, IsCalleeSaved r → r ≠ .x1 → sw.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregsw r hr h1).trans ((hrx7 r hn.2.2.2.2).trans ((hrx6 r hn.2.2.2.1).trans ((hrx5 r hn.2.2.2.1).trans ((hrx4 r hn.2.2.1).trans ((hrx3 r hn.2.2.1).trans ((hrx2 r hn.2.1).trans ((hrx1 r hn.1).trans (hcs_b1 r hr h1))))))))
    -- 1194: bareiss_gs
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
    have hne_ij : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hdet' : (Matrix.of B').det = -(Matrix.of B).det := det_rowSwap B hne_ij
    have hgs' : ∀ t (ht : t < k), gsSqQ B' t ht ≤ (2 : ℚ) ^ 59 := fun t ht =>
      (gsSqQ_rowSwap_adj_le B hdet hi1 hik (delta_num := 99) (delta_den := 100) (by decide) (by decide) hfail ht).trans
        (max_le (hgs (i - 1) (by omega)) (hgs t ht))
    have hbd' : BlllBdBounds B' :=
      hbd.of_bD_le (blll_bD_rowSwap_le B hdet hi1 hik hfail)
    have hrows' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ (2 : ℚ) ^ 108 := fun r hr => by
      let idx : Fin k := Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨r, hr⟩
      have h := hrows idx.val idx.isLt
      simpa [rowSqQ, gsDot, B', rowSwap, idx] using h
    have hrows122' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ (2 : ℚ) ^ 125 := fun r hr => (hrows' r hr).trans (by norm_num)
    have hbnds' := blll_bareiss_bounds B' (by rw [hdet']; exact neg_ne_zero.mpr hdet) hk33 hbd' hrows122'
    obtain ⟨bc, rbc, hpcbc, hmbc, hx1_bc, hrbc⟩ := step_jal_ex (regions := regions) (s := sw) (idx := 1194) (target := lbl_bareiss_gs) (by omega) hpcsw dec_1194 (pc_jal_bwd (off := 2095468) (by decide) (by decide) (by omega) (by simp [lbl_bareiss_gs])) (by decide)
    have hB_bc : readB bc bBase k = B' := by
      have : readB bc bBase k = readB sw bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmbc]
      exact this.trans hBsw
    have htone_bc : getS bc (tb + 30 * (8 * L)) L = 1 := by
      have htone_lt := h_tone.lt_pow64
      rw [show getS bc (tb + 30 * (8 * L)) L = getS cmp (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
        rw [show rdW bc (tb + 30 * (8 * L) + 8 * l) = rdW sw (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmbc],
            hmemsw.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
        simp [rdW, MachineState.getMem, hmx7_cmp], htone_cmp]
    obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, hM_bar⟩ :=
      run_bareiss_gs hb.toRead hm h_ta h_tb h_tq (h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
        h_sa h_sb h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL2 hL49 hk20 (by omega)
        (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (hb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hb_m
        (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL30] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (by rw [hB_bc, hdet']; exact neg_ne_zero.mpr hdet) htone_bc
        (by rw [hB_bc, hL30]; exact hbnds'.1) (by rw [hB_bc, hL30]; exact hbnds'.2)
        hpcbc hx1_bc
        ((hrbc .x8 (by decide)).trans ((hcs_sw .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))
        ((hrbc .x9 (by decide)).trans ((hcs_sw .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))
        ((hrbc .x18 (by decide)).trans ((hcs_sw .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))
        ((hrbc .x19 (by decide)).trans ((hcs_sw .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))
        ((hrbc .x21 (by decide)).trans ((hcs_sw .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
        ((hrbc .x22 (by decide)).trans ((hcs_sw .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))
        ((hrbc .x24 (by decide)).trans ((hcs_sw .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24))
        ((hrbc .x27 (by decide)).trans ((hcs_sw .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27))
    have hcs_bar : ∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = s.getReg r := fun r hr h1 =>
      (hreg_bar r hr).trans ((hrbc r h1).trans (hcs_sw r hr h1))
    have h21_bar := (hcs_bar .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have hnot_bar_64 : ¬BareissMod mBase k L sb tb (sb + 64) := by
      simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
    have hnot_bar_264 : ¬BareissMod mBase k L sb tb (sb + 264) := by
      simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
    have h64_bar : rdW bar (sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem_bar (sb + 64) (by omega) hnot_bar_64, show rdW bc (sb + 64) = rdW sw (sb + 64) by simp [rdW, MachineState.getMem, hmbc],
          hmemsw.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          show rdW x7 (sb + 64) = rdW cmp (sb + 64) by simp [rdW, MachineState.getMem, hmx7_cmp], h64_cmp]
    have h264_lt : sb + 264 + 8 ≤ 2 ^ 64 := by have := h264.lt_pow64; omega
    have h264_bar : rdW bar (sb + 264) = BitVec.ofNat 64 a := by
      rw [hmem_bar (sb + 264) (by omega) hnot_bar_264, show rdW bc (sb + 264) = rdW sw (sb + 264) by simp [rdW, MachineState.getMem, hmbc],
          hmemsw.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          show rdW x7 (sb + 264) = rdW cmp (sb + 264) by simp [rdW, MachineState.getMem, hmx7_cmp], h264_cmp]
    -- 1195..1202: i' = max (a + 1) (i - 1), j 1065
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := bar) (idx := 1195) (addr := sb + 64) (by omega) hpc_bar dec_1195 (by rw [h21_bar, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1196) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcn1 dec_1196 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h64_bar, blll_add_4095_eq hi1 (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hmn3, hx6_n3, hrn3⟩ := step_ld_ex (regions := regions) (s := n2) (idx := 1197) (addr := sb + 264) (by omega) hpcn2 dec_1197 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_bar), show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2 (by decide)
    obtain ⟨n4, rn4, hpcn4, hmn4, hx6_n4, hrn4⟩ := step_alu_ex (regions := regions) (s := n3) (idx := 1198) (rd := .x6) (val := BitVec.ofNat 64 (a + 1)) (by omega) hpcn3 dec_1198 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_n3, show rdW n2 (sb + 264) = rdW bar (sb + 264) by simp [rdW, MachineState.getMem, hmn2, hmn1], h264_bar, bv64_add_one (by omega)]) (by decide)
    have hmn4_bar : n4.mem = bar.mem := hmn4.trans (hmn3.trans (hmn2.trans hmn1))
    have hx5_n4 : n4.getReg .x5 = BitVec.ofNat 64 (i - 1) := (hrn4 .x5 (by decide)).trans ((hrn3 .x5 (by decide)).trans hx5_n2)
    have hset : ∃ n5 : State, GuardedRunsLe regions n4 n5 2 2 ∧ n5.pc = BitVec.ofNat 64 (4096 + 4 * 1201) ∧
        n5.mem = bar.mem ∧ n5.getReg .x5 = BitVec.ofNat 64 (max (a + 1) (i - 1)) ∧
        (∀ r, r ≠ .x5 → n5.getReg r = n4.getReg r) := by
      by_cases hge : a + 1 ≤ i - 1
      · obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := n4) (idx := 1199) (target := 1201) (by omega) hpcn4 dec_1199 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx5_n4, hx6_n4, blll_bge_true_nat hge (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpcn4]
              rw [show (8 : BitVec 13) = BitVec.ofNat 13 8 from rfl]
              exact congrArg n4.setPC (pc_branch_fwd (idx := 1199) (target := 1201) (off := 8) (by decide) (by decide)))
        exact ⟨f1, (GuardedRunsLe.of_exact rf1).mono (by omega) (by omega), hpcf1, hmf1.trans hmn4_bar,
          by rw [hrf1 .x5, hx5_n4, max_eq_right hge], fun r _ => hrf1 r⟩
      · have hlt : i - 1 < a + 1 := by omega
        obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := n4) (idx := 1199) (target := 1200) (by omega) hpcn4 dec_1199 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx5_n4, hx6_n4, blll_bge_false_nat hlt (by omega)]; simp only [not_true_eq_false, ite_false, hpcn4]; exact congrArg n4.setPC (pc_add4 1199))
        obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1200) (rd := .x5) (val := BitVec.ofNat 64 (a + 1)) (by omega) hpcf1 dec_1200 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf1 .x6).trans hx6_n4, sext12_zero, BitVec.add_zero]) (by decide)
        exact ⟨f2, (GuardedRunsLe.of_exact (rf1.thenDo rf2)).mono (by omega) (by simp only [instructionCycles]; omega), hpcf2, hmf2.trans (hmf1.trans hmn4_bar),
          by rw [hx5_f2, max_eq_left (by omega)], fun r hr => (hrf2 r hr).trans (hrf1 r)⟩
    obtain ⟨n5, rn5, hpcn5, hmn5_bar, hx5_n5, hrn5⟩ := hset
    obtain ⟨n6, rn6, hpcn6, hwrn6, hfrn6, hrn6⟩ := step_sd_ex (regions := regions) (s := n5) (idx := 1201) (addr := sb + 64) (by omega) hpcn5 dec_1201 (by rw [(hrn5 .x21 (by decide)).trans ((hrn4 .x21 (by decide)).trans ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_bar)))), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
    obtain ⟨n7, rn7, hpcn7, hmn7, hrn7⟩ := step_j_ex (regions := regions) (s := n6) (idx := 1202) (target := 1065) (by omega) hpcn6 dec_1202 (pc_jal_bwd (off := 2096604) (by decide) (by decide) (by omega) (by decide))
    have hB_bar : readB bar bBase k = B' := by
      funext r c
      have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      change (rdW bar _).toInt = _
      rw [hmem_bar (bAddr bBase k r.val c.val) (by omega) (blll_not_bareissMod_b hb_m hb_tb hb_hdr r.isLt c.isLt)]
      exact congrFun (congrFun hB_bc r) c
    have hB'_n7 : readB n7 bBase k = B' := by
      funext r c
      have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      change (rdW n7 _).toInt = _
      rw [show rdW n7 (bAddr bBase k r.val c.val) = rdW n6 (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmn7],
          hfrn6 (bAddr bBase k r.val c.val) (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)),
          show rdW n5 (bAddr bBase k r.val c.val) = rdW bar (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hmn5_bar]]
      exact congrFun (congrFun hB_bar r) c
    have hsw_lt : ∀ u : Fin k, u.val < i - 1 → Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ u = u := fun u hu =>
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hred' : ∀ r (hr : r < max (a + 1) (i - 1)), ∀ l, l < r →
        2 * |minorB (gramMat B') l r l| ≤ bD (gramMat B') (l + 1) := fun r hr l hl => by
      by_cases hlt : r < i - 1
      · have hminor_eq : minorB (gramMat B') l r l = minorB (gramMat B) l r l := by
          simp only [minorB, (show l ≤ k by omega), (show r < k by omega), (show l < k by omega), and_self, dite_true]
          congr 1; ext x y
          simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
          rw [hsw_lt _ (by split_ifs <;> dsimp <;> omega), hsw_lt _ (by split_ifs <;> dsimp <;> omega)]
        rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
        exact hred r (by omega) l hl
      · -- Case `r = a < i` when `i = a + 1`: `r = i - 1` was swapped with `i`, WAIT:
        -- Here `max (a + 1) (i - 1) = a + 1`, so `r ≤ a`, meaning `r = a` and `i = a + 1`.
        -- Both row `a` and row `a + 1` were ALREADY size-reduced against all `l < a` by `sr_row`!
        have hr_eq : r = i - 1 := by omega
        subst hr_eq
        have hminor_eq : minorB (gramMat B') l (i - 1) l = minorB (gramMat B) l i l := by
          simp only [minorB, (show l ≤ k by omega), (show i - 1 < k by omega), (show i < k by omega), (show l < k by omega), and_self, dite_true]
          congr 1; ext x y
          simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
          have h1 : Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩
              (if h : x.val < l then ⟨x.val, by omega⟩ else ⟨i - 1, by omega⟩) =
              if h : x.val < l then ⟨x.val, by omega⟩ else ⟨i, hik⟩ := by
            split_ifs with hx
            · exact hsw_lt _ (by dsimp; omega)
            · simp
          have h2 : Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩
              (if h : y.val < l then ⟨y.val, by omega⟩ else ⟨l, by omega⟩) =
              if h : y.val < l then ⟨y.val, by omega⟩ else ⟨l, by omega⟩ := by
            split_ifs with hy
            · exact hsw_lt _ (by dsimp; omega)
            · exact hsw_lt _ (by dsimp; omega)
          rw [h1, h2]
        rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
        exact hred i le_rfl l (by omega)
    have hlov' : ∀ t, a + 1 ≤ t → t < max (a + 1) (i - 1) →
        (99 : Int) * bD (gramMat B') t ^ 2 - (100 : Int) * minorB (gramMat B') (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B') (t + 1) * bD (gramMat B') (t - 1)) := fun t ht1 ht2 => by
      have ht_lt : t < i - 1 := by omega
      have hminor_eq : minorB (gramMat B') (t - 1) t (t - 1) = minorB (gramMat B) (t - 1) t (t - 1) := by
        simp only [minorB, (show t - 1 ≤ k by omega), (show t < k by omega), (show t - 1 < k by omega), and_self, dite_true]
        congr 1; ext x y
        simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
        rw [hsw_lt _ (by split_ifs <;> dsimp <;> omega), hsw_lt _ (by split_ifs <;> dsimp <;> omega)]
      rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
      exact hlov t ht1 (by omega)
    have hmem_n7_cmp : MemExcept cmp n7 (BlockLLLMod bBase mBase k L sb tb) :=
      (MemExcept.of_mem_eq hmx7_cmp _).trans ((MemExcept.of_memOnlyIn hmemsw fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
        ((MemExcept.of_mem_eq hmbc _).trans ((hmem_bar.mono fun _ ha => blll_bareissMod_to_blockLLLMod ha).trans
          ((MemExcept.of_mem_eq hmn5_bar _).trans (fun a ha hn => by
            rw [show rdW n7 a = rdW n6 a by simp [rdW, MachineState.getMem, hmn7], hfrn6 a ha (by
              simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange] at hn; omega)])))))
    have hcs_n7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n7.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn7 r).trans ((hrn6 r).trans ((hrn5 r hn.1).trans ((hrn4 r hn.2).trans ((hrn3 r hn.2).trans ((hrn2 r hn.1).trans ((hrn1 r hn.1).trans (hcs_bar r hr h1)))))))
    have hbar_def : 20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
        bmISum k 0 k * (32 + 8 * L) +
        bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) = cBlllBareiss k L := rfl
    have r_tail := (((((GuardedRunsLe.of_exact (((((((rb1.thenDo rx1).thenDo rx2).thenDo rx3).thenDo rx4).thenDo rx5).thenDo rx6).thenDo rx7)).thenDo rsw).thenDo
      (GuardedRunsLe.of_exact rbc)).thenDo rbar).thenDo
      (GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4))).thenDo (rn5.thenDo (GuardedRunsLe.of_exact (rn6.thenDo rn7)))
    refine ⟨n7, true, max (a + 1) (i - 1),
      (r_pre_all.thenDo r_tail).mono (by rw [hbar_def]; simp only [cBlllLov]; omega) (by rw [hbar_def]; simp only [instructionCycles, cBlllLov]; omega),
      hpcn7, hcs_n7, hmem_cmp_s.trans hmem_n7_cmp, le_max_left _ _, by omega,
      by rw [show rdW n7 (sb + 64) = rdW n6 (sb + 64) by simp [rdW, MachineState.getMem, hmn7], hwrn6, hx5_n5],
      by
        have htone_lt := h_tone.lt_pow64
        rw [show getS n7 (tb + 30 * (8 * L)) L = getS bar (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
              rw [show rdW n7 (tb + 30 * (8 * L) + 8 * l) = rdW n6 (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmn7],
                  hfrn6 (tb + 30 * (8 * L) + 8 * l) (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)),
                  show rdW n5 (tb + 30 * (8 * L) + 8 * l) = rdW bar (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmn5_bar]],
            show getS bar (tb + 30 * (8 * L)) L = getS bc (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_bar (tb + 30 * (8 * L) + 8 * l) (by omega) (by
              simp only [BareissMod, BareissHdr, InRange]; rcases hm_tb with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega), htone_bc],
      fun r hr col => by
        rw [hB'_n7]
        change B ((Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hik⟩) r) col = B r col
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)],
      by rw [hB'_n7]; exact sameRowLat_trans hlat (sameRowLat_rowSwap B _ _),
      by rw [hB'_n7, hdet', neg_sq]; exact hdsq,
      by rw [hB'_n7, hdet']; exact neg_ne_zero.mpr hdet,
      by rw [hB'_n7]; exact hgs', by rw [hB'_n7]; exact hbd', by rw [hB'_n7]; exact hred', by rw [hB'_n7]; exact hlov', by rw [hB'_n7]; exact hrows',
      fun r col hr hcol => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
        have hge := triAddr_ge mBase L r col
        have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
          have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
        rw [show getS n7 _ L = getS bar _ L from getS_congr fun l hl => by
              rw [show rdW n7 (triAddr mBase L r col + 8 * l) = rdW n6 (triAddr mBase L r col + 8 * l) by simp [rdW, MachineState.getMem, hmn7],
                  hfrn6 (triAddr mBase L r col + 8 * l) (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)),
                  show rdW n5 (triAddr mBase L r col + 8 * l) = rdW bar (triAddr mBase L r col + 8 * l) by simp [rdW, MachineState.getMem, hmn5_bar]],
            hM_bar r col hr hcol, hB_bc, hB'_n7],
      by simp only [ite_true]; exact ⟨trivial, by rw [hB'_n7]; exact lll_swap_decreases_phi B hdet hi1 hik (delta_num := 99) (delta_den := 100) (by decide) hfail, hB'_n7, fun t ht => by rw [hB'_n7]; exact gsSqQ_rowSwap_adj_le B hdet hi1 hik (delta_num := 99) (delta_den := 100) (by decide) (by decide) hfail ht⟩⟩
  · -- No-swap branch: 1176 -> 1203..1206 (i' = i + 1)
    have hslt_f : (cmp.getReg .x10).slt 0#64 = false := by
      rw [hx10_cmp', ite_eq_right hfail]; split_ifs <;> decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1176) (target := 1203) (by omega) hpccmp dec_1176 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccmp]
          rw [show (108 : BitVec 13) = BitVec.ofNat 13 108 from rfl]
          exact congrArg cmp.setPC (pc_branch_fwd (idx := 1176) (target := 1203) (off := 108) (by decide) (by decide)))
    have h21_b1 := (hrb1 .x21).trans h21_cmp
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1203) (addr := sb + 64) (by omega) hpcb1 dec_1203 (by rw [h21_b1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1204) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcn1 dec_1204 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, show rdW b1 (sb + 64) = rdW cmp (sb + 64) by simp [rdW, MachineState.getMem, hmb1], h64_cmp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 1205) (addr := sb + 64) (by omega) hpcn2 dec_1205 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_b1), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 1206) (target := 1065) (by omega) hpcn3 dec_1206 (pc_jal_bwd (off := 2096588) (by decide) (by decide) (by omega) (by decide))
    have hmem_n4_cmp : MemExcept cmp n4 (fun a => a = sb + 64) := fun a ha hn => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfrn3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmn2, hmn1, hmb1]
    have hB_n4 : readB n4 bBase k = B := by
      funext r c
      have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      change (rdW n4 _).toInt = _
      rw [hmem_n4_cmp _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
      exact congrFun (congrFun hB_cmp r) c
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h5).trans ((hrn1 r h5).trans ((hrb1 r).trans (hcs_cmp r hr h1)))))
    have hlov_i : (99 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2 ≤
        (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by dsimp only [lhsV, rhsV] at hfail; omega
    refine ⟨n4, false, i + 1,
      (r_pre_all.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4))).mono (by simp only [cBlllLov]; omega) (by simp only [instructionCycles, cBlllLov]; omega),
      hpcn4, hcs_n4, hmem_cmp_s.trans (hmem_n4_cmp.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))),
      by omega, by omega,
      by rw [show rdW n4 (sb + 64) = rdW n3 (sb + 64) by simp [rdW, MachineState.getMem, hmn4], hwrn3, hx5_n2],
      by rw [show getS n4 _ L = getS cmp _ L from getS_congr fun l hl => hmem_n4_cmp _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone_cmp],
      fun r _ col => by rw [hB_n4],
      by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4],
      fun r hr l hl => by rw [hB_n4]; exact hred r (by omega) l hl,
      fun t ht1 ht2 => by
        rw [hB_n4]
        by_cases hti : t = i
        · subst t; exact hlov_i
        · exact hlov t ht1 (by omega),
      by rwa [hB_n4],
      fun r col hr hcol => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
        have hge := triAddr_ge mBase L r col
        have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
          have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
        rw [show getS n4 _ L = getS cmp _ L from getS_congr fun l hl =>
              hmem_n4_cmp _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)),
            hB_n4]
        exact hM_cmp r col hr hcol,
      by simp only [Bool.false_eq_true, ite_false]; exact ⟨trivial, hB_n4⟩⟩

set_option maxHeartbeats 800000 in
/-- Main `block_lll` loop (`1065..1207`), structurally recursive on `fuel ≥ 2 * (2149488 - swaps) + (c - i)`. -/
private theorem block_lll_lp_loop {regions : MemoryRegions} {bBase mBase k L sb tb a c : Nat}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (h264 : BufOk regions (sb + 264) 1 false)
    (h272 : BufOk regions (sb + 272) 1 false)
    (h376 : BufOk regions (sb + 376) 1 true)
    (h384 : BufOk regions (sb + 384) 1 true)
    (hL30 : L = 30) (hac : a < c) (hck : c ≤ k) (hk33 : k ≤ 33)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hphi0 : lllPhi (gramMat B0) ≤ 2 ^ 31152)
    {M_gs : ℚ} (hM_gs_nn : 0 ≤ M_gs) (hM_gs_le : M_gs ≤ (2 : ℚ) ^ 59)
    (hwin : ∀ (B : Fin k → Fin k → Int) (i : Nat) (hi : i < c),
      SameRowLat B0 B →
      HermiteSVP.Compose.UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B)ᵀ a c →
      (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) →
      BlllBdBounds B →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, B r col = B0 r col) →
      (∀ r (hr : r < k), a ≤ r → r < c →
        rowSqQ B r hr ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs ∨
        ∀ col : Fin k, B ⟨r, hr⟩ col = B0 ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ t, a + 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat B) t ^ 2 -
          (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      SrRowCert B i (by omega)) :
    ∀ (fuel i swaps : Nat) (s : State),
      a ≤ i → i ≤ c →
      (100 : Int) ^ swaps * lllPhi (gramMat (readB s bBase k)) ≤ (99 : Int) ^ swaps * lllPhi (gramMat B0) →
      swaps ≤ 2149488 →
      2 * (2149488 - swaps) + (c - i) ≤ fuel →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1065) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x25 = BitVec.ofNat 64 99 →
      s.getReg .x26 = BitVec.ofNat 64 100 →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 64) = BitVec.ofNat 64 i →
      rdW s (sb + 264) = BitVec.ofNat 64 a →
      rdW s (sb + 272) = BitVec.ofNat 64 c →
      getS s (tb + 30 * (8 * L)) L = 1 →
      SameRowLat B0 (readB s bBase k) →
      (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 →
      (Matrix.of (readB s bBase k)).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ M_gs) →
      BlllBdBounds (readB s bBase k) →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB s bBase k r col = B0 r col) →
      (∀ r (hr : r < k), a ≤ r → r < c →
        rowSqQ (readB s bBase k) r hr ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs ∨
        ∀ col : Fin k, readB s bBase k ⟨r, hr⟩ col = B0 ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1)) →
      (∀ t, a + 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat (readB s bBase k)) t ^ 2 -
          (100 : Int) * minorB (gramMat (readB s bBase k)) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB s bBase k)) (t + 1) * bD (gramMat (readB s bBase k)) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108) →
      (∀ r col, r < k → col ≤ r →
        getS s (triAddr mBase L r col) L = minorB (gramMat (readB s bBase k)) col r col) →
      HermiteSVP.Compose.UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of (readB s bBase k))ᵀ a c →
      ∃ sf : State, GuardedRunsLe regions s sf (3 + fuel * cBlllIter k L) (3 + fuel * cBlllIter k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1207) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (BlockLLLMod bBase mBase k L sb tb) ∧
        getS sf (tb + 30 * (8 * L)) L = 1 ∧
        (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sf bBase k r col = readB s bBase k r col) ∧
        SameRowLat B0 (readB sf bBase k) ∧
        (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ M_gs) ∧
        BlllBdBounds (readB sf bBase k) ∧
        (∀ r (hr : r < c), ∀ l, l < r →
          2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
        (∀ t, a + 1 ≤ t → t < c →
          (99 : Int) * bD (gramMat (readB sf bBase k)) t ^ 2 -
            (100 : Int) * minorB (gramMat (readB sf bBase k)) (t - 1) t (t - 1) ^ 2 ≤
            (100 : Int) * (bD (gramMat (readB sf bBase k)) (t + 1) * bD (gramMat (readB sf bBase k)) (t - 1))) ∧
        (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
        (∀ r col, r < k → col ≤ r →
          getS sf (triAddr mBase L r col) L = minorB (gramMat (readB sf bBase k)) col r col) ∧
        HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c ∧
        (∀ M_win : ℚ, (∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (readB s bBase k) t ht ≤ M_win) →
          ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (readB sf bBase k) t ht ≤ M_win) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have h264r := h264.word (show 0 < 1 by decide)
  have h272r := h272.word (show 0 < 1 by decide)
  have h384w := h384.word (show 0 < 1 by decide)
  intro fuel
  induction fuel with
  | zero =>
    intro i swaps s hai hic _ _ hfuel hpc _ _ _ _ hx21 _ _ _ _ _ h64 _ h272_v htone hlat hdsq hdet hgs hbd _ _ hred hlov hrows hM _
    have hi_eq : i = c := by omega
    subst i
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1065) (addr := sb + 64) (by omega) hpc dec_1065 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1066) (addr := sb + 272) (by omega) hpc1 dec_1066 (by rw [(hr1 .x21 (by decide)).trans hx21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1067) (target := 1207) (by omega) hpc2 dec_1067 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h64), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], h272_v, blll_bge_true_nat le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (560 : BitVec 13) = BitVec.ofNat 13 560 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1067) (target := 1207) (off := 560) (by decide) (by decide)))
    have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hBeq : readB s3 bBase k = readB s bBase k := by funext r col; simp [readB, rdW, MachineState.getMem, hmeq]
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
      fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
      MemExcept.of_mem_eq hmeq _,
      by rw [show getS s3 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq], htone],
      fun r _ col => by rw [hBeq],
      by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq],
      fun r col hr hcol => by rw [show getS s3 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq], hBeq]; exact hM r col hr hcol,
      by rw [hBeq]; exact HermiteSVP.Compose.UnimodularOnWindow.refl _ a c,
      fun _ h t ht h1 h2 => by rw [hBeq]; exact h t ht h1 h2⟩
  | succ fuel ih =>
    intro i swaps s hai hic hdec hsw hfuel hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx25 hx26 hx27 h64 h264_v h272_v htone hlat hdsq hdet hgs hbd hpre_out hrows_src hred hlov hrows hM hunim_in
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1065) (addr := sb + 64) (by omega) hpc dec_1065 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1066) (addr := sb + 272) (by omega) hpc1 dec_1066 (by rw [(hr1 .x21 (by decide)).trans hx21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2 (by decide)
    by_cases hdone : i = c
    · subst i
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1067) (target := 1207) (by omega) hpc2 dec_1067 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h64), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], h272_v, blll_bge_true_nat le_rfl (by omega)]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
            rw [show (560 : BitVec 13) = BitVec.ofNat 13 560 from rfl]
            exact congrArg s2.setPC (pc_branch_fwd (idx := 1067) (target := 1207) (off := 560) (by decide) (by decide)))
      have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
      have hBeq : readB s3 bBase k = readB s bBase k := by funext r col; simp [readB, rdW, MachineState.getMem, hmeq]
      refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
        fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
        MemExcept.of_mem_eq hmeq _,
        by rw [show getS s3 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq], htone],
        fun r _ col => by rw [hBeq],
        by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq],
        fun r col hr hcol => by rw [show getS s3 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq], hBeq]; exact hM r col hr hcol,
        by rw [hBeq]; exact HermiteSVP.Compose.UnimodularOnWindow.refl _ a c,
        fun _ h t ht h1 h2 => by rw [hBeq]; exact h t ht h1 h2⟩
    · have hi_lt : i < c := by omega
      have hik : i < k := by omega
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1067) (target := 1068) (by omega) hpc2 dec_1067 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h64), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], h272_v, blll_bge_false_nat hi_lt (by omega)]
            simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1067))
      have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hr3 r).trans ((hr2 r hn.2).trans (hr1 r hn.1))
      -- 1068..1069: sb[384] := i, call sr_row
      obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 1068) (addr := sb + 384) (by omega) hpc3 dec_1068 (by rw [(hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (384 : BitVec 12) = BitVec.ofNat 12 384 from rfl, bv64_add_sext12_nat (off := 384) (by decide)]) h384w.1 h384w.2.1 h384w.2.2
      obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4) (idx := 1069) (target := lbl_sr_row) (by omega) hpc4 dec_1069 (pc_jal_bwd (off := 2096884) (by decide) (by decide) (by omega) (by simp [lbl_sr_row])) (by decide)
      have hmem_s5 : MemExcept s s5 (fun addr => addr = sb + 384) := fun addr ha hn => by
        rw [show rdW s5 addr = rdW s4 addr by simp [rdW, MachineState.getMem, hm5], hfr4 addr ha (by omega)]
        simp [rdW, MachineState.getMem, hm3, hm2, hm1]
      have hB5 : readB s5 bBase k = readB s bBase k := by
        funext r col
        have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt col.isLt
        have hge : bBase ≤ bAddr bBase k r.val col.val := Nat.le_add_right _ _
        change (rdW s5 _).toInt = (rdW s _).toInt
        exact congrArg BitVec.toInt (hmem_s5 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)))
      have h384_5 : rdW s5 (sb + 384) = BitVec.ofNat 64 i := by
        rw [show rdW s5 (sb + 384) = rdW s4 (sb + 384) by simp [rdW, MachineState.getMem, hm5], hwr4,
            (hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h64))]
      have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s.getReg r := fun r hr h1 =>
        (hr5 r h1).trans ((hr4 r).trans (hcs3 r hr h1))
      have hM5 : ∀ r col, r < k → col ≤ r → getS s5 (triAddr mBase L r col) L = minorB (gramMat (readB s5 bBase k)) col r col := fun r col hr hcol => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
        have hge := triAddr_ge mBase L r col
        have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
          have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
        rw [show getS s5 _ L = getS s _ L from getS_congr fun l hl => hmem_s5 _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)), hB5]
        exact hM r col hr hcol
      have hcert5 : SrRowCert (readB s5 bBase k) i hik :=
        hwin (readB s5 bBase k) i hi_lt (by rwa [hB5]) (by rwa [hB5]) (by rwa [hB5]) (by rwa [hB5]) (by rwa [hB5])
          (fun r hr col => by rw [hB5]; exact hpre_out r hr col)
          (fun r hr h1 h2 => by rw [hB5]; exact hrows_src r hr h1 h2)
          (by rwa [hB5]) (by rwa [hB5]) (by rwa [hB5])
      obtain ⟨sr, rsr, hpcsr, hcssr, hmemsr, htonesr, hrows_eqsr, hlatsr, hdsqsr, hdetsr, hgssr, hphisr, hredsr, hm_eqsr, hbD_eqsr, hrowssr, hMsr, hunimsr⟩ :=
        run_sr_row (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
          h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num hhdr h376 h384.toRead
          hL30 hik hk33 (by omega) hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hpc5 hx1_5
          ((hcs5 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs5 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
          ((hcs5 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
          ((hcs5 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
          ((hcs5 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
          h384_5
          (by rw [show getS s5 _ L = getS s _ L from getS_congr fun l hl => hmem_s5 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
          (by rwa [hB5]) (by rwa [hB5]) (by rwa [hB5]) (fun t ht => by rw [hB5]; exact (hgs t ht).trans hM_gs_le) (by rwa [hB5]) (by rwa [hB5])
          hcert5
          (by rwa [hB5]) hM5
      have hgs_sr : ∀ t (ht : t < k), gsSqQ (readB sr bBase k) t ht ≤ M_gs := fun t ht => by
        rw [gsSqQ_eq_bD_div _ hdetsr ht, hbD_eqsr (t + 1) (by omega), hbD_eqsr t (by omega),
            hB5, ← gsSqQ_eq_bD_div _ hdet ht]
        exact hgs t ht
      have hbdsr : BlllBdBounds (readB sr bBase k) :=
        (by rwa [hB5] : BlllBdBounds (readB s5 bBase k)).of_bD_le fun m hm => (hbD_eqsr m hm).le
      have hlovsr : ∀ t, a + 1 ≤ t → t < i →
          (99 : Int) * bD (gramMat (readB sr bBase k)) t ^ 2 -
            (100 : Int) * minorB (gramMat (readB sr bBase k)) (t - 1) t (t - 1) ^ 2 ≤
            (100 : Int) * (bD (gramMat (readB sr bBase k)) (t + 1) * bD (gramMat (readB sr bBase k)) (t - 1)) := by
        intro t ht1 ht2
        rw [hbD_eqsr t (by omega), hbD_eqsr (t + 1) (by omega), hbD_eqsr (t - 1) (by omega),
            hm_eqsr t ht2 (t - 1) (by omega), hB5]
        exact hlov t ht1 ht2
      -- 1070..1072: check i == a
      have hnot_sr_hdr : ∀ off, (off = 64 ∨ off = 264 ∨ off = 272) →
          ¬(SrRowMod bBase mBase k L sb tb (sb + off) ∨ sb + off = sb + 376) := fun off hoff h => by
        rcases h with h | h
        · simp only [SrRowMod, SrRowHdr, SdivHdr, BareissHdr, InRange, hL30] at h hb_hdr hm_hdr htb_hdr
          rcases h with h | h | h | h | h | h | h
          · rcases hb_hdr with h1 | h1 <;> omega
          · rcases hm_hdr with h2 | h2 <;> omega
          · rcases htb_hdr with h3 | h3 <;> omega
          · rcases htb_hdr with h3 | h3 <;> omega
          · rcases htb_hdr with h3 | h3 <;> omega
          · rcases htb_hdr with h3 | h3 <;> omega
          · rcases h with h | h | h | h | h | h <;> first | omega | (rcases h with h | h | h | h <;> omega)
        · omega
      have h64_sr : rdW sr (sb + 64) = BitVec.ofNat 64 i := by
        rw [hmemsr _ (by omega) (hnot_sr_hdr 64 (Or.inl rfl)), hmem_s5 _ (by omega) (by omega)]; exact h64
      have h264_sr : rdW sr (sb + 264) = BitVec.ofNat 64 a := by
        rw [hmemsr _ (by have := h264.lt_pow64; omega) (hnot_sr_hdr 264 (Or.inr (Or.inl rfl))),
            hmem_s5 _ (by have := h264.lt_pow64; omega) (by omega)]; exact h264_v
      have h272_sr : rdW sr (sb + 272) = BitVec.ofNat 64 c := by
        rw [hmemsr _ (by have := h272.lt_pow64; omega) (hnot_sr_hdr 272 (Or.inr (Or.inr rfl))),
            hmem_s5 _ (by have := h272.lt_pow64; omega) (by omega)]; exact h272_v
      have hcs_sr : ∀ r, IsCalleeSaved r → r ≠ .x1 → sr.getReg r = s.getReg r := fun r hr h1 =>
        (hcssr r hr).trans (hcs5 r hr h1)
      have h21_sr := (hcs_sr .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
      obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := sr) (idx := 1070) (addr := sb + 64) (by omega) hpcsr dec_1070 (by rw [h21_sr, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
      obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_ld_ex (regions := regions) (s := c1) (idx := 1071) (addr := sb + 264) (by omega) hpcc1 dec_1071 (by rw [(hrc1 .x21 (by decide)).trans h21_sr, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2 (by decide)
      have hmem_sr_s : MemExcept s sr (BlockLLLMod bBase mBase k L sb tb) :=
        (hmem_s5.mono fun addr ha => by subst ha; simp only [BlockLLLMod, BlockLLLHdr, true_or, or_true]).trans (hmemsr.mono fun _ ha => by rcases ha with ha | rfl; exact srRowMod_to_blockLLLMod ha; simp only [BlockLLLMod, BlockLLLHdr, true_or, or_true])
      have hrows_out_sr : ∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sr bBase k r col = readB s bBase k r col := fun r hr col => by
        rw [hrows_eqsr r (by omega) col, hB5]
      have hpre_out_sr : ∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sr bBase k r col = B0 r col := fun r hr col =>
        (hrows_out_sr r hr col).trans (hpre_out r hr col)
      have hrows_src_sr : ∀ r (hr : r < k), a ≤ r → r < c →
          rowSqQ (readB sr bBase k) r hr ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs ∨
          ∀ col : Fin k, readB sr bBase k ⟨r, hr⟩ col = B0 ⟨r, hr⟩ col := fun r hr h1 h2 => by
        by_cases hri : r = i
        · subst hri
          left
          have hsr_le := rowSqQ_le_of_size_red (readB sr bBase k) hdetsr hM_gs_nn hgs_sr hr
            (fun l hl => hredsr r le_rfl l hl)
          have hrc1 : (r : ℚ) ≤ ((c - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : r ≤ c - 1)
          have hfac : (1 + (r : ℚ) / 4) ≤ 1 + ((c - 1 : Nat) : ℚ) / 4 := by linarith
          exact hsr_le.trans (mul_le_mul_of_nonneg_right hfac hM_gs_nn)
        · have heq : ∀ col : Fin k, readB sr bBase k ⟨r, hr⟩ col = readB s bBase k ⟨r, hr⟩ col := fun col => by
            rw [hrows_eqsr ⟨r, hr⟩ hri col, hB5]
          rcases hrows_src r hr h1 h2 with hle | hB0
          · left; simpa only [rowSqQ, gsDot, heq] using hle
          · right; exact fun col => (heq col).trans (hB0 col)
      have hphi_sr : lllPhi (gramMat (readB sr bBase k)) = lllPhi (gramMat (readB s bBase k)) := by rw [hphisr, hB5]
      by_cases hi_eq_a : i = a
      · -- Jump to 1203..1206: i' = a + 1
        subst i
        obtain ⟨c3, rc3, hpcc3, hmc3, hrc3⟩ := step_br_ex (regions := regions) (s := c2) (idx := 1072) (target := 1203) (by omega) hpcc2 dec_1072 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hrc2 .x5 (by decide)).trans (hx5_c1.trans h64_sr), hx6_c2, show rdW c1 (sb + 264) = rdW sr (sb + 264) by simp [rdW, MachineState.getMem, hmc1], h264_sr]
              simp only [beq_self_eq_true, ite_true, hpcc2]
              rw [show (524 : BitVec 13) = BitVec.ofNat 13 524 from rfl]
              exact congrArg c2.setPC (pc_branch_fwd (idx := 1072) (target := 1203) (off := 524) (by decide) (by decide)))
        have h21_c3 := (hrc3 .x21).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_sr))
        obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := c3) (idx := 1203) (addr := sb + 64) (by omega) hpcc3 dec_1203 (by rw [h21_c3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
        obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1204) (rd := .x5) (val := BitVec.ofNat 64 (a + 1)) (by omega) hpcn1 dec_1204 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, show rdW c3 (sb + 64) = rdW sr (sb + 64) by simp [rdW, MachineState.getMem, hmc3, hmc2, hmc1], h64_sr, bv64_add_one (by omega)]) (by decide)
        obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 1205) (addr := sb + 64) (by omega) hpcn2 dec_1205 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_c3), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
        obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 1206) (target := 1065) (by omega) hpcn3 dec_1206 (pc_jal_bwd (off := 2096588) (by decide) (by decide) (by omega) (by decide))
        have hmem_n4_sr : MemExcept sr n4 (fun addr => addr = sb + 64) := fun addr ha hn => by
          rw [show rdW n4 addr = rdW n3 addr by simp [rdW, MachineState.getMem, hmn4], hfrn3 addr ha (by omega)]; simp [rdW, MachineState.getMem, hmn2, hmn1, hmc3, hmc2, hmc1]
        have hB_n4 : readB n4 bBase k = readB sr bBase k := by
          funext r col
          have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt col.isLt
          have hge : bBase ≤ bAddr bBase k r.val col.val := Nat.le_add_right _ _
          change (rdW n4 _).toInt = _
          exact congrArg BitVec.toInt (hmem_n4_sr _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)))
        have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hn.1).trans ((hrn1 r hn.1).trans ((hrc3 r).trans ((hrc2 r hn.2).trans ((hrc1 r hn.1).trans (hcs_sr r hr h1)))))))
        obtain ⟨sf, rf, hpcf, hcssf, hmemf, htonef, hrows_outf, hlatf, hdsqf, hdetf, hgsf, hbdf, hredf, hlovf, hrowsf, hMf, hunimf, hgswinf⟩ :=
          ih (a + 1) swaps n4 (by omega) (by omega) (by rw [hB_n4, hphi_sr]; exact hdec) hsw (by omega) hpcn4
            ((hcs_n4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
            ((hcs_n4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
            ((hcs_n4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
            ((hcs_n4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
            ((hcs_n4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
            ((hcs_n4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
            ((hcs_n4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
            ((hcs_n4 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
            ((hcs_n4 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
            ((hcs_n4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
            (by rw [show rdW n4 (sb + 64) = rdW n3 (sb + 64) by simp [rdW, MachineState.getMem, hmn4], hwrn3, hx5_n2])
            ((hmem_n4_sr (sb + 264) (by have := h264.lt_pow64; omega) (by omega)).trans h264_sr)
            ((hmem_n4_sr (sb + 272) (by have := h272.lt_pow64; omega) (by omega)).trans h272_sr)
            (by
              have htone_lt := h_tone.lt_pow64
              rw [show getS n4 (tb + 30 * (8 * L)) L = getS sr (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_n4_sr (tb + 30 * (8 * L) + 8 * l) (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htonesr])
            (by rwa [hB_n4]) (by rwa [hB_n4]) (by rwa [hB_n4]) (fun t ht => by rw [hB_n4]; exact hgs_sr t ht) (by rwa [hB_n4])
            (fun r hr col => by rw [hB_n4]; exact hpre_out_sr r hr col)
            (fun r hr h1 h2 => by rw [hB_n4]; exact hrows_src_sr r hr h1 h2)
            (fun r hr l hl => by rw [hB_n4]; exact hredsr r (by omega) l hl)
            (fun t ht1 ht2 => by omega)
            (by rwa [hB_n4])
            (fun r col hr hcol => by
              have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
              have hge := triAddr_ge mBase L r col
              have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
                have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
              rw [show getS n4 _ L = getS sr _ L from getS_congr fun l hl => hmem_n4_sr _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)), hB_n4]
              exact hMsr r col hr hcol)
            (by
              have hunim_sr : HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sr bBase k))ᵀ a c := by
                rw [← hB5]; exact hunimsr a c hai hi_lt hck
              rw [hB_n4]
              exact hunim_in.trans hunim_sr)
        have r_step := ((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo rsr).thenDo
          (GuardedRunsLe.of_exact ((((((rc1.thenDo rc2).thenDo rc3).thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4))
        refine ⟨sf, (r_step.thenDo rf).mono
            (by rw [Nat.succ_mul]; simp only [cBlllIter]; omega)
            (by rw [Nat.succ_mul]; simp only [instructionCycles, cBlllIter]; omega),
          hpcf, fun r hr h1 => (hcssf r hr h1).trans (hcs_n4 r hr h1),
          (hmem_sr_s.trans (hmem_n4_sr.mono fun addr ha => by subst ha; simp only [BlockLLLMod, BlockLLLHdr, true_or, or_true])).trans hmemf,
          htonef, fun r hr col => (hrows_outf r hr col).trans (by rw [hB_n4]; exact hrows_out_sr r hr col),
          hlatf, hdsqf, hdetf, hgsf, hbdf, hredf, hlovf, hrowsf, hMf,
          by
            have hunim_sr : HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sr bBase k))ᵀ a c := by
              rw [← hB5]; exact hunimsr a c hai hi_lt hck
            rw [hB_n4] at hunimf
            exact hunim_sr.trans hunimf,
          fun M_win hwin_s => hgswinf M_win fun t ht h1 h2 => by
            rw [hB_n4, gsSqQ_eq_bD_div _ hdetsr ht, hbD_eqsr (t + 1) (by omega), hbD_eqsr t (by omega),
                hB5, ← gsSqQ_eq_bD_div _ hdet ht]
            exact hwin_s t ht h1 h2⟩
      · -- a < i < c: run Lovász check + swap/increment
        have hai_lt : a < i := by omega
        have hne_ia : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a := fun h => by
          have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
        obtain ⟨c3, rc3, hpcc3, hmc3, hrc3⟩ := step_br_ex (regions := regions) (s := c2) (idx := 1072) (target := 1073) (by omega) hpcc2 dec_1072 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hrc2 .x5 (by decide)).trans (hx5_c1.trans h64_sr), hx6_c2, show rdW c1 (sb + 264) = rdW sr (sb + 264) by simp [rdW, MachineState.getMem, hmc1], h264_sr]
              simp only [beq_iff_eq, hne_ia, ite_false, hpcc2]
              exact congrArg c2.setPC (pc_add4 (1071 + 1)))
        have hcs_c3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c3.getReg r = s.getReg r := fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrc3 r).trans ((hrc2 r hn.2).trans ((hrc1 r hn.1).trans (hcs_sr r hr h1)))
        have hmeq_c3 : c3.mem = sr.mem := hmc3.trans (hmc2.trans hmc1)
        have hB_c3 : readB c3 bBase k = readB sr bBase k := by funext r col; simp [readB, rdW, MachineState.getMem, hmeq_c3]
        obtain ⟨nxt, swapped, i', rnxt, hpcn, hcs_nxt_c3, hmem_nxt_c3, hi'a1, hi'c, h64n, htonen, hrows_outn, hlatn, hdsqn, hdetn, hgsn, hbdn, hredn, hlovn, hrowsn, hMn, hpost⟩ :=
          blll_lov_step (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tone
            h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars hhdr h264 hL30 hai_lt hi_lt hck hk33
            hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hpcc3
            ((hrc3 .x5).trans ((hrc2 .x5 (by decide)).trans (hx5_c1.trans h64_sr)))
            ((hcs_c3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
            ((hcs_c3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
            ((hcs_c3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
            ((hcs_c3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
            ((hcs_c3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
            ((hcs_c3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
            ((hcs_c3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
            ((hcs_c3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
            ((hcs_c3 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
            ((hcs_c3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
            (by simp [rdW, MachineState.getMem, hmeq_c3]; exact h64_sr)
            (by simp [rdW, MachineState.getMem, hmeq_c3]; exact h264_sr)
            (by rw [show getS c3 _ L = getS sr _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq_c3], htonesr])
            (by rwa [hB_c3]) (by rwa [hB_c3]) (by rwa [hB_c3]) (by rwa [hB_c3]) (by rwa [hB_c3]) (by rwa [hB_c3])
            (fun t ht1 ht2 => by rw [hB_c3]; exact hlovsr t (by omega) ht2)
            (by rwa [hB_c3])
            (fun r col hr hcol => by rw [show getS c3 _ L = getS sr _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq_c3], hB_c3]; exact hMsr r col hr hcol)
        have hcs_nxt : ∀ r, IsCalleeSaved r → r ≠ .x1 → nxt.getReg r = s.getReg r := fun r hr h1 =>
          (hcs_nxt_c3 r hr h1).trans (hcs_c3 r hr h1)
        have hmem_nxt_s : MemExcept s nxt (BlockLLLMod bBase mBase k L sb tb) :=
          hmem_sr_s.trans ((MemExcept.of_mem_eq hmeq_c3 _).trans hmem_nxt_c3)
        have h264_n : rdW nxt (sb + 264) = BitVec.ofNat 64 a := by
          rw [hmem_nxt_s (sb + 264) (by have := h264.lt_pow64; omega) (by simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange]; rcases hb_hdr with h|h <;> rcases hm_hdr with h'|h' <;> rcases htb_hdr with h''|h'' <;> omega)]; exact h264_v
        have h272_n : rdW nxt (sb + 272) = BitVec.ofNat 64 c := by
          rw [hmem_nxt_s (sb + 272) (by have := h272.lt_pow64; omega) (by simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange]; rcases hb_hdr with h|h <;> rcases hm_hdr with h'|h' <;> rcases htb_hdr with h''|h'' <;> omega)]; exact h272_v
        have hrec : ∃ swaps' : Nat,
            (100 : Int) ^ swaps' * lllPhi (gramMat (readB nxt bBase k)) ≤ (99 : Int) ^ swaps' * lllPhi (gramMat B0) ∧
            swaps' ≤ 2149488 ∧ 2 * (2149488 - swaps') + (c - i') ≤ fuel := by
          cases swapped
          · simp only [Bool.false_eq_true, ite_false] at hpost
            exact ⟨swaps, by rw [hpost.2, hB_c3, hphi_sr]; exact hdec, hsw, by omega⟩
          · simp only [ite_true] at hpost
            have hdec' : (100 : Int) ^ (swaps + 1) * lllPhi (gramMat (readB nxt bBase k)) ≤
                (99 : Int) ^ (swaps + 1) * lllPhi (gramMat B0) := by
              have h1 : (100 : Int) ^ swaps * ((100 : Int) * lllPhi (gramMat (readB nxt bBase k))) ≤
                  (100 : Int) ^ swaps * ((99 : Int) * lllPhi (gramMat (readB sr bBase k))) :=
                mul_le_mul_of_nonneg_left (by rw [← hB_c3]; exact hpost.2.1.le) (pow_nonneg (by decide) _)
              rw [hphi_sr] at h1
              have h2 : (99 : Int) * ((100 : Int) ^ swaps * lllPhi (gramMat (readB s bBase k))) ≤
                  (99 : Int) * ((99 : Int) ^ swaps * lllPhi (gramMat B0)) :=
                mul_le_mul_of_nonneg_left hdec (by decide)
              rw [pow_succ, pow_succ]; linarith
            have hsw' : swaps + 1 ≤ 2149488 :=
              lll_swaps_le_2149488 (lllPhi_pos (readB nxt bBase k) hdetn) hphi0 hdec'
            exact ⟨swaps + 1, hdec', hsw', by omega⟩
        have hgs_n : ∀ t (ht : t < k), gsSqQ (readB nxt bBase k) t ht ≤ M_gs := by
          intro t ht
          cases swapped
          · simp only [Bool.false_eq_true, ite_false] at hpost
            rw [hpost.2, hB_c3]; exact hgs_sr t ht
          · simp only [ite_true] at hpost
            have h1 := hpost.2.2.2 t ht
            rw [hB_c3] at h1
            exact h1.trans (max_le (hgs_sr (i - 1) (by omega)) (hgs_sr t ht))
        have hpre_out_n : ∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB nxt bBase k r col = B0 r col :=
          fun r hr col => (hrows_outn r hr col).trans (by rw [hB_c3]; exact hpre_out_sr r hr col)
        have hrows_src_n : ∀ r (hr : r < k), a ≤ r → r < c →
            rowSqQ (readB nxt bBase k) r hr ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs ∨
            ∀ col : Fin k, readB nxt bBase k ⟨r, hr⟩ col = B0 ⟨r, hr⟩ col := by
          intro r hr h1 h2
          cases swapped
          · simp only [Bool.false_eq_true, ite_false] at hpost
            rw [hpost.2, hB_c3]; exact hrows_src_sr r hr h1 h2
          · simp only [ite_true] at hpost
            let idx : Fin k := Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨r, hr⟩
            have hrow_eq : ∀ col : Fin k, readB nxt bBase k ⟨r, hr⟩ col = readB sr bBase k idx col := fun col => by
              rw [hpost.2.2.1, hB_c3]; rfl
            by_cases h1' : (⟨r, hr⟩ : Fin k) = ⟨i - 1, by omega⟩
            · left
              have hidx_eq : idx = ⟨i, hik⟩ := by dsimp only [idx]; rw [h1', Equiv.swap_apply_left]
              have hsr_le := rowSqQ_le_of_size_red (readB sr bBase k) hdetsr hM_gs_nn hgs_sr idx.isLt
                (fun l hl => hredsr idx.val (by rw [hidx_eq]) l hl)
              have hi_le : (idx.val : ℚ) ≤ ((c - 1 : Nat) : ℚ) := by
                have : idx.val = i := congrArg Fin.val hidx_eq
                exact_mod_cast (by omega : idx.val ≤ c - 1)
              have hfac : (1 + (idx.val : ℚ) / 4) ≤ 1 + ((c - 1 : Nat) : ℚ) / 4 := by linarith
              have hle : rowSqQ (readB sr bBase k) idx.val idx.isLt ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs :=
                hsr_le.trans (mul_le_mul_of_nonneg_right hfac hM_gs_nn)
              simpa only [rowSqQ, gsDot, hrow_eq] using hle
            · by_cases h2' : (⟨r, hr⟩ : Fin k) = ⟨i, hik⟩
              · left
                have hidx_eq : idx = ⟨i - 1, by omega⟩ := by dsimp only [idx]; rw [h2', Equiv.swap_apply_right]
                have hsr_le := rowSqQ_le_of_size_red (readB sr bBase k) hdetsr hM_gs_nn hgs_sr idx.isLt
                  (fun l hl => hredsr idx.val (by rw [hidx_eq]; dsimp; omega) l hl)
                have hi_le : (idx.val : ℚ) ≤ ((c - 1 : Nat) : ℚ) := by
                  have : idx.val = i - 1 := congrArg Fin.val hidx_eq
                  exact_mod_cast (by omega : idx.val ≤ c - 1)
                have hfac : (1 + (idx.val : ℚ) / 4) ≤ 1 + ((c - 1 : Nat) : ℚ) / 4 := by linarith
                have hle : rowSqQ (readB sr bBase k) idx.val idx.isLt ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs :=
                  hsr_le.trans (mul_le_mul_of_nonneg_right hfac hM_gs_nn)
                simpa only [rowSqQ, gsDot, hrow_eq] using hle
              · have hidx_eq : idx = ⟨r, hr⟩ := by dsimp only [idx]; rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
                have hrow_r : ∀ col : Fin k, readB nxt bBase k ⟨r, hr⟩ col = readB sr bBase k ⟨r, hr⟩ col := fun col => by
                  rw [hrow_eq col, hidx_eq]
                rcases hrows_src_sr r hr h1 h2 with hle | hB0
                · left; simpa only [rowSqQ, gsDot, hrow_r] using hle
                · right; exact fun col => (hrow_r col).trans (hB0 col)
        have hunim_sr : HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sr bBase k))ᵀ a c := by
          rw [← hB5]; exact hunimsr a c hai hi_lt hck
        have hunim_nxt : HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB sr bBase k))ᵀ (Matrix.of (readB nxt bBase k))ᵀ a c := by
          cases swapped
          · simp only [Bool.false_eq_true, ite_false] at hpost
            rw [hpost.2, hB_c3]; exact HermiteSVP.Compose.UnimodularOnWindow.refl _ a c
          · simp only [ite_true] at hpost
            rw [hpost.2.2.1, hB_c3]
            exact unimodularOnWindow_rowSwap (readB sr bBase k) hai_lt hi_lt hck
        obtain ⟨swaps', hdec', hsw', hfuel'⟩ := hrec
        obtain ⟨sf, rf, hpcf, hcssf, hmemf, htonef, hrows_outf, hlatf, hdsqf, hdetf, hgsf, hbdf, hredf, hlovf, hrowsf, hMf, hunimf, hgswinf⟩ :=
          ih i' swaps' nxt (by omega) hi'c hdec' hsw' hfuel' hpcn
            ((hcs_nxt .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
            ((hcs_nxt .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
            ((hcs_nxt .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
            ((hcs_nxt .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
            ((hcs_nxt .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
            ((hcs_nxt .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
            ((hcs_nxt .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
            ((hcs_nxt .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
            ((hcs_nxt .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
            ((hcs_nxt .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
            h64n h264_n h272_n htonen hlatn hdsqn hdetn hgs_n hbdn hpre_out_n hrows_src_n hredn hlovn hrowsn hMn
            ((hunim_in.trans hunim_sr).trans hunim_nxt)
        have r_step := (((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo rsr).thenDo
          (GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rc3))).thenDo rnxt
        refine ⟨sf, (r_step.thenDo rf).mono
            (by rw [Nat.succ_mul]; simp only [cBlllIter]; omega)
            (by rw [Nat.succ_mul]; simp only [instructionCycles, cBlllIter]; omega),
          hpcf, fun r hr h1 => (hcssf r hr h1).trans (hcs_nxt r hr h1),
          hmem_nxt_s.trans hmemf, htonef,
          fun r hr col => (hrows_outf r hr col).trans ((hrows_outn r hr col).trans (by rw [hB_c3]; exact hrows_out_sr r hr col)),
          hlatf, hdsqf, hdetf, hgsf, hbdf, hredf, hlovf, hrowsf, hMf,
          (hunim_sr.trans hunim_nxt).trans hunimf,
          fun M_win hwin_s => hgswinf M_win fun t ht h1 h2 => by
            have hsr_w : ∀ u (hu : u < k), a ≤ u → u < c → gsSqQ (readB sr bBase k) u hu ≤ M_win := fun u hu hu1 hu2 => by
              rw [gsSqQ_eq_bD_div _ hdetsr hu, hbD_eqsr (u + 1) (by omega), hbD_eqsr u (by omega),
                  hB5, ← gsSqQ_eq_bD_div _ hdet hu]
              exact hwin_s u hu hu1 hu2
            cases swapped
            · simp only [Bool.false_eq_true, ite_false] at hpost
              rw [hpost.2, hB_c3]; exact hsr_w t ht h1 h2
            · simp only [ite_true] at hpost
              have h1' := hpost.2.2.2 t ht
              rw [hB_c3] at h1'
              exact h1'.trans (max_le (hsr_w (i - 1) (by omega) (by omega) (by omega)) (hsr_w t ht h1 h2))⟩

/-- Generalized verified `block_lll` (`1061..1208`) threading an arbitrary `gsSqQ` cap `M_gs ≤ 2^59`. -/
theorem run_block_lll_gen {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb a c ret : Nat}
    {M_gs : ℚ} (hM_gs_nn : 0 ≤ M_gs) (hM_gs_le : M_gs ≤ (2 : ℚ) ^ 59)
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (h264 : BufOk regions (sb + 264) 1 false)
    (h272 : BufOk regions (sb + 272) 1 false)
    (h376 : BufOk regions (sb + 376) 1 true)
    (h384 : BufOk regions (sb + 384) 1 true)
    (hL30 : L = 30) (hac : a < c) (hck : c ≤ k) (hk33 : k ≤ 33) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ M_gs)
    (hbd0 : BlllBdBounds (readB s bBase k))
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108)
    (hred_pre : ∀ r (hr : r < a), ∀ l, l < r →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hwin : ∀ (B : Fin k → Fin k → Int) (i : Nat) (hi : i < c),
      SameRowLat (readB s bBase k) B →
      HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of B)ᵀ a c →
      (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) →
      BlllBdBounds B →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, B r col = readB s bBase k r col) →
      (∀ r (hr : r < k), a ≤ r → r < c →
        rowSqQ B r hr ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs ∨
        ∀ col : Fin k, B ⟨r, hr⟩ col = readB s bBase k ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ t, a + 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat B) t ^ 2 -
          (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      SrRowCert B i (by omega))
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_block_lll))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 99)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h264_v : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272_v : rdW s (sb + 272) = BitVec.ofNat 64 c) :
    ∃ sf : State, GuardedRunsLe regions s sf (cBlockLLL k L) (cBlockLLL k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun addr => addr = sb ∨ BlockLLLMod bBase mBase k L sb tb addr) ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sf bBase k r col = readB s bBase k r col) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of (readB s bBase k)).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ M_gs) ∧
      BlllBdBounds (readB sf bBase k) ∧
      (∀ r (hr : r < c), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ t, a + 1 ≤ t → t < c →
        (99 : Int) * bD (gramMat (readB sf bBase k)) t ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (t + 1) * bD (gramMat (readB sf bBase k)) (t - 1))) ∧
      (∀ i j (hai : a ≤ i) (hij : i ≤ j) (hjc : j < c),
        gsSqQ (readB sf bBase k) i (lt_of_le_of_lt hij (lt_of_lt_of_le hjc hck)) ≤
          ((50 : ℚ) / 37) ^ (j - i) * gsSqQ (readB sf bBase k) j (lt_of_lt_of_le hjc hck)) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
      (∀ r col, r < k → col ≤ r →
        getS sf (triAddr mBase L r col) L = minorB (gramMat (readB sf bBase k)) col r col) ∧
      HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c ∧
      (∀ M_win : ℚ, (∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (readB s bBase k) t ht ≤ M_win) →
        ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (readB sf bBase k) t ht ≤ M_win) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h0w := hhdr.word (show 0 < 32 by decide)
  have h0r := hhdr.toRead.word (show 0 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have h264r := h264.word (show 0 < 1 by decide)
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  have hphi0 := blll_phi_le_2p31152 (readB s bBase k) hdet0 hk33 (fun t ht => (hgs0 t ht).trans hM_gs_le)
  have hbnds0 := blll_bareiss_bounds (readB s bBase k) hdet0 hk33 hbd0 (fun r hr => (hrows0 r hr).trans (by norm_num))
  -- 1061: save ra at sb; 1062: bareiss_gs
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1061) (addr := sb) (by omega) hpc dec_1061 (by rw [hx21, sext12_zero, BitVec.add_zero]) h0w.1 h0w.2.1 h0w.2.2
  obtain ⟨bc, rbc, hpcbc, hmbc, hx1_bc, hrbc⟩ := step_jal_ex (regions := regions) (s := s1) (idx := 1062) (target := lbl_bareiss_gs) (by omega) hpc1 dec_1062 (pc_jal_bwd (off := 2095996) (by decide) (by decide) (by omega) (by simp [lbl_bareiss_gs])) (by decide)
  have hB_bc : readB bc bBase k = readB s bBase k := by
    have hb_lt := hb.lt_pow64
    funext r col
    have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt col.isLt
    have hge : bBase ≤ bAddr bBase k r.val col.val := Nat.le_add_right _ _
    change (rdW bc (bAddr bBase k r.val col.val)).toInt = (rdW s (bAddr bBase k r.val col.val)).toInt
    rw [show rdW bc (bAddr bBase k r.val col.val) = rdW s1 (bAddr bBase k r.val col.val) by simp [rdW, MachineState.getMem, hmbc],
        hfr1 (bAddr bBase k r.val col.val) (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
  have htone_bc : getS bc (tb + 30 * (8 * L)) L = 1 := by
    have htone_lt := h_tone.lt_pow64
    rw [show getS bc (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
      rw [show rdW bc (tb + 30 * (8 * L) + 8 * l) = rdW s1 (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmbc],
          hfr1 (tb + 30 * (8 * L) + 8 * l) (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega))], htone]
  obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, hM_bar⟩ :=
    run_bareiss_gs hb.toRead hm h_ta h_tb h_tq (h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      h_sa h_sb h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL2 hL49 hk20 (by omega)
      (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hb_m
      (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL30] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (by rw [hB_bc]; exact hdet0) htone_bc
      (by rw [hB_bc, hL30]; exact hbnds0.1) (by rw [hB_bc, hL30]; exact hbnds0.2)
      hpcbc hx1_bc
      ((hrbc .x8 (by decide)).trans ((hr1 .x8).trans hx8))
      ((hrbc .x9 (by decide)).trans ((hr1 .x9).trans hx9))
      ((hrbc .x18 (by decide)).trans ((hr1 .x18).trans hx18))
      ((hrbc .x19 (by decide)).trans ((hr1 .x19).trans hx19))
      ((hrbc .x21 (by decide)).trans ((hr1 .x21).trans hx21))
      ((hrbc .x22 (by decide)).trans ((hr1 .x22).trans hx22))
      ((hrbc .x24 (by decide)).trans ((hr1 .x24).trans hx24))
      ((hrbc .x27 (by decide)).trans ((hr1 .x27).trans hx27))
  have hcs_bar : ∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = s.getReg r := fun r hr h1 =>
    (hreg_bar r hr).trans ((hrbc r h1).trans (hr1 r))
  have h264_bar : rdW bar (sb + 264) = BitVec.ofNat 64 a := by
    rw [hmem_bar (sb + 264) (by have := h264.lt_pow64; omega) (by simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h|h <;> rcases htb_hdr with h'|h' <;> omega),
        show rdW bc (sb + 264) = rdW s1 (sb + 264) by simp [rdW, MachineState.getMem, hmbc],
        hfr1 (sb + 264) (by have := h264.lt_pow64; omega) (by omega)]; exact h264_v
  have h272_bar : rdW bar (sb + 272) = BitVec.ofNat 64 c := by
    rw [hmem_bar (sb + 272) (by have := h272.lt_pow64; omega) (by simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h|h <;> rcases htb_hdr with h'|h' <;> omega),
        show rdW bc (sb + 272) = rdW s1 (sb + 272) by simp [rdW, MachineState.getMem, hmbc],
        hfr1 (sb + 272) (by have := h272.lt_pow64; omega) (by omega)]; exact h272_v
  -- 1063..1064: i := sb[264]; sd sb[64], i
  have h21_bar := (hcs_bar .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  obtain ⟨i1, ri1, hpci1, hmi1, hx5_i1, hri1⟩ := step_ld_ex (regions := regions) (s := bar) (idx := 1063) (addr := sb + 264) (by omega) hpc_bar dec_1063 (by rw [h21_bar, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2 (by decide)
  obtain ⟨i2, ri2, hpci2, hwri2, hfri2, hri2⟩ := step_sd_ex (regions := regions) (s := i1) (idx := 1064) (addr := sb + 64) (by omega) hpci1 dec_1064 (by rw [(hri1 .x21 (by decide)).trans h21_bar, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
  have hcs_i2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → i2.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hri2 r).trans ((hri1 r h5).trans (hcs_bar r hr h1))
  have hmem_i2_s : MemExcept s i2 (fun addr => addr = sb ∨ BlockLLLMod bBase mBase k L sb tb addr) :=
    MemExcept.trans (fun addr ha hn => by rw [hfr1 addr ha (by omega)])
      (MemExcept.trans (MemExcept.of_mem_eq hmbc _)
        (MemExcept.trans (hmem_bar.mono fun _ ha => Or.inr (blll_bareissMod_to_blockLLLMod ha))
          (fun addr ha hn => by rw [hfri2 addr ha (by simp only [BlockLLLMod, BlockLLLHdr] at hn; omega)]; simp [rdW, MachineState.getMem, hmi1])))
  have hB_i2 : readB i2 bBase k = readB s bBase k := by
    funext r col
    have hrc := blll_bAddr_le_end (bBase := bBase) r.isLt col.isLt
    have hge : bBase ≤ bAddr bBase k r.val col.val := Nat.le_add_right _ _
    change (rdW i2 (bAddr bBase k r.val col.val)).toInt = (rdW s (bAddr bBase k r.val col.val)).toInt
    exact congrArg BitVec.toInt (by
      rw [show rdW i2 (bAddr bBase k r.val col.val) = rdW bar (bAddr bBase k r.val col.val) by
            rw [hfri2 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmi1],
          hmem_bar _ (by omega) (by
            intro hm'
            simp only [BareissMod, BareissHdr, InRange] at hm'
            rcases hm' with h|h|h|h|h|h
            · rcases hb_m with h1|h1 <;> omega
            · rcases hb_tb with h1|h1 <;> omega
            · rcases hb_tb with h1|h1 <;> omega
            · rcases hb_tb with h1|h1 <;> omega
            · rcases hb_tb with h1|h1 <;> omega
            · rcases hb_hdr with h1|h1 <;> omega),
          show rdW bc (bAddr bBase k r.val col.val) = rdW s1 (bAddr bBase k r.val col.val) by simp [rdW, MachineState.getMem, hmbc],
          hfr1 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))])
  obtain ⟨lp, rlp, hpclp, hcslp, hmemlp, htonelp, hrows_outlp, hlatf, hdsqf, hdetf, hgsf, hbdf, hredf, hlovf, hrowsf, hMf, hunimlp, hgswinlp⟩ :=
    block_lll_lp_loop (B0 := readB s bBase k) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
      h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr h264 h272 h376 h384
      hL30 hac hck hk33 hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hphi0 hM_gs_nn hM_gs_le hwin (2 * 2149488 + k) a 0 i2 le_rfl hac.le
      (by rw [hB_i2]; simp) (by decide) (by omega) hpci2
      ((hcs_i2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs_i2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_i2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_i2 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs_i2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_i2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_i2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs_i2 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
      ((hcs_i2 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      ((hcs_i2 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      (hwri2.trans (hx5_i1.trans h264_bar))
      (by rw [hfri2 (sb + 264) (by have := h264.lt_pow64; omega) (by omega)]; simp [rdW, MachineState.getMem, hmi1]; exact h264_bar)
      (by rw [hfri2 (sb + 272) (by have := h272.lt_pow64; omega) (by omega)]; simp [rdW, MachineState.getMem, hmi1]; exact h272_bar)
      (by rw [show getS i2 _ L = getS s _ L from getS_congr fun l hl => hmem_i2_s _ (by have := h_tone.lt_pow64; omega) (by simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange]; rcases hb_tb with h|h <;> rcases hm_tb with h'|h' <;> rcases htb_hdr with h''|h'' <;> omega), htone])
      (by rw [hB_i2]; exact sameRowLat_refl _) (by rw [hB_i2]) (by rw [hB_i2]; exact hdet0)
      (by rw [hB_i2]; exact hgs0) (by rw [hB_i2]; exact hbd0)
      (fun r _ col => by rw [hB_i2])
      (fun r hr h1 h2 => Or.inr (fun col => by rw [hB_i2]))
      (by rw [hB_i2]; exact hred_pre) (fun t h1 h2 => by omega)
      (fun r hr => by rw [hB_i2]; exact hrows0 r hr)
      (fun r col hr hcol => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
        have hge := triAddr_ge mBase L r col
        have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
          have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
        rw [show getS i2 _ L = getS bar _ L from getS_congr fun l hl => by
              rw [hfri2 _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmi1],
            hM_bar r col hr hcol, hB_bc, hB_i2])
      (by rw [hB_i2]; exact HermiteSVP.Compose.UnimodularOnWindow.refl _ a c)
  -- 1207..1208: restore ra from sb and return
  have h0_lp : rdW lp sb = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmemlp sb (by omega) (by
      intro h
      simp only [BlockLLLMod, BlockLLLHdr, BareissHdr, InRange, hL30] at h hb_hdr hm_hdr htb_hdr
      rcases h with h | h | h | h | h | h | h
      · rcases hb_hdr with h1 | h1 <;> omega
      · rcases hm_hdr with h2 | h2 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega)]
    rw [hfri2 sb (by omega) (by omega), show rdW i1 sb = rdW bar sb by simp [rdW, MachineState.getMem, hmi1],
        hmem_bar sb (by omega) (by simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h|h <;> rcases htb_hdr with h'|h' <;> omega),
        show rdW bc sb = rdW s1 sb by simp [rdW, MachineState.getMem, hmbc], hwr1, hra]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := lp) (idx := 1207) (addr := sb) (by omega) hpclp dec_1207 (by rw [(hcslp .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs_i2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), sext12_zero, BitVec.add_zero]) h0r.1 h0r.2.1 h0r.2.2 (by decide)
  have hra_e1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans h0_lp
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 1208) (target := ret) (by omega) hpce1 dec_1208 hra_e1 hret
  have hBe2 : readB e2 bBase k = readB lp bBase k := by funext r col; simp [readB, rdW, MachineState.getMem, hme2, hme1]
  have hbar_def : 20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
      bmISum k 0 k * (32 + 8 * L) +
      bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) = cBlllBareiss k L := rfl
  have r_all := ((((GuardedRunsLe.of_exact (r1.thenDo rbc)).thenDo rbar).thenDo (GuardedRunsLe.of_exact (ri1.thenDo ri2))).thenDo rlp).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, r_all.mono (by rw [hbar_def]; simp only [cBlockLLL]; omega) (by rw [hbar_def]; simp only [instructionCycles, cBlockLLL]; omega),
    hpce2, fun r hr => if h1 : r = .x1 then h1 ▸ (hre2 .x1).trans (hra_e1.trans hra.symm)
      else (hre2 r).trans ((hre1 r h1).trans ((hcslp r hr h1).trans (hcs_i2 r hr h1))),
    (hmem_i2_s.trans (hmemlp.mono fun _ ha => Or.inr ha)).trans (MemExcept.of_mem_eq (hme2.trans hme1) _),
    by rw [show getS e2 _ L = getS lp _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme2, hme1], htonelp],
    fun r hr col => by rw [hBe2, hrows_outlp r hr col, hB_i2],
    by rw [hBe2]; exact hlatf, by rw [hBe2]; exact hdsqf, by rw [hBe2]; exact hdetf,
    by rw [hBe2]; exact hgsf, by rw [hBe2]; exact hbdf, by rw [hBe2]; exact hredf, by rw [hBe2]; exact hlovf,
    fun i j hai hij hjc => blll_gsSqQ_ratio_99_window (readB e2 bBase k) (by rw [hBe2]; exact hdetf) hai hij (by omega)
      (fun t ht1 ht2 => by
        rw [hBe2]
        have := hredf t (by omega) (t - 1) (by omega)
        rwa [show t - 1 + 1 = t by omega] at this)
      (fun t ht1 ht2 => by rw [hBe2]; exact hlovf t ht1 (by omega)),
    by rw [hBe2]; exact hrowsf,
    fun r col hr hcol => by
      rw [show getS e2 _ L = getS lp _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme2, hme1], hBe2]
      exact hMf r col hr hcol,
    by rw [hBe2, ← hB_i2]; exact hunimlp,
    fun M_win hwin_s t ht h1 h2 => by
      rw [hBe2]
      exact hgswinlp M_win (fun u hu hu1 hu2 => by rw [hB_i2]; exact hwin_s u hu hu1 hu2) t ht h1 h2⟩

/-- Full verified `block_lll` (`1061..1208`) specialized to `M_gs = 2^59`. -/
theorem run_block_lll {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb a c ret : Nat}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (h264 : BufOk regions (sb + 264) 1 false)
    (h272 : BufOk regions (sb + 272) 1 false)
    (h376 : BufOk regions (sb + 376) 1 true)
    (h384 : BufOk regions (sb + 384) 1 true)
    (hL30 : L = 30) (hac : a < c) (hck : c ≤ k) (hk33 : k ≤ 33) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 59)
    (hbd0 : BlllBdBounds (readB s bBase k))
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108)
    (hred_pre : ∀ r (hr : r < a), ∀ l, l < r →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hwin : ∀ (B : Fin k → Fin k → Int) (i : Nat) (hi : i < c),
      SameRowLat (readB s bBase k) B →
      (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
      BlllBdBounds B →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, B r col = readB s bBase k r col) →
      (∀ r (hr : r < k), a ≤ r → r < c →
        rowSqQ B r hr ≤ 9 * (2 : ℚ) ^ 59 ∨
        ∀ col : Fin k, B ⟨r, hr⟩ col = readB s bBase k ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ t, a + 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat B) t ^ 2 -
          (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      SrRowCert B i (by omega))
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_block_lll))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 99)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h264_v : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272_v : rdW s (sb + 272) = BitVec.ofNat 64 c) :
    ∃ sf : State, GuardedRunsLe regions s sf (cBlockLLL k L) (cBlockLLL k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun addr => addr = sb ∨ BlockLLLMod bBase mBase k L sb tb addr) ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sf bBase k r col = readB s bBase k r col) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of (readB s bBase k)).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
      BlllBdBounds (readB sf bBase k) ∧
      (∀ r (hr : r < c), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ t, a + 1 ≤ t → t < c →
        (99 : Int) * bD (gramMat (readB sf bBase k)) t ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (t + 1) * bD (gramMat (readB sf bBase k)) (t - 1))) ∧
      (∀ i j (hai : a ≤ i) (hij : i ≤ j) (hjc : j < c),
        gsSqQ (readB sf bBase k) i (lt_of_le_of_lt hij (lt_of_lt_of_le hjc hck)) ≤
          ((50 : ℚ) / 37) ^ (j - i) * gsSqQ (readB sf bBase k) j (lt_of_lt_of_le hjc hck)) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
      (∀ r col, r < k → col ≤ r →
        getS sf (triAddr mBase L r col) L = minorB (gramMat (readB sf bBase k)) col r col) ∧
      HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c := by
  obtain ⟨sf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩ :=
    run_block_lll_gen (M_gs := (2 : ℚ) ^ 59) (by norm_num) le_rfl
      hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
      h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num
      hhdr h264 h272 h376 h384 hL30 hac hck hk33 hret
      hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hdet0 hgs0 hbd0 hrows0 hred_pre
      (fun B i hi hlat _ hdet hgs hbd hpre hsrc hred hlov hrows =>
        hwin B i hi hlat hdet hgs hbd hpre
          (fun r hr h1 h2 => (hsrc r hr h1 h2).imp (fun hle => by
            have hc32 : ((c - 1 : Nat) : ℚ) ≤ 32 := by exact_mod_cast (by omega : c - 1 ≤ 32)
            have hfac : (1 + ((c - 1 : Nat) : ℚ) / 4) ≤ 9 := by linarith
            exact hle.trans (mul_le_mul_of_nonneg_right hfac (pow_nonneg (by norm_num) 59))) id)
          hred hlov hrows)
      htone hpc hra hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx25 hx26 hx27 h264_v h272_v
  exact ⟨sf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

end HermiteSVP.Gen
