import Submission.GenBareiss
import Submission.LLLBounds

/-!
# Verified Exact Bareiss `delta`-LLL (`lll_run`, 1002..1199)

`run_lll_run_generic` handles `85 ≤ dn < 100` with a caller-supplied relative potential budget and lower
potential bound, plus independent input bounds `gsSqQ ≤ 2^44` and `rowSqQ ≤ 5 * 2^44`. `run_lll_run`
remains a `99/100` compatibility wrapper for existing callers.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Header slots modified by `lll_lp_loop` (including `bareiss_gs` and `bi_round_div`; excludes saved `ra` at `sb`). -/
def LLLHdr (sb a : Nat) : Prop :=
  a = sb + 56 ∨ a = sb + 64 ∨ a = sb + 72 ∨ a = sb + 232 ∨ a = sb + 248 ∨
  BareissHdr sb a

/-- Complete memory footprint modified by `lll_lp_loop`. -/
def LLLMod (bBase mBase k L sb tb : Nat) (a : Nat) : Prop :=
  InRange a bBase (bBase + 8 * (k * k)) ∨
  InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
  InRange a tb (tb + 16 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
  InRange a (tb + 36 * (8 * L)) (tb + 41 * (8 * L)) ∨
  InRange a (tb + 42 * (8 * L)) (tb + 45 * (8 * L)) ∨
  LLLHdr sb a

private theorem rdivMod_to_lllMod {bBase mBase k L sb tb a : Nat}
    (h : RdivMod (tb + 4 * (8 * L)) L sb tb a) : LLLMod bBase mBase k L sb tb a := by
  simp only [RdivMod, SdivHdr, LLLMod, LLLHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h <;> omega

private theorem bareissMod_to_lllMod {bBase mBase k L sb tb a : Nat}
    (h : BareissMod mBase k L sb tb a) : LLLMod bBase mBase k L sb tb a := by
  simp only [BareissMod, LLLMod, LLLHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h|h|h <;> omega

private theorem mulsMod_to_lllMod {bBase mBase k L sb tb dst a : Nat}
    (hdst : tb ≤ dst ∧ dst + 16 * L ≤ tb + 16 * (8 * L))
    (h : InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨ InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) :
    LLLMod bBase mBase k L sb tb a := by
  simp only [MulsHdr, LLLMod, LLLHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h <;> omega

private theorem bAddr_le_end {bBase k r c : Nat} (hr : r < k) (hc : c < k) :
    bAddr bBase k r c + 8 ≤ bBase + 8 * (k * k) := by
  have h1 : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h2 := Nat.mul_le_mul_left 8 h1
  have h3 : bAddr bBase k r c = bBase + 8 * (r * k + c) := by unfold bAddr; ring
  omega

private theorem not_bareissMod_b {bBase mBase k L sb tb r c : Nat}
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hr : r < k) (hc : c < k) :
    ¬BareissMod mBase k L sb tb (bAddr bBase k r c) := by
  intro h
  have hrc := bAddr_le_end (bBase := bBase) hr hc
  have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
  simp only [BareissMod, BareissHdr, InRange] at h
  rcases h with h | h | h | h | h
  · rcases hb_m with h1 | h1 <;> omega
  · rcases hb_tb with h2 | h2 <;> omega
  · rcases hb_tb with h2 | h2 <;> omega
  · rcases hb_tb with h2 | h2 <;> omega
  · rcases hb_hdr with h3 | h3 <;> omega

private theorem triAddr_disj_slot {mBase k L tb r c slot w : Nat}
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

private theorem triAddr_disj_hdr {mBase k L sb r c : Nat}
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (hr : r < k) (hc : c ≤ r) :
    triAddr mBase L r c + 8 * L ≤ sb ∨ sb + 256 ≤ triAddr mBase L r c := by
  have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
  have hge := triAddr_ge mBase L r c
  rcases hm_hdr with h | h
  · exact Or.inl (hle.trans h)
  · exact Or.inr (h.trans hge)

/-- Signed value of `bi_sub` when the exact difference fits in signed `M` limbs. -/
private theorem getS_sub_of_mod {s s' : State} {dst pa pb M : Nat}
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

/-- Signed value of `bi_mul_small` when the exact product fits in signed `L2` limbs. -/
theorem getS_mul_small_eq {s s' : State} {dst pa L2 : Nat} {m : BitVec 64}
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

/-- Arithmetic helpers for `-1` (`4095`) and `-2` (`4094`) `ADDI` immediates. -/
theorem bv64_add_4095_eq {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq h2, bv64_toNat_eq (by omega),
      show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
  omega

theorem bv64_add_4094_eq {n : Nat} (h1 : 2 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (4094 : BitVec 12) = BitVec.ofNat 64 (n - 2) := by
  have hse : signExtend12 (4094 : BitVec 12) = BitVec.ofInt 64 (-2) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq h2, bv64_toNat_eq (by omega),
      show (BitVec.ofInt 64 (-2)).toNat = 2 ^ 64 - 2 by decide]
  omega

theorem bv64_blt_neg1_zero_true : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide

theorem bv64_blt_nat_zero_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_false_iff_not, not_lt,
    bv64_toNat_eq (by omega : n < 2 ^ 64), show (0#64 : BitVec 64).toNat = 0 by decide]
  split_ifs <;> omega

theorem bv64_bge_false_nat {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_true_eq, bv64_toNat_eq (by omega : a < 2 ^ 64),
    bv64_toNat_eq (by omega : b < 2 ^ 64)]
  split_ifs <;> omega

theorem bv64_bge_true_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_false_iff_not, not_lt, bv64_toNat_eq (by omega : a < 2 ^ 64),
    bv64_toNat_eq (by omega : b < 2 ^ 64)]
  split_ifs <;> omega

theorem bv64_bAddr_eq {bBase k r c : Nat} (h : bBase + (r * (8 * k) + 8 * c) < 2 ^ 64) :
    BitVec.ofNat 64 bBase + BitVec.ofNat 64 r * BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * c) =
      BitVec.ofNat 64 (bAddr bBase k r c) := by
  rw [← BitVec.ofNat_mul, bv64_add, bv64_add, Nat.add_assoc]; rfl

theorem bAddr_word {regions : MemoryRegions} {bBase k r c : Nat} {w : Bool}
    (hb : BufOk regions bBase (k * k) w) (hr : r < k) (hc : c < k) :
    bAddr bBase k r c + 8 ≤ MEMORY_BYTES ∧ bAddr bBase k r c % 8 = 0 ∧
    regions.permits image (bAddr bBase k r c) 8 w = true := by
  have hi : r * k + c < k * k := by nlinarith
  have hw := hb.word hi
  have heq : bBase + 8 * (r * k + c) = bAddr bBase k r c := by unfold bAddr; ring
  rwa [heq] at hw

/-- Helper: `rowSqQ` gives `|B[r][c]|^2 ≤ rowSqQ B r`. -/
theorem entry_sq_le_rowSqQ {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat} (hr : r < k) (hc : c < k) :
    (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 ≤ rowSqQ B r hr := by
  rw [rowSqQ_eq_sum]
  exact Finset.single_le_sum (f := fun i : Fin k => (B ⟨r, hr⟩ i : ℚ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨c, hc⟩ : Fin k))

/-- Helper: `rowSqQ ≤ 2^81` implies `|B[r][c]| < 2^41`. -/
theorem entry_lt_2p41 {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat} (hr : r < k) (hc : c < k)
    (hrow : rowSqQ B r hr ≤ (2 : ℚ) ^ 81) :
    |B ⟨r, hr⟩ ⟨c, hc⟩| < 2 ^ 41 := by
  have h1 := (entry_sq_le_rowSqQ B hr hc).trans hrow
  have h2 : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 < ((2 : ℚ) ^ 41) ^ 2 := by
    have : (2 : ℚ) ^ 81 < ((2 : ℚ) ^ 41) ^ 2 := by norm_num
    linarith
  have h3 : (|B ⟨r, hr⟩ ⟨c, hc⟩| : ℚ) < (2 : ℚ) ^ 41 := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2 ^ 41) hge 2
    rw [sq_abs] at this; linarith
  exact_mod_cast h3

/-- Helper: `|rowSqQ| ≤ 5 * 2^44` implies `|B[r][c]| < 2^24`. -/
theorem entry_lt_2p24 {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat} (hr : r < k) (hc : c < k)
    (hrow : rowSqQ B r hr ≤ 5 * (2 : ℚ) ^ 44) :
    |B ⟨r, hr⟩ ⟨c, hc⟩| < 2 ^ 24 := by
  have h1 := (entry_sq_le_rowSqQ B hr hc).trans hrow
  have h2 : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 < ((2 : ℚ) ^ 24) ^ 2 := by norm_num at h1 ⊢; linarith
  have h3 : (|B ⟨r, hr⟩ ⟨c, hc⟩| : ℚ) < (2 : ℚ) ^ 24 := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2 ^ 24) hge 2
    rw [sq_abs] at this; linarith
  exact_mod_cast h3

/-- Helper: `rowSqQ ≤ 2^81` for all `r` and `gsSqQ ≤ 2^44` implies `|minorB| < 2^767` and `|partial dot| < 2^767`. -/
theorem lll_bareiss_bounds {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk16 : k ≤ 16)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 81) :
    (∀ i j n, (hi : i < k) → (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then B ⟨i, hi⟩ t * B ⟨j, by omega⟩ t else 0| < 2 ^ 767) ∧
    (∀ t r c, t ≤ k → r < k → c < k →
      |minorB (gramMat B) t r c| < 2 ^ 767) := by
  constructor
  · intro i j n hi hj hn
    have hsum : |∑ t : Fin k, if t.val < n then B ⟨i, hi⟩ t * B ⟨j, by omega⟩ t else 0| ≤
        ∑ t : Fin k, (2 : Int) ^ 82 := by
      calc _ ≤ ∑ t : Fin k, |if t.val < n then B ⟨i, hi⟩ t * B ⟨j, by omega⟩ t else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin k, (2 : Int) ^ 82 := Finset.sum_le_sum fun t _ => by
            split_ifs
            · have hi' := entry_lt_2p41 B hi t.isLt (hrows i hi)
              have hj' := entry_lt_2p41 B (by omega : j < k) t.isLt (hrows j (by omega))
              rw [abs_mul]
              have hmul : |B ⟨i, hi⟩ t| * |B ⟨j, by omega⟩ t| ≤ (2 ^ 41 : Int) * 2 ^ 41 :=
                mul_le_mul hi'.le hj'.le (abs_nonneg _) (by norm_num)
              exact hmul.trans (by norm_num)
            · norm_num
    have htot : ∑ _t : Fin k, (2 : Int) ^ 82 = (k : Int) * 2 ^ 82 := by simp
    rw [htot] at hsum
    have hk_le : (k : Int) * 2 ^ 82 < 2 ^ 767 := by
      have hk16' : (k : Int) ≤ 16 := by exact_mod_cast hk16
      calc (k : Int) * 2 ^ 82 ≤ 16 * 2 ^ 82 := mul_le_mul_of_nonneg_right hk16' (by norm_num)
        _ = 2 ^ 86 := by norm_num
        _ < 2 ^ 767 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num : 86 < 767)
    exact lt_of_le_of_lt hsum hk_le
  · intro t r c ht hr hc
    by_cases htk : t = k
    · subst htk; rw [minorB_eq_zero_of_lt_left _ le_rfl hr hc]; exact pow_pos (by norm_num) 767
    · have ht15 : t ≤ 15 := by omega
      have hbd := bD_le_pow B hdet (by norm_num : (0 : ℚ) ≤ 2 ^ 44) hgs ht
      have hbd_nn : (0 : ℚ) ≤ bD (gramMat B) t := by exact_mod_cast (bD_gram_pos B hdet ht).le
      have hbd_sq : (bD (gramMat B) t : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 44) ^ 30 := by
        have h1 : (bD (gramMat B) t : ℚ) ≤ (2 : ℚ) ^ (44 * 15) := by
          calc _ ≤ ((2 : ℚ) ^ 44) ^ t := hbd
            _ ≤ ((2 : ℚ) ^ 44) ^ 15 := pow_le_pow_right₀ (by norm_num) ht15
            _ = (2 : ℚ) ^ (44 * 15) := by rw [← pow_mul]
        have h2 := pow_le_pow_left₀ hbd_nn h1 2
        simpa [← pow_mul] using h2
      have hmsq := minorB_sq_le B hdet ht hr hc
      have hrr := hrows r hr
      have hcc := hrows c hc
      have hprod : (bD (gramMat B) t : ℚ) ^ 2 * rowSqQ B r hr * rowSqQ B c hc <
          ((2 : ℚ) ^ 767) ^ 2 := by
        have h1 := mul_le_mul hbd_sq hrr (rowSqQ_nonneg B hr) (by positivity)
        have h2 := mul_le_mul h1 hcc (rowSqQ_nonneg B hc) (by positivity)
        have h3 : ((2 : ℚ) ^ 44) ^ 30 * (2 : ℚ) ^ 81 * (2 : ℚ) ^ 81 < ((2 : ℚ) ^ 767) ^ 2 := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
          exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by norm_num : 44 * 30 + 81 + 81 < 767 * 2)
        exact h2.trans_lt h3
      have hsq_lt : (minorB (gramMat B) t r c : ℚ) ^ 2 < ((2 : ℚ) ^ 767) ^ 2 := hmsq.trans_lt hprod
      have habsQ : |(minorB (gramMat B) t r c : ℚ)| < (2 : ℚ) ^ 767 := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 767) hge 2
        rw [sq_abs] at this; linarith
      exact_mod_cast habsQ

/-- Helper: `lllPhi (gramMat B) ≤ 2^5280` when `k ≤ 16` and `∀ t < k, gsSqQ B t ≤ 2^44`. -/
theorem lllPhi_le_2p5280 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk16 : k ≤ 16) (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44) :
    lllPhi (gramMat B) ≤ 2 ^ 5280 := by
  have hQ : (lllPhi (gramMat B) : ℚ) ≤ ((2 : ℚ) ^ 44) ^ (∑ m ∈ Finset.Ico 1 k, m) := by
    rw [lllPhi, Int.cast_prod]
    calc ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ)
        ≤ ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 44) ^ m := by
          have hsub : ∀ S : Finset Nat, (∀ m ∈ S, m ≤ k) →
              ∏ m ∈ S, (bD (gramMat B) m : ℚ) ≤ ∏ m ∈ S, ((2 : ℚ) ^ 44) ^ m := fun S hS => by
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              have ha_le : a ≤ k := hS a (Finset.mem_cons_self a s)
              have hs_le : ∀ m ∈ s, m ≤ k := fun m hm => hS m (Finset.mem_cons_of_mem hm)
              have hnn_a : (0 : ℚ) ≤ bD (gramMat B) a := by exact_mod_cast (bD_gram_pos B hdet ha_le).le
              have hnn_s : (0 : ℚ) ≤ ∏ m ∈ s, (bD (gramMat B) m : ℚ) :=
                Finset.prod_nonneg fun m hm => by exact_mod_cast (bD_gram_pos B hdet (hs_le m hm)).le
              exact mul_le_mul (bD_le_pow B hdet (by norm_num) hgs ha_le) (ih hs_le) hnn_s (by positivity)
          exact hsub _ fun m hm => (Finset.mem_Ico.mp hm).2.le
      _ = ((2 : ℚ) ^ 44) ^ (∑ m ∈ Finset.Ico 1 k, m) :=
          Finset.prod_pow_eq_pow_sum (Finset.Ico 1 k) (fun m => m) ((2 : ℚ) ^ 44)
  have hsum_le : ∑ m ∈ Finset.Ico 1 k, m ≤ 120 := by
    have : Finset.Ico 1 k ⊆ Finset.Ico 1 16 := Finset.Ico_subset_Ico_right hk16
    calc ∑ m ∈ Finset.Ico 1 k, m ≤ ∑ m ∈ Finset.Ico 1 16, m :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => Nat.zero_le _)
      _ = 120 := by decide
  have hfin : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ 5280 := by
    calc _ ≤ ((2 : ℚ) ^ 44) ^ (∑ m ∈ Finset.Ico 1 k, m) := hQ
      _ ≤ ((2 : ℚ) ^ 44) ^ 120 := pow_le_pow_right₀ (by norm_num) hsum_le
      _ = (2 : ℚ) ^ 5280 := by rw [← pow_mul]
  exact_mod_cast hfin

/-- Row-update loop `lll_upd` (1049..1059): `B[i][c] := B[i][c] - q * B[j][c]` for `c = t..k-1`. -/
private theorem lll_upd_loop {regions : MemoryRegions} {bBase k i j : Nat} {q : Int}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hi : i < k) (hj : j < k) (hji : j < i) (hk : k < 2 ^ 20)
    (hq_fit : |q| < 2 ^ 63)
    (hres_fit : ∀ c (hc : c < k),
      |q * B0 ⟨j, hj⟩ ⟨c, hc⟩| < 2 ^ 63 ∧
      |B0 ⟨i, hi⟩ ⟨c, hc⟩ - q * B0 ⟨j, hj⟩ ⟨c, hc⟩| < 2 ^ 63) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      readB s bBase k = (fun r c =>
        if r.val = i ∧ c.val < t then B0 ⟨i, hi⟩ c - q * B0 ⟨j, hj⟩ c else B0 r c) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1049) →
      s.getReg .x7 = BitVec.ofNat 64 (bBase + i * (8 * k)) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x28 = BitVec.ofNat 64 (bBase + j * (8 * k)) →
      s.getReg .x29 = BitVec.ofNat 64 t →
      s.getReg .x31 = BitVec.ofInt 64 q →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * 13) (2 + rem * 13) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1060) ∧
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
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1049) (target := 1060) (by omega) hpc dec_1049 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, bv64_bge_true_nat le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (44 : BitVec 13) = BitVec.ofNat 13 44 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1049) (target := 1060) (off := 44) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, ?_⟩
    funext r c
    have hread : readB s1 bBase k r c = readB s bBase k r c := by simp [readB, rdW, MachineState.getMem, hm1]
    rw [hread, hB]; simp [rowUpdate, c.isLt, show (r = ⟨i, hi⟩) ↔ r.val = i from ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩]
  | succ rem ih =>
    intro t s hsum hB hpc hx7 hx8 hx28 hx29 hx31
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1049) (target := 1050) (by omega) hpc dec_1049 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, bv64_bge_false_nat ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1049))
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1050) (rd := .x30) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpc1 dec_1050 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x29).trans hx29, slli3_eq_mul8 (by omega)]) (by decide)
    have hx7_2 := (hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)
    have hx28_2 := (hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)
    have hai : bBase + i * (8 * k) + 8 * t = bAddr bBase k i t := by unfold bAddr; ring
    have haj : bBase + j * (8 * k) + 8 * t = bAddr bBase k j t := by unfold bAddr; ring
    have hwi := bAddr_word hb hi ht_lt
    have hwir := bAddr_word hb.toRead hi ht_lt
    have hwjr := bAddr_word hb.toRead hj ht_lt
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1051) (rd := .x10) (val := BitVec.ofNat 64 (bAddr bBase k i t)) (by omega) hpc2 dec_1051 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx7_2, hx30_2, bv64_add, hai]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1052) (addr := bAddr bBase k i t) (by omega) hpc3 dec_1052 (by rw [hx10_3, sext12_zero, BitVec.add_zero]) hwir.1 hwir.2.1 hwir.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1053) (rd := .x12) (val := BitVec.ofNat 64 (bAddr bBase k j t)) (by omega) hpc4 dec_1053 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans hx28_2), (hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans hx30_2), bv64_add, haj]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 1054) (addr := bAddr bBase k j t) (by omega) hpc5 dec_1054 (by rw [hx12_5, sext12_zero, BitVec.add_zero]) hwjr.1 hwjr.2.1 hwjr.2.2 (by decide)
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
    obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1055) (rd := .x12) (val := BitVec.ofInt 64 (q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩)) (by omega) hpc6 dec_1055 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx31_6, hx12_6, hmul_val]) (by decide)
    have hx11_7 := (hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4))
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 1056) (rd := .x11) (val := BitVec.ofInt 64 (B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩)) (by omega) hpc7 dec_1056 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_7, hx12_7, hsub_val]) (by decide)
    have hx10_8 := (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3))))
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8) (idx := 1057) (addr := bAddr bBase k i t) (by omega) hpc8 dec_1057 (by rw [hx10_8, sext12_zero, BitVec.add_zero]) hwi.1 hwi.2.1 hwi.2.2
    have hx29_9 := (hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29))))))))
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 1058) (rd := .x29) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpc9 dec_1058 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_9, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (regions := regions) (s := s10) (idx := 1059) (target := 1049) (by omega) hpc10 dec_1059 (pc_jal_bwd (off := 2097112) (by decide) (by decide) (by omega) (by decide))
    have hms8 : s8.mem = s.mem := hm8.trans (hm7.trans hms6)
    have hkeep : ∀ r, r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 ∧ r ≠ .x30 → s11.getReg r = s.getReg r := fun r hn =>
      (hr11 r).trans ((hr10 r hn.2.2.2.1).trans ((hr9 r).trans ((hr8 r hn.2.1).trans ((hr7 r hn.2.2.1).trans ((hr6 r hn.2.2.1).trans ((hr5 r hn.2.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.1).trans ((hr2 r hn.2.2.2.2).trans (hr1 r))))))))))
    have hmem_s11 : MemOnlyIn s s11 bBase (bBase + 8 * (k * k)) := fun a ha hn => by
      rw [show rdW s11 a = rdW s9 a by simp [rdW, MachineState.getMem, hm11, hm10]]
      have hdisj : a ≠ bAddr bBase k i t := by
        have hi_lt : i * k + t < k * k := by nlinarith
        have hba : bAddr bBase k i t = bBase + 8 * (i * k + t) := by unfold bAddr; ring
        have h8 : 8 * (i * k + t) + 8 ≤ 8 * (k * k) := by
          have : i * k + t + 1 ≤ k * k := hi_lt
          exact Nat.mul_le_mul_left 8 this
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
        have hf := (hres_fit t ht_lt).2
        have hmod : (B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩).bmod (2 ^ 64) =
            B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩ := by
          let v := B0 ⟨i, hi⟩ ⟨t, ht_lt⟩ - q * B0 ⟨j, hj⟩ ⟨t, ht_lt⟩
          have hv : -(2 ^ 63 : Int) < v ∧ v < 2 ^ 63 := abs_lt.mp hf
          have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by norm_num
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

/-- Row-swap loop `lll_sw` (1177..1186): swaps `B[i]` and `B[i-1]` for `c = t..k-1`. -/
private theorem lll_sw_loop {regions : MemoryRegions} {bBase k i : Nat} {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hi1 : 1 ≤ i) (hik : i < k) (hk : k < 2 ^ 20) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      readB s bBase k = (fun r c =>
        if c.val < t then rowSwap B0 ⟨i - 1, by omega⟩ ⟨i, hik⟩ r c else B0 r c) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1177) →
      s.getReg .x7 = BitVec.ofNat 64 (bBase + i * (8 * k)) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x28 = BitVec.ofNat 64 (bBase + (i - 1) * (8 * k)) →
      s.getReg .x29 = BitVec.ofNat 64 t →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * 10) (2 + rem * 10) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1187) ∧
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
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1177) (target := 1187) (by omega) hpc dec_1177 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, bv64_bge_true_nat le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1177) (target := 1187) (off := 40) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, ?_⟩
    funext r c
    have hread : readB s1 bBase k r c = readB s bBase k r c := by simp [readB, rdW, MachineState.getMem, hm1]
    rw [hread, hB]; dsimp only; rw [if_pos c.isLt]
  | succ rem ih =>
    intro t s hsum hB hpc hx7 hx8 hx28 hx29
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1177) (target := 1178) (by omega) hpc dec_1177 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx29, hx8, bv64_bge_false_nat ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1177))
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1178) (rd := .x30) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpc1 dec_1178 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x29).trans hx29, slli3_eq_mul8 (by omega)]) (by decide)
    have hai : bBase + i * (8 * k) + 8 * t = bAddr bBase k i t := by unfold bAddr; ring
    have haj : bBase + (i - 1) * (8 * k) + 8 * t = bAddr bBase k (i - 1) t := by unfold bAddr; ring
    have hwi := bAddr_word hb hik ht_lt
    have hwj := bAddr_word hb (by omega : i - 1 < k) ht_lt
    have hwir := bAddr_word hb.toRead hik ht_lt
    have hwjr := bAddr_word hb.toRead (by omega : i - 1 < k) ht_lt
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1179) (rd := .x10) (val := BitVec.ofNat 64 (bAddr bBase k i t)) (by omega) hpc2 dec_1179 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7), hx30_2, bv64_add, hai]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1180) (rd := .x11) (val := BitVec.ofNat 64 (bAddr bBase k (i - 1) t)) (by omega) hpc3 dec_1180 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)), (hr3 .x30 (by decide)).trans hx30_2, bv64_add, haj]) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 1181) (addr := bAddr bBase k i t) (by omega) hpc4 dec_1181 (by rw [(hr4 .x10 (by decide)).trans hx10_3, sext12_zero, BitVec.add_zero]) hwir.1 hwir.2.1 hwir.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx13_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 1182) (addr := bAddr bBase k (i - 1) t) (by omega) hpc5 dec_1182 (by rw [(hr5 .x11 (by decide)).trans hx11_4, sext12_zero, BitVec.add_zero]) hwjr.1 hwjr.2.1 hwjr.2.2 (by decide)
    have hms6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hx10_6 := (hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3))
    have hx11_6 := (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6) (idx := 1183) (addr := bAddr bBase k i t) (by omega) hpc6 dec_1183 (by rw [hx10_6, sext12_zero, BitVec.add_zero]) hwi.1 hwi.2.1 hwi.2.2
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 1184) (addr := bAddr bBase k (i - 1) t) (by omega) hpc7 dec_1184 (by rw [(hr7 .x11).trans hx11_6, sext12_zero, BitVec.add_zero]) hwj.1 hwj.2.1 hwj.2.2
    have hx29_8 := (hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 1185) (rd := .x29) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpc8 dec_1185 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_8, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (s := s9) (idx := 1186) (target := 1177) (by omega) hpc9 dec_1186 (pc_jal_bwd (off := 2097116) (by decide) (by decide) (by omega) (by decide))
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


/-- Cycle cost helpers for `GenLLL` (`dim-8`, `k ≤ 8, L = 6`). -/
def cBareiss (k L : Nat) : Nat :=
  20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
    bmISum k 0 k * (32 + 8 * L) +
    bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))

def cRdiv (L : Nat) : Nat := 290 + 240 * L + 128 * L * (76 + 40 * L)

def cSrStep (k L : Nat) : Nat := 80 + cRdiv L + (4 + 8 * L) + (2 + 13 * k) + cBareiss k L

def cLov1 (L : Nat) : Nat :=
  100 + (3 + 8 * L) + 2 * (120 + 64 * L + L * (13 + 21 * L)) + 2 * (4 + 15 * (2 * L))

def cLov2 (L : Nat) : Nat :=
  60 + (120 + 64 * L + L * (13 + 21 * L)) + 2 * (4 + 15 * (2 * L)) + (14 + 10 * (2 * L))

def cLov (k L : Nat) : Nat :=
  cLov1 L + cLov2 L + 40 + (3 + 8 * L) + (2 + 10 * k)

def cLllIter (k L : Nat) : Nat := 20 + cBareiss k L + (k - 1) * cSrStep k L + cLov k L

/-- Unified geometric envelope: `(5/3)^j * (9/2)^d ≤ 1.4e9` for `j + d ≤ 14`. -/
private theorem lll_sr_geom_le {j d : Nat} (h : j + d ≤ 14) :
    ((5 : ℚ) / 3) ^ j * ((9 : ℚ) / 2) ^ d ≤ 1400000000 := by
  have h1 : ((5 : ℚ) / 3) ^ j ≤ ((9 : ℚ) / 2) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2 : ((5 : ℚ) / 3) ^ j * ((9 : ℚ) / 2) ^ d ≤ ((9 : ℚ) / 2) ^ (j + d) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : ((9 : ℚ) / 2) ^ (j + d) ≤ ((9 : ℚ) / 2) ^ 14 :=
    pow_le_pow_right₀ (by norm_num) h
  have h4 : ((9 : ℚ) / 2) ^ 14 ≤ 1400000000 := by norm_num
  exact (h2.trans h3).trans h4

/-- Row norm bound for row `i` during `lll_sr` (`k ≤ 16`): `rowSqQ B i ≤ 2^81`. -/
private theorem lll_sr_row_le {k i j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk16 : k ≤ 16) (hik : i < k) (hji : j < i)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44)
    (hmu_hi : ∀ l (hl : l ≤ j),
      gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) ≤
        (5 * ((9 : ℚ) / 2) ^ (i - 1 - j)) * ((5 : ℚ) / 3) ^ (j - l) * (2 : ℚ) ^ 44)
    (hred_hi : ∀ l, j < l → l < i →
      2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) :
    rowSqQ B i hik ≤ (2 : ℚ) ^ 81 := by
  rw [rowSqQ_eq_bStar_sum B hdet hik]
  have hα_ge1 : (1 : ℚ) ≤ (5 : ℚ) / 3 := by norm_num
  have hgeom := lll_sr_geom_le (j := j) (d := i - 1 - j) (by omega)
  have hsum : ∑ l : Fin i, gsMuQ B i l.val hik (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ l : Fin i, (if l.val ≤ j then (5 * 1400000000 : ℚ) * (2 : ℚ) ^ 44
                    else (1 / 4 : ℚ) * (2 : ℚ) ^ 44) :=
    Finset.sum_le_sum fun l _ => by
      by_cases hle : l.val ≤ j
      · simp only [hle, ite_true]
        have h1 := hmu_hi l.val hle
        have h2 : ((5 : ℚ) / 3) ^ (j - l.val) ≤ ((5 : ℚ) / 3) ^ j :=
          pow_le_pow_right₀ hα_ge1 (by omega)
        have h3 : (5 * ((9 : ℚ) / 2) ^ (i - 1 - j)) * ((5 : ℚ) / 3) ^ (j - l.val) ≤ 5 * 1400000000 := by
          have h3a : ((9 : ℚ) / 2) ^ (i - 1 - j) * ((5 : ℚ) / 3) ^ (j - l.val) ≤
              ((9 : ℚ) / 2) ^ (i - 1 - j) * ((5 : ℚ) / 3) ^ j :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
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
  have hpart : ∑ l : Fin i, (if l.val ≤ j then (5 * 1400000000 : ℚ) * (2 : ℚ) ^ 44
                              else (1 / 4 : ℚ) * (2 : ℚ) ^ 44) ≤
      (15 * (5 * 1400000000) : ℚ) * (2 : ℚ) ^ 44 + (15 / 4 : ℚ) * (2 : ℚ) ^ 44 := by
    rw [Finset.sum_ite]
    have hc1 : (Finset.univ.filter (fun l : Fin i => l.val ≤ j)).card ≤ 15 := by
      calc _ ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_filter_le _ _
        _ = i := by simp
        _ ≤ 15 := by omega
    have hc2 : (Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j)).card ≤ 15 := by
      calc _ ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_filter_le _ _
        _ = i := by simp
        _ ≤ 15 := by omega
    have h1 : ∑ _l ∈ Finset.univ.filter (fun l : Fin i => l.val ≤ j),
        (5 * 1400000000 : ℚ) * (2 : ℚ) ^ 44 ≤ (15 * (5 * 1400000000) : ℚ) * (2 : ℚ) ^ 44 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc1Q : ((Finset.univ.filter (fun l : Fin i => l.val ≤ j)).card : ℚ) ≤ 15 := by exact_mod_cast hc1
      nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 44]
    have h2 : ∑ _l ∈ Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j), (1 / 4 : ℚ) * (2 : ℚ) ^ 44 ≤
        (15 / 4 : ℚ) * (2 : ℚ) ^ 44 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc2Q : ((Finset.univ.filter (fun l : Fin i => ¬l.val ≤ j)).card : ℚ) ≤ 15 := by exact_mod_cast hc2
      nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 44]
    exact add_le_add h1 h2
  have hgs_i := hgs i hik
  nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 44]

/-- Helper: extract signed `i64` from `rdW s addr` when `getS s addr L = q` and `|q| < 2^63`. -/
theorem rdW_toInt_of_getS {s : State} {addr L : Nat} {q : Int}
    (hLpos : 0 < L) (hS : getS s addr L = q) (hq : |q| < 2 ^ 63) :
    rdW s addr = BitVec.ofInt 64 q := by
  have hlt_u := getU_lt s addr L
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
    have h := getU_succ s addr 0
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

/-- Helper: `getU s addr L = 0 ↔ q = 0` when `getS s addr (2 * L) = q` and `|q| < 2^(64 * L - 1)`. -/
theorem getU_low_zero_iff_of_getS2L {s : State} {addr L : Nat} {q : Int}
    (hLpos : 0 < L) (hS : getS s addr (2 * L) = q)
    (hq : |q| < 2 ^ (64 * L - 1)) :
    getU s addr L = 0 ↔ q = 0 := by
  have htrunc := getS_trunc_eq hLpos hS (by linarith [abs_lt.mp hq]) (abs_lt.mp hq).2
  have hlt := getU_lt s addr L
  unfold getS at htrunc; dsimp only at htrunc
  constructor
  · intro h0; rw [h0] at htrunc; simp at htrunc; exact htrunc.symm
  · intro hq0; subst hq0; split_ifs at htrunc <;> omega

private theorem minorB_rowUpdate_lt {k : Nat} (B : Fin k → Fin k → Int) {i j b a : Nat}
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

/-- Non-zero row update + Bareiss refresh block (`1038..1060`) extracted from `lll_sr_loop`. -/
private theorem lll_sr_upd_bar {regions : MemoryRegions} {bBase mBase k L sb tb i j : Nat}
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
    (hL12 : L = 12) (hji : j < i) (hik : i < k) (hk16 : k ≤ 16)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hq_lt39 : |q| < 2 ^ 39)
    (hres_fit : ∀ c (hc : c < k),
      |q * B ⟨j, by omega⟩ ⟨c, hc⟩| < 2 ^ 63 ∧
      |B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, by omega⟩ ⟨c, hc⟩| < 2 ^ 63)
    (hB'_det : (Matrix.of (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)).det ≠ 0)
    (hB'_gs : ∀ t (ht : t < k), gsSqQ (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) t ht ≤ (2 : ℚ) ^ 44)
    (hB'_rows77 : ∀ r (hr : r < k), rowSqQ (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) r hr ≤ (2 : ℚ) ^ 81)
    {u1 : State}
    (hpcu1 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 1038))
    (hx8 : u1.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : u1.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : u1.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : u1.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : u1.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : u1.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : u1.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx27 : u1.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h64 : rdW u1 (sb + 64) = BitVec.ofNat 64 i)
    (h72 : rdW u1 (sb + 72) = BitVec.ofNat 64 j)
    (htone : getS u1 (tb + 30 * (8 * L)) L = 1)
    (hq_val : getS u1 (tb + 4 * (8 * L)) (2 * L) = q)
    (hB : readB u1 bBase k = B) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    ∃ bar : State,
      GuardedRunsLe regions u1 bar (21 + (2 + 13 * k) + cBareiss k L) (21 + (2 + 13 * k) + cBareiss k L) ∧
      bar.pc = BitVec.ofNat 64 (4096 + 4 * 1061) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = u1.getReg r) ∧
      MemExcept u1 bar (LLLMod bBase mBase k L sb tb) ∧
      rdW bar (sb + 64) = BitVec.ofNat 64 i ∧
      rdW bar (sb + 72) = BitVec.ofNat 64 j ∧
      getS bar (tb + 30 * (8 * L)) L = 1 ∧
      readB bar bBase k = B' ∧
      (∀ r c, r < k → c ≤ r → getS bar (triAddr mBase L r c) L = minorB (gramMat B') c r c) := by
  intro B'
  have hjk : j < k := by omega
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64 := by have := h_bars.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1038) (rd := .x5) (val := 4#64) (by omega) hpcu1 dec_1038 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx5_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1039) (rd := .x5) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcu2 dec_1039 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u2, (hru2 .x18 (by decide)).trans hx18, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx5_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1040) (rd := .x5) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcu3 dec_1040 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans hx22), hx5_u3, bv64_add]) (by decide)
  have hq0r := h_tq.toRead.word (show 0 < 2 * L by omega)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx31_u5, hru5⟩ := step_ld_ex (regions := regions) (s := u4) (idx := 1041) (addr := tb + 4 * (8 * L)) (by omega) hpcu4 dec_1041 (by rw [hx5_u4, sext12_zero, BitVec.add_zero]) hq0r.1 hq0r.2.1 hq0r.2.2 (by decide)
  have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
  have hq_word : u5.getReg .x31 = BitVec.ofInt 64 q := by
    rw [hx31_u5, show rdW u4 (tb + 4 * (8 * L)) = rdW u1 (tb + 4 * (8 * L)) by simp [rdW, MachineState.getMem, hmu4_u1]]
    exact rdW_toInt_of_getS (by omega : 0 < 2 * L) hq_val (by have : (2 : Int) ^ 39 < 2 ^ 63 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num); omega)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx5_u6, hru6⟩ := step_ld_ex (regions := regions) (s := u5) (idx := 1042) (addr := sb + 64) (by omega) hpcu5 dec_1042 (by rw [(hru5 .x21 (by decide)).trans ((hru4 .x21 (by decide)).trans ((hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans hx21))), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx6_u7, hru7⟩ := step_ld_ex (regions := regions) (s := u6) (idx := 1043) (addr := sb + 72) (by omega) hpcu6 dec_1043 (by rw [(hru6 .x21 (by decide)).trans ((hru5 .x21 (by decide)).trans ((hru4 .x21 (by decide)).trans ((hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans hx21)))), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
  have hmu7_u1 : u7.mem = u1.mem := hmu7.trans (hmu6.trans (hmu5.trans hmu4_u1))
  have hx5_u7 : u7.getReg .x5 = BitVec.ofNat 64 i := (hru7 .x5 (by decide)).trans (hx5_u6.trans (by simp [rdW, MachineState.getMem, hmu5, hmu4, hmu3, hmu2]; exact h64))
  have hx6_u7' : u7.getReg .x6 = BitVec.ofNat 64 j := hx6_u7.trans (by simp [rdW, MachineState.getMem, hmu6, hmu5, hmu4, hmu3, hmu2]; exact h72)
  have hcs_u7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u7.getReg r = u1.getReg r := fun r hr _ => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hru7 r hn.2.1).trans ((hru6 r hn.1).trans ((hru5 r hn.2.2).trans ((hru4 r hn.1).trans ((hru3 r hn.1).trans (hru2 r hn.1)))))
  obtain ⟨u8, ru8, hpcu8, hmu8, hx7_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1044) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpcu7 dec_1044 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u7, (hcs_u7 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx7_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 1045) (rd := .x7) (val := BitVec.ofNat 64 (bBase + i * (8 * k))) (by omega) hpcu8 dec_1045 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru8 .x19 (by decide)).trans ((hcs_u7 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19), hx7_u8, bv64_add]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx28_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 1046) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k))) (by omega) hpcu9 dec_1046 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x6 (by decide)).trans ((hru8 .x6 (by decide)).trans hx6_u7'), (hru9 .x27 (by decide)).trans ((hru8 .x27 (by decide)).trans ((hcs_u7 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx28_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 1047) (rd := .x28) (val := BitVec.ofNat 64 (bBase + j * (8 * k))) (by omega) hpcu10 dec_1047 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru10 .x19 (by decide)).trans ((hru9 .x19 (by decide)).trans ((hru8 .x19 (by decide)).trans ((hcs_u7 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))), hx28_u10, bv64_add]) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx29_u12, hru12⟩ := step_alu_ex (regions := regions) (s := u11) (idx := 1048) (rd := .x29) (val := 0#64) (by omega) hpcu11 dec_1048 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hmu12_u1 : u12.mem = u1.mem := (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans hmu8)))).trans hmu7_u1
  have hB_u12 : readB u12 bBase k = B := by
    have : readB u12 bBase k = readB u1 bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmu12_u1]
    exact this.trans hB
  obtain ⟨up, rup, hpc_up, hreg_up, hmem_up, hB_up⟩ :=
    lll_upd_loop (B0 := B) hb hik hjk hji hk20 (by omega) hres_fit k 0 u12 (by omega)
      (by rw [hB_u12]; funext r c; simp) hpcu12
      ((hru12 .x7 (by decide)).trans ((hru11 .x7 (by decide)).trans ((hru10 .x7 (by decide)).trans hx7_u9)))
      ((hru12 .x8 (by decide)).trans ((hru11 .x8 (by decide)).trans ((hru10 .x8 (by decide)).trans ((hru9 .x8 (by decide)).trans ((hru8 .x8 (by decide)).trans ((hcs_u7 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))))))
      ((hru12 .x28 (by decide)).trans hx28_u11) hx29_u12
      ((hru12 .x31 (by decide)).trans ((hru11 .x31 (by decide)).trans ((hru10 .x31 (by decide)).trans ((hru9 .x31 (by decide)).trans ((hru8 .x31 (by decide)).trans ((hru7 .x31 (by decide)).trans ((hru6 .x31 (by decide)).trans hq_word)))))))
  have hcs_up : ∀ r, IsCalleeSaved r → r ≠ .x1 → up.getReg r = u1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_up r hr h1).trans ((hru12 r hn.2.2).trans ((hru11 r hn.2.1).trans ((hru10 r hn.2.1).trans ((hru9 r hn.1).trans ((hru8 r hn.1).trans (hcs_u7 r hr h1))))))
  obtain ⟨bc, rbc, hpcbc, hmbc, hx1_bc, hrbc⟩ := step_jal_ex (regions := regions) (s := up) (idx := 1060) (target := lbl_bareiss_gs) (by omega) hpc_up dec_1060 (pc_jal_bwd (off := 2096004) (by decide) (by decide) (by omega) (by simp [lbl_bareiss_gs])) (by decide)
  have hB_bc : readB bc bBase k = B' := by
    have : readB bc bBase k = readB up bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmbc]
    exact this.trans hB_up
  have hbnds := lll_bareiss_bounds B' hB'_det hk16 hB'_gs hB'_rows77
  have htone_bc : getS bc (tb + 30 * (8 * L)) L = 1 := by
    have ht30 := h_tone.lt_pow64
    rw [show getS bc (tb + 30 * (8 * L)) L = getS u1 (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
      have hlt_l : tb + 30 * (8 * L) + 8 * l + 8 ≤ tb + 45 * (8 * L) := by rw [hL12]; omega
      rw [show rdW bc (tb + 30 * (8 * L) + 8 * l) = rdW up (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hmbc],
          hmem_up.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simp [rdW, MachineState.getMem, hmu12_u1]]
    exact htone
  obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, hM_bar⟩ :=
    run_bareiss_gs hb.toRead hm h_ta h_tb h_tq (h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      h_sa h_sb h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL2 hL49 hk20 (by omega)
      (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hb_hdr hb_m
      (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hm_hdr
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) Or.inr)
      (by rw [hB_bc]; exact hB'_det) htone_bc
      (by rw [hB_bc, hL12]; exact hbnds.1) (by rw [hB_bc, hL12]; exact hbnds.2)
      hpcbc hx1_bc
      ((hrbc .x8 (by decide)).trans ((hcs_up .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))
      ((hrbc .x9 (by decide)).trans ((hcs_up .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))
      ((hrbc .x18 (by decide)).trans ((hcs_up .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))
      ((hrbc .x19 (by decide)).trans ((hcs_up .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))
      ((hrbc .x21 (by decide)).trans ((hcs_up .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
      ((hrbc .x22 (by decide)).trans ((hcs_up .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))
      ((hrbc .x24 (by decide)).trans ((hcs_up .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24))
      ((hrbc .x27 (by decide)).trans ((hcs_up .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27))
  have hmem_bar_u1 : MemExcept u1 bar (LLLMod bBase mBase k L sb tb) :=
    (MemExcept.of_mem_eq hmu12_u1 _).trans
      ((MemExcept.of_memOnlyIn hmem_up fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
        ((MemExcept.of_mem_eq hmbc _).trans (hmem_bar.mono fun _ ha => bareissMod_to_lllMod ha)))
  have hnot_bar_64 : ¬BareissMod mBase k L sb tb (sb + 64) := by
    simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hnot_bar_72 : ¬BareissMod mBase k L sb tb (sb + 72) := by
    simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hnot_bar_30 : ∀ l, l < L → ¬BareissMod mBase k L sb tb (tb + 30 * (8 * L) + 8 * l) := by
    intro l hl; simp only [BareissMod, BareissHdr, InRange]; rcases hm_tb with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hbar_def : 20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
      bmISum k 0 k * (32 + 8 * L) +
      bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) = cBareiss k L := rfl
  have r_upd_p := (((GuardedRunsLe.of_exact ((((((((((ru2.thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)).thenDo rup).thenDo (GuardedRunsLe.of_exact rbc)).thenDo rbar
  have ht30 := h_tone.lt_pow64
  refine ⟨bar, r_upd_p.mono (by rw [hbar_def]; omega) (by simp only [instructionCycles]; rw [hbar_def]; omega),
    hpc_bar, fun r hr h1 => (hreg_bar r hr).trans ((hrbc r h1).trans (hcs_up r hr h1)),
    hmem_bar_u1,
    by rw [hmem_bar (sb + 64) (by omega) hnot_bar_64,
           show rdW bc (sb + 64) = rdW up (sb + 64) by simp [rdW, MachineState.getMem, hmbc],
           hmem_up.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           show rdW u12 (sb + 64) = rdW u1 (sb + 64) by simp [rdW, MachineState.getMem, hmu12_u1]]; exact h64,
    by rw [hmem_bar (sb + 72) (by omega) hnot_bar_72,
           show rdW bc (sb + 72) = rdW up (sb + 72) by simp [rdW, MachineState.getMem, hmbc],
           hmem_up.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           show rdW u12 (sb + 72) = rdW u1 (sb + 72) by simp [rdW, MachineState.getMem, hmu12_u1]]; exact h72,
    by rw [show getS bar (tb + 30 * (8 * L)) L = getS bc (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_bar _ (by omega) (hnot_bar_30 l hl), htone_bc],
    by funext r c
       have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
       change (rdW bar _).toInt = _
       rw [hmem_bar _ (by omega) (not_bareissMod_b hb_m hb_tb hb_hdr r.isLt c.isLt)]
       exact congrFun (congrFun hB_bc r) c,
    by intro r c hr hc; rw [hM_bar r c hr hc, hB_bc]⟩

/-- Size-reduction inner loop `lll_sr` (1011..1064) for row `i` from `j` down to `0`. -/
private theorem lll_sr_loop {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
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
    (hL12 : L = 12) (hk1 : 1 ≤ i) (hik : i < k) (hk16 : k ≤ 16)
    {dn : Nat} (hdn_lo : 85 ≤ dn) (hdn_hi : dn < 100)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb) :
    ∀ (rem : Nat) (s : State),
      (hrem_le : rem ≤ i) →
      let B := readB s bBase k
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1011) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 64) = BitVec.ofNat 64 i →
      rdW s (sb + 72) = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      getS s (tb + 30 * (8 * L)) L = 1 →
      SameRowLat B0 B →
      (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2 →
      (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44) →
      (∀ a b, 1 ≤ a → a < i → b < a → 2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1)) →
      (∀ a, 1 ≤ a → a < i →
        (dn : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1))) →
      (∀ r (hr : r < k), r ≠ i → rowSqQ B r hr ≤ 5 * (2 : ℚ) ^ 44) →
      (∀ l (hl : l < rem),
        gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) ≤
          (5 * ((9 : ℚ) / 2) ^ (i - rem)) * ((5 : ℚ) / 3) ^ (rem - 1 - l) * (2 : ℚ) ^ 44) →
      (∀ l, rem ≤ l → l < i → 2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) →
      (∀ r c, r < k → c ≤ r → getS s (triAddr mBase L r c) L = minorB (gramMat B) c r c) →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * cSrStep k L) (2 + rem * cSrStep k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1065) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (LLLMod bBase mBase k L sb tb) ∧
        rdW sf (sb + 64) = BitVec.ofNat 64 i ∧
        getS sf (tb + 30 * (8 * L)) L = 1 ∧
        SameRowLat B0 (readB sf bBase k) ∧
        (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 44) ∧
        lllPhi (gramMat (readB sf bBase k)) = lllPhi (gramMat (readB s bBase k)) ∧
        (∀ a b, 1 ≤ a → a ≤ i → b < a →
          2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
        (∀ a, 1 ≤ a → a < i →
          (dn : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
            (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
            (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
        (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44) ∧
        (∀ r c, r < k → c ≤ r →
          getS sf (triAddr mBase L r c) L = minorB (gramMat (readB sf bBase k)) c r c) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 45 * (8 * L) ≤ 2 ^ 64 := by have := h_t2num.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h72r := hhdr.toRead.word (show 9 < 32 by decide)
  have h72w := hhdr.word (show 9 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  intro rem
  induction rem with
  | zero =>
    intro s _ B hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h64 h72 htone hlat hdsq hdet hgs hred_p hlov_p hrows_ne _ hred_hi hM
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1011) (addr := sb + 72) (by omega) hpc dec_1011 (by rw [hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1012) (target := 1065) (by omega) hpc1 dec_1012 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1, show rdW s (sb + 72) = BitVec.ofInt 64 (-1) by simpa using h72, getReg_x0, bv64_blt_neg1_zero_true]; simp only [ite_true, hpc1]
          rw [show (212 : BitVec 13) = BitVec.ofNat 13 212 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1012) (target := 1065) (off := 212) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    have hBeq : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq]
    have hred_all : ∀ a b, 1 ≤ a → a ≤ i → b < a →
        2 * |minorB (gramMat (readB s bBase k)) b a b| ≤ bD (gramMat (readB s bBase k)) (b + 1) := by
      intro a b ha1 hai hba
      by_cases ha : a = i
      · subst a; exact hred_hi b (by omega) hba
      · exact hred_p a b ha1 (by omega) hba
    have hrow_i : rowSqQ (readB s bBase k) i hik ≤ 5 * (2 : ℚ) ^ 44 := by
      have hr := rowSqQ_le_of_size_red (readB s bBase k) hdet (by norm_num : (0 : ℚ) ≤ 2 ^ 44) hgs hik
        (fun l hl => hred_hi l (by omega) hl)
      have hi15 : (i : ℚ) ≤ 15 := by exact_mod_cast (by omega : i ≤ 15)
      have hfac : (1 + (i : ℚ) / 4) ≤ 5 := by linarith
      calc rowSqQ (readB s bBase k) i hik ≤ (1 + (i : ℚ) / 4) * (2 : ℚ) ^ 44 := hr
        _ ≤ 5 * (2 : ℚ) ^ 44 := mul_le_mul_of_nonneg_right hfac (pow_nonneg (by norm_num) 44)
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega),
      hpc2, fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _,
      by simp [rdW, MachineState.getMem, hmeq]; exact h64,
      by rw [show getS s2 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], htone],
      by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rwa [hBeq], by rw [hBeq], by rwa [hBeq], by rwa [hBeq],
      fun r hr => by
        rw [hBeq]
        by_cases hri : r = i
        · subst r; exact hrow_i
        · exact hrows_ne r hr hri,
      fun r c hr hc => by
        rw [show getS s2 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hBeq]
        exact hM r c hr hc⟩
  | succ rem ih =>
    intro s hrem_le B hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h64 h72 htone hlat hdsq hdet hgs hred_p hlov_p hrows_ne hmu_hi hred_hi hM
    let j := rem
    have hji : j < i := by omega
    have hjk : j < k := by omega
    have h72j : rdW s (sb + 72) = BitVec.ofNat 64 j := by simpa [j] using h72
    -- 1011..1012: check j >= 0
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1011) (addr := sb + 72) (by omega) hpc dec_1011 (by rw [hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1012) (target := 1013) (by omega) hpc1 dec_1012 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1, h72j, getReg_x0, bv64_blt_nat_zero_false (by omega)]; simp only [Bool.false_eq_true, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1012))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    have h21_2 := (hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_2 := (hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h24_2 := (hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
    have h18_2 := (hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_2 := (hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    have hm2_eq : s2.mem = s.mem := hm2.trans hm1
    -- 1013..1031: bi_round_div(T_Q, M[i][j], M[j][j])
    obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 1013) (addr := sb + 64) (by omega) hpc2 dec_1013 (by rw [h21_2, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_ld_ex (regions := regions) (s := a1) (idx := 1014) (addr := sb + 72) (by omega) hpca1 dec_1014 (by rw [(hra1 .x21 (by decide)).trans h21_2, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    have h64_a2 : a2.getReg .x5 = BitVec.ofNat 64 i := (hra2 .x5 (by decide)).trans (hx5_a1.trans (by simp [rdW, MachineState.getMem, hm2_eq]; exact h64))
    have h72_a2 : a2.getReg .x6 = BitVec.ofNat 64 j := hx6_a2.trans (by simp [rdW, MachineState.getMem, hma1, hm2_eq]; exact h72j)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1015) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpca2 dec_1015 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h64_a2, sext12_one]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1016) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpca3 dec_1016 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x5 (by decide)).trans h64_a2, hx28_a3]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1017) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca4 dec_1017 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1018) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpca5 dec_1018 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5, (hra5 .x6 (by decide)).trans ((hra4 .x6 (by decide)).trans ((hra3 .x6 (by decide)).trans h72_a2))]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1019) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i j * (8 * L))) (by omega) hpca6 dec_1019 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans h18_2))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx11_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1020) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i j)) (by omega) hpca7 dec_1020 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans h24_2)))))), hx28_a7, bv64_add]; rfl) (by decide)
    have hcs_a8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a8.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra8 r hn.2.2.1).trans ((hra7 r hn.2.2.2).trans ((hra6 r hn.2.2.2).trans ((hra5 r hn.2.2.2).trans ((hra4 r hn.2.2.2).trans ((hra3 r hn.2.2.2).trans ((hra2 r hn.2.1).trans ((hra1 r hn.1).trans (hcs2 r hr h1))))))))
    obtain ⟨b1, rb1, hpcb1, hmb1, hx6_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := a8) (idx := 1021) (addr := sb + 72) (by omega) hpca8 dec_1021 (by rw [(hcs_a8 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    have hma8_s : a8.mem = s.mem := (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))).trans hm2_eq
    have h72_b1 : b1.getReg .x6 = BitVec.ofNat 64 j := hx6_b1.trans (by simp [rdW, MachineState.getMem, hma8_s]; exact h72j)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx28_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1022) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcb1 dec_1022 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h72_b1, sext12_one]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx28_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1023) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcb2 dec_1023 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x6 (by decide)).trans h72_b1, hx28_b2]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx28_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1024) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcb3 dec_1024 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b3]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx28_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1025) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpcb4 dec_1025 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b4, (hrb4 .x6 (by decide)).trans ((hrb3 .x6 (by decide)).trans ((hrb2 .x6 (by decide)).trans h72_b1))]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx28_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1026) (rd := .x28) (val := BitVec.ofNat 64 (triIdx j j * (8 * L))) (by omega) hpcb5 dec_1026 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b5, (hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcs_a8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 1027) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcb6 dec_1027 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb6 .x24 (by decide)).trans ((hrb5 .x24 (by decide)).trans ((hrb4 .x24 (by decide)).trans ((hrb3 .x24 (by decide)).trans ((hrb2 .x24 (by decide)).trans ((hrb1 .x24 (by decide)).trans ((hcs_a8 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)))))), hx28_b6, bv64_add]; rfl) (by decide)
    obtain ⟨b8, rb8, hpcb8, hmb8, hx10_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 1028) (rd := .x10) (val := 4#64) (by omega) hpcb7 dec_1028 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b9, rb9, hpcb9, hmb9, hx10_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 1029) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcb8 dec_1029 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b8, (hrb8 .x18 (by decide)).trans ((hrb7 .x18 (by decide)).trans ((hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcs_a8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))))))]; congr 2; exact (BitVec.ofNat_mul 4 (8 * L)).symm) (by decide)
    obtain ⟨b10, rb10, hpcb10, hmb10, hx10_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 1030) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcb9 dec_1030 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb9 .x22 (by decide)).trans ((hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_a8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))))))), hx10_b9, bv64_add]) (by decide)
    obtain ⟨b11, rb11, hpcb11, hmb11, hx1_b11, hrb11⟩ := step_jal_ex (regions := regions) (s := b10) (idx := 1031) (target := lbl_bi_round_div) (by omega) hpcb10 dec_1031 (pc_jal_bwd (off := 2095196) (by decide) (by decide) (by omega) (by simp [lbl_bi_round_div])) (by decide)
    have hmb11_s : b11.mem = s.mem := (hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))))).trans hma8_s
    have hcs_b11 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b11.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrb11 r h1).trans ((hrb10 r hn.2.1).trans ((hrb9 r hn.2.1).trans ((hrb8 r hn.2.1).trans ((hrb7 r hn.2.2.1).trans ((hrb6 r hn.2.2.2).trans ((hrb5 r hn.2.2.2).trans ((hrb4 r hn.2.2.2).trans ((hrb3 r hn.2.2.2).trans ((hrb2 r hn.2.2.2).trans ((hrb1 r hn.1).trans (hcs_a8 r hr h1)))))))))))
    have htm_ij := triIdx_lt hik hji.le
    have htm_jj := triIdx_lt hjk le_rfl
    have hnum_eq : getS b11 (triAddr mBase L i j) L = minorB (gramMat (readB s bBase k)) j i j := by
      rw [show getS b11 (triAddr mBase L i j) L = getS s (triAddr mBase L i j) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb11_s], hM i j hik hji.le]
    have hden_eq : getS b11 (triAddr mBase L j j) L = bD (gramMat (readB s bBase k)) (j + 1) := by
      rw [show getS b11 (triAddr mBase L j j) L = getS s (triAddr mBase L j j) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb11_s], hM j j hjk le_rfl, minorB_diag _ hjk]
    obtain ⟨rd, rrd, hpc_rd, hreg_rd, hmem_rd, hq_rd⟩ :=
      run_bi_round_div h_tq (triAddr_buf hm hik hji.le).toRead (triAddr_buf hm hjk le_rfl).toRead
        h_tr h_tsc h_tse h_tsf h_tdent h_t2num hhdr hLpos hL49 (by omega) htb_hdr
        (Or.inl (by omega)) (by rcases htb_hdr with h|h <;> [left; right] <;> omega)
        (hm_tb.elim (fun h => Or.inl (by have := triAddr_le_end (mBase := mBase) (L := L) hik hji.le; omega))
                    (fun h => Or.inr (by have := triAddr_ge mBase L i j; omega)))
        (hm_hdr.elim (fun h => Or.inl (by have := triAddr_le_end (mBase := mBase) (L := L) hik hji.le; omega))
                     (fun h => Or.inr (by have := triAddr_ge mBase L i j; omega)))
        (hm_tb.elim (fun h => Or.inl (by have := triAddr_le_end (mBase := mBase) (L := L) hjk le_rfl; omega))
                    (fun h => Or.inr (by have := triAddr_ge mBase L j j; omega)))
        (by rcases triAddr_disj_slot hm_tb hjk le_rfl (slot := 4) (w := 16) (by decide) with h | h
            · exact Or.inl h
            · exact Or.inr (by simpa [show (16 : Nat) * L = 16 * L from rfl] using h))
        (hm_hdr.elim (fun h => Or.inl (by have := triAddr_le_end (mBase := mBase) (L := L) hjk le_rfl; omega))
                     (fun h => Or.inr (by have := triAddr_ge mBase L j j; omega)))
        (by rw [hden_eq]; exact bD_gram_pos _ hdet (by omega))
        hpcb11 hx1_b11
        ((hrb11 .x10 (by decide)).trans hx10_b10)
        ((hrb11 .x11 (by decide)).trans ((hrb10 .x11 (by decide)).trans ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans ((hrb4 .x11 (by decide)).trans ((hrb3 .x11 (by decide)).trans ((hrb2 .x11 (by decide)).trans ((hrb1 .x11 (by decide)).trans hx11_a8)))))))))))
        ((hrb11 .x12 (by decide)).trans ((hrb10 .x12 (by decide)).trans ((hrb9 .x12 (by decide)).trans ((hrb8 .x12 (by decide)).trans hx12_b7))))
        ((hcs_b11 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_b11 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_b11 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_b11 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    let B := readB s bBase k
    let q : Int := (2 * minorB (gramMat B) j i j + bD (gramMat B) (j + 1)) / (2 * bD (gramMat B) (j + 1))
    have hq_val : getS rd (tb + 4 * (8 * L)) (2 * L) = q := by rw [hq_rd, hnum_eq, hden_eq]
    have hround : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1) :=
      round_div_bound (bD_gram_pos B hdet (by omega))
    have hmu_cur : ∀ l (hl : l ≤ j), gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) ≤
        (5 * ((9 : ℚ) / 2) ^ (i - 1 - j)) * ((5 : ℚ) / 3) ^ (j - l) * (2 : ℚ) ^ 44 := by
      intro l hl; have := hmu_hi l (by omega)
      rwa [show i - (rem + 1) = i - 1 - j by omega, show rem + 1 - 1 - l = j - l by omega] at this
    have hD_ge5 : (5 : ℚ) ≤ 5 * ((9 : ℚ) / 2) ^ (i - 1 - j) := by
      have : (1 : ℚ) ≤ ((9 : ℚ) / 2) ^ (i - 1 - j) := one_le_pow₀ (by norm_num)
      linarith
    have hstep_m := lll_sr_mu_step (B := B) (hdet := hdet) (hk16 := hk16)
      (i := i) (j := j) (dn := dn) (hji := hji) (hik := hik)
      (hdn_lo := hdn_lo) (hdn_hi := hdn_hi) (M0 := (2 : ℚ) ^ 44)
      (D := 5 * ((9 : ℚ) / 2) ^ (i - 1 - j))
      (hM0 := by norm_num) (hD := hD_ge5) (hgs := hgs)
      (hred_pref := hred_p) (hlov_pref := hlov_p) (hbound_cur := hmu_cur)
      (q := q) (hq := hround)
    have hq_lt39 : |q| < 2 ^ 39 := by
      have h1 := hstep_m.1
      have hgeom := lll_sr_geom_le (j := j) (d := i - 1 - j) (by omega)
      have hsq : (q : ℚ) ^ 2 < ((2 : ℚ) ^ 39) ^ 2 := by
        have hprod_le : ((5 : ℚ) / 3) ^ j * (5 * ((9 : ℚ) / 2) ^ (i - 1 - j)) ≤ 5 * 1400000000 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 44)
        have hcap : 2 * ((5 * 1400000000 : ℚ) * (2 : ℚ) ^ 44 + 1 / 4) < ((2 : ℚ) ^ 39) ^ 2 := by norm_num
        linarith
      have hQ : |(q : ℚ)| < (2 : ℚ) ^ 39 := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2 ^ 39) hge 2
        rw [sq_abs] at this; linarith
      exact_mod_cast hQ
    have hcs_rd : ∀ r, IsCalleeSaved r → r ≠ .x1 → rd.getReg r = s.getReg r := fun r hr h1 =>
      (hreg_rd r hr).trans (hcs_b11 r hr h1)
    have hmem_rd_s : MemExcept s rd (LLLMod bBase mBase k L sb tb) :=
      (MemExcept.of_mem_eq hmb11_s _).trans (hmem_rd.mono fun _ ha => rdivMod_to_lllMod ha)
    -- 1032..1036: bi_is_zero(T_Q, L)
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := rd) (idx := 1032) (rd := .x10) (val := 4#64) (by omega) hpc_rd dec_1032 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1033) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcz1 dec_1033 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans ((hcs_rd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; congr 2; exact (BitVec.ofNat_mul 4 (8 * L)).symm) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1034) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcz2 dec_1034 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans ((hcs_rd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_z2, bv64_add]) (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1035) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_1035 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans ((hcs_rd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1036) (target := lbl_bi_is_zero) (by omega) hpcz4 dec_1036 (pc_jal_bwd (off := 2093684) (by decide) (by decide) (by omega) (by simp [lbl_bi_is_zero])) (by decide)
    have hmz5_rd : z5.mem = rd.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
    obtain ⟨iz, riz, hpc_iz, hmiz, hreg_iz, hx10_iz⟩ :=
      run_bi_is_zero ((h_tq.sub (off := 0) (n := L) (by omega)).toRead |> fun h => by simpa using h)
        (by omega) (by omega) hpcz5 hx1_z5
        ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
        ((hrz5 .x11 (by decide)).trans hx11_z4)
    have hiz_rd : iz.mem = rd.mem := hmiz.trans hmz5_rd
    have hcs_iz : ∀ r, IsCalleeSaved r → r ≠ .x1 → iz.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_iz r hn.1 hn.2.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs_rd r hr h1))))))
    have hq_zero_iff : getU z5 (tb + 4 * (8 * L)) L = 0 ↔ q = 0 := by
      rw [show getU z5 (tb + 4 * (8 * L)) L = getU rd (tb + 4 * (8 * L)) L from getU_congr fun l _ => by simp [rdW, MachineState.getMem, hmz5_rd]]
      exact getU_low_zero_iff_of_getS2L hLpos hq_val (by rw [hL12]; have : (2 : Int) ^ 39 < 2 ^ (64 * 12 - 1) := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num); omega)
    have hnot_rdiv_64 : ¬RdivMod (tb + 4 * (8 * L)) L sb tb (sb + 64) := by
      simp only [RdivMod, SdivHdr, InRange]; rcases htb_hdr with h|h <;> omega
    have hnot_rdiv_72 : ¬RdivMod (tb + 4 * (8 * L)) L sb tb (sb + 72) := by
      simp only [RdivMod, SdivHdr, InRange]; rcases htb_hdr with h|h <;> omega
    have hnot_rdiv_30 : ∀ l, l < L → ¬RdivMod (tb + 4 * (8 * L)) L sb tb (tb + 30 * (8 * L) + 8 * l) := by
      intro l hl; simp only [RdivMod, SdivHdr, InRange]; rcases htb_hdr with h|h <;> omega
    have hnot_rdiv_b : ∀ r c, r < k → c < k → ¬RdivMod (tb + 4 * (8 * L)) L sb tb (bAddr bBase k r c) := by
      intro r c hr hc
      have hrc := bAddr_le_end (bBase := bBase) hr hc
      have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
      intro h
      simp only [RdivMod, SdivHdr, InRange] at h
      rcases hb_tb with h1|h1 <;> rcases hb_hdr with h2|h2 <;> omega
    have hnot_rdiv_m : ∀ r c l, r < k → c ≤ r → l < L → ¬RdivMod (tb + 4 * (8 * L)) L sb tb (triAddr mBase L r c + 8 * l) := by
      intro r c l hr hc hl
      have hge := triAddr_ge mBase L r c
      have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
      intro h
      simp only [RdivMod, SdivHdr, InRange] at h
      rcases hm_tb with h1|h1 <;> rcases hm_hdr with h2|h2 <;> omega
    have hcs_pre_eq : rdW iz (sb + 64) = BitVec.ofNat 64 i ∧ rdW iz (sb + 72) = BitVec.ofNat 64 j ∧
        getS iz (tb + 30 * (8 * L)) L = 1 ∧ readB iz bBase k = B := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show rdW iz (sb + 64) = rdW rd (sb + 64) by simp [rdW, MachineState.getMem, hiz_rd],
            hmem_rd (sb + 64) (by omega) hnot_rdiv_64]
        simpa [rdW, MachineState.getMem, hmb11_s] using h64
      · rw [show rdW iz (sb + 72) = rdW rd (sb + 72) by simp [rdW, MachineState.getMem, hiz_rd],
            hmem_rd (sb + 72) (by omega) hnot_rdiv_72]
        simpa [rdW, MachineState.getMem, hmb11_s] using h72j
      · rw [show getS iz (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
          rw [show rdW iz (tb + 30 * (8 * L) + 8 * l) = rdW rd (tb + 30 * (8 * L) + 8 * l) by simp [rdW, MachineState.getMem, hiz_rd],
              hmem_rd (tb + 30 * (8 * L) + 8 * l) (by have := h_tone.lt_pow64; omega) (hnot_rdiv_30 l hl)]
          simp [rdW, MachineState.getMem, hmb11_s]]
        exact htone
      · funext r c
        have hrc : bAddr bBase k r.val c.val + 8 ≤ bBase + 8 * (k * k) := by
          have h1 : r.val * k + c.val + 1 ≤ k * k := by
            have : r.val * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k r.isLt
            omega
          have h2 := Nat.mul_le_mul_left 8 h1
          have h3 : bAddr bBase k r.val c.val = bBase + 8 * (r.val * k + c.val) := by unfold bAddr; ring
          omega
        change (rdW iz (bAddr bBase k r.val c.val)).toInt = (rdW s (bAddr bBase k r.val c.val)).toInt
        rw [show rdW iz (bAddr bBase k r.val c.val) = rdW rd (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hiz_rd],
            hmem_rd (bAddr bBase k r.val c.val) (by omega) (hnot_rdiv_b r.val c.val r.isLt c.isLt)]
        simp [rdW, MachineState.getMem, hmb11_s]
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, hjk⟩ q
    have hB'_lat : SameRowLat B0 B' := sameRowLat_trans hlat (sameRowLat_rowUpdate B (by intro h; have := congrArg Fin.val h; dsimp at this; omega) q)
    have hB'_det : (Matrix.of B').det = (Matrix.of B).det := det_rowUpdate B (by intro h; have := congrArg Fin.val h; dsimp at this; omega) q
    have hB'_gs : ∀ t (ht : t < k), gsSqQ B' t ht ≤ (2 : ℚ) ^ 44 := fun t ht => by
      rw [gsSqQ_rowUpdate_eq B hdet hji hik ht q]; exact hgs t ht
    have hB'_rows_ne : ∀ r (hr : r < k), r ≠ i → rowSqQ B' r hr ≤ 5 * (2 : ℚ) ^ 44 := fun r hr hne => by
      have heq : rowSqQ B' r hr = rowSqQ B r hr := by
        simp only [rowSqQ, gsDot, B', rowUpdate, show (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ from fun h => hne (congrArg Fin.val h), ite_false]
      rw [heq]; exact hrows_ne r hr hne
    have hB'_red_p : ∀ a b, 1 ≤ a → a < i → b < a →
        2 * |minorB (gramMat B') b a b| ≤ bD (gramMat B') (b + 1) := fun a b ha1 hai hba => by
      dsimp only [B']
      rw [minorB_rowUpdate_lt B (by omega) hai (by omega) hik q,
          bD_rowUpdate_eq B hji hik q (by omega)]
      exact hred_p a b ha1 hai hba
    have hB'_lov_p : ∀ a, 1 ≤ a → a < i →
        (dn : Int) * bD (gramMat B') a ^ 2 - (100 : Int) * minorB (gramMat B') (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B') (a + 1) * bD (gramMat B') (a - 1)) := fun a ha1 hai => by
      dsimp only [B']
      rw [bD_rowUpdate_eq B hji hik q (by omega), bD_rowUpdate_eq B hji hik q (by omega),
          bD_rowUpdate_eq B hji hik q (by omega),
          minorB_rowUpdate_lt B (by omega) hai (by omega) hik q]
      exact hlov_p a ha1 hai
    have hB'_red_hi : ∀ l, j ≤ l → l < i →
        2 * |minorB (gramMat B') l i l| ≤ bD (gramMat B') (l + 1) := fun l hjl hli => by
      by_cases hl : l = j
      · subst l; exact hstep_m.2.2
      · dsimp only [B']
        rw [minorB_rowUpdate_gt B (by omega) hli hik q,
            bD_rowUpdate_eq B hji hik q (by omega)]
        exact hred_hi l (by omega) hli
    have hB'_mu : ∀ l (hl : l < j),
        gsMuQ B' i l hik (by omega) ^ 2 * gsSqQ B' l (by omega) ≤
          (5 * ((9 : ℚ) / 2) ^ (i - j)) * ((5 : ℚ) / 3) ^ (j - 1 - l) * (2 : ℚ) ^ 44 := fun l hl => by
      have h := hstep_m.2.1 l hl
      have heq : ((9 : ℚ) / 2) * (5 * ((9 : ℚ) / 2) ^ (i - 1 - j)) = 5 * ((9 : ℚ) / 2) ^ (i - j) := by
        have hs : i - j = (i - 1 - j) + 1 := by omega
        rw [hs, pow_succ]; ring
      rw [heq] at h; exact h
    have r_pre := (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo ((ra1.thenDo ra2).thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo ra6 |>.thenDo ra7 |>.thenDo ra8))).thenDo
      (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6 |>.thenDo rb7 |>.thenDo rb8 |>.thenDo rb9 |>.thenDo rb10 |>.thenDo rb11))).thenDo
      (rrd.thenDo ((GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo riz))
    -- 1037..1060: branch q = 0 -> skip update/bareiss, else update B[i] and call bareiss_gs
    have hafter : ∃ ua : State, GuardedRunsLe regions iz ua (1 + 21 + (2 + 13 * k) + cBareiss k L) (1 + 21 + (2 + 13 * k) + cBareiss k L) ∧
        ua.pc = BitVec.ofNat 64 (4096 + 4 * 1061) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → ua.getReg r = s.getReg r) ∧
        MemExcept s ua (LLLMod bBase mBase k L sb tb) ∧
        rdW ua (sb + 64) = BitVec.ofNat 64 i ∧
        rdW ua (sb + 72) = BitVec.ofNat 64 j ∧
        getS ua (tb + 30 * (8 * L)) L = 1 ∧
        readB ua bBase k = B' ∧
        (∀ r c, r < k → c ≤ r → getS ua (triAddr mBase L r c) L = minorB (gramMat B') c r c) := by
      by_cases hqz : q = 0
      · have hB'_eq : B' = B := by funext r c; simp only [B', rowUpdate, hqz, zero_mul, sub_zero]; split_ifs with h <;> simp [h]
        obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1037) (target := 1061) (by omega) hpc_iz dec_1037 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx10_iz, if_pos (hq_zero_iff.mpr hqz), getReg_x0, if_pos (by decide), hpc_iz]
              rw [show (96 : BitVec 13) = BitVec.ofNat 13 96 from rfl]
              exact congrArg iz.setPC (pc_branch_fwd (idx := 1037) (target := 1061) (off := 96) (by decide) (by decide)))
        refine ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega),
          hpcu1, fun r hr h1 => (hru1 r).trans (hcs_iz r hr h1),
          hmem_rd_s.trans (MemExcept.of_mem_eq (hmu1.trans hiz_rd) _),
          by rw [show rdW u1 (sb + 64) = rdW iz (sb + 64) by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.1,
          by rw [show rdW u1 (sb + 72) = rdW iz (sb + 72) by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.1,
          by rw [show getS u1 (tb + 30 * (8 * L)) L = getS iz (tb + 30 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.2.1,
          by rw [hB'_eq, show readB u1 bBase k = readB iz bBase k by funext r c; simp [readB, rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.2.2,
          fun r c hr hc => by
            have hge := triAddr_ge mBase L r c
            have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
            have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
              have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
            rw [hB'_eq, show getS u1 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l hl => by
              rw [show rdW u1 (triAddr mBase L r c + 8 * l) = rdW rd (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmu1, hiz_rd],
                  hmem_rd (triAddr mBase L r c + 8 * l) (by omega) (hnot_rdiv_m r c l hr hc hl)]
              simp [rdW, MachineState.getMem, hmb11_s]]
            exact hM r c hr hc⟩
      · have hne0 : iz.getReg .x10 = 0#64 := by
          rw [hx10_iz, if_neg (fun h => hqz (hq_zero_iff.mp h))]
        obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1037) (target := 1038) (by omega) hpc_iz dec_1037 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hne0, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpc_iz]; exact congrArg iz.setPC (pc_add4 1037))
        have hrow_i_le : rowSqQ B i hik ≤ (2 : ℚ) ^ 81 := lll_sr_row_le B hdet hk16 hik hji hgs hmu_cur (fun l hl1 hl2 => hred_hi l (by omega) hl2)
        have hres_fit : ∀ c (hc : c < k),
            |q * B ⟨j, hjk⟩ ⟨c, hc⟩| < 2 ^ 63 ∧
            |B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, hjk⟩ ⟨c, hc⟩| < 2 ^ 63 := fun c hc => by
          have hbj_sq := (entry_sq_le_rowSqQ B hjk hc).trans (hrows_ne j hjk (by omega))
          have hbj : |B ⟨j, hjk⟩ ⟨c, hc⟩| ≤ 10000000 := by
            have hval : (B ⟨j, hjk⟩ ⟨c, hc⟩ : ℚ) ^ 2 ≤ 5 * (2 : ℚ) ^ 44 := hbj_sq
            have hcap : (5 : ℚ) * 2 ^ 44 < (10000000 : ℚ) ^ 2 := by norm_num
            have habs : (|B ⟨j, hjk⟩ ⟨c, hc⟩| : ℚ) ≤ 10000000 := by
              by_contra hgt; push Not at hgt
              have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 10000000) hgt.le 2
              rw [sq_abs] at hsq
              linarith
            exact_mod_cast habs
          have hbi := entry_lt_2p41 B hik hc hrow_i_le
          have hmul_bound : |q * B ⟨j, hjk⟩ ⟨c, hc⟩| < 2 ^ 63 - 2 ^ 41 := by
            rw [abs_mul]
            calc |q| * |B ⟨j, hjk⟩ ⟨c, hc⟩| ≤ (2 ^ 39 - 1) * 10000000 :=
                  mul_le_mul (by omega) hbj (abs_nonneg _) (by norm_num)
              _ < 2 ^ 63 - 2 ^ 41 := by norm_num
          have hmul : |q * B ⟨j, hjk⟩ ⟨c, hc⟩| < 2 ^ 63 := by omega
          have hres : |B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, hjk⟩ ⟨c, hc⟩| < 2 ^ 63 := by
            calc |B ⟨i, hik⟩ ⟨c, hc⟩ - q * B ⟨j, hjk⟩ ⟨c, hc⟩|
                ≤ |B ⟨i, hik⟩ ⟨c, hc⟩| + |q * B ⟨j, hjk⟩ ⟨c, hc⟩| := abs_sub _ _
              _ < 2 ^ 41 + (2 ^ 63 - 2 ^ 41) := add_lt_add hbi hmul_bound
              _ = 2 ^ 63 := by ring
          exact ⟨hmul, hres⟩
        have hrow_i_B' : rowSqQ B' i hik ≤ (2 : ℚ) ^ 81 := by
          by_cases hj0 : j = 0
          · have hr := rowSqQ_le_of_size_red B' (by rwa [hB'_det]) (by norm_num : (0 : ℚ) ≤ 2 ^ 44) hB'_gs hik
              (fun l hl => hB'_red_hi l (by omega) hl)
            have hi15 : (i : ℚ) ≤ 15 := by exact_mod_cast (by omega : i ≤ 15)
            have hfac : (1 + (i : ℚ) / 4) ≤ 5 := by linarith
            calc rowSqQ B' i hik ≤ (1 + (i : ℚ) / 4) * (2 : ℚ) ^ 44 := hr
              _ ≤ 5 * (2 : ℚ) ^ 44 := mul_le_mul_of_nonneg_right hfac (pow_nonneg (by norm_num) 44)
              _ ≤ (2 : ℚ) ^ 81 := by norm_num
          · refine lll_sr_row_le B' (by rwa [hB'_det]) hk16 hik (by omega : j - 1 < i) hB'_gs
              (fun l hl => ?_) (fun l hl1 hl2 => hB'_red_hi l (by omega) hl2)
            have hmu_l := hB'_mu l (by omega)
            rwa [show i - 1 - (j - 1) = i - j by omega]
        have hB'_rows77 : ∀ r (hr : r < k), rowSqQ B' r hr ≤ (2 : ℚ) ^ 81 := fun r hr => by
          by_cases hri : r = i
          · subst hri; exact hrow_i_B'
          · exact (hB'_rows_ne r hr hri).trans (by norm_num)
        have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = s.getReg r := fun r hr h1 =>
          (hru1 r).trans (hcs_iz r hr h1)
        obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, h64_bar, h72_bar, htone_bar, hB_bar, hM_bar⟩ :=
          lll_sr_upd_bar (B := B) (q := q) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tone
            h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL12 hji hik hk16 hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr
            hq_lt39 hres_fit (by rw [hB'_det]; exact hdet) hB'_gs hB'_rows77 hpcu1
            ((hcs_u1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
            ((hcs_u1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
            ((hcs_u1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
            ((hcs_u1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
            ((hcs_u1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
            ((hcs_u1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
            ((hcs_u1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
            ((hcs_u1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
            (by rw [show rdW u1 (sb + 64) = rdW iz (sb + 64) by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.1)
            (by rw [show rdW u1 (sb + 72) = rdW iz (sb + 72) by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.1)
            (by rw [show getS u1 _ L = getS iz _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.2.1)
            (by rw [show getS u1 _ (2 * L) = getS rd _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu1, hiz_rd]]; exact hq_val)
            (by rw [show readB u1 bBase k = readB iz bBase k by funext r c; simp [readB, rdW, MachineState.getMem, hmu1]]; exact hcs_pre_eq.2.2.2)
        refine ⟨bar, ((GuardedRunsLe.of_exact ru1).thenDo rbar).mono (by omega) (by omega),
          hpc_bar, fun r hr h1 => (hreg_bar r hr h1).trans (hcs_u1 r hr h1),
          hmem_rd_s.trans ((MemExcept.of_mem_eq (hmu1.trans hiz_rd) _).trans hmem_bar),
          h64_bar, h72_bar, htone_bar, hB_bar, hM_bar⟩
    obtain ⟨ua, rua, hpcua, hcsua, hmemua, h64ua, h72ua, htoneua, hBua, hMua⟩ := hafter
    -- 1061..1064: j := j - 1; j lll_sr (1011)
    have h21_ua := (hcsua .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨d1, rd1, hpcd1, hmd1, hx6_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := ua) (idx := 1061) (addr := sb + 72) (by omega) hpcua dec_1061 (by rw [h21_ua, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
    obtain ⟨d2, rd2, hpcd2, hmd2, hx6_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1062) (rd := .x6) (val := if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1)) (by omega) hpcd1 dec_1062 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx6_d1, h72ua]; by_cases hj0 : j = 0
          · subst hj0; rw [ite_eq_left rfl]; exact congrArg (fun v => (d1.setReg .x6 v).setPC (d1.pc + 4)) (by decide)
          · rw [ite_eq_right hj0]; exact congrArg (fun v => (d1.setReg .x6 v).setPC (d1.pc + 4)) (bv64_add_4095_eq (by omega) (by omega))) (by decide)
    obtain ⟨d3, rd3, hpcd3, hwrd3, hfrd3, hrd3⟩ := step_sd_ex (regions := regions) (s := d2) (idx := 1063) (addr := sb + 72) (by omega) hpcd2 dec_1063 (by rw [(hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_ua), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72w.1 h72w.2.1 h72w.2.2
    obtain ⟨d4, rd4, hpcd4, hmd4, hrd4⟩ := step_j_ex (regions := regions) (s := d3) (idx := 1064) (target := 1011) (by omega) hpcd3 dec_1064 (pc_jal_bwd (off := 2096940) (by decide) (by decide) (by omega) (by decide))
    have hcs_d4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d4.getReg r = s.getReg r := fun r hr h1 => by
      have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrd4 r).trans ((hrd3 r).trans ((hrd2 r h6).trans ((hrd1 r h6).trans (hcsua r hr h1))))
    have hmem_d4_ua : MemExcept ua d4 (fun a => a = sb + 72) := fun a ha hn => by
      rw [show rdW d4 a = rdW d3 a by simp [rdW, MachineState.getMem, hmd4], hfrd3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmd2, hmd1]
    have hBd4 : readB d4 bBase k = B' := by
      funext r c
      have hrc_lt := bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hrc_ge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      change (rdW d4 _).toInt = _
      rw [hmem_d4_ua _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
      exact congrFun (congrFun hBua r) c
    obtain ⟨sf, rf, hpcf, hregf, hmemf, h64f, htonef, hlatf, hdsqf, hdetf, hgsf, hphif, hredf, hlovf, hrowsf, hMf⟩ :=
      ih d4 (by omega) hpcd4
        ((hcs_d4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_d4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_d4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_d4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_d4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_d4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_d4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs_d4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_d4_ua _ (by omega) (by omega)).trans h64ua)
        (by rw [show rdW d4 (sb + 72) = rdW d3 (sb + 72) by simp [rdW, MachineState.getMem, hmd4], hwrd3, hx6_d2])
        (by rw [show getS d4 (tb + 30 * (8 * L)) L = getS ua (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_d4_ua _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htoneua])
        (by rwa [hBd4]) (by rwa [hBd4, hB'_det]) (by rwa [hBd4, hB'_det])
        (by rwa [hBd4]) (by rwa [hBd4]) (by rwa [hBd4]) (by rwa [hBd4])
        (by rw [hBd4]; exact hB'_mu) (by rw [hBd4]; exact hB'_red_hi)
        (fun r c hr hc => by
          have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
          have hge := triAddr_ge mBase L r c
          have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
            have h := hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
          rw [show getS d4 (triAddr mBase L r c) L = getS ua (triAddr mBase L r c) L from getS_congr fun l hl => hmem_d4_ua _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)), hBd4]
          exact hMua r c hr hc)
    have r_dn := GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4)
    have hstep_c : cSrStep k L = 80 + (290 + 240 * L + 128 * L * (76 + 40 * L)) + (4 + 8 * L) + (2 + 13 * k) + cBareiss k L := rfl
    refine ⟨sf, (((r_pre.thenDo rua).thenDo r_dn).thenDo rf).mono
        (by rw [Nat.add_mul, one_mul, hstep_c]; omega)
        (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul, hstep_c]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_d4 r hr h1),
      (hmemua.trans (hmem_d4_ua.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))))).trans hmemf,
      h64f, htonef, hlatf, hdsqf, hdetf, hgsf, hphif.trans (by rw [hBd4]; exact lllPhi_rowUpdate B hji hik q), hredf, hlovf, hrowsf, hMf⟩

/-- Bounds for all intermediate `2 * L`-limb signed values in `lll_lov_step` (`L = 12`, `k ≤ 16`). -/
private theorem lll_lov_bounds_dn {k i dn : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk16 : k ≤ 16) (hi1 : 1 ≤ i) (hik : i < k)
    (hdn : 85 ≤ dn) (hd100 : dn ≤ 100)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ 5 * (2 : ℚ) ^ 44) :
    let G := gramMat B
    let lhs := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
    let rhs1 := (dn : Int) * (bD G i * bD G i)
    let rhs2 := (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1))
    |bD G (i + 1) * bD G (i - 1)| < 2 ^ 1420 ∧
    |lhs| < 2 ^ 1535 ∧
    |bD G i * bD G i| < 2 ^ 1420 ∧
    |rhs1| < 2 ^ 1535 ∧
    |minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)| < 2 ^ 1420 ∧
    |rhs2| < 2 ^ 1535 ∧
    |rhs1 - rhs2| < 2 ^ 1535 := by
  intro G lhs rhs1 rhs2
  have hbd_le : ∀ t, t ≤ k → (bD G t : ℚ) ≤ (2 : ℚ) ^ 704 := fun t ht => by
    calc (bD G t : ℚ) ≤ ((2 : ℚ) ^ 44) ^ t := bD_le_pow B hdet (by norm_num) hgs ht
      _ ≤ ((2 : ℚ) ^ 44) ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (2 : ℚ) ^ 704 := by rw [← pow_mul]
  have hbd_im1_le : (bD G (i - 1) : ℚ) ≤ (2 : ℚ) ^ 616 := by
    calc (bD G (i - 1) : ℚ) ≤ ((2 : ℚ) ^ 44) ^ (i - 1) := bD_le_pow B hdet (by norm_num) hgs (by omega)
      _ ≤ ((2 : ℚ) ^ 44) ^ 14 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (2 : ℚ) ^ 616 := by rw [← pow_mul]
  have hbd_nn : ∀ t, t ≤ k → 0 ≤ bD G t := fun t ht => (bD_gram_pos B hdet ht).le
  have hb_i1 : bD G (i + 1) ≤ 2 ^ 704 := Int.cast_le.mp (show ((bD G (i + 1) : Int) : ℚ) ≤ ((2 ^ 704 : Int) : ℚ) by rw [Int.cast_pow, Int.cast_ofNat]; exact hbd_le (i + 1) (by omega))
  have hb_im1 : bD G (i - 1) ≤ 2 ^ 704 := Int.cast_le.mp (show ((bD G (i - 1) : Int) : ℚ) ≤ ((2 ^ 704 : Int) : ℚ) by rw [Int.cast_pow, Int.cast_ofNat]; exact hbd_le (i - 1) (by omega))
  have hb_i : bD G i ≤ 2 ^ 704 := Int.cast_le.mp (show ((bD G i : Int) : ℚ) ≤ ((2 ^ 704 : Int) : ℚ) by rw [Int.cast_pow, Int.cast_ofNat]; exact hbd_le i (by omega))
  have hpow1408_1420 : (2 : Int) ^ 704 * 2 ^ 704 < 2 ^ 1420 := by
    rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h1 : |bD G (i + 1) * bD G (i - 1)| < 2 ^ 1420 := by
    rw [abs_of_nonneg (mul_nonneg (hbd_nn _ (by omega)) (hbd_nn _ (by omega)))]
    exact lt_of_le_of_lt (mul_le_mul hb_i1 hb_im1 (hbd_nn _ (by omega)) (pow_nonneg (by norm_num) _)) hpow1408_1420
  have h2 : |bD G i * bD G i| < 2 ^ 1420 := by
    rw [abs_of_nonneg (mul_nonneg (hbd_nn _ (by omega)) (hbd_nn _ (by omega)))]
    exact lt_of_le_of_lt (mul_le_mul hb_i hb_i (hbd_nn _ (by omega)) (pow_nonneg (by norm_num) _)) hpow1408_1420
  have hm_sq : (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 616) ^ 2 * (5 * (2 : ℚ) ^ 44) * (5 * (2 : ℚ) ^ 44) := by
    have hms := minorB_sq_le B hdet (by omega : i - 1 ≤ k) hik (by omega : i - 1 < k)
    have hbd2 := pow_le_pow_left₀ (by exact_mod_cast hbd_nn (i - 1) (by omega)) hbd_im1_le 2
    have hrr := hrows i hik
    have hcc := hrows (i - 1) (by omega)
    exact hms.trans (mul_le_mul (mul_le_mul hbd2 hrr (rowSqQ_nonneg B hik) (by positivity)) hcc (rowSqQ_nonneg B (by omega)) (by positivity))
  have hm_le : minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) < 2 ^ 1420 := by
    have hQ : ((minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) : Int) : ℚ) < (2 : ℚ) ^ 1420 := by
      have : ((minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) : Int) : ℚ) = (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 := by
        push_cast; ring
      have hcap : ((2 : ℚ) ^ 616) ^ 2 * (5 * (2 : ℚ) ^ 44) * (5 * (2 : ℚ) ^ 44) < (2 : ℚ) ^ 1420 := by
        have hrew : ((2 : ℚ) ^ 616) ^ 2 * (5 * (2 : ℚ) ^ 44) * (5 * (2 : ℚ) ^ 44) = 25 * (2 : ℚ) ^ 1320 := by
          rw [← pow_mul]
          calc (2 : ℚ) ^ (616 * 2) * (5 * (2 : ℚ) ^ 44) * (5 * (2 : ℚ) ^ 44)
              = 25 * ((2 : ℚ) ^ 1232 * (2 : ℚ) ^ 44 * (2 : ℚ) ^ 44) := by ring
            _ = 25 * (2 : ℚ) ^ (1232 + 44 + 44) := by rw [← pow_add, ← pow_add]
            _ = 25 * (2 : ℚ) ^ 1320 := by norm_num
        have h32 : (25 : ℚ) * (2 : ℚ) ^ 1320 < (2 : ℚ) ^ 1325 := by
          have : (2 : ℚ) ^ 1325 = 32 * (2 : ℚ) ^ 1320 := by
            rw [show (32 : ℚ) = (2 : ℚ) ^ 5 by norm_num, ← pow_add]
          rw [this]; exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 1320)
        exact (hrew ▸ h32).trans (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by norm_num))
      rw [this]; exact hm_sq.trans_lt hcap
    exact_mod_cast hQ
  have h3 : |minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)| < 2 ^ 1420 := by
    rw [abs_of_nonneg (mul_self_nonneg _)]; exact hm_le
  have h100_le : ∀ x : Int, |x| < 2 ^ 1420 → |(100 : Int) * x| < 2 ^ 1427 := fun x hx => by
    rw [abs_mul, show |(100 : Int)| = 100 by decide]
    have hmul : (100 : Int) * |x| < 128 * 2 ^ 1420 := by
      have h1 : (100 : Int) * |x| ≤ 100 * 2 ^ 1420 := mul_le_mul_of_nonneg_left hx.le (by norm_num)
      have h2 : (100 : Int) * 2 ^ 1420 < 128 * 2 ^ 1420 := mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 1420)
      exact h1.trans_lt h2
    have : (128 : Int) * 2 ^ 1420 = 2 ^ 1427 := by
      rw [show (128 : Int) = 2 ^ 7 by norm_num, ← pow_add]
    exact hmul.trans_eq this
  have h1427_lt : (2 : Int) ^ 1427 < 2 ^ 1535 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  refine ⟨h1, ?_, h2, ?_, h3, ?_, ?_⟩
  · dsimp only [lhs]; exact (h100_le _ h1).trans h1427_lt
  · dsimp only [rhs1]
    have hsq_nn : 0 ≤ bD G i * bD G i := mul_nonneg (hbd_nn i (by omega)) (hbd_nn i (by omega))
    have hr_dn : |(dn : Int) * (bD G i * bD G i)| ≤ |(100 : Int) * (bD G i * bD G i)| := by
      rw [abs_of_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le dn) hsq_nn),
        abs_of_nonneg (mul_nonneg (by norm_num) hsq_nn)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd100) hsq_nn
    exact (hr_dn.trans_lt (h100_le _ h2)).trans h1427_lt
  · dsimp only [rhs2]; exact (h100_le _ h3).trans h1427_lt
  · have htr := abs_sub rhs1 rhs2
    have hr1 : |rhs1| < 2 ^ 1427 := by
      dsimp only [rhs1]
      have hsq_nn : 0 ≤ bD G i * bD G i := mul_nonneg (hbd_nn i (by omega)) (hbd_nn i (by omega))
      have hr_dn : |(dn : Int) * (bD G i * bD G i)| ≤ |(100 : Int) * (bD G i * bD G i)| := by
        rw [abs_of_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le dn) hsq_nn),
          abs_of_nonneg (mul_nonneg (by norm_num) hsq_nn)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd100) hsq_nn
      exact hr_dn.trans_lt (h100_le _ h2)
    have hr2 : |rhs2| < 2 ^ 1427 := by dsimp only [rhs2]; exact h100_le _ h3
    have h1428 : (2 : Int) ^ 1427 + 2 ^ 1427 = 2 ^ 1428 := by rw [← two_mul, ← pow_succ']
    have h1428_lt : (2 : Int) ^ 1428 < 2 ^ 1535 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    exact (htr.trans_lt (add_lt_add hr1 hr2)).trans (by rw [h1428]; exact h1428_lt)


/-- The existing 99/100 Lovász envelope, retained as a compatibility specialization. -/
private theorem lll_lov_bounds {k i : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk16 : k ≤ 16) (hi1 : 1 ≤ i) (hik : i < k)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ 5 * (2 : ℚ) ^ 44) :
    let G := gramMat B
    let lhs := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
    let rhs1 := (99 : Int) * (bD G i * bD G i)
    let rhs2 := (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1))
    |bD G (i + 1) * bD G (i - 1)| < 2 ^ 1420 ∧
    |lhs| < 2 ^ 1535 ∧
    |bD G i * bD G i| < 2 ^ 1420 ∧
    |rhs1| < 2 ^ 1535 ∧
    |minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)| < 2 ^ 1420 ∧
    |rhs2| < 2 ^ 1535 ∧
    |rhs1 - rhs2| < 2 ^ 1535 := by
  exact lll_lov_bounds_dn B hdet hk16 hi1 hik (by norm_num : 85 ≤ 99) (by norm_num : 99 ≤ 100) hgs hrows

/-- Part 1 of `lll_lov_step` (`1065..1132`): computes `T_LLLD = 100 * d_{i+1} * d_{i-1}` and
`T_LLLR = 99 * d_i^2`, exiting at `pc = 1133`. -/
private theorem lll_lov_part1 {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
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
    (hL12 : L = 12) (hi1 : 1 ≤ i) (hik : i < k) (hk16 : k ≤ 16)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1065))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    {dn : Nat}
    (hdn_lo : 85 ≤ dn) (hdn_hi : dn ≤ 100)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 dn)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (h64 : rdW s (sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 44)
    (hrows : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44)
    (hM : ∀ r c, r < k → c ≤ r →
      getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) :
    let B := readB s bBase k
    let G := gramMat B
    ∃ t4 : State,
      GuardedRunsLe regions s t4 (cLov1 L) (cLov1 L) ∧
      t4.pc = BitVec.ofNat 64 (4096 + 4 * 1133) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = s.getReg r) ∧
      MemExcept s t4 (LLLMod bBase mBase k L sb tb) ∧
      rdW t4 (sb + 64) = BitVec.ofNat 64 i ∧
      getS t4 (tb + 30 * (8 * L)) L = 1 ∧
      readB t4 bBase k = B ∧
      (∀ r c, r < k → c ≤ r → getS t4 (triAddr mBase L r c) L = minorB G c r c) ∧
      getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) ∧
      getS t4 (tb + 38 * (8 * L)) (2 * L) = (dn : Int) * (bD G i * bD G i) := by
  let B := readB s bBase k
  let G := gramMat B
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have htb_lt : tb + 40 * (8 * L) ≤ 2 ^ 64 := by have := h_lllr.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hk20 : k < 2 ^ 20 := by omega
  have hbnds := lll_lov_bounds_dn B hdet hk16 hi1 hik hdn_lo hdn_hi hgs hrows
  -- 1065..1089: T_DM := (i == 1 ? 1 : M[i-2][i-2]) = bD G (i-1)
  have h_dm : ∃ sd : State, GuardedRunsLe regions s sd (24 + 8 * L) (24 + 8 * L) ∧
      sd.pc = BitVec.ofNat 64 (4096 + 4 * 1090) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r) ∧
      MemOnlyIn s sd (tb + 31 * (8 * L)) (tb + 32 * (8 * L)) ∧
      getS sd (tb + 31 * (8 * L)) L = bD G (i - 1) := by
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1065) (addr := sb + 64) (by omega) hpc dec_1065 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1066) (rd := .x6) (val := 1#64) (by omega) hpc1 dec_1066 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hr2 r hn.2).trans (hr1 r hn.1)
    by_cases hi_eq1 : i = 1
    · subst i
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1067) (target := 1068) (by omega) hpc2 dec_1067 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h64), hx6_2]; simp [hpc2, pc_add4])
      obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1068) (rd := .x10) (val := 31#64) (by omega) hpca1 dec_1068 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1069) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca2 dec_1069 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a2, (hra2 .x18 (by decide)).trans ((hra1 .x18).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1070) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca3 dec_1070 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), hx10_a3, bv64_add]) (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1071) (rd := .x11) (val := 30#64) (by omega) hpca4 dec_1071 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1072) (rd := .x11) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpca5 dec_1072 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1073) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpca6 dec_1073 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))), hx11_a6, bv64_add]) (by decide)
      obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1074) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_1074 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1075) (target := lbl_bi_copy) (by omega) hpca8 dec_1075 (pc_jal_bwd (off := 2093248) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hma9_s : a9.mem = s.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1)))))))))
      obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
        run_bi_copy h_tdm h_tone (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca9 hx1_a9
          ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4)))))
          ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7))
          ((hra9 .x12 (by decide)).trans hx12_a8)
      obtain ⟨ej, rej, hpcej, hmej, hrej⟩ := step_j_ex (regions := regions) (s := cp) (idx := 1076) (target := 1090) (by omega) hpc_cp dec_1076 (pc_jal_fwd (off := 56) (by decide) (by decide))
      refine ⟨ej, ((GuardedRunsLe.of_exact (((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8 |>.thenDo ra9)).thenDo (rcp.thenDo (GuardedRunsLe.of_exact rej))).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcej, fun r hr h1 => by
          have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrej r).trans ((hreg_cp r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2).trans ((hra7 r hn.2.2.1).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r).trans (hcs2 r hr h1))))))))))),
        (MemOnlyIn.of_mem_eq hma9_s _ _).trans ((hmem_cp.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hmej _ _)),
        by rw [show getS ej _ L = getS cp _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmej], hS_cp,
               show getS a9 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_s], htone]; simp [bD_zero]⟩
    · have hi2 : 2 ≤ i := by omega
      have hne1 : BitVec.ofNat 64 i ≠ 1#64 := fun h => hi_eq1 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1067) (target := 1077) (by omega) hpc2 dec_1067 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h64), hx6_2]; simp only [bne_iff_ne, ne_eq, hne1, not_false_eq_true, ite_true, hpc2]
            rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
            exact congrArg s2.setPC (pc_branch_fwd (idx := 1067) (target := 1077) (off := 40) (by decide) (by decide)))
      obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_ld_ex (regions := regions) (s := a1) (idx := 1077) (addr := sb + 64) (by omega) hpca1 dec_1077 (by rw [(hra1 .x21).trans ((hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1078) (rd := .x5) (val := BitVec.ofNat 64 (i - 2)) (by omega) hpca2 dec_1078 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a2, show rdW a1 (sb + 64) = rdW s (sb + 64) by simp [rdW, MachineState.getMem, hma1, hm2, hm1], h64, bv64_add_4094_eq hi2 (by omega)]) (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1079) (rd := .x28) (val := BitVec.ofNat 64 (i - 2) + 1#64) (by omega) hpca3 dec_1079 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a3, sext12_one]) (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1080) (rd := .x28) (val := BitVec.ofNat 64 (i - 2) * (BitVec.ofNat 64 (i - 2) + 1#64)) (by omega) hpca4 dec_1080 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x5 (by decide)).trans hx5_a3, hx28_a4]) (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1081) (rd := .x28) (val := (BitVec.ofNat 64 (i - 2) * (BitVec.ofNat 64 (i - 2) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca5 dec_1081 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5]) (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1082) (rd := .x28) (val := (BitVec.ofNat 64 (i - 2) * (BitVec.ofNat 64 (i - 2) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 2)) (by omega) hpca6 dec_1082 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x5 (by decide)).trans ((hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans hx5_a3))]) (by decide)
      obtain ⟨a8, ra8, hpca8, hma8, hx28_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1083) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (i - 2) (i - 2) * (8 * L))) (by omega) hpca7 dec_1083 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a7, (hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
      obtain ⟨a9, ra9, hpca9, hma9, hx11_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1084) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (i - 2) (i - 2))) (by omega) hpca8 dec_1084 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x24 (by decide)).trans ((hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24).trans ((hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)))))))), hx28_a8, bv64_add]; rfl) (by decide)
      have hcs_a9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a9.getReg r = s.getReg r := fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hra9 r hn.2.1).trans ((hra8 r hn.2.2).trans ((hra7 r hn.2.2).trans ((hra6 r hn.2.2).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans ((hra1 r).trans (hcs2 r hr h1)))))))))
      obtain ⟨a10, ra10, hpca10, hma10, hx10_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1085) (rd := .x10) (val := 31#64) (by omega) hpca9 dec_1085 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨a11, ra11, hpca11, hma11, hx10_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 1086) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca10 dec_1086 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a10, (hra10 .x18 (by decide)).trans ((hcs_a9 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨a12, ra12, hpca12, hma12, hx10_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 1087) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca11 dec_1087 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hcs_a9 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a11, bv64_add]) (by decide)
      obtain ⟨a13, ra13, hpca13, hma13, hx12_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := 1088) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca12 dec_1088 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra12 .x9 (by decide)).trans ((hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hcs_a9 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨a14, ra14, hpca14, hma14, hx1_a14, hra14⟩ := step_jal_ex (regions := regions) (s := a13) (idx := 1089) (target := lbl_bi_copy) (by omega) hpca13 dec_1089 (pc_jal_bwd (off := 2093192) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hma14_s : a14.mem = s.mem := hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1))))))))))))))
      have htm := triIdx_lt (show i - 2 < k by omega) le_rfl
      obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
        run_bi_copy h_tdm (triAddr_buf hm (show i - 2 < k by omega) le_rfl).toRead
          (hm_tb.elim (fun h => Or.inr (Or.inr (by have := triAddr_le_end (mBase := mBase) (L := L) (show i - 2 < k by omega) le_rfl; omega)))
                      (fun h => Or.inr (Or.inl (by have := triAddr_ge mBase L (i - 2) (i - 2); omega))))
          (by omega) (by omega) hpca14 hx1_a14
          ((hra14 .x10 (by decide)).trans ((hra13 .x10 (by decide)).trans hx10_a12))
          ((hra14 .x11 (by decide)).trans ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans hx11_a9)))))
          ((hra14 .x12 (by decide)).trans hx12_a13)
      refine ⟨cp, (GuardedRunsLe.of_exact (((((((((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14)).thenDo rcp |>.mono (by omega) (by simp only [instructionCycles]; omega),
        hpc_cp, fun r hr h1 => by
          have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hreg_cp r hn.1).trans ((hra14 r h1).trans ((hra13 r hn.2.2).trans ((hra12 r hn.2.1).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.1).trans (hcs_a9 r hr h1)))))),
        (MemOnlyIn.of_mem_eq hma14_s _ _).trans (hmem_cp.mono le_rfl (by omega)),
        by rw [hS_cp, show getS a14 _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma14_s],
               hM (i - 2) (i - 2) (by omega) le_rfl, minorB_diag G (by omega : i - 2 < k), show i - 2 + 1 = i - 1 by omega]⟩
  obtain ⟨sd, rsd, hpcsd, hcssd, hmemsd, hdm_sd⟩ := h_dm
  -- 1090..1168: compute T_LLLD and T_LLLR and compare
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
  have hnot_muls_64 : ∀ a, a = sb + 64 → ¬MulsHdr sb a := by intro a ha; subst a; simp only [MulsHdr, InRange]; omega
  -- 1090..1102: T_A := M[i][i] * T_DM
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := sd) (idx := 1090) (addr := sb + 64) (by omega) hpcsd dec_1090 (by rw [h21_sd, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1091) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcm1 dec_1091 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h64_sd, sext12_one]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1092) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcm2 dec_1092 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans (hx5_m1.trans h64_sd), hx28_m2]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1093) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcm3 dec_1093 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1094) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 i) (by omega) hpcm4 dec_1094 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans ((hrm2 .x5 (by decide)).trans (hx5_m1.trans h64_sd)))]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1095) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i i * (8 * L))) (by omega) hpcm5 dec_1095 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_sd)))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1096) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i i)) (by omega) hpcm6 dec_1096 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans h24_sd))))), hx28_m6, bv64_add]; rfl) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1097) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm7 dec_1097 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_sd)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1098) (rd := .x12) (val := 31#64) (by omega) hpcm8 dec_1098 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx12_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1099) (rd := .x12) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpcm9 dec_1099 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m9, (hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_sd)))))))), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx12_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1100) (rd := .x12) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpcm10 dec_1100 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_sd))))))))), hx12_m10, bv64_add]) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1101) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm11 dec_1101 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans h9_sd)))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx1_m13, hrm13⟩ := step_jal_ex (regions := regions) (s := m12) (idx := 1102) (target := lbl_bi_mul_s) (by omega) hpcm12 dec_1102 (pc_jal_bwd (off := 2093820) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm13_sd : m13.mem = sd.mem := hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))
  have htm_ii := triIdx_lt hik le_rfl
  obtain ⟨t1, rt1, hpct1, hregt1, hmemt1, hSt1⟩ :=
    run_bi_mul_s h_ta (triAddr_buf hm hik le_rfl).toRead h_tdm.toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      (triAddr_disj_slot hm_tb hik le_rfl (slot := 9) (w := 8) (by decide)).symm
      (Or.inl (by omega))
      (Or.inl (by simp only [hL12]; omega))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) Or.inr)
      (triAddr_disj_hdr hm_hdr hik le_rfl)
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      hpcm13 hx1_m13
      ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans hx10_m8)))))
      ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))
      ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans hx12_m11))
      ((hrm13 .x13 (by decide)).trans hx13_m12)
      ((hrm13 .x18 (by decide)).trans ((hrm12 .x18 (by decide)).trans ((hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_sd)))))))))))))
      ((hrm13 .x21 (by decide)).trans ((hrm12 .x21 (by decide)).trans ((hrm11 .x21 (by decide)).trans ((hrm10 .x21 (by decide)).trans ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans h21_sd)))))))))))))
      ((hrm13 .x22 (by decide)).trans ((hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_sd)))))))))))))
  have hTA1 : getS t1 tb (2 * L) = bD G (i + 1) * bD G (i - 1) := by
    rw [hSt1, show getS m13 (triAddr mBase L i i) L = getS sd _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_sd],
        show getS m13 (tb + 31 * (8 * L)) L = getS sd _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_sd],
        hM_sd i i hik le_rfl, minorB_diag G hik, hdm_sd]
  have hcs_t1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt1 r hr).trans ((hrm13 r h1).trans ((hrm12 r hn.2.2.2.2.1).trans ((hrm11 r hn.2.2.2.1).trans ((hrm10 r hn.2.2.2.1).trans ((hrm9 r hn.2.2.2.1).trans ((hrm8 r hn.2.1).trans ((hrm7 r hn.2.2.1).trans ((hrm6 r hn.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2).trans ((hrm2 r hn.2.2.2.2.2).trans ((hrm1 r hn.1).trans (hcssd r hr h1))))))))))))))
  -- 1103..1109: T_LLLD := T_A * 100
  obtain ⟨l1, rl1, hpcl1, hml1, hx10_l1, hrl1⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1103) (rd := .x10) (val := 36#64) (by omega) hpct1 dec_1103 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨l2, rl2, hpcl2, hml2, hx10_l2, hrl2⟩ := step_alu_ex (regions := regions) (s := l1) (idx := 1104) (rd := .x10) (val := BitVec.ofNat 64 (36 * (8 * L))) (by omega) hpcl1 dec_1104 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_l1, (hrl1 .x18 (by decide)).trans ((hcs_t1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨l3, rl3, hpcl3, hml3, hx10_l3, hrl3⟩ := step_alu_ex (regions := regions) (s := l2) (idx := 1105) (rd := .x10) (val := BitVec.ofNat 64 (tb + 36 * (8 * L))) (by omega) hpcl2 dec_1105 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl2 .x22 (by decide)).trans ((hrl1 .x22 (by decide)).trans ((hcs_t1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_l2, bv64_add]) (by decide)
  obtain ⟨l4, rl4, hpcl4, hml4, hx11_l4, hrl4⟩ := step_alu_ex (regions := regions) (s := l3) (idx := 1106) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcl3 dec_1106 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl3 .x22 (by decide)).trans ((hrl2 .x22 (by decide)).trans ((hrl1 .x22 (by decide)).trans ((hcs_t1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨l5, rl5, hpcl5, hml5, hx12_l5, hrl5⟩ := step_alu_ex (regions := regions) (s := l4) (idx := 1107) (rd := .x12) (val := BitVec.ofNat 64 100) (by omega) hpcl4 dec_1107 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl4 .x26 (by decide)).trans ((hrl3 .x26 (by decide)).trans ((hrl2 .x26 (by decide)).trans ((hrl1 .x26 (by decide)).trans ((hcs_t1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨l6, rl6, hpcl6, hml6, hx13_l6, hrl6⟩ := step_alu_ex (regions := regions) (s := l5) (idx := 1108) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcl5 dec_1108 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl5 .x9 (by decide)).trans ((hrl4 .x9 (by decide)).trans ((hrl3 .x9 (by decide)).trans ((hrl2 .x9 (by decide)).trans ((hrl1 .x9 (by decide)).trans ((hcs_t1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨l7, rl7, hpcl7, hml7, hx1_l7, hrl7⟩ := step_jal_ex (regions := regions) (s := l6) (idx := 1109) (target := lbl_bi_mul_small) (by omega) hpcl6 dec_1109 (pc_jal_bwd (off := 2095744) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hml7_t1 : l7.mem = t1.mem := hml7.trans (hml6.trans (hml5.trans (hml4.trans (hml3.trans (hml2.trans hml1)))))
  obtain ⟨t2, rt2, hpct2, hregt2, hmemt2, hUt2⟩ :=
    run_bi_mul_small h_llld h_ta.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcl7 hx1_l7
      ((hrl7 .x10 (by decide)).trans ((hrl6 .x10 (by decide)).trans ((hrl5 .x10 (by decide)).trans ((hrl4 .x10 (by decide)).trans hx10_l3))))
      ((hrl7 .x11 (by decide)).trans ((hrl6 .x11 (by decide)).trans ((hrl5 .x11 (by decide)).trans hx11_l4)))
      ((hrl7 .x12 (by decide)).trans ((hrl6 .x12 (by decide)).trans hx12_l5))
      ((hrl7 .x13 (by decide)).trans hx13_l6)
  have hLLLD : getS t2 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by
    have h64 : 64 * (2 * L) - 1 = 1535 := by omega
    have hmul := getS_mul_small_eq (by omega : 0 < 2 * L) hUt2
      (by rw [h64, show getS l7 tb (2 * L) = bD G (i + 1) * bD G (i - 1) by rw [show getS l7 tb (2 * L) = getS t1 tb (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hml7_t1], hTA1], bv64_toNat_eq (by decide : 100 < 2 ^ 64), mul_comm, Nat.cast_ofNat]; have := abs_lt.mp hbnds.2.1; dsimp only [G]; linarith)
      (by rw [h64, show getS l7 tb (2 * L) = bD G (i + 1) * bD G (i - 1) by rw [show getS l7 tb (2 * L) = getS t1 tb (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hml7_t1], hTA1], bv64_toNat_eq (by decide : 100 < 2 ^ 64), mul_comm, Nat.cast_ofNat]; have := abs_lt.mp hbnds.2.1; dsimp only [G]; linarith)
    rw [hmul, show getS l7 tb (2 * L) = bD G (i + 1) * bD G (i - 1) by rw [show getS l7 tb (2 * L) = getS t1 tb (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hml7_t1], hTA1], bv64_toNat_eq (by decide : 100 < 2 ^ 64)]; ring
  have hcs_t2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt2 r hn.1).trans ((hrl7 r h1).trans ((hrl6 r hn.2.2.2.2).trans ((hrl5 r hn.2.2.2.1).trans ((hrl4 r hn.2.2.1).trans ((hrl3 r hn.2.1).trans ((hrl2 r hn.2.1).trans ((hrl1 r hn.2.1).trans (hcs_t1 r hr h1))))))))
  -- 1110..1123: T_B := M[i-1][i-1]^2
  have h64_t2 : rdW t2 (sb + 64) = BitVec.ofNat 64 i := by
    rw [hmemt2.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW l7 (sb + 64) = rdW t1 (sb + 64) by simp [rdW, MachineState.getMem, hml7_t1],
        hmemt1 (sb + 64) (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
        show rdW m13 (sb + 64) = rdW sd (sb + 64) by simp [rdW, MachineState.getMem, hmm13_sd], h64_sd]
  have h21_t2 := (hcs_t2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_t2 := (hcs_t2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h24_t2 := (hcs_t2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  have h18_t2 := (hcs_t2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_t2 := (hcs_t2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h25_t2 := (hcs_t2 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25
  have h26_t2 := (hcs_t2 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26
  have hM_t2 : ∀ r c, r < k → c ≤ r → getS t2 (triAddr mBase L r c) L = minorB G c r c := fun r c hr hc => by
    have htm := triIdx_lt hr hc
    have hge := triAddr_ge mBase L r c
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hrc : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by omega
    rw [show getS t2 (triAddr mBase L r c) L = getS sd (triAddr mBase L r c) L from getS_congr fun l hl => by
      rw [hmemt2.rdW_eq (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
          show rdW l7 (triAddr mBase L r c + 8 * l) = rdW t1 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hml7_t1],
          hmemt1 (triAddr mBase L r c + 8 * l) (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hm_tb with h1 | h1 <;> rcases hm_hdr with h2 | h2 <;> omega),
          show rdW m13 (triAddr mBase L r c + 8 * l) = rdW sd (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmm13_sd]]]
    exact hM_sd r c hr hc
  obtain ⟨q1, rq1, hpcq1, hmq1, hx5_q1, hrq1⟩ := step_ld_ex (regions := regions) (s := t2) (idx := 1110) (addr := sb + 64) (by omega) hpct2 dec_1110 (by rw [h21_t2, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx5_q2, hrq2⟩ := step_alu_ex (regions := regions) (s := q1) (idx := 1111) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcq1 dec_1111 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_q1, h64_t2, bv64_add_4095_eq hi1 (by omega)]) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx28_q3, hrq3⟩ := step_alu_ex (regions := regions) (s := q2) (idx := 1112) (rd := .x28) (val := BitVec.ofNat 64 (i - 1) + 1#64) (by omega) hpcq2 dec_1112 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_q2, sext12_one]) (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx28_q4, hrq4⟩ := step_alu_ex (regions := regions) (s := q3) (idx := 1113) (rd := .x28) (val := BitVec.ofNat 64 (i - 1) * (BitVec.ofNat 64 (i - 1) + 1#64)) (by omega) hpcq3 dec_1113 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq3 .x5 (by decide)).trans hx5_q2, hx28_q3]) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx28_q5, hrq5⟩ := step_alu_ex (regions := regions) (s := q4) (idx := 1114) (rd := .x28) (val := (BitVec.ofNat 64 (i - 1) * (BitVec.ofNat 64 (i - 1) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcq4 dec_1114 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_q4]) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx28_q6, hrq6⟩ := step_alu_ex (regions := regions) (s := q5) (idx := 1115) (rd := .x28) (val := (BitVec.ofNat 64 (i - 1) * (BitVec.ofNat 64 (i - 1) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 1)) (by omega) hpcq5 dec_1115 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_q5, (hrq5 .x5 (by decide)).trans ((hrq4 .x5 (by decide)).trans ((hrq3 .x5 (by decide)).trans hx5_q2))]) (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx28_q7, hrq7⟩ := step_alu_ex (regions := regions) (s := q6) (idx := 1116) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (i - 1) (i - 1) * (8 * L))) (by omega) hpcq6 dec_1116 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_q6, (hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans h18_t2))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx11_q8, hrq8⟩ := step_alu_ex (regions := regions) (s := q7) (idx := 1117) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (i - 1) (i - 1))) (by omega) hpcq7 dec_1117 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq7 .x24 (by decide)).trans ((hrq6 .x24 (by decide)).trans ((hrq5 .x24 (by decide)).trans ((hrq4 .x24 (by decide)).trans ((hrq3 .x24 (by decide)).trans ((hrq2 .x24 (by decide)).trans ((hrq1 .x24 (by decide)).trans h24_t2)))))), hx28_q7, bv64_add]; rfl) (by decide)
  obtain ⟨q9, rq9, hpcq9, hmq9, hx10_q9, hrq9⟩ := step_alu_ex (regions := regions) (s := q8) (idx := 1118) (rd := .x10) (val := 2#64) (by omega) hpcq8 dec_1118 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨q10, rq10, hpcq10, hmq10, hx10_q10, hrq10⟩ := step_alu_ex (regions := regions) (s := q9) (idx := 1119) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcq9 dec_1119 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_q9, (hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans ((hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans h18_t2)))))))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨q11, rq11, hpcq11, hmq11, hx10_q11, hrq11⟩ := step_alu_ex (regions := regions) (s := q10) (idx := 1120) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcq10 dec_1120 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq10 .x22 (by decide)).trans ((hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans h22_t2))))))))), hx10_q10, bv64_add]) (by decide)
  obtain ⟨q12, rq12, hpcq12, hmq12, hx12_q12, hrq12⟩ := step_alu_ex (regions := regions) (s := q11) (idx := 1121) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L (i - 1) (i - 1))) (by omega) hpcq11 dec_1121 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq11 .x11 (by decide)).trans ((hrq10 .x11 (by decide)).trans ((hrq9 .x11 (by decide)).trans hx11_q8)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q13, rq13, hpcq13, hmq13, hx13_q13, hrq13⟩ := step_alu_ex (regions := regions) (s := q12) (idx := 1122) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcq12 dec_1122 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq12 .x9 (by decide)).trans ((hrq11 .x9 (by decide)).trans ((hrq10 .x9 (by decide)).trans ((hrq9 .x9 (by decide)).trans ((hrq8 .x9 (by decide)).trans ((hrq7 .x9 (by decide)).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans h9_t2))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q14, rq14, hpcq14, hmq14, hx1_q14, hrq14⟩ := step_jal_ex (regions := regions) (s := q13) (idx := 1123) (target := lbl_bi_mul_s) (by omega) hpcq13 dec_1123 (pc_jal_bwd (off := 2093736) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmq14_t2 : q14.mem = t2.mem := hmq14.trans (hmq13.trans (hmq12.trans (hmq11.trans (hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))))))
  have htm_im1 := triIdx_lt (show i - 1 < k by omega) le_rfl
  obtain ⟨t3, rt3, hpct3, hregt3, hmemt3, hSt3⟩ :=
    run_bi_mul_s h_tb (triAddr_buf hm (show i - 1 < k by omega) le_rfl).toRead (triAddr_buf hm (show i - 1 < k by omega) le_rfl).toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      (triAddr_disj_slot hm_tb (show i - 1 < k by omega) le_rfl (slot := 9) (w := 8) (by decide)).symm
      (triAddr_disj_slot hm_tb (show i - 1 < k by omega) le_rfl (slot := 10) (w := 8) (by decide)).symm
      (triAddr_disj_slot hm_tb (show i - 1 < k by omega) le_rfl (slot := 9) (w := 8) (by decide)).symm
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (triAddr_disj_hdr hm_hdr (show i - 1 < k by omega) le_rfl)
      (triAddr_disj_hdr hm_hdr (show i - 1 < k by omega) le_rfl)
      hpcq14 hx1_q14
      ((hrq14 .x10 (by decide)).trans ((hrq13 .x10 (by decide)).trans ((hrq12 .x10 (by decide)).trans hx10_q11)))
      ((hrq14 .x11 (by decide)).trans ((hrq13 .x11 (by decide)).trans ((hrq12 .x11 (by decide)).trans ((hrq11 .x11 (by decide)).trans ((hrq10 .x11 (by decide)).trans ((hrq9 .x11 (by decide)).trans hx11_q8))))))
      ((hrq14 .x12 (by decide)).trans ((hrq13 .x12 (by decide)).trans hx12_q12))
      ((hrq14 .x13 (by decide)).trans hx13_q13)
      ((hrq14 .x18 (by decide)).trans ((hrq13 .x18 (by decide)).trans ((hrq12 .x18 (by decide)).trans ((hrq11 .x18 (by decide)).trans ((hrq10 .x18 (by decide)).trans ((hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans ((hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans h18_t2))))))))))))))
      ((hrq14 .x21 (by decide)).trans ((hrq13 .x21 (by decide)).trans ((hrq12 .x21 (by decide)).trans ((hrq11 .x21 (by decide)).trans ((hrq10 .x21 (by decide)).trans ((hrq9 .x21 (by decide)).trans ((hrq8 .x21 (by decide)).trans ((hrq7 .x21 (by decide)).trans ((hrq6 .x21 (by decide)).trans ((hrq5 .x21 (by decide)).trans ((hrq4 .x21 (by decide)).trans ((hrq3 .x21 (by decide)).trans ((hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans h21_t2))))))))))))))
      ((hrq14 .x22 (by decide)).trans ((hrq13 .x22 (by decide)).trans ((hrq12 .x22 (by decide)).trans ((hrq11 .x22 (by decide)).trans ((hrq10 .x22 (by decide)).trans ((hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans h22_t2))))))))))))))
  have hTB1 : getS t3 (tb + 2 * (8 * L)) (2 * L) = bD G i * bD G i := by
    rw [hSt3, show getS q14 _ L = getS t2 _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmq14_t2],
        hM_t2 (i - 1) (i - 1) (by omega) le_rfl, minorB_diag G (by omega : i - 1 < k), show i - 1 + 1 = i by omega]
  have hdn_scaled : |(dn : Int) * (bD G i * bD G i)| < 2 ^ 1535 := by
    have hx := (abs_lt.mp hbnds.2.2.1)
    have hdn_abs : |(dn : Int)| ≤ 100 := by rw [abs_of_nonneg (by omega : (0 : Int) ≤ dn)]; omega
    have hprod : |(dn : Int) * (bD G i * bD G i)| ≤ 100 * |bD G i * bD G i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hdn_abs (abs_nonneg _)
    have hxabs : |bD G i * bD G i| < (2 : Int) ^ 1420 := abs_lt.mpr hx
    have hsmall : 100 * |bD G i * bD G i| < (2 : Int) ^ 1535 := by
      calc
        100 * |bD G i * bD G i| < 100 * (2 : Int) ^ 1420 := mul_lt_mul_of_pos_left hxabs (by norm_num)
        _ = (2 : Int) ^ 1420 * 100 := by ring
        _ < (2 : Int) ^ 1420 * (2 : Int) ^ 115 :=
          mul_lt_mul_of_pos_left (by norm_num : (100 : Int) < 2 ^ 115) (pow_pos (by norm_num : (2 : Int) > 0) _)
        _ = (2 : Int) ^ 1535 := by rw [← pow_add]
    exact lt_of_le_of_lt hprod hsmall
  have hcs_t3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t3.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt3 r hr).trans ((hrq14 r h1).trans ((hrq13 r hn.2.2.2.2.1).trans ((hrq12 r hn.2.2.2.1).trans ((hrq11 r hn.2.1).trans ((hrq10 r hn.2.1).trans ((hrq9 r hn.2.1).trans ((hrq8 r hn.2.2.1).trans ((hrq7 r hn.2.2.2.2.2).trans ((hrq6 r hn.2.2.2.2.2).trans ((hrq5 r hn.2.2.2.2.2).trans ((hrq4 r hn.2.2.2.2.2).trans ((hrq3 r hn.2.2.2.2.2).trans ((hrq2 r hn.1).trans ((hrq1 r hn.1).trans (hcs_t2 r hr h1)))))))))))))))
  -- 1124..1132: T_LLLR := T_B * 99
  obtain ⟨r1', rr1, hpcr1, hmr1, hx10_r1, hrr1⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1124) (rd := .x10) (val := 38#64) (by omega) hpct3 dec_1124 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨r2', rr2, hpcr2, hmr2, hx10_r2, hrr2⟩ := step_alu_ex (regions := regions) (s := r1') (idx := 1125) (rd := .x10) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcr1 dec_1125 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_r1, (hrr1 .x18 (by decide)).trans ((hcs_t3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨r3', rr3, hpcr3, hmr3, hx10_r3, hrr3⟩ := step_alu_ex (regions := regions) (s := r2') (idx := 1126) (rd := .x10) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcr2 dec_1126 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrr2 .x22 (by decide)).trans ((hrr1 .x22 (by decide)).trans ((hcs_t3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_r2, bv64_add]) (by decide)
  obtain ⟨r4', rr4, hpcr4, hmr4, hx11_r4, hrr4⟩ := step_alu_ex (regions := regions) (s := r3') (idx := 1127) (rd := .x11) (val := 2#64) (by omega) hpcr3 dec_1127 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨r5', rr5, hpcr5, hmr5, hx11_r5, hrr5⟩ := step_alu_ex (regions := regions) (s := r4') (idx := 1128) (rd := .x11) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcr4 dec_1128 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_r4, (hrr4 .x18 (by decide)).trans ((hrr3 .x18 (by decide)).trans ((hrr2 .x18 (by decide)).trans ((hrr1 .x18 (by decide)).trans ((hcs_t3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨r6', rr6, hpcr6, hmr6, hx11_r6, hrr6⟩ := step_alu_ex (regions := regions) (s := r5') (idx := 1129) (rd := .x11) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcr5 dec_1129 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrr5 .x22 (by decide)).trans ((hrr4 .x22 (by decide)).trans ((hrr3 .x22 (by decide)).trans ((hrr2 .x22 (by decide)).trans ((hrr1 .x22 (by decide)).trans ((hcs_t3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_r5, bv64_add]) (by decide)
  obtain ⟨r7', rr7, hpcr7, hmr7, hx12_r7, hrr7⟩ := step_alu_ex (regions := regions) (s := r6') (idx := 1130) (rd := .x12) (val := BitVec.ofNat 64 dn) (by omega) hpcr6 dec_1130 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrr6 .x25 (by decide)).trans ((hrr5 .x25 (by decide)).trans ((hrr4 .x25 (by decide)).trans ((hrr3 .x25 (by decide)).trans ((hrr2 .x25 (by decide)).trans ((hrr1 .x25 (by decide)).trans ((hcs_t3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨r8', rr8, hpcr8, hmr8, hx13_r8, hrr8⟩ := step_alu_ex (regions := regions) (s := r7') (idx := 1131) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcr7 dec_1131 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrr7 .x9 (by decide)).trans ((hrr6 .x9 (by decide)).trans ((hrr5 .x9 (by decide)).trans ((hrr4 .x9 (by decide)).trans ((hrr3 .x9 (by decide)).trans ((hrr2 .x9 (by decide)).trans ((hrr1 .x9 (by decide)).trans ((hcs_t3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨r9', rr9, hpcr9, hmr9, hx1_r9, hrr9⟩ := step_jal_ex (regions := regions) (s := r8') (idx := 1132) (target := lbl_bi_mul_small) (by omega) hpcr8 dec_1132 (pc_jal_bwd (off := 2095652) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hmr9_t3 : r9'.mem = t3.mem := hmr9.trans (hmr8.trans (hmr7.trans (hmr6.trans (hmr5.trans (hmr4.trans (hmr3.trans (hmr2.trans hmr1)))))))
  obtain ⟨t4, rt4, hpct4, hregt4, hmemt4, hUt4⟩ :=
    run_bi_mul_small h_lllr h_tb.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcr9 hx1_r9
      ((hrr9 .x10 (by decide)).trans ((hrr8 .x10 (by decide)).trans ((hrr7 .x10 (by decide)).trans ((hrr6 .x10 (by decide)).trans ((hrr5 .x10 (by decide)).trans ((hrr4 .x10 (by decide)).trans hx10_r3))))))
      ((hrr9 .x11 (by decide)).trans ((hrr8 .x11 (by decide)).trans ((hrr7 .x11 (by decide)).trans hx11_r6)))
      ((hrr9 .x12 (by decide)).trans ((hrr8 .x12 (by decide)).trans hx12_r7))
      ((hrr9 .x13 (by decide)).trans hx13_r8)
  have hLLLR1 : getS t4 (tb + 38 * (8 * L)) (2 * L) = (dn : Int) * (bD G i * bD G i) := by
    have h64 : 64 * (2 * L) - 1 = 1535 := by omega
    have hmul := getS_mul_small_eq (by omega : 0 < 2 * L) hUt4
      (by rw [h64, show getS r9' (tb + 2 * (8 * L)) (2 * L) = bD G i * bD G i by rw [show getS r9' (tb + 2 * (8 * L)) (2 * L) = getS t3 (tb + 2 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmr9_t3], hTB1], bv64_toNat_eq (by omega : dn < 2 ^ 64), mul_comm]; exact (abs_lt.mp hdn_scaled).1.le)
      (by rw [h64, show getS r9' (tb + 2 * (8 * L)) (2 * L) = bD G i * bD G i by rw [show getS r9' (tb + 2 * (8 * L)) (2 * L) = getS t3 (tb + 2 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmr9_t3], hTB1], bv64_toNat_eq (by omega : dn < 2 ^ 64), mul_comm]; exact (abs_lt.mp hdn_scaled).2)
    rw [hmul, show getS r9' (tb + 2 * (8 * L)) (2 * L) = bD G i * bD G i by rw [show getS r9' (tb + 2 * (8 * L)) (2 * L) = getS t3 (tb + 2 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmr9_t3], hTB1], bv64_toNat_eq (by omega : dn < 2 ^ 64)]; ring
  have hcs_t4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt4 r hn.1).trans ((hrr9 r h1).trans ((hrr8 r hn.2.2.2.2).trans ((hrr7 r hn.2.2.2.1).trans ((hrr6 r hn.2.2.1).trans ((hrr5 r hn.2.2.1).trans ((hrr4 r hn.2.2.1).trans ((hrr3 r hn.2.1).trans ((hrr2 r hn.2.1).trans ((hrr1 r hn.2.1).trans (hcs_t3 r hr h1))))))))))
  -- 1133..1144: T_A := M[i][i-1]^2
  have h64_t4 : rdW t4 (sb + 64) = BitVec.ofNat 64 i := by
    rw [hmemt4.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW r9' (sb + 64) = rdW t3 (sb + 64) by simp [rdW, MachineState.getMem, hmr9_t3],
        hmemt3 (sb + 64) (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
        show rdW q14 (sb + 64) = rdW t2 (sb + 64) by simp [rdW, MachineState.getMem, hmq14_t2], h64_t2]
  have hM_t4 : ∀ r c, r < k → c ≤ r → getS t4 (triAddr mBase L r c) L = minorB G c r c := fun r c hr hc => by
    have hge := triAddr_ge mBase L r c
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hrc : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by omega
    rw [show getS t4 (triAddr mBase L r c) L = getS t2 (triAddr mBase L r c) L from getS_congr fun l hl => by
      rw [hmemt4.rdW_eq (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
          show rdW r9' (triAddr mBase L r c + 8 * l) = rdW t3 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmr9_t3],
          hmemt3 (triAddr mBase L r c + 8 * l) (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hm_tb with h1 | h1 <;> rcases hm_hdr with h2 | h2 <;> omega),
          show rdW q14 (triAddr mBase L r c + 8 * l) = rdW t2 (triAddr mBase L r c + 8 * l) by simp [rdW, MachineState.getMem, hmq14_t2]]]
    exact hM_t2 r c hr hc
  have hmem_t4_s : MemExcept s t4 (LLLMod bBase mBase k L sb tb) :=
    (MemExcept.of_memOnlyIn hmemsd fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))).trans
      ((MemExcept.of_mem_eq hmm13_sd _).trans ((hmemt1.mono fun _ ha => mulsMod_to_lllMod ⟨le_rfl, by omega⟩ ha).trans
        ((MemExcept.of_mem_eq hml7_t1 _).trans ((MemExcept.of_memOnlyIn hmemt2 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))).trans
          ((MemExcept.of_mem_eq hmq14_t2 _).trans ((hmemt3.mono fun _ ha => mulsMod_to_lllMod ⟨by omega, by omega⟩ ha).trans
            ((MemExcept.of_mem_eq hmr9_t3 _).trans (MemExcept.of_memOnlyIn hmemt4 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))
  have ht30 := h_tone.lt_pow64
  have hllld_lt := h_llld.lt_pow64
  have htone_t4 : getS t4 (tb + 30 * (8 * L)) L = 1 := by
    rw [show getS t4 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 30 * (8 * L) + 8 * l
      change rdW t4 a = rdW s a
      rw [hmemt4.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW r9' a = rdW t3 a by simp [rdW, MachineState.getMem, hmr9_t3],
          hmemt3 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW q14 a = rdW t2 a by simp [rdW, MachineState.getMem, hmq14_t2],
          hmemt2.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW l7 a = rdW t1 a by simp [rdW, MachineState.getMem, hml7_t1],
          hmemt1 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW m13 a = rdW sd a by simp [rdW, MachineState.getMem, hmm13_sd],
          hmemsd a (by omega) (Or.inl (by omega))], htone]
  have hB_t4 : readB t4 bBase k = B := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    let a := bAddr bBase k r.val c.val
    change (rdW t4 a).toInt = (rdW s a).toInt
    rw [hmemt4.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW r9' a = rdW t3 a by simp [rdW, MachineState.getMem, hmr9_t3],
        hmemt3 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h1 | h1 <;> rcases hb_hdr with h2 | h2 <;> omega),
        show rdW q14 a = rdW t2 a by simp [rdW, MachineState.getMem, hmq14_t2],
        hmemt2.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW l7 a = rdW t1 a by simp [rdW, MachineState.getMem, hml7_t1],
        hmemt1 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h1 | h1 <;> rcases hb_hdr with h2 | h2 <;> omega),
        show rdW m13 a = rdW sd a by simp [rdW, MachineState.getMem, hmm13_sd],
        hmemsd a (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
  have hLLLD_t4 : getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by
    rw [show getS t4 (tb + 36 * (8 * L)) (2 * L) = getS t2 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      let a := tb + 36 * (8 * L) + 8 * l
      change rdW t4 a = rdW t2 a
      rw [hmemt4.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW r9' a = rdW t3 a by simp [rdW, MachineState.getMem, hmr9_t3],
          hmemt3 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW q14 a = rdW t2 a by simp [rdW, MachineState.getMem, hmq14_t2]], hLLLD]
  have r_part1 := (((rsd.thenDo ((GuardedRunsLe.of_exact ((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13)).thenDo rt1)).thenDo
    ((GuardedRunsLe.of_exact ((((((rl1.thenDo rl2).thenDo rl3).thenDo rl4).thenDo rl5).thenDo rl6).thenDo rl7)).thenDo rt2)).thenDo
    (((GuardedRunsLe.of_exact (((((((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo rq10).thenDo rq11).thenDo rq12).thenDo rq13).thenDo rq14)).thenDo rt3).thenDo
      ((GuardedRunsLe.of_exact ((((((((rr1.thenDo rr2).thenDo rr3).thenDo rr4).thenDo rr5).thenDo rr6).thenDo rr7).thenDo rr8).thenDo rr9)).thenDo rt4)))
  exact ⟨t4, r_part1.mono (by simp only [cLov1]; omega) (by simp only [instructionCycles, cLov1]; omega),
    hpct4, hcs_t4, hmem_t4_s, h64_t4, htone_t4, hB_t4, hM_t4, hLLLD_t4, hLLLR1⟩

/-- Second half of Lovász arithmetic (1133..1168): computes `T_LLLR -= 100 * M[i][i-1]^2` and `bi_cmp_s(T_LLLD, T_LLLR, 2*L)`. -/
private theorem lll_lov_part2 {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    {B : Fin k → Fin k → Int}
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
    (hL12 : L = 12) (hi1 : 1 ≤ i) (hik : i < k) (hk16 : k ≤ 16)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {t4 : State}
    (hpct4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 1133))
    (hx9 : t4.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : t4.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : t4.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : t4.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : t4.getReg .x24 = BitVec.ofNat 64 mBase)
    {dn : Nat}
    (hdn_lo : 85 ≤ dn) (hdn_hi : dn ≤ 100)
    (hx26 : t4.getReg .x26 = BitVec.ofNat 64 100)
    (h64_t4 : rdW t4 (sb + 64) = BitVec.ofNat 64 i)
    (htone_t4 : getS t4 (tb + 30 * (8 * L)) L = 1)
    (hB_t4 : readB t4 bBase k = B)
    (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 44)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ 5 * (2 : ℚ) ^ 44)
    (hM_t4 : ∀ r c, r < k → c ≤ r → getS t4 (triAddr mBase L r c) L = minorB (gramMat B) c r c)
    (hLLLD_t4 : getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)))
    (hLLLR1 : getS t4 (tb + 38 * (8 * L)) (2 * L) = (dn : Int) * (bD (gramMat B) i * bD (gramMat B) i)) :
    let G := gramMat B
    let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
    let rhsV : Int := (dn : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
    ∃ cmp : State,
      GuardedRunsLe regions t4 cmp (cLov2 L) (cLov2 L) ∧
      cmp.pc = BitVec.ofNat 64 (4096 + 4 * 1169) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = t4.getReg r) ∧
      MemExcept t4 cmp (LLLMod bBase mBase k L sb tb) ∧
      cmp.getReg .x10 = (if lhsV < rhsV then BitVec.ofInt 64 (-1) else if rhsV < lhsV then 1#64 else 0#64) ∧
      rdW cmp (sb + 64) = BitVec.ofNat 64 i ∧
      getS cmp (tb + 30 * (8 * L)) L = 1 ∧
      readB cmp bBase k = B := by
  let G := gramMat B
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 40 * (8 * L) ≤ 2 ^ 64 := by have := h_lllr.lt_pow64; omega
  have ht30 := h_tone.lt_pow64
  have hllld_lt := h_llld.lt_pow64
  have hlllr_lt := h_lllr.lt_pow64
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hbnds := lll_lov_bounds_dn B hdet hk16 hi1 hik hdn_lo hdn_hi hgs hrows
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := t4) (idx := 1133) (addr := sb + 64) (by omega) hpct4 dec_1133 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx6_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1134) (rd := .x6) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcu1 dec_1134 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u1, h64_t4, bv64_add_4095_eq hi1 (by omega)]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1135) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcu2 dec_1135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru2 .x5 (by decide)).trans (hx5_u1.trans h64_t4), sext12_one]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1136) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcu3 dec_1136 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru3 .x5 (by decide)).trans ((hru2 .x5 (by decide)).trans (hx5_u1.trans h64_t4)), hx28_u3]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx28_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1137) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcu4 dec_1137 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u4]) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx28_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1138) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 1)) (by omega) hpcu5 dec_1138 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u5, (hru5 .x6 (by decide)).trans ((hru4 .x6 (by decide)).trans ((hru3 .x6 (by decide)).trans hx6_u2))]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx28_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1139) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i (i - 1) * (8 * L))) (by omega) hpcu6 dec_1139 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u6, (hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx11_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1140) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i (i - 1))) (by omega) hpcu7 dec_1140 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru7 .x24 (by decide)).trans ((hru6 .x24 (by decide)).trans ((hru5 .x24 (by decide)).trans ((hru4 .x24 (by decide)).trans ((hru3 .x24 (by decide)).trans ((hru2 .x24 (by decide)).trans ((hru1 .x24 (by decide)).trans hx24)))))), hx28_u7, bv64_add]; rfl) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx10_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 1141) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcu8 dec_1141 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru8 .x22 (by decide)).trans ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hx22))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx12_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 1142) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L i (i - 1))) (by omega) hpcu9 dec_1142 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x11 (by decide)).trans hx11_u8, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx13_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 1143) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcu10 dec_1143 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru10 .x9 (by decide)).trans ((hru9 .x9 (by decide)).trans ((hru8 .x9 (by decide)).trans ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hx9))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx1_u12, hru12⟩ := step_jal_ex (regions := regions) (s := u11) (idx := 1144) (target := lbl_bi_mul_s) (by omega) hpcu11 dec_1144 (pc_jal_bwd (off := 2093652) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmu12_t4 : u12.mem = t4.mem := hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))))
  have hcs_u12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u12.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hru12 r h1).trans ((hru11 r hn.2.2.2.2.2.1).trans ((hru10 r hn.2.2.2.2.1).trans ((hru9 r hn.2.2.1).trans ((hru8 r hn.2.2.2.1).trans ((hru7 r hn.2.2.2.2.2.2).trans ((hru6 r hn.2.2.2.2.2.2).trans ((hru5 r hn.2.2.2.2.2.2).trans ((hru4 r hn.2.2.2.2.2.2).trans ((hru3 r hn.2.2.2.2.2.2).trans ((hru2 r hn.2.1).trans (hru1 r hn.1)))))))))))
  obtain ⟨t5, rt5, hpct5, hregt5, hmemt5, hSt5⟩ :=
    run_bi_mul_s h_ta (triAddr_buf hm hik (by omega : i - 1 ≤ i)).toRead (triAddr_buf hm hik (by omega : i - 1 ≤ i)).toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      (triAddr_disj_slot hm_tb hik (by omega : i - 1 ≤ i) (slot := 9) (w := 8) (by decide)).symm
      (triAddr_disj_slot hm_tb hik (by omega : i - 1 ≤ i) (slot := 10) (w := 8) (by decide)).symm
      (triAddr_disj_slot hm_tb hik (by omega : i - 1 ≤ i) (slot := 9) (w := 8) (by decide)).symm
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) Or.inr)
      (triAddr_disj_hdr hm_hdr hik (by omega : i - 1 ≤ i))
      (triAddr_disj_hdr hm_hdr hik (by omega : i - 1 ≤ i))
      hpcu12 hx1_u12
      ((hru12 .x10 (by decide)).trans ((hru11 .x10 (by decide)).trans ((hru10 .x10 (by decide)).trans hx10_u9)))
      ((hru12 .x11 (by decide)).trans ((hru11 .x11 (by decide)).trans ((hru10 .x11 (by decide)).trans ((hru9 .x11 (by decide)).trans hx11_u8))))
      ((hru12 .x12 (by decide)).trans ((hru11 .x12 (by decide)).trans hx12_u10))
      ((hru12 .x13 (by decide)).trans hx13_u11)
      ((hcs_u12 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_u12 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_u12 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
  have hTA2 : getS t5 tb (2 * L) = minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := by
    rw [hSt5, show getS u12 (triAddr mBase L i (i - 1)) L = getS t4 (triAddr mBase L i (i - 1)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu12_t4],
        hM_t4 i (i - 1) hik (by omega)]
  have hcs_t5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = t4.getReg r := fun r hr h1 =>
    (hregt5 r hr).trans (hcs_u12 r hr h1)
  -- 1145..1151: T_B := T_A * 100
  obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 1145) (rd := .x10) (val := 2#64) (by omega) hpct5 dec_1145 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨v2, rv2, hpcv2, hmv2, hx10_v2, hrv2⟩ := step_alu_ex (regions := regions) (s := v1) (idx := 1146) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcv1 dec_1146 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_v1, (hrv1 .x18 (by decide)).trans ((hcs_t5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨v3, rv3, hpcv3, hmv3, hx10_v3, hrv3⟩ := step_alu_ex (regions := regions) (s := v2) (idx := 1147) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcv2 dec_1147 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans ((hcs_t5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_v2, bv64_add]) (by decide)
  obtain ⟨v4, rv4, hpcv4, hmv4, hx11_v4, hrv4⟩ := step_alu_ex (regions := regions) (s := v3) (idx := 1148) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcv3 dec_1148 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans ((hcs_t5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx12_v5, hrv5⟩ := step_alu_ex (regions := regions) (s := v4) (idx := 1149) (rd := .x12) (val := BitVec.ofNat 64 100) (by omega) hpcv4 dec_1149 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv4 .x26 (by decide)).trans ((hrv3 .x26 (by decide)).trans ((hrv2 .x26 (by decide)).trans ((hrv1 .x26 (by decide)).trans ((hcs_t5 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨v6, rv6, hpcv6, hmv6, hx13_v6, hrv6⟩ := step_alu_ex (regions := regions) (s := v5) (idx := 1150) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcv5 dec_1150 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv5 .x9 (by decide)).trans ((hrv4 .x9 (by decide)).trans ((hrv3 .x9 (by decide)).trans ((hrv2 .x9 (by decide)).trans ((hrv1 .x9 (by decide)).trans ((hcs_t5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨v7, rv7, hpcv7, hmv7, hx1_v7, hrv7⟩ := step_jal_ex (regions := regions) (s := v6) (idx := 1151) (target := lbl_bi_mul_small) (by omega) hpcv6 dec_1151 (pc_jal_bwd (off := 2095576) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hmv7_t5 : v7.mem = t5.mem := hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))))
  obtain ⟨t6, rt6, hpct6, hregt6, hmemt6, hUt6⟩ :=
    run_bi_mul_small h_tb h_ta.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcv7 hx1_v7
      ((hrv7 .x10 (by decide)).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans ((hrv4 .x10 (by decide)).trans hx10_v3))))
      ((hrv7 .x11 (by decide)).trans ((hrv6 .x11 (by decide)).trans ((hrv5 .x11 (by decide)).trans hx11_v4)))
      ((hrv7 .x12 (by decide)).trans ((hrv6 .x12 (by decide)).trans hx12_v5))
      ((hrv7 .x13 (by decide)).trans hx13_v6)
  have hTB2 : getS t6 (tb + 2 * (8 * L)) (2 * L) = (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)) := by
    have h64 : 64 * (2 * L) - 1 = 1535 := by omega
    have hmul := getS_mul_small_eq (by omega : 0 < 2 * L) hUt6
      (by rw [h64, show getS v7 tb (2 * L) = _ from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5]).trans hTA2, bv64_toNat_eq (by decide : 100 < 2 ^ 64), mul_comm, Nat.cast_ofNat]; have := abs_lt.mp hbnds.2.2.2.2.2.1; dsimp only [G]; linarith)
      (by rw [h64, show getS v7 tb (2 * L) = _ from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5]).trans hTA2, bv64_toNat_eq (by decide : 100 < 2 ^ 64), mul_comm, Nat.cast_ofNat]; have := abs_lt.mp hbnds.2.2.2.2.2.1; dsimp only [G]; linarith)
    rw [hmul, show getS v7 tb (2 * L) = _ from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5]).trans hTA2, bv64_toNat_eq (by decide : 100 < 2 ^ 64)]; ring
  have hcs_t6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t6.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt6 r hn.1).trans ((hrv7 r h1).trans ((hrv6 r hn.2.2.2.2).trans ((hrv5 r hn.2.2.2.1).trans ((hrv4 r hn.2.2.1).trans ((hrv3 r hn.2.1).trans ((hrv2 r hn.2.1).trans ((hrv1 r hn.2.1).trans (hcs_t5 r hr h1))))))))
  -- 1152..1160: T_LLLR := T_LLLR - T_B
  have hLLLR_t6 : getS t6 (tb + 38 * (8 * L)) (2 * L) = (dn : Int) * (bD G i * bD G i) := by
    rw [show getS t6 (tb + 38 * (8 * L)) (2 * L) = getS t4 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      let a := tb + 38 * (8 * L) + 8 * l
      change rdW t6 a = rdW t4 a
      rw [hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], hLLLR1]
  have hLLLD_t6 : getS t6 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by
    rw [show getS t6 (tb + 36 * (8 * L)) (2 * L) = getS t4 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      let a := tb + 36 * (8 * L) + 8 * l
      change rdW t6 a = rdW t4 a
      rw [hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], hLLLD_t4]
  obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 1152) (rd := .x10) (val := 38#64) (by omega) hpct6 dec_1152 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx10_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1153) (rd := .x10) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcw1 dec_1153 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_w1, (hrw1 .x18 (by decide)).trans ((hcs_t6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨w3, rw3, hpcw3, hmw3, hx10_w3, hrw3⟩ := step_alu_ex (regions := regions) (s := w2) (idx := 1154) (rd := .x10) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcw2 dec_1154 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans ((hcs_t6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_w2, bv64_add]) (by decide)
  obtain ⟨w4, rw4, hpcw4, hmw4, hx11_w4, hrw4⟩ := step_alu_ex (regions := regions) (s := w3) (idx := 1155) (rd := .x11) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcw3 dec_1155 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_w3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨w5, rw5, hpcw5, hmw5, hx12_w5, hrw5⟩ := step_alu_ex (regions := regions) (s := w4) (idx := 1156) (rd := .x12) (val := 2#64) (by omega) hpcw4 dec_1156 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w6, rw6, hpcw6, hmw6, hx12_w6, hrw6⟩ := step_alu_ex (regions := regions) (s := w5) (idx := 1157) (rd := .x12) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcw5 dec_1157 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_w5, (hrw5 .x18 (by decide)).trans ((hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans ((hcs_t6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨w7, rw7, hpcw7, hmw7, hx12_w7, hrw7⟩ := step_alu_ex (regions := regions) (s := w6) (idx := 1158) (rd := .x12) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcw6 dec_1158 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw6 .x22 (by decide)).trans ((hrw5 .x22 (by decide)).trans ((hrw4 .x22 (by decide)).trans ((hrw3 .x22 (by decide)).trans ((hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans ((hcs_t6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))), hx12_w6, bv64_add]) (by decide)
  obtain ⟨w8, rw8, hpcw8, hmw8, hx13_w8, hrw8⟩ := step_alu_ex (regions := regions) (s := w7) (idx := 1159) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcw7 dec_1159 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw7 .x9 (by decide)).trans ((hrw6 .x9 (by decide)).trans ((hrw5 .x9 (by decide)).trans ((hrw4 .x9 (by decide)).trans ((hrw3 .x9 (by decide)).trans ((hrw2 .x9 (by decide)).trans ((hrw1 .x9 (by decide)).trans ((hcs_t6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨w9, rw9, hpcw9, hmw9, hx1_w9, hrw9⟩ := step_jal_ex (regions := regions) (s := w8) (idx := 1160) (target := lbl_bi_sub) (by omega) hpcw8 dec_1160 (pc_jal_bwd (off := 2093116) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hmw9_t6 : w9.mem = t6.mem := hmw9.trans (hmw8.trans (hmw7.trans (hmw6.trans (hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1)))))))
  obtain ⟨t7, rt7, hpct7, hregt7, hmemt7, hUsub⟩ :=
    run_bi_sub h_lllr h_lllr.toRead h_tb.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcw9 hx1_w9
      ((hrw9 .x10 (by decide)).trans ((hrw8 .x10 (by decide)).trans ((hrw7 .x10 (by decide)).trans ((hrw6 .x10 (by decide)).trans ((hrw5 .x10 (by decide)).trans ((hrw4 .x10 (by decide)).trans hx10_w3))))))
      ((hrw9 .x11 (by decide)).trans ((hrw8 .x11 (by decide)).trans ((hrw7 .x11 (by decide)).trans ((hrw6 .x11 (by decide)).trans ((hrw5 .x11 (by decide)).trans hx11_w4)))))
      ((hrw9 .x12 (by decide)).trans ((hrw8 .x12 (by decide)).trans hx12_w7))
      ((hrw9 .x13 (by decide)).trans hx13_w8)
  have hLLLR2 : getS t7 (tb + 38 * (8 * L)) (2 * L) = (dn : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2 := by
    have ha : getS w9 (tb + 38 * (8 * L)) (2 * L) = (dn : Int) * (bD G i * bD G i) := by
      rw [show getS w9 (tb + 38 * (8 * L)) (2 * L) = getS t6 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw9_t6], hLLLR_t6]
    have hb' : getS w9 (tb + 2 * (8 * L)) (2 * L) = (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)) := by
      rw [show getS w9 (tb + 2 * (8 * L)) (2 * L) = getS t6 (tb + 2 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw9_t6], hTB2]
    have h64 : 64 * (2 * L) - 1 = 1535 := by omega
    have hres := getS_sub_of_mod (by omega : 0 < 2 * L) hUsub
      (by rw [h64, ha, hb']; have := abs_lt.mp hbnds.2.2.2.2.2.2; linarith)
      (by rw [h64, ha, hb']; have := abs_lt.mp hbnds.2.2.2.2.2.2; linarith)
    rw [hres, ha, hb']; ring
  have hcs_t7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t7.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt7 r hn.1).trans ((hrw9 r h1).trans ((hrw8 r hn.2.2.2.2).trans ((hrw7 r hn.2.2.2.1).trans ((hrw6 r hn.2.2.2.1).trans ((hrw5 r hn.2.2.2.1).trans ((hrw4 r hn.2.2.1).trans ((hrw3 r hn.2.1).trans ((hrw2 r hn.2.1).trans ((hrw1 r hn.2.1).trans (hcs_t6 r hr h1))))))))))
  -- 1161..1168: bi_cmp_s(T_LLLD, T_LLLR, 2*L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := t7) (idx := 1161) (rd := .x10) (val := 36#64) (by omega) hpct7 dec_1161 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1162) (rd := .x10) (val := BitVec.ofNat 64 (36 * (8 * L))) (by omega) hpcc1 dec_1162 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans ((hcs_t7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1163) (rd := .x10) (val := BitVec.ofNat 64 (tb + 36 * (8 * L))) (by omega) hpcc2 dec_1163 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_t7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_c2, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1164) (rd := .x11) (val := 38#64) (by omega) hpcc3 dec_1164 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1165) (rd := .x11) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcc4 dec_1165 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_t7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1166) (rd := .x11) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcc5 dec_1166 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_t7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_c5, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1167) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcc6 dec_1167 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_t7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (regions := regions) (s := c7) (idx := 1168) (target := lbl_bi_cmp_s) (by omega) hpcc7 dec_1168 (pc_jal_bwd (off := 2093204) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmc8_t7 : c8.mem = t7.mem := hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
  obtain ⟨cmp, rcmp, hpccmp, hmcmp, hregcmp, hx10_cmp⟩ :=
    run_bi_cmp_s h_llld.toRead h_lllr.toRead (by omega) (by omega) (by omega) hpcc8 hx1_c8
      ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))
      ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6))
      ((hrc8 .x12 (by decide)).trans hx12_c7)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.1).trans ((hrc8 r h1).trans ((hrc7 r hn.2.2.2).trans ((hrc6 r hn.2.2.1).trans ((hrc5 r hn.2.2.1).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.1).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.2.1).trans (hcs_t7 r hr h1)))))))))
  let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
  let rhsV : Int := (dn : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
  have hmc_eq : cmp.mem = t7.mem := hmcmp.trans hmc8_t7
  have hx10_cmp' : cmp.getReg .x10 = (if lhsV < rhsV then BitVec.ofInt 64 (-1) else if rhsV < lhsV then 1#64 else 0#64) := by
    have hL' : getS c8 (tb + 36 * (8 * L)) (2 * L) = lhsV := by
      rw [show getS c8 (tb + 36 * (8 * L)) (2 * L) = getS t7 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc8_t7],
          show getS t7 (tb + 36 * (8 * L)) (2 * L) = getS t6 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
            let a := tb + 36 * (8 * L) + 8 * l
            change rdW t7 a = rdW t6 a
            rw [hmemt7.rdW_eq (by omega) (Or.inl (by omega)), show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6]], hLLLD_t6]
    have hR' : getS c8 (tb + 38 * (8 * L)) (2 * L) = rhsV := by
      rw [show getS c8 (tb + 38 * (8 * L)) (2 * L) = getS t7 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc8_t7], hLLLR2]
    rw [hx10_cmp, hL', hR']
  have hmem_cmp_t4 : MemExcept t4 cmp (LLLMod bBase mBase k L sb tb) :=
    (MemExcept.of_mem_eq hmu12_t4 _).trans ((hmemt5.mono fun _ ha => mulsMod_to_lllMod ⟨le_rfl, by omega⟩ ha).trans
      ((MemExcept.of_mem_eq hmv7_t5 _).trans ((MemExcept.of_memOnlyIn hmemt6 fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((MemExcept.of_mem_eq hmw9_t6 _).trans ((MemExcept.of_memOnlyIn hmemt7 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) |>.trans (MemExcept.of_mem_eq hmc_eq _))))))
  have h64_cmp : rdW cmp (sb + 64) = BitVec.ofNat 64 i := by
    let a := sb + 64
    change rdW cmp a = _
    rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
        hmemt7.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
        hmemt6.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
        hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
        show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4], h64_t4]
  have htone_cmp : getS cmp (tb + 30 * (8 * L)) L = 1 := by
    rw [show getS cmp (tb + 30 * (8 * L)) L = getS t4 (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 30 * (8 * L) + 8 * l
      change rdW cmp a = rdW t4 a
      rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
          hmemt7.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
          hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], htone_t4]
  have hB_cmp : readB cmp bBase k = B := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    let a := bAddr bBase k r.val c.val
    change (rdW cmp a).toInt = _
    rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
        hmemt7.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
        hmemt6.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
        hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h1 | h1 <;> rcases hb_hdr with h2 | h2 <;> omega),
        show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]]
    exact congrFun (congrFun hB_t4 r) c
  have r_p2 :=
    ((((GuardedRunsLe.of_exact (((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)).thenDo rt5).thenDo
      ((GuardedRunsLe.of_exact ((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7)).thenDo rt6)).thenDo
      (((GuardedRunsLe.of_exact ((((((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6).thenDo rw7).thenDo rw8).thenDo rw9)).thenDo rt7).thenDo
        ((GuardedRunsLe.of_exact (((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8)).thenDo rcmp)))
  exact ⟨cmp, r_p2.mono (by simp only [cLov2]; omega) (by simp only [instructionCycles, cLov2]; omega),
    hpccmp, hcs_cmp, hmem_cmp_t4, hx10_cmp', h64_cmp, htone_cmp, hB_cmp⟩

/-- Lovász test + swap/increment step `lll_lov` (1065..1197). -/
private theorem lll_lov_step {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    {B0 : Fin k → Fin k → Int}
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
    (hL12 : L = 12) (hi1 : 1 ≤ i) (hik : i < k) (hk16 : k ≤ 16)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1065))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    {dn : Nat} (hdn_lo : 85 ≤ dn) (hdn_hi : dn ≤ 100)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 dn)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h64 : rdW s (sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hlat : SameRowLat B0 (readB s bBase k))
    (hdsq : (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 44)
    (hred : ∀ a b, 1 ≤ a → a ≤ i → b < a →
      2 * |minorB (gramMat (readB s bBase k)) b a b| ≤ bD (gramMat (readB s bBase k)) (b + 1))
    (hlov : ∀ a, 1 ≤ a → a < i →
      (dn : Int) * bD (gramMat (readB s bBase k)) a ^ 2 -
        (100 : Int) * minorB (gramMat (readB s bBase k)) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat (readB s bBase k)) (a + 1) * bD (gramMat (readB s bBase k)) (a - 1)))
    (hrows : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44)
    (hM : ∀ r c, r < k → c ≤ r →
      getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) :
    ∃ (sf : State) (swapped : Bool) (i' : Nat),
      GuardedRunsLe regions s sf (cLov k L) (cLov k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1005) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (LLLMod bBase mBase k L sb tb) ∧
      1 ≤ i' ∧ i' ≤ k ∧
      rdW sf (sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      SameRowLat B0 (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 44) ∧
      (∀ a b, 1 ≤ a → a < i' → b < a →
        2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
      (∀ a, 1 ≤ a → a < i' →
        (dn : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44) ∧
      (if swapped then
          i' = max 1 (i - 1) ∧
          (100 : Int) * lllPhi (gramMat (readB sf bBase k)) < (dn : Int) * lllPhi (gramMat (readB s bBase k))
       else
          i' = i + 1 ∧ readB sf bBase k = readB s bBase k) := by
  let B := readB s bBase k
  let G := gramMat B
  let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
  let rhsV : Int := (dn : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have hk20 : k < 2 ^ 20 := by omega
  obtain ⟨t4, rt4_p1, hpct4, hcs_t4, hmem_t4_s, h64_t4, htone_t4, hB_t4, hM_t4, hLLLD_t4, hLLLR1⟩ :=
    lll_lov_part1 hb hm h_ta h_tb h_sa h_sb h_tone h_tdm h_llld h_lllr hhdr hL12 hi1 hik hk16
      hb_tb hb_hdr hm_tb hm_hdr htb_hdr hpc hx9 hx18 hx21 hx22 hx24 (dn := dn) hdn_lo hdn_hi hx25 hx26 h64 htone hdet hgs hrows hM
  obtain ⟨cmp, rcmp_p2, hpccmp, hcs_cmp_t4, hmem_cmp_t4, hx10_cmp', h64_cmp, htone_cmp, hB_cmp⟩ :=
    lll_lov_part2 hb hm h_ta h_tb h_sa h_sb h_tone h_llld h_lllr hhdr hL12 hi1 hik hk16
      hb_tb hb_hdr hm_tb hm_hdr htb_hdr hpct4
      ((hcs_t4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_t4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_t4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_t4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_t4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      (dn := dn) hdn_lo hdn_hi
      ((hcs_t4 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      h64_t4 htone_t4 hB_t4 hdet hgs hrows hM_t4 hLLLD_t4 hLLLR1
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 =>
    (hcs_cmp_t4 r hr h1).trans (hcs_t4 r hr h1)
  have hmem_cmp_s : MemExcept s cmp (LLLMod bBase mBase k L sb tb) := hmem_t4_s.trans hmem_cmp_t4
  have r_pre_all := rt4_p1.thenDo rcmp_p2
  have h21_cmp := (hcs_cmp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  -- 1169..1197: branch lhs < rhs -> swap; else i + 1
  by_cases hfail : lhsV < rhsV
  · -- Swap branch: 1169..1186..1193
    have hslt_t : (cmp.getReg .x10).slt 0#64 = true := by rw [hx10_cmp', ite_eq_left hfail]; decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1169) (target := 1170) (by omega) hpccmp dec_1169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_t]; simp only [not_true_eq_false, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1169))
    have hcs_b1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b1.getReg r = s.getReg r := fun r hr h1 => (hrb1 r).trans (hcs_cmp r hr h1)
    obtain ⟨x1, rx1, hpcx1, hmx1, hx5_x1, hrx1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1170) (addr := sb + 64) (by omega) hpcb1 dec_1170 (by rw [(hcs_b1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    have h64_x1 : x1.getReg .x5 = BitVec.ofNat 64 i := hx5_x1.trans (by simp [rdW, MachineState.getMem, hmb1]; exact h64_cmp)
    obtain ⟨x2, rx2, hpcx2, hmx2, hx6_x2, hrx2⟩ := step_alu_ex (regions := regions) (s := x1) (idx := 1171) (rd := .x6) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcx1 dec_1171 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h64_x1, bv64_add_4095_eq hi1 (by omega)]) (by decide)
    obtain ⟨x3, rx3, hpcx3, hmx3, hx7_x3, hrx3⟩ := step_alu_ex (regions := regions) (s := x2) (idx := 1172) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpcx2 dec_1172 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx2 .x5 (by decide)).trans h64_x1, (hrx2 .x27 (by decide)).trans ((hrx1 .x27 (by decide)).trans ((hcs_b1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨x4, rx4, hpcx4, hmx4, hx7_x4, hrx4⟩ := step_alu_ex (regions := regions) (s := x3) (idx := 1173) (rd := .x7) (val := BitVec.ofNat 64 (bBase + i * (8 * k))) (by omega) hpcx3 dec_1173 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx3 .x19 (by decide)).trans ((hrx2 .x19 (by decide)).trans ((hrx1 .x19 (by decide)).trans ((hcs_b1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))), hx7_x3, bv64_add]) (by decide)
    obtain ⟨x5, rx5, hpcx5, hmx5, hx28_x5, hrx5⟩ := step_alu_ex (regions := regions) (s := x4) (idx := 1174) (rd := .x28) (val := BitVec.ofNat 64 ((i - 1) * (8 * k))) (by omega) hpcx4 dec_1174 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx4 .x6 (by decide)).trans ((hrx3 .x6 (by decide)).trans hx6_x2), (hrx4 .x27 (by decide)).trans ((hrx3 .x27 (by decide)).trans ((hrx2 .x27 (by decide)).trans ((hrx1 .x27 (by decide)).trans ((hcs_b1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨x6, rx6, hpcx6, hmx6, hx28_x6, hrx6⟩ := step_alu_ex (regions := regions) (s := x5) (idx := 1175) (rd := .x28) (val := BitVec.ofNat 64 (bBase + (i - 1) * (8 * k))) (by omega) hpcx5 dec_1175 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx5 .x19 (by decide)).trans ((hrx4 .x19 (by decide)).trans ((hrx3 .x19 (by decide)).trans ((hrx2 .x19 (by decide)).trans ((hrx1 .x19 (by decide)).trans ((hcs_b1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))))), hx28_x5, bv64_add]) (by decide)
    obtain ⟨x7, rx7, hpcx7, hmx7, hx29_x7, hrx7⟩ := step_alu_ex (regions := regions) (s := x6) (idx := 1176) (rd := .x29) (val := 0#64) (by omega) hpcx6 dec_1176 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hmx7_cmp : x7.mem = cmp.mem := hmx7.trans (hmx6.trans (hmx5.trans (hmx4.trans (hmx3.trans (hmx2.trans (hmx1.trans hmb1))))))
    obtain ⟨sw, rsw, hpcsw, hregsw, hmemsw, hBsw⟩ :=
      lll_sw_loop (B0 := B) hb hi1 hik hk20 k 0 x7 (by omega)
        (by have : readB x7 bBase k = readB cmp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmx7_cmp]
            rw [this, hB_cmp]; funext r c; simp only [Nat.not_lt_zero, ite_false]; rfl) hpcx7
        ((hrx7 .x7 (by decide)).trans ((hrx6 .x7 (by decide)).trans ((hrx5 .x7 (by decide)).trans hx7_x4)))
        ((hrx7 .x8 (by decide)).trans ((hrx6 .x8 (by decide)).trans ((hrx5 .x8 (by decide)).trans ((hrx4 .x8 (by decide)).trans ((hrx3 .x8 (by decide)).trans ((hrx2 .x8 (by decide)).trans ((hrx1 .x8 (by decide)).trans ((hcs_b1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))))))))
        ((hrx7 .x28 (by decide)).trans hx28_x6) hx29_x7
    have hcs_sw : ∀ r, IsCalleeSaved r → r ≠ .x1 → sw.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregsw r hr h1).trans ((hrx7 r hn.2.2.2.2).trans ((hrx6 r hn.2.2.2.1).trans ((hrx5 r hn.2.2.2.1).trans ((hrx4 r hn.2.2.1).trans ((hrx3 r hn.2.2.1).trans ((hrx2 r hn.2.1).trans ((hrx1 r hn.1).trans (hcs_b1 r hr h1))))))))
    have h21_sw := (hcs_sw .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h64_sw : rdW sw (sb + 64) = BitVec.ofNat 64 i := by
      rw [hmemsw.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          show rdW x7 (sb + 64) = rdW cmp (sb + 64) by simp [rdW, MachineState.getMem, hmx7_cmp], h64_cmp]
    -- 1187..1193: i' = max 1 (i - 1), j 1005
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sw) (idx := 1187) (addr := sb + 64) (by omega) hpcsw dec_1187 (by rw [h21_sw, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1188) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcn1 dec_1188 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h64_sw, bv64_add_4095_eq hi1 (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hmn3, hx6_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 1189) (rd := .x6) (val := 1#64) (by omega) hpcn2 dec_1189 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    have hset : ∃ n4 : State, GuardedRunsLe regions n3 n4 2 2 ∧ n4.pc = BitVec.ofNat 64 (4096 + 4 * 1192) ∧
        n4.mem = sw.mem ∧ n4.getReg .x5 = BitVec.ofNat 64 (max 1 (i - 1)) ∧
        (∀ r, r ≠ .x5 → n4.getReg r = n3.getReg r) := by
      have hmn3_sw : n3.mem = sw.mem := hmn3.trans (hmn2.trans hmn1)
      by_cases hge1 : 1 ≤ i - 1
      · obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := n3) (idx := 1190) (target := 1192) (by omega) hpcn3 dec_1190 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hrn3 .x5 (by decide)).trans hx5_n2, hx6_n3, bv64_bge_true_nat hge1 (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpcn3]
              rw [show (8 : BitVec 13) = BitVec.ofNat 13 8 from rfl]
              exact congrArg n3.setPC (pc_branch_fwd (idx := 1190) (target := 1192) (off := 8) (by decide) (by decide)))
        exact ⟨f1, (GuardedRunsLe.of_exact rf1).mono (by omega) (by omega), hpcf1, hmf1.trans hmn3_sw,
          by rw [hrf1 .x5, (hrn3 .x5 (by decide)).trans hx5_n2, max_eq_right hge1], fun r _ => hrf1 r⟩
      · have hlt1 : i - 1 < 1 := by omega
        obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := n3) (idx := 1190) (target := 1191) (by omega) hpcn3 dec_1190 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hrn3 .x5 (by decide)).trans hx5_n2, hx6_n3, bv64_bge_false_nat hlt1 (by omega)]; simp only [not_true_eq_false, ite_false, hpcn3]; exact congrArg n3.setPC (pc_add4 1190))
        obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1191) (rd := .x5) (val := 1#64) (by omega) hpcf1 dec_1191 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
        exact ⟨f2, (GuardedRunsLe.of_exact (rf1.thenDo rf2)).mono (by omega) (by simp only [instructionCycles]; omega), hpcf2, hmf2.trans (hmf1.trans hmn3_sw),
          by rw [hx5_f2, max_eq_left (by omega)], fun r hr => (hrf2 r hr).trans (hrf1 r)⟩
    obtain ⟨n4, rn4, hpcn4, hmn4_sw, hx5_n4, hrn4⟩ := hset
    obtain ⟨n5, rn5, hpcn5, hwrn5, hfrn5, hrn5⟩ := step_sd_ex (regions := regions) (s := n4) (idx := 1192) (addr := sb + 64) (by omega) hpcn4 dec_1192 (by rw [(hrn4 .x21 (by decide)).trans ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_sw))), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
    obtain ⟨n6, rn6, hpcn6, hmn6, hrn6⟩ := step_j_ex (regions := regions) (s := n5) (idx := 1193) (target := 1005) (by omega) hpcn5 dec_1193 (pc_jal_bwd (off := 2096400) (by decide) (by decide) (by omega) (by decide))
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
    have hne_ij : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hdet' : (Matrix.of B').det = -(Matrix.of B).det := det_rowSwap B hne_ij
    have hB'_n6 : readB n6 bBase k = B' := by
      funext r c
      have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      let a := bAddr bBase k r.val c.val
      change (rdW n6 a).toInt = _
      rw [show rdW n6 a = rdW n5 a by simp [rdW, MachineState.getMem, hmn6],
          hfrn5 a (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)),
          show rdW n4 a = rdW sw a by simp [rdW, MachineState.getMem, hmn4_sw]]
      exact congrFun (congrFun hBsw r) c
    have hgs' : ∀ t (ht : t < k), gsSqQ B' t ht ≤ (2 : ℚ) ^ 44 := fun t ht =>
      (gsSqQ_rowSwap_adj_le B hdet hi1 hik (delta_num := dn) (delta_den := 100) (by decide) hdn_hi hfail ht).trans
        (max_le (hgs (i - 1) (by omega)) (hgs t ht))
    have hrows' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ 5 * (2 : ℚ) ^ 44 := fun r hr => by
      let idx : Fin k := Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨r, hr⟩
      have h := hrows idx.val idx.isLt
      simpa [rowSqQ, gsDot, B', rowSwap, idx] using h
    have hsw_lt : ∀ u : Fin k, u.val < i - 1 → Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ u = u := fun u hu =>
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hred' : ∀ a b, 1 ≤ a → a < max 1 (i - 1) → b < a →
        2 * |minorB (gramMat B') b a b| ≤ bD (gramMat B') (b + 1) := fun a b ha1 ha hba => by
      have ha_lt : a < i - 1 := by omega
      have hminor_eq : minorB (gramMat B') b a b = minorB (gramMat B) b a b := by
        simp only [minorB, (show b ≤ k by omega), (show a < k by omega), (show b < k by omega), and_self, dite_true]
        congr 1; ext x y
        simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
        rw [hsw_lt _ (by split_ifs <;> dsimp <;> omega), hsw_lt _ (by split_ifs <;> dsimp <;> omega)]
      rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
      exact hred a b ha1 (by omega) hba
    have hlov' : ∀ a, 1 ≤ a → a < max 1 (i - 1) →
        (dn : Int) * bD (gramMat B') a ^ 2 - (100 : Int) * minorB (gramMat B') (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B') (a + 1) * bD (gramMat B') (a - 1)) := fun a ha1 ha => by
      have ha_lt : a < i - 1 := by omega
      have hminor_eq : minorB (gramMat B') (a - 1) a (a - 1) = minorB (gramMat B) (a - 1) a (a - 1) := by
        simp only [minorB, (show a - 1 ≤ k by omega), (show a < k by omega), (show a - 1 < k by omega), and_self, dite_true]
        congr 1; ext x y
        simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
        rw [hsw_lt _ (by split_ifs <;> dsimp <;> omega), hsw_lt _ (by split_ifs <;> dsimp <;> omega)]
      rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
      exact hlov a ha1 (by omega)
    have hmem_n6_cmp : MemExcept cmp n6 (LLLMod bBase mBase k L sb tb) :=
      (MemExcept.of_mem_eq hmx7_cmp _).trans ((MemExcept.of_memOnlyIn hmemsw fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
        ((MemExcept.of_mem_eq hmn4_sw _).trans
          (fun a ha hn => by
            rw [show rdW n6 a = rdW n5 a by simp [rdW, MachineState.getMem, hmn6], hfrn5 a ha (by
              simp only [LLLHdr] at hn; omega)])))
    have hcs_n6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n6.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn6 r).trans ((hrn5 r).trans ((hrn4 r hn.1).trans ((hrn3 r hn.2).trans ((hrn2 r hn.1).trans ((hrn1 r hn.1).trans (hcs_sw r hr h1))))))
    have r_tail := ((((GuardedRunsLe.of_exact (((((((rb1.thenDo rx1).thenDo rx2).thenDo rx3).thenDo rx4).thenDo rx5).thenDo rx6).thenDo rx7)).thenDo rsw).thenDo
      (GuardedRunsLe.of_exact ((rn1.thenDo rn2).thenDo rn3))).thenDo rn4).thenDo (GuardedRunsLe.of_exact (rn5.thenDo rn6))
    refine ⟨n6, true, max 1 (i - 1), (r_pre_all.thenDo r_tail).mono (by simp only [cLov]; omega) (by simp only [instructionCycles, cLov]; omega),
      hpcn6, hcs_n6, hmem_cmp_s.trans hmem_n6_cmp, le_max_left _ _, by omega,
      by rw [show rdW n6 (sb + 64) = rdW n5 (sb + 64) by simp [rdW, MachineState.getMem, hmn6], hwrn5, hx5_n4],
      by rw [show getS n6 (tb + 30 * (8 * L)) L = getS cmp (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_n6_cmp _ (by have := h_tone.lt_pow64; omega) (by simp only [LLLMod, LLLHdr, BareissHdr, InRange]; rcases hb_tb with h1|h1 <;> rcases hm_tb with h2|h2 <;> rcases htb_hdr with h3|h3 <;> omega), htone_cmp],
      by rw [hB'_n6]; exact sameRowLat_trans hlat (sameRowLat_rowSwap B _ _),
      by rw [hB'_n6, hdet', neg_sq]; exact hdsq,
      by rw [hB'_n6, hdet']; exact neg_ne_zero.mpr hdet,
      by rw [hB'_n6]; exact hgs', by rw [hB'_n6]; exact hred', by rw [hB'_n6]; exact hlov', by rw [hB'_n6]; exact hrows',
      by simp only [ite_true]; exact ⟨trivial, by rw [hB'_n6]; exact lll_swap_decreases_phi B hdet hi1 hik (delta_num := dn) (delta_den := 100) (by decide) hfail⟩⟩
  · -- No-swap branch: 1169 -> 1194..1197 (i' = i + 1)
    have hslt_f : (cmp.getReg .x10).slt 0#64 = false := by
      rw [hx10_cmp', ite_eq_right hfail]; split_ifs <;> decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1169) (target := 1194) (by omega) hpccmp dec_1169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccmp]
          rw [show (100 : BitVec 13) = BitVec.ofNat 13 100 from rfl]
          exact congrArg cmp.setPC (pc_branch_fwd (idx := 1169) (target := 1194) (off := 100) (by decide) (by decide)))
    have h21_b1 := (hrb1 .x21).trans h21_cmp
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1194) (addr := sb + 64) (by omega) hpcb1 dec_1194 (by rw [h21_b1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1195) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcn1 dec_1195 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, show rdW b1 (sb + 64) = rdW cmp (sb + 64) by simp [rdW, MachineState.getMem, hmb1], h64_cmp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 1196) (addr := sb + 64) (by omega) hpcn2 dec_1196 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_b1), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 1197) (target := 1005) (by omega) hpcn3 dec_1197 (pc_jal_bwd (off := 2096384) (by decide) (by decide) (by omega) (by decide))
    have hmem_n4_cmp : MemExcept cmp n4 (fun a => a = sb + 64) := fun a ha hn => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfrn3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmn2, hmn1, hmb1]
    have hB_n4 : readB n4 bBase k = B := by
      funext r c
      have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      let a := bAddr bBase k r.val c.val
      change (rdW n4 a).toInt = _
      rw [hmem_n4_cmp a (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
      exact congrFun (congrFun hB_cmp r) c
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h5).trans ((hrn1 r h5).trans ((hrb1 r).trans (hcs_cmp r hr h1)))))
    have hlov_i : (dn : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2 ≤
        (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by dsimp only [lhsV, rhsV] at hfail; omega
    refine ⟨n4, false, i + 1, (r_pre_all.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4))).mono (by simp only [cLov]; omega) (by simp only [instructionCycles, cLov]; omega),
      hpcn4, hcs_n4, hmem_cmp_s.trans (hmem_n4_cmp.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))),
      by omega, by omega,
      by rw [show rdW n4 (sb + 64) = rdW n3 (sb + 64) by simp [rdW, MachineState.getMem, hmn4], hwrn3, hx5_n2],
      by rw [show getS n4 (tb + 30 * (8 * L)) L = getS cmp (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_n4_cmp _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone_cmp],
      by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4],
      fun a b ha1 ha hba => by rw [hB_n4]; exact hred a b ha1 (by omega) hba,
      fun a ha1 ha => by
        rw [hB_n4]
        by_cases hai : a = i
        · subst a; exact hlov_i
        · exact hlov a ha1 (by omega),
      by rwa [hB_n4], by simp only [Bool.false_eq_true, ite_false]; exact ⟨trivial, hB_n4⟩⟩

/-- Generic main LLL loop `lll_lp` (1005..1197), with Lovasz numerator `dn`; structurally recursive on `fuel ≥ 2 * (maxSwaps - swaps) + (k - i)`. -/
private theorem lll_lp_loop {regions : MemoryRegions} {bBase mBase k L sb tb : Nat} {dn maxSwaps : Nat}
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
    (hL12 : L = 12) (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hdn_lo : 85 ≤ dn) (hdn_hi : dn < 100)
    (phiMin : ℚ)
    (hphiMin : ∀ Bcur, SameRowLat B0 Bcur → (Matrix.of Bcur).det ≠ 0 →
      phiMin ≤ (lllPhi (gramMat Bcur) : ℚ)) :
    ∀ (fuel i swaps : Nat) (s : State),
      1 ≤ i → i ≤ k →
      (100 : Int) ^ swaps * lllPhi (gramMat (readB s bBase k)) ≤ (dn : Int) ^ swaps * lllPhi (gramMat B0) →
      swaps ≤ maxSwaps →
      ((dn : ℚ) / 100) ^ (maxSwaps - swaps) * (lllPhi (gramMat (readB s bBase k)) : ℚ) < phiMin →
      2 * (maxSwaps - swaps) + (k - i) ≤ fuel →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1005) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x25 = BitVec.ofNat 64 dn →
      s.getReg .x26 = BitVec.ofNat 64 100 →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 64) = BitVec.ofNat 64 i →
      getS s (tb + 30 * (8 * L)) L = 1 →
      SameRowLat B0 (readB s bBase k) →
      (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 →
      (Matrix.of (readB s bBase k)).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 44) →
      (∀ a b, 1 ≤ a → a < i → b < a →
        2 * |minorB (gramMat (readB s bBase k)) b a b| ≤ bD (gramMat (readB s bBase k)) (b + 1)) →
      (∀ a, 1 ≤ a → a < i →
        (dn : Int) * bD (gramMat (readB s bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB s bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB s bBase k)) (a + 1) * bD (gramMat (readB s bBase k)) (a - 1))) →
      (∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44) →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + fuel * cLllIter k L) (2 + fuel * cLllIter k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1198) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (LLLMod bBase mBase k L sb tb) ∧
        SameRowLat B0 (readB sf bBase k) ∧
        (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 44) ∧
        (∀ a b, 1 ≤ a → a < k → b < a →
          2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
        (∀ a, 1 ≤ a → a < k →
          (dn : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
            (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
            (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
        (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 45 * (8 * L) ≤ 2 ^ 64 := by have := h_t2num.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h72w := hhdr.word (show 9 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro i swaps s hi1 hik _ hsw hrem hfuel hpc hx8 _ _ _ hx21 _ _ _ _ _ h64 _ hlat hdsq hdet hgs hred hlov hrows
    have hi_eq : i = k := by omega
    subst i
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1005) (addr := sb + 64) (by omega) hpc dec_1005 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1006) (target := 1198) (by omega) hpc1 dec_1006 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_nat le_rfl (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (768 : BitVec 13) = BitVec.ofNat 13 768 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1006) (target := 1198) (off := 768) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    have hBeq : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq]
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _, by rw [hBeq]; exact hlat, by rw [hBeq]; exact hdsq, by rw [hBeq]; exact hdet, by rw [hBeq]; exact hgs, by rw [hBeq]; exact hred, by rw [hBeq]; exact hlov, by rw [hBeq]; exact hrows⟩
  | succ fuel ih =>
    intro i swaps s hi1 hik hdec hsw hrem hfuel hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx25 hx26 hx27 h64 htone hlat hdsq hdet hgs hred hlov hrows
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1005) (addr := sb + 64) (by omega) hpc dec_1005 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    by_cases hdone : i = k
    · subst i
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1006) (target := 1198) (by omega) hpc1 dec_1006 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_nat le_rfl (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
            rw [show (768 : BitVec 13) = BitVec.ofNat 13 768 from rfl]
            exact congrArg s1.setPC (pc_branch_fwd (idx := 1006) (target := 1198) (off := 768) (by decide) (by decide)))
      have hmeq : s2.mem = s.mem := hm2.trans hm1
      have hBeq : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq]
      refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
        fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
        MemExcept.of_mem_eq hmeq _, by rw [hBeq]; exact hlat, by rw [hBeq]; exact hdsq, by rw [hBeq]; exact hdet, by rw [hBeq]; exact hgs, by rw [hBeq]; exact hred, by rw [hBeq]; exact hlov, by rw [hBeq]; exact hrows⟩
    · have hi_lt : i < k := by omega
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1006) (target := 1007) (by omega) hpc1 dec_1006 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_nat hi_lt (by omega)]; simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1006))
      have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
        (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
      have hmeq2 : s2.mem = s.mem := hm2.trans hm1
      have hB2 : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq2]
      -- 1007: bareiss_gs
      obtain ⟨bc, rbc, hpcbc, hmbc, hx1_bc, hrbc⟩ := step_jal_ex (regions := regions) (s := s2) (idx := 1007) (target := lbl_bareiss_gs) (by omega) hpc2 dec_1007 (pc_jal_bwd (off := 2096216) (by decide) (by decide) (by omega) (by simp [lbl_bareiss_gs])) (by decide)
      have hB_bc : readB bc bBase k = readB s bBase k := by
        have : readB bc bBase k = readB s2 bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmbc]
        exact this.trans hB2
      have hrows77 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 81 :=
        fun r hr => (hrows r hr).trans (by norm_num)
      have hbnds := lll_bareiss_bounds (readB s bBase k) hdet hk16 hgs hrows77
      obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, hM_bar⟩ :=
        run_bareiss_gs hb.toRead hm h_ta h_tb h_tq (h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
          h_sa h_sb h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL2 hL49 hk20 (by omega)
          (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hb_hdr hb_m
          (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hm_hdr
          (htb_hdr.elim (fun h => Or.inl (by simp only [hL12] at h ⊢; omega)) Or.inr)
          (by rw [hB_bc]; exact hdet)
          (by rw [show getS bc _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbc, hmeq2]]; exact htone)
          (by rw [hB_bc, hL12]; exact hbnds.1) (by rw [hB_bc, hL12]; exact hbnds.2)
          hpcbc hx1_bc
          ((hrbc .x8 (by decide)).trans ((hcs2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))
          ((hrbc .x9 (by decide)).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))
          ((hrbc .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))
          ((hrbc .x19 (by decide)).trans ((hcs2 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))
          ((hrbc .x21 (by decide)).trans ((hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
          ((hrbc .x22 (by decide)).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))
          ((hrbc .x24 (by decide)).trans ((hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24))
          ((hrbc .x27 (by decide)).trans ((hcs2 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27))
      have hcs_bar : ∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = s.getReg r := fun r hr h1 =>
        (hreg_bar r hr).trans ((hrbc r h1).trans (hcs2 r hr h1))
      have hnot_bar_64 : ¬BareissMod mBase k L sb tb (sb + 64) := by
        simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
      have hnot_bar_30 : ∀ l, l < L → ¬BareissMod mBase k L sb tb (tb + 30 * (8 * L) + 8 * l) := by
        intro l hl; simp only [BareissMod, BareissHdr, InRange]; rcases hm_tb with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
      have hnot_bar_b : ∀ r c, r < k → c < k → ¬BareissMod mBase k L sb tb (bAddr bBase k r c) := by
        intro r c hr hc
        have hrc := bAddr_le_end (bBase := bBase) hr hc
        have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
        intro h; simp only [BareissMod, BareissHdr, InRange] at h
        rcases hb_m with h1|h1 <;> rcases hb_tb with h2|h2 <;> rcases hb_hdr with h3|h3 <;> omega
      have h64_bar : rdW bar (sb + 64) = BitVec.ofNat 64 i := by
        rw [hmem_bar _ (by omega) hnot_bar_64]; simpa [rdW, MachineState.getMem, hmbc, hmeq2] using h64
      have hB_bar : readB bar bBase k = readB s bBase k := by
        funext r c
        have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
        change (rdW bar _).toInt = (rdW s _).toInt
        rw [hmem_bar _ (by omega) (hnot_bar_b r.val c.val r.isLt c.isLt)]
        simp [rdW, MachineState.getMem, hmbc, hmeq2]
      have htone_bar : getS bar (tb + 30 * (8 * L)) L = 1 := by
        rw [show getS bar _ L = getS s _ L from getS_congr fun l hl => by
          rw [hmem_bar _ (by omega) (hnot_bar_30 l hl)]; simp [rdW, MachineState.getMem, hmbc, hmeq2]]
        exact htone
      -- 1008..1010: j := i - 1
      have h21_bar := (hcs_bar .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
      obtain ⟨j1, rj1, hpcj1, hmj1, hx5_j1, hrj1⟩ := step_ld_ex (regions := regions) (s := bar) (idx := 1008) (addr := sb + 64) (by omega) hpc_bar dec_1008 (by rw [h21_bar, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
      obtain ⟨j2, rj2, hpcj2, hmj2, hx5_j2, hrj2⟩ := step_alu_ex (regions := regions) (s := j1) (idx := 1009) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcj1 dec_1009 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_j1, h64_bar, bv64_add_4095_eq hi1 (by omega)]) (by decide)
      obtain ⟨j3, rj3, hpcj3, hwrj3, hfrj3, hrj3⟩ := step_sd_ex (regions := regions) (s := j2) (idx := 1010) (addr := sb + 72) (by omega) hpcj2 dec_1010 (by rw [(hrj2 .x21 (by decide)).trans ((hrj1 .x21 (by decide)).trans h21_bar), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72w.1 h72w.2.1 h72w.2.2
      have hcs_j3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → j3.getReg r = s.getReg r := fun r hr h1 => by
        have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrj3 r).trans ((hrj2 r h5).trans ((hrj1 r h5).trans (hcs_bar r hr h1)))
      have hmem_j3_bar : MemExcept bar j3 (fun a => a = sb + 72) := fun a ha hn => by
        rw [hfrj3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmj2, hmj1]
      have hB_j3 : readB j3 bBase k = readB s bBase k := by
        funext r c
        have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
        have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
        change (rdW j3 _).toInt = _
        rw [hmem_j3_bar _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
        exact congrFun (congrFun hB_bar r) c
      obtain ⟨sr, rsr, hpcsr, hcssr, hmemsr, h64sr, htonesr, hlatsr, hdsqsr, hdetsr, hgssr, hphisr, hredsr, hlovsr, hrowssr, hMsr⟩ :=
        lll_sr_loop (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num
          hhdr hL12 hi1 hi_lt hk16 (dn := dn) hdn_lo hdn_hi hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr i j3 le_rfl hpcj3
          ((hcs_j3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_j3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_j3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_j3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
          ((hcs_j3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_j3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
          ((hcs_j3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
          ((hcs_j3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
          ((hmem_j3_bar _ (by omega) (by omega)).trans h64_bar)
          (by rw [hwrj3, hx5_j2, ite_eq_right (by omega)])
          (by rw [show getS j3 _ L = getS bar _ L from getS_congr fun l hl => hmem_j3_bar _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone_bar])
          (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3])
          (fun r hr _ => by rw [hB_j3]; exact hrows r hr)
          (fun l hl => by
            rw [hB_j3, show i - i = 0 by omega, pow_zero, mul_one]
            have hri := hrows i hi_lt
            rw [rowSqQ_eq_bStar_sum (readB s bBase k) hdet hi_lt] at hri
            have hle := Finset.single_le_sum (f := fun x : Fin i => gsMuQ (readB s bBase k) i x.val hi_lt (by omega) ^ 2 * gsSqQ (readB s bBase k) x.val (by omega))
              (fun x _ => mul_nonneg (sq_nonneg _) (bStar_props (readB s bBase k) hdet x.val (by omega)).2.1.le)
              (Finset.mem_univ (⟨l, hl⟩ : Fin i))
            have hsi := (bStar_props (readB s bBase k) hdet i hi_lt).2.1
            have hpow_ge1 : (1 : ℚ) ≤ ((5 : ℚ) / 3) ^ (i - 1 - l) := one_le_pow₀ (by norm_num)
            have h5_le : 5 * (2 : ℚ) ^ 44 ≤ 5 * ((5 : ℚ) / 3) ^ (i - 1 - l) * (2 : ℚ) ^ 44 := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge1 (by norm_num : (0 : ℚ) ≤ 5)) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 44)
              linarith
            linarith)
          (fun l h1 h2 => by omega)
          (fun r c hr hc => by
            have hge := triAddr_ge mBase L r c
            have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
            have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
              have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
            rw [show getS j3 (triAddr mBase L r c) L = getS bar (triAddr mBase L r c) L from getS_congr fun l hl => hmem_j3_bar _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)),
                hM_bar r c hr hc, hB_bc, hB_j3])
      have hcs_sr : ∀ r, IsCalleeSaved r → r ≠ .x1 → sr.getReg r = s.getReg r := fun r hr h1 =>
        (hcssr r hr h1).trans (hcs_j3 r hr h1)
      obtain ⟨nxt, swapped, i', rnxt, hpcn, hcsn, hmemn, hi'1, hi'k, h64n, htonen, hlatn, hdsqn, hdetn, hgsn, hredn, hlovn, hrowsn, hbr⟩ :=
        lll_lov_step (B0 := B0) hb hm h_ta h_tb h_sa h_sb h_tone h_tdm h_llld h_lllr hhdr hL12 hi1 hi_lt hk16 hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr
          hpcsr ((hcs_sr .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_sr .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_sr .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_sr .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
          ((hcs_sr .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_sr .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
          ((hcs_sr .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
          (dn := dn) hdn_lo (by omega)
          ((hcs_sr .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
          ((hcs_sr .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
          ((hcs_sr .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
          h64sr htonesr hlatsr hdsqsr hdetsr hgssr hredsr hlovsr hrowssr hMsr
      have hphi_sr : lllPhi (gramMat (readB sr bBase k)) = lllPhi (gramMat (readB s bBase k)) :=
        hphisr.trans (by rw [hB_j3])
      have hmem_bar_s : MemExcept s bar (LLLMod bBase mBase k L sb tb) :=
        (MemExcept.of_mem_eq (hmbc.trans hmeq2) _).trans (hmem_bar.mono fun _ ha => bareissMod_to_lllMod ha)
      have hmem_nxt_s : MemExcept s nxt (LLLMod bBase mBase k L sb tb) :=
        hmem_bar_s.trans ((hmem_j3_bar.mono fun a ha => by simp only [LLLMod, LLLHdr, BareissHdr, InRange]; omega).trans (hmemsr.trans hmemn))
      have hcs_nxt : ∀ r, IsCalleeSaved r → r ≠ .x1 → nxt.getReg r = s.getReg r := fun r hr h1 =>
        (hcsn r hr h1).trans (hcs_sr r hr h1)
      have hrec : ∃ (swaps' : Nat),
          (100 : Int) ^ swaps' * lllPhi (gramMat (readB nxt bBase k)) ≤ (dn : Int) ^ swaps' * lllPhi (gramMat B0) ∧
          swaps' ≤ maxSwaps ∧
          ((dn : ℚ) / 100) ^ (maxSwaps - swaps') * (lllPhi (gramMat (readB nxt bBase k)) : ℚ) < phiMin ∧
          2 * (maxSwaps - swaps') + (k - i') ≤ fuel := by
        cases swapped with
        | false =>
          rcases hbr with ⟨hi'_eq, hBeq⟩
          refine ⟨swaps, by rwa [hBeq, hphi_sr], hsw, ?_, by omega⟩
          simpa [hBeq, hphi_sr] using hrem
        | true =>
          rcases hbr with ⟨hi'_eq, hlt_phi⟩
          have hdec' : (100 : Int) ^ (swaps + 1) * lllPhi (gramMat (readB nxt bBase k)) ≤
              (dn : Int) ^ (swaps + 1) * lllPhi (gramMat B0) := by
            rw [pow_succ, pow_succ]
            have h1 := mul_le_mul_of_nonneg_left hlt_phi.le (pow_nonneg (by decide : (0 : Int) ≤ 100) swaps)
            have h2 := mul_le_mul_of_nonneg_right hdec (by omega : (0 : Int) ≤ dn)
            rw [hphi_sr] at h1
            calc
              (100 : Int) ^ (swaps + 1) * lllPhi (gramMat (readB nxt bBase k)) =
                  (100 : Int) ^ swaps * (100 * lllPhi (gramMat (readB nxt bBase k))) := by
                rw [pow_succ]
                ring
              _ ≤ (100 : Int) ^ swaps * (dn * lllPhi (gramMat (readB s bBase k))) := h1
              _ = (100 : Int) ^ swaps * lllPhi (gramMat (readB s bBase k)) * dn := by
                ring
              _ ≤ (dn : Int) ^ swaps * lllPhi (gramMat B0) * dn := h2
              _ = (dn : Int) ^ (swaps + 1) * lllPhi (gramMat B0) := by rw [pow_succ]; ring
          have hlt_max : swaps < maxSwaps := by
            by_contra hnot
            have heq : swaps = maxSwaps := by omega
            have hmin := hphiMin (readB s bBase k) hlat hdet
            have hrem' : (lllPhi (gramMat (readB s bBase k)) : ℚ) < phiMin := by
              simpa [heq] using hrem
            linarith
          have hsw' : swaps + 1 ≤ maxSwaps := by omega
          have hrem_rat : (100 : ℚ) * (lllPhi (gramMat (readB nxt bBase k)) : ℚ) <
              (dn : ℚ) * (lllPhi (gramMat (readB s bBase k)) : ℚ) := by
            rw [hphi_sr] at hlt_phi
            exact_mod_cast hlt_phi
          have hrem_rat' : (lllPhi (gramMat (readB nxt bBase k)) : ℚ) <
              ((dn : ℚ) / 100) * (lllPhi (gramMat (readB s bBase k)) : ℚ) := by
            have : (lllPhi (gramMat (readB nxt bBase k)) : ℚ) * 100 <
                (dn : ℚ) * (lllPhi (gramMat (readB s bBase k)) : ℚ) := by linarith
            rw [div_mul_eq_mul_div]
            exact (lt_div_iff₀ (by norm_num : (0 : ℚ) < 100)).2 this
          have hq_pos : (0 : ℚ) < (dn : ℚ) / 100 := by
            have : (0 : ℚ) < dn := by exact_mod_cast (show 0 < dn by omega)
            positivity
          have hpow : maxSwaps - (swaps + 1) + 1 = maxSwaps - swaps := by omega
          have hrem' : ((dn : ℚ) / 100) ^ (maxSwaps - (swaps + 1)) *
              (lllPhi (gramMat (readB nxt bBase k)) : ℚ) < phiMin := by
            have hmul := mul_lt_mul_of_pos_left hrem_rat'
              (pow_pos hq_pos (maxSwaps - (swaps + 1)))
            have heqpow : ((dn : ℚ) / 100) ^ (maxSwaps - (swaps + 1)) * ((dn : ℚ) / 100) =
                ((dn : ℚ) / 100) ^ (maxSwaps - swaps) := by
              rw [← pow_succ, hpow]
            have hstep : ((dn : ℚ) / 100) ^ (maxSwaps - (swaps + 1)) *
                (lllPhi (gramMat (readB nxt bBase k)) : ℚ) <
                ((dn : ℚ) / 100) ^ (maxSwaps - swaps) *
                  (lllPhi (gramMat (readB s bBase k)) : ℚ) := by
              calc
                _ < ((dn : ℚ) / 100) ^ (maxSwaps - (swaps + 1)) *
                    (((dn : ℚ) / 100) * (lllPhi (gramMat (readB s bBase k)) : ℚ)) := hmul
                _ = _ := by rw [← mul_assoc, heqpow]
            exact hstep.trans hrem
          refine ⟨swaps + 1, hdec', hsw', hrem', by omega⟩
      obtain ⟨swaps', hdec', hsw', hrem', hfuel'⟩ := hrec
      obtain ⟨sf, rf, hpcf, hcssf, hmemf, hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩ :=
        ih i' swaps' nxt hi'1 hi'k hdec' hsw' hrem' hfuel' hpcn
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
          h64n htonen hlatn hdsqn hdetn hgsn hredn hlovn hrowsn
      have r_step := (((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo rbc)).thenDo rbar).thenDo (GuardedRunsLe.of_exact ((rj1.thenDo rj2).thenDo rj3))).thenDo rsr).thenDo rnxt)
      refine ⟨sf, (r_step.thenDo rf).mono (by
          have hmul : i * cSrStep k L ≤ (k - 1) * cSrStep k L := Nat.mul_le_mul_right _ (by omega)
          have hsucc : (fuel + 1) * cLllIter k L = fuel * cLllIter k L + cLllIter k L := Nat.succ_mul fuel _
          have hbar : cBareiss k L = 20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
              bmISum k 0 k * (32 + 8 * L) +
              bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) := rfl
          rw [hsucc, show cLllIter k L = 20 + cBareiss k L + (k - 1) * cSrStep k L + cLov k L from rfl, hbar]; omega) (by
          have hmul : i * cSrStep k L ≤ (k - 1) * cSrStep k L := Nat.mul_le_mul_right _ (by omega)
          have hsucc : (fuel + 1) * cLllIter k L = fuel * cLllIter k L + cLllIter k L := Nat.succ_mul fuel _
          have hbar : cBareiss k L = 20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
              bmISum k 0 k * (32 + 8 * L) +
              bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) := rfl
          simp only [instructionCycles]; rw [hsucc, show cLllIter k L = 20 + cBareiss k L + (k - 1) * cSrStep k L + cLov k L from rfl, hbar]; omega),
        hpcf, fun r hr h1 => (hcssf r hr h1).trans (hcs_nxt r hr h1), hmem_nxt_s.trans hmemf,
        hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩

/-- Generic verified `lll_run` (1002..1199): reduces the input under `dn/100` Lovasz with separate
Gram-Schmidt and row-norm preconditions, and caller-provided relative potential budget/lower bound. -/
theorem run_lll_run_generic {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb ret dn maxSwaps : Nat}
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
    (hL12 : L = 12) (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 44)
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44)
    (hdn_lo : 85 ≤ dn) (hdn_hi : dn < 100)
    (phiMin : ℚ)
    (hphiMin : ∀ Bcur, SameRowLat (readB s bBase k) Bcur → (Matrix.of Bcur).det ≠ 0 →
      phiMin ≤ (lllPhi (gramMat Bcur) : ℚ))
    (hbudget : ((dn : ℚ) / 100) ^ maxSwaps * (lllPhi (gramMat (readB s bBase k)) : ℚ) < phiMin)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_lll_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 dn)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k)) :
    ∃ sf : State, GuardedRunsLe regions s sf (7 + (2 * maxSwaps + 15) * cLllIter k L) (7 + (2 * maxSwaps + 15) * cLllIter k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => a = sb ∨ LLLMod bBase mBase k L sb tb a) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of (readB s bBase k)).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 44) ∧
      (∀ a b, 1 ≤ a → a < k → b < a →
        2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
      (∀ a, 1 ≤ a → a < k →
        (dn : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h0w := hhdr.word (show 0 < 32 by decide)
  have h0r := hhdr.toRead.word (show 0 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have hphi0 := lllPhi_le_2p5280 (readB s bBase k) hdet0 hk16 hgs0
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1002) (addr := sb) (by omega) hpc dec_1002 (by rw [hx21, sext12_zero, BitVec.add_zero]) h0w.1 h0w.2.1 h0w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1003) (rd := .x5) (val := 1#64) (by omega) hpc1 dec_1003 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 1004) (addr := sb + 64) (by omega) hpc2 dec_1004 (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hr3 r).trans ((hr2 r h5).trans (hr1 r))
  have hmem_s3 : MemExcept s s3 (fun a => a = sb ∨ a = sb + 64) := fun a ha hn => by
    rw [hfr3 a ha (by omega)]; simp [rdW, MachineState.getMem, hm2]; exact hfr1 a ha (by omega)
  have hB3 : readB s3 bBase k = readB s bBase k := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW s3 _).toInt = (rdW s _).toInt
    exact congrArg BitVec.toInt (hmem_s3 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)))
  obtain ⟨lp, rlp, hpclp, hcslp, hmemlp, hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩ :=
    lll_lp_loop (B0 := readB s bBase k) (dn := dn) (maxSwaps := maxSwaps) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
      h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr hL12 hk1 hk16
      hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hdn_lo hdn_hi phiMin hphiMin (2 * maxSwaps + 15) 1 0 s3 le_rfl hk1
      (by rw [hB3]; simp) (by omega) (by rw [hB3]; exact hbudget) (by omega) hpc3
      ((hcs3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
      ((hcs3 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      ((hcs3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      (hwr3.trans hx5_2)
      (by rw [show getS s3 _ L = getS s _ L from getS_congr fun l hl => hmem_s3 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
      (by rw [hB3]; exact sameRowLat_refl _) (by rw [hB3]) (by rw [hB3]; exact hdet0)
      (by rw [hB3]; exact hgs0) (fun a b h1 h2 => by omega) (fun a h1 h2 => by omega)
      (by rw [hB3]; exact hrows0)
  have h0_lp : rdW lp sb = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmemlp sb (by omega) (by
      intro h
      simp only [LLLMod, LLLHdr, BareissHdr, InRange, hL12] at h hb_hdr hm_hdr htb_hdr
      rcases h with h | h | h | h | h | h | h
      · rcases hb_hdr with h1 | h1 <;> omega
      · rcases hm_hdr with h2 | h2 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega)]
    rw [hfr3 sb (by omega) (by omega), show rdW s2 sb = rdW s1 sb by simp [rdW, MachineState.getMem, hm2], hwr1, hra]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := lp) (idx := 1198) (addr := sb) (by omega) hpclp dec_1198 (by rw [(hcslp .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), sext12_zero, BitVec.add_zero]) h0r.1 h0r.2.1 h0r.2.2 (by decide)
  have hra_e1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans h0_lp
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 1199) (target := ret) (by omega) hpce1 dec_1199 hra_e1 hret
  have hBe2 : readB e2 bBase k = readB lp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hme2, hme1]
  refine ⟨e2, (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rlp).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono (by omega) (by simp only [instructionCycles]; omega),
    hpce2, fun r hr => if h1 : r = .x1 then h1 ▸ (hre2 .x1).trans (hra_e1.trans hra.symm)
      else (hre2 r).trans ((hre1 r h1).trans ((hcslp r hr h1).trans (hcs3 r hr h1))),
    (hmem_s3.mono fun a ha => by rcases ha with h|h; exact Or.inl h; exact Or.inr (by simp only [LLLMod, LLLHdr, h, true_or, or_true])).trans ((hmemlp.mono fun _ ha => Or.inr ha).trans (MemExcept.of_mem_eq (hme2.trans hme1) _)),
    by rw [hBe2]; exact hlatf, by rw [hBe2]; exact hdsqf, by rw [hBe2]; exact hdetf,
    by rw [hBe2]; exact hgsf, by rw [hBe2]; exact hredf, by rw [hBe2]; exact hlovf, by rw [hBe2]; exact hrowsf⟩


/-- Full verified `lll_run` (1002..1199): reduces input basis `B0` (`rowSqQ ≤ 2^44`) to a
`99/100`-LLL-reduced basis in the same lattice. -/
theorem run_lll_run {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb ret : Nat}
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
    (hL12 : L = 12) (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 44)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_lll_run))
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
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k)) :
    ∃ sf : State, GuardedRunsLe regions s sf (7 + (2 * 364320 + 15) * cLllIter k L) (7 + (2 * 364320 + 15) * cLllIter k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => a = sb ∨ LLLMod bBase mBase k L sb tb a) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of (readB s bBase k)).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 44) ∧
      (∀ a b, 1 ≤ a → a < k → b < a →
        2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
      (∀ a, 1 ≤ a → a < k →
        (99 : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h0w := hhdr.word (show 0 < 32 by decide)
  have h0r := hhdr.toRead.word (show 0 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 44 := fun t ht => by
    have h1 := rowSqQ_eq_bStar_sum (readB s bBase k) hdet0 ht
    have hnn : 0 ≤ ∑ l : Fin t, gsMuQ (readB s bBase k) t l.val ht (by omega) ^ 2 *
        gsSqQ (readB s bBase k) l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props _ hdet0 l.val (by omega)).2.1.le
    linarith [hrows0 t ht]
  have hphi0 := lllPhi_le_2p5280 (readB s bBase k) hdet0 hk16 hgs0
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1002) (addr := sb) (by omega) hpc dec_1002 (by rw [hx21, sext12_zero, BitVec.add_zero]) h0w.1 h0w.2.1 h0w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1003) (rd := .x5) (val := 1#64) (by omega) hpc1 dec_1003 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 1004) (addr := sb + 64) (by omega) hpc2 dec_1004 (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hr3 r).trans ((hr2 r h5).trans (hr1 r))
  have hmem_s3 : MemExcept s s3 (fun a => a = sb ∨ a = sb + 64) := fun a ha hn => by
    rw [hfr3 a ha (by omega)]; simp [rdW, MachineState.getMem, hm2]; exact hfr1 a ha (by omega)
  have hB3 : readB s3 bBase k = readB s bBase k := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW s3 _).toInt = (rdW s _).toInt
    exact congrArg BitVec.toInt (hmem_s3 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)))
  have hcapQ : (2 : ℚ) ^ 5280 * (99 : ℚ) ^ 364320 < (100 : ℚ) ^ 364320 := by
    exact_mod_cast pow99_cap_364320
  have hbudget : ((99 : ℚ) / 100) ^ 364320 * (lllPhi (gramMat (readB s bBase k)) : ℚ) < 1 := by
    have hfac : 0 ≤ ((99 : ℚ) / 100) ^ 364320 := by positivity
    calc
      ((99 : ℚ) / 100) ^ 364320 * (lllPhi (gramMat (readB s bBase k)) : ℚ)
          ≤ ((99 : ℚ) / 100) ^ 364320 * (2 : ℚ) ^ 5280 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hphi0) hfac
      _ = ((99 : ℚ) ^ 364320 * (2 : ℚ) ^ 5280) / (100 : ℚ) ^ 364320 := by
            rw [div_pow]
            ring
      _ < 1 := (div_lt_one (by positivity)).2 (by rw [mul_comm]; exact hcapQ)
  obtain ⟨lp, rlp, hpclp, hcslp, hmemlp, hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩ :=
    lll_lp_loop (B0 := readB s bBase k) (dn := 99) (maxSwaps := 364320) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
      h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr hL12 hk1 hk16
      hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr (by norm_num : 85 ≤ 99) (by norm_num : 99 < 100)
      (phiMin := 1) (by intro Bcur _ hdet; exact_mod_cast (show (1 : Int) ≤ lllPhi (gramMat Bcur) from by have := lllPhi_pos Bcur hdet; omega))
      (2 * 364320 + 15) 1 0 s3 le_rfl hk1
      (by rw [hB3]; simp) (by omega) (by rw [hB3]; exact hbudget) (by omega) hpc3
      ((hcs3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
      ((hcs3 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      ((hcs3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      (hwr3.trans hx5_2)
      (by rw [show getS s3 _ L = getS s _ L from getS_congr fun l hl => hmem_s3 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone])
      (by rw [hB3]; exact sameRowLat_refl _) (by rw [hB3]) (by rw [hB3]; exact hdet0)
      (by rw [hB3]; exact hgs0) (fun a b h1 h2 => by omega) (fun a h1 h2 => by omega)
      (by rw [hB3]; intro r hr; exact (hrows0 r hr).trans (by norm_num))
  have h0_lp : rdW lp sb = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmemlp sb (by omega) (by
      intro h
      simp only [LLLMod, LLLHdr, BareissHdr, InRange, hL12] at h hb_hdr hm_hdr htb_hdr
      rcases h with h | h | h | h | h | h | h
      · rcases hb_hdr with h1 | h1 <;> omega
      · rcases hm_hdr with h2 | h2 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega)]
    rw [hfr3 sb (by omega) (by omega), show rdW s2 sb = rdW s1 sb by simp [rdW, MachineState.getMem, hm2], hwr1, hra]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := lp) (idx := 1198) (addr := sb) (by omega) hpclp dec_1198 (by rw [(hcslp .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), sext12_zero, BitVec.add_zero]) h0r.1 h0r.2.1 h0r.2.2 (by decide)
  have hra_e1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans h0_lp
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 1199) (target := ret) (by omega) hpce1 dec_1199 hra_e1 hret
  have hBe2 : readB e2 bBase k = readB lp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hme2, hme1]
  refine ⟨e2, (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rlp).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono (by omega) (by simp only [instructionCycles]; omega),
    hpce2, fun r hr => if h1 : r = .x1 then h1 ▸ (hre2 .x1).trans (hra_e1.trans hra.symm)
      else (hre2 r).trans ((hre1 r h1).trans ((hcslp r hr h1).trans (hcs3 r hr h1))),
    (hmem_s3.mono fun a ha => by rcases ha with h|h; exact Or.inl h; exact Or.inr (by simp only [LLLMod, LLLHdr, h, true_or, or_true])).trans ((hmemlp.mono fun _ ha => Or.inr ha).trans (MemExcept.of_mem_eq (hme2.trans hme1) _)),
    by rw [hBe2]; exact hlatf, by rw [hBe2]; exact hdsqf, by rw [hBe2]; exact hdetf,
    by rw [hBe2]; exact hgsf, by rw [hBe2]; exact hredf, by rw [hBe2]; exact hlovf, by rw [hBe2]; exact hrowsf⟩

end HermiteSVP.Gen
