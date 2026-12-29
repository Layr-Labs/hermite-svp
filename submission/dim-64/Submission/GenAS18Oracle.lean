import Submission.GenAS18OraclePre

/-!
# Certified RV64IM AS18 Exact-SVP Oracle (`GenAS18Oracle`)

Certifies `as18_oracle` (`2435..2713`) in RV64IM against `rv64AS18Oracle`:
1. `or_lvl_lp_spec` (`2582..2668` → `2669`): deterministic `GuardedRunsLe` matching `oraclePush`.
2. `or_samp_lp_spec` (`2570..2677` → `2678`): `RandSpec` matching `oracleLadder` (`K = 2^114` samples).
3. `or_lad_lp_spec` (`2561..2710` → `2711`): `RandSpec` matching `oracleLadders` (`4` ladders, `O(1)` gen-id clear).
4. `run_as18_oracle` (`2435..2713` → `ret`): top-level `RandSpec` matching `rv64AS18Oracle`.
-/

set_option maxHeartbeats 2000000

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.AS18

-- =====================================================================
-- 1. Memory Frame & Generation-Counter Table Invariant
-- =====================================================================

/-- Offset of `m` in `BkzLayout` (`bkzBase + 32`). -/
def OFF_BKZ_M : Nat := 32

private theorem mulsHdr_in_sb {sb a : Nat} (h : MulsHdr sb a) : InRange a sb (sb + 256) := by
  rcases h with h|h|h|h <;> (simp only [InRange] at *; omega)

private theorem two_pow_lt_int_o {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide : (1 : Int) < 2) h

private theorem bv64_slt_true_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega), if_pos (by omega)]; omega

private theorem bv64_slt_false_of_ge {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega), if_pos (by omega)]; omega

private theorem getU_eq_of_rdW_o {s1 s2 : State} {a1 a2 L : Nat}
    (h : ∀ j < L, rdW s1 (a1 + 8 * j) = rdW s2 (a2 + 8 * j)) :
    getU s1 a1 L = getU s2 a2 L := by
  unfold getU
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

private theorem getS_eq_of_rdW_o {s1 s2 : State} {a1 a2 L : Nat}
    (h : ∀ j < L, rdW s1 (a1 + 8 * j) = rdW s2 (a2 + 8 * j)) :
    getS s1 a1 L = getS s2 a2 L := by
  unfold getS; rw [getU_eq_of_rdW_o h]

private theorem lt_pow64_of_mem {a : Nat} (h : a + 8 ≤ MEMORY_BYTES) : a < 2 ^ 64 := by
  unfold MEMORY_BYTES at h; omega

private theorem as18_hdr_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {off : Nat} (hoff : off < 8 * AS18_HDR_WORDS) :
    al.as18Base + off < 2 ^ 64 := by
  have h := al.has18_lt
  simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h hoff ⊢; omega

private theorem as18_bestNorm_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {j : Nat} (hj : j < FP_L_W) :
    al.bestNormAddr + 8 * j < 2 ^ 64 :=
  lt_pow64_of_mem (al.bestNorm_ok.word hj).1

private theorem as18_piOverS2_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {j : Nat} (hj : j < 4) :
    al.piOverS2Addr + 8 * j < 2 ^ 64 :=
  lt_pow64_of_mem (al.piOverS2_ok.word hj).1

private theorem as18_center_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {j : Nat} (hj : j < FP_L_W) :
    al.centerAddr + 8 * j < 2 ^ 64 :=
  lt_pow64_of_mem (al.center_ok.word hj).1

private theorem as18_curVec_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {u : Nat} (hu : u < AS18_BETA) :
    al.curVecAddr u < 2 ^ 64 :=
  lt_pow64_of_mem (al.curVec_word_ok hu).1

private theorem as18_diffVec_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {u : Nat} (hu : u < AS18_BETA) :
    al.diffVecAddr u < 2 ^ 64 :=
  lt_pow64_of_mem (al.diffVec_word_ok hu).1

private theorem as18_avgVec_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {u : Nat} (hu : u < AS18_BETA) :
    al.avgVecAddr u < 2 ^ 64 :=
  lt_pow64_of_mem (al.avgVec_word_ok hu).1

private theorem as18_bestC_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {u : Nat} (hu : u < AS18_BETA) :
    al.bl.bestCAddr u < 2 ^ 64 := by
  have h := (al.bl.hbkz_ok.word (i := 42 + u) (by unfold BKZ_EXTRA_WORDS AS18_BETA at *; omega)).1
  have heq : al.bl.lay.sbEnd + 8 * (42 + u) = al.bl.bestCAddr u := by
    unfold BkzLayout.bestCAddr BkzLayout.bkzBase OFF_BEST_C; ring
  rw [heq] at h; exact lt_pow64_of_mem h

private theorem as18_bkzm_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) :
    al.bl.bkzBase + OFF_BKZ_M < 2 ^ 64 := by
  have h := (al.bl.hbkz_ok.word (i := 4) (by unfold BKZ_EXTRA_WORDS; decide)).1
  exact lt_pow64_of_mem h

private theorem as18_slotGen_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {t idx : Nat} (ht : t < AS18_T) (hi : idx < 2 ^ AS18_BETA) :
    al.slotGenAddr t idx < 2 ^ 64 :=
  lt_pow64_of_mem (al.slotGen_word_ok ht hi).1

private theorem as18_slotCoord_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {t idx u : Nat} (ht : t < AS18_T) (hi : idx < 2 ^ AS18_BETA) (hu : u < AS18_BETA) :
    al.slotCoordAddr t idx u < 2 ^ 64 :=
  lt_pow64_of_mem (al.slotCoord_word_ok ht hi hu).1

private theorem as18_dAddr_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    al.bl.lay.dAddr j + 8 * t < 2 ^ 64 :=
  lt_pow64_of_mem ((al.bl.lay.dAddr_ok hj).word ht).1

private theorem as18_muAddr_lt64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a b t : Nat} (ha : a < k) (hb : b < a) (ht : t < FP_L_MU) :
    al.bl.lay.muAddr a b + 8 * t < 2 ^ 64 :=
  lt_pow64_of_mem ((al.bl.lay.muAddr_ok ha hb).word ht).1

/-- Memory modified by `as18_oracle` (all disjoint from `B`, `D`, `MU`!). -/
def OracleMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  (al.AS18Mod a ∧ a ≠ al.as18Base + OFF_AS18_TOUR) ∨
  a = al.bl.bkzBase + OFF_BKZ_M ∨
  (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120) ∨
  InRange a al.bl.lay.tb (al.bl.lay.tb + 11 * (8 * FP_L_W))

/-- Invariant relating the RV64IM memory state `s` to the pure `OracleState m` at generation `gen_id`. -/
structure OracleMemInv {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (pos m gen_id : Nat)
    (st : OracleState m) (s : State) : Prop where
  hgen : rdW s (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id
  hgen_pos : 1 ≤ gen_id
  hgen_lt : gen_id < 2 ^ 63
  hpos : rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos
  hm_w : rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m
  hfound : rdW s (al.as18Base + OFF_AS18_FOUND) = BitVec.ofNat 64 (if st.found then 1 else 0)
  hbestNorm : getS s al.bestNormAddr FP_L_W = st.bestNorm
  hbestC : st.found = true → ∀ w : Fin m, rdW s (al.bl.bestCAddr w.val) = BitVec.ofInt 64 (st.bestC w)
  htable_le : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)),
    (rdW s (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id
  htable_eq : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)),
    match st.table t idx with
    | none => (rdW s (al.slotGenAddr t.val idx.val)).toNat < gen_id
    | some v =>
        rdW s (al.slotGenAddr t.val idx.val) = BitVec.ofNat 64 gen_id ∧
        (∀ w : Fin m, rdW s (al.slotCoordAddr t.val idx.val w.val) = BitVec.ofInt 64 (v w)) ∧
        (∀ w : Fin m, |v w| ≤ (2 : Int) ^ 60)

-- Disjointness helpers for `OracleMod`
private theorem oracleMod_disj_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    ¬ OracleMod al (al.bl.lay.dAddr j + 8 * t) := by
  have hd_lo : al.bl.lay.bBase ≤ al.bl.lay.dAddr j := by
    unfold FPLayout.dAddr FPLayout.dBase FPLayout.btmpBase; omega
  have hd_hi : al.bl.lay.dAddr j + 8 * FP_L_W ≤ al.bl.lay.sbEnd := by
    unfold FPLayout.dAddr FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
    have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1; omega
  have hsb_b : al.bl.lay.sb + 256 ≤ al.bl.lay.bBase := by
    unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
  have htb_b : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.bBase := by
    unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
  rintro (⟨h1, _⟩ | h2 | h3 | h4)
  · rcases h1 with h1 | h1
    · simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase] at h1; omega
    · simp only [BkzLayout.bkzBase, OFF_BEST_C] at h1; omega
  · simp only [BkzLayout.bkzBase, OFF_BKZ_M] at h2; omega
  · simp only [InRange] at h3; omega
  · simp only [InRange] at h4; omega

private theorem oracleMod_disj_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a b t : Nat} (ha : a < k) (hb : b < a) (ht : t < FP_L_MU) :
    ¬ OracleMod al (al.bl.lay.muAddr a b + 8 * t) := by
  have hm_lo : al.bl.lay.bBase ≤ al.bl.lay.muAddr a b := by
    simp only [FPLayout.muAddr, FPLayout.muRowBase, FPLayout.muBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase]; omega
  have hm_hi : al.bl.lay.muAddr a b + 8 * FP_L_MU ≤ al.bl.lay.sbEnd := by
    simp only [FPLayout.muAddr, FPLayout.muTriIdx, FPLayout.muRowBase, FPLayout.sbEnd]
    have h1 : a * (a - 1) / 2 + b + 1 ≤ k * (k - 1) / 2 := by
      have hle : a ≤ k - 1 := by omega
      have h2 : (a + 1) * a / 2 ≤ k * (k - 1) / 2 := by
        apply Nat.div_le_div_right
        have : a + 1 ≤ k := ha
        exact Nat.mul_le_mul this hle
      have h3 : (a + 1) * a = a * (a - 1) + 2 * a := by
        cases a with
        | zero => omega
        | succ a' => simp only [Nat.add_sub_cancel]; ring
      have h4 : (a + 1) * a / 2 = a * (a - 1) / 2 + a := by
        rw [h3, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      omega
    have hmul := Nat.mul_le_mul_right (8 * FP_L_MU) h1
    simp only [FP_L_MU] at hmul ⊢; ring_nf at hmul ⊢; omega
  have hsb_b : al.bl.lay.sb + 256 ≤ al.bl.lay.bBase := by
    unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
  have htb_b : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.bBase := by
    unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
  rintro (⟨h1, _⟩ | h2 | h3 | h4)
  · rcases h1 with h1 | h1
    · simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase] at h1; omega
    · simp only [BkzLayout.bkzBase, OFF_BEST_C] at h1; omega
  · simp only [BkzLayout.bkzBase, OFF_BKZ_M] at h2; omega
  · simp only [InRange] at h3; omega
  · simp only [InRange] at h4; omega

private theorem as18Base_lt_pow64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : al.as18Base + 8 * AS18_EXTRA_WORDS < 2 ^ 64 :=
  al.has18_lt

private theorem slotAddr_disj {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {t1 idx1 t2 idx2 : Nat} (ht1 : t1 < AS18_T) (hi1 : idx1 < 2 ^ AS18_BETA)
    (ht2 : t2 < AS18_T) (hi2 : idx2 < 2 ^ AS18_BETA)
    (hne : t1 ≠ t2 ∨ idx1 ≠ idx2) :
    al.slotAddr t1 idx1 + 8 * AS18_SLOT_WORDS ≤ al.slotAddr t2 idx2 ∨
    al.slotAddr t2 idx2 + 8 * AS18_SLOT_WORDS ≤ al.slotAddr t1 idx1 := by
  have hlin_ne : t1 * 2 ^ AS18_BETA + idx1 ≠ t2 * 2 ^ AS18_BETA + idx2 := by
    intro heq
    have hdiv : (idx1 + t1 * 2 ^ AS18_BETA) / 2 ^ AS18_BETA =
                (idx2 + t2 * 2 ^ AS18_BETA) / 2 ^ AS18_BETA := by
      rw [Nat.add_comm idx1, Nat.add_comm idx2, heq]
    have hmod : (idx1 + t1 * 2 ^ AS18_BETA) % 2 ^ AS18_BETA =
                (idx2 + t2 * 2 ^ AS18_BETA) % 2 ^ AS18_BETA := by
      rw [Nat.add_comm idx1, Nat.add_comm idx2, heq]
    have hpos : 0 < 2 ^ AS18_BETA := Nat.pow_pos (by decide)
    rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2, zero_add, zero_add] at hdiv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hmod
    rcases hne with h | h
    · exact h hdiv
    · exact h hmod
  unfold AS18Layout.slotAddr
  rcases Nat.lt_or_gt_of_ne hlin_ne with hlt | hgt
  · left
    have h1 : (t1 * 2 ^ AS18_BETA + idx1 + 1) * AS18_SLOT_WORDS ≤
              (t2 * 2 ^ AS18_BETA + idx2) * AS18_SLOT_WORDS := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, one_mul] at h1; omega
  · right
    have h1 : (t2 * 2 ^ AS18_BETA + idx2 + 1) * AS18_SLOT_WORDS ≤
              (t1 * 2 ^ AS18_BETA + idx1) * AS18_SLOT_WORDS := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at h1; omega

private theorem slotCoord_buf_ok {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {t idx m : Nat}
    (ht : t < AS18_T) (hidx : idx < 2 ^ AS18_BETA) (hm : m ≤ AS18_BETA) :
    BufOk regions (al.slotAddr t idx + 8) m true := by
  have hlin : t * 2 ^ AS18_BETA + idx < AS18_T * 2 ^ AS18_BETA := by
    have h1 : (t + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA := Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, one_mul] at h1; omega
  have htot : (t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS + 1 + m ≤ AS18_TABLE_WORDS := by
    unfold AS18_TABLE_WORDS
    have h1 : (t * 2 ^ AS18_BETA + idx + 1) * AS18_SLOT_WORDS ≤
              AS18_T * 2 ^ AS18_BETA * AS18_SLOT_WORDS := Nat.mul_le_mul_right _ hlin
    rw [Nat.add_mul, one_mul] at h1
    simp only [AS18_SLOT_WORDS] at h1 ⊢; omega
  have hb := al.has18_ok.sub (off := AS18_HDR_WORDS + ((t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS + 1))
    (n := m) (by unfold AS18_EXTRA_WORDS; omega)
  have heq : al.bl.bkzEnd + 8 * (AS18_HDR_WORDS + ((t * 2 ^ AS18_BETA + idx) * AS18_SLOT_WORDS + 1)) =
      al.slotAddr t idx + 8 := by
    unfold AS18Layout.slotAddr AS18Layout.as18TableBase AS18Layout.as18Base; ring
  rwa [heq] at hb

private theorem curVec_buf_ok {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {m : Nat} (hm : m ≤ AS18_BETA) :
    BufOk regions (al.curVecAddr 0) m true := by
  have hb := al.has18_ok.sub (off := 32) (n := m) (by simp only [AS18_EXTRA_WORDS, AS18_HDR_WORDS, AS18_BETA] at *; omega)
  have heq : al.bl.bkzEnd + 8 * 32 = al.curVecAddr 0 := by
    unfold AS18Layout.curVecAddr AS18Layout.as18Base OFF_AS18_CUR_VEC; ring
  rwa [heq] at hb

private theorem diffVec_buf_ok {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {m : Nat} (hm : m ≤ AS18_BETA) :
    BufOk regions (al.diffVecAddr 0) m true := by
  have hb := al.has18_ok.sub (off := 80) (n := m) (by simp only [AS18_EXTRA_WORDS, AS18_HDR_WORDS, AS18_BETA] at *; omega)
  have heq : al.bl.bkzEnd + 8 * 80 = al.diffVecAddr 0 := by
    unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC; ring
  rwa [heq] at hb

private theorem avgVec_buf_ok {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {m : Nat} (hm : m ≤ AS18_BETA) :
    BufOk regions (al.avgVecAddr 0) m true := by
  have hb := al.has18_ok.sub (off := 128) (n := m) (by simp only [AS18_EXTRA_WORDS, AS18_HDR_WORDS, AS18_BETA] at *; omega)
  have heq : al.bl.bkzEnd + 8 * 128 = al.avgVecAddr 0 := by
    unfold AS18Layout.avgVecAddr AS18Layout.as18Base OFF_AS18_AVG_VEC; ring
  rwa [heq] at hb

private theorem bestC_buf_ok {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {m : Nat} (hm : m ≤ AS18_BETA) :
    BufOk regions (al.bl.bestCAddr 0) m true := by
  have hb := al.bl.hbkz_ok.sub (off := 42) (n := m) (by simp only [BKZ_EXTRA_WORDS, AS18_BETA] at *; omega)
  have heq : al.bl.lay.sbEnd + 8 * 42 = al.bl.bestCAddr 0 := by
    unfold BkzLayout.bestCAddr BkzLayout.bkzBase OFF_BEST_C; ring
  rwa [heq] at hb

/-- Helper: `bv64` unsigned `<` / `≥` for small naturals. -/
private theorem bv64_ult_true_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact hab

private theorem bv64_ult_false_of_ge {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem step_mul_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 * s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 * s.getReg rs2) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_add_bv_o {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 + s.getReg rs2) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_slli_bv_o {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 <<< sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 <<< sh.toNat) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

/-- `OracleMod` preserves `as18Base + OFF_AS18_RA_RUN`, `PI_OVER_S2`, `LADDER`, `SAMPLE_LO`, `SAMPLE_HI`
when modified only inside `OrLvlMod`. -/
def OrLvlMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_RA_SUB ∨
  a = al.as18Base + OFF_AS18_LVL ∨
  a = al.as18Base + OFF_AS18_FOUND ∨
  a = al.as18Base + OFF_AS18_U ∨
  a = al.as18Base + OFF_AS18_V ∨
  a = al.as18Base + OFF_AS18_SLOT_PTR ∨
  InRange a al.bestNormAddr (al.bestNormAddr + 8 * FP_L_W) ∨
  InRange a (al.curVecAddr 0) (al.curVecAddr AS18_BETA) ∨
  InRange a (al.diffVecAddr 0) (al.diffVecAddr AS18_BETA) ∨
  InRange a (al.avgVecAddr 0) (al.avgVecAddr AS18_BETA) ∨
  InRange a al.normAccAddr (al.normAccAddr + 8 * FP_L_W) ∨
  InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W) ∨
  InRange a al.tmp2Addr (al.tmp2Addr + 8 * (2 * FP_L_W)) ∨
  InRange a al.as18TableBase al.as18End ∨
  InRange a (al.bl.bestCAddr 0) (al.bl.bestCAddr AS18_BETA) ∨
  (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120) ∨
  InRange a al.bl.lay.tb (al.bl.lay.tb + 11 * (8 * FP_L_W))

private theorem orLvlMod_subset_oracleMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : OrLvlMod al a) : OracleMod al a := by
  have h1 : al.as18Base + 8 * AS18_HDR_WORDS ≤ al.as18End := by
    unfold AS18Layout.as18End AS18_EXTRA_WORDS; omega
  have h2 : al.bl.bestCAddr AS18_BETA ≤ al.bl.bkzEnd := by
    unfold BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl ⟨Or.inl (by subst h; simp only [OFF_AS18_RA_SUB, AS18_HDR_WORDS] at *; omega), by subst h; unfold OFF_AS18_RA_SUB OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by subst h; simp only [OFF_AS18_LVL, AS18_HDR_WORDS] at *; omega), by subst h; unfold OFF_AS18_LVL OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by subst h; simp only [OFF_AS18_FOUND, AS18_HDR_WORDS] at *; omega), by subst h; unfold OFF_AS18_FOUND OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by subst h; simp only [OFF_AS18_U, AS18_HDR_WORDS] at *; omega), by subst h; unfold OFF_AS18_U OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by subst h; simp only [OFF_AS18_V, AS18_HDR_WORDS] at *; omega), by subst h; unfold OFF_AS18_V OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by subst h; simp only [OFF_AS18_SLOT_PTR, AS18_HDR_WORDS] at *; omega), by subst h; unfold OFF_AS18_SLOT_PTR OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, AS18_BETA, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, AS18_BETA, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, AS18_BETA, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.normAccAddr, OFF_AS18_NORM_ACC, FP_L_W, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.normAccAddr, OFF_AS18_NORM_ACC, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, FP_L_W, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, FP_L_W, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, FP_L_W, AS18_HDR_WORDS] at *; omega), by simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.as18TableBase] at *; omega), by simp only [InRange, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_TOUR] at *; omega⟩
  · exact Or.inl ⟨Or.inr (by simp only [InRange, BkzLayout.bestCAddr, AS18_BETA] at h h2; omega), by simp only [InRange, BkzLayout.bestCAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_BEST_C, BKZ_EXTRA_WORDS, AS18_BETA, OFF_AS18_TOUR] at h ⊢; omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `OrLvlMod` is disjoint from header offsets `0, 16, 24, 32, 40, 56, 64` and `PI_OVER_S2`. -/
private theorem orLvlMod_disj_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 56 ∨ off = 64 ∨
            (1920 ≤ off ∧ off < 1952)) :
    ¬ OrLvlMod al (al.as18Base + off) := by
  have hsb : al.bl.lay.sb + 256 ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
      FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      FPLayout.bBase FPLayout.tb; omega
  have htb : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
      FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      FPLayout.bBase FPLayout.tb FP_L_W; omega
  have hbc : al.bl.bestCAddr 44 ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
      OFF_BEST_C BKZ_EXTRA_WORDS; omega
  rintro (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h) <;>
    simp only [InRange, AS18Layout.bestNormAddr, AS18Layout.curVecAddr, AS18Layout.diffVecAddr,
      AS18Layout.avgVecAddr, AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr,
      AS18Layout.tmp2Addr, AS18Layout.as18TableBase, OFF_AS18_RA_SUB, OFF_AS18_LVL, OFF_AS18_FOUND,
      OFF_AS18_U, OFF_AS18_V, OFF_AS18_SLOT_PTR, OFF_AS18_BEST_NORM, OFF_AS18_CUR_VEC,
      OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, OFF_AS18_NORM_ACC, OFF_AS18_CENTER, OFF_AS18_TMP1,
      OFF_AS18_TMP2, FP_L_W, AS18_BETA, AS18_HDR_WORDS] at h hsb htb hbc <;>
    (rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨_, _⟩ <;> omega)

/-- Cycle bound per level of `or_lvl_lp` (`m ≤ 44`). -/
def cyOrLvlStep : Nat := 2600000

-- =====================================================================
-- 2. `or_lvl_lp_spec` (`2582..2668` → `2669`): Streaming Push Loop
-- =====================================================================

theorem or_lvl_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {MU : Nat → Nat → Int} {pos m gen_id : Nat}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| < (2 : Int) ^ 420)
    (hD_bounds : ∀ j < k, 0 ≤ D j ∧ D j < (2 : Int) ^ 600) :
    ∀ (rem : Nat) (st : OracleState m) (cur : Fin m → Int) (s : State),
      rem ≤ AS18_T →
      (∀ w : Fin m, |cur w| ≤ (2 : Int) ^ 60) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lvl_lp) →
      FPRegs al.bl.lay s →
      OracleMemInv al pos m gen_id st s →
      rdW s (al.as18Base + OFF_AS18_LVL) = BitVec.ofNat 64 (AS18_T - rem) →
      (∀ w : Fin m, rdW s (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w)) →
      (∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) →
      ∃ sf : State, GuardedRunsLe regions s sf (20 + rem * cyOrLvlStep) (25 + rem * cyOrLvlStep) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_samp_next) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (OrLvlMod al) ∧
        OracleMemInv al pos m gen_id (oraclePush D MU pos m hm rem st cur) sf := by
  have hlt_as18 := al.has18_lt
  have hm44 : m ≤ 44 := hm
  have hw_lvl := al.hdr_word_ok (w := 6) (by unfold AS18_HDR_WORDS; omega)
  have hw_m   := (al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_gen := (al.hdr_word_ok (w := 2) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_fnd := al.hdr_word_ok (w := 9) (by unfold AS18_HDR_WORDS; omega)
  have hw_sp  := al.hdr_word_ok (w := 14) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_bn := al.bestNorm_ok
  have hbuf_na := al.normAcc_ok
  have hbuf_cv := curVec_buf_ok al hm
  have hbuf_dv := diffVec_buf_ok al hm
  have hbuf_av := avgVec_buf_ok al hm
  have hbuf_bc := bestC_buf_ok al hm
  intro rem
  induction rem with
  | zero =>
    intro st cur s _ _ hpc hregs hinv hlvl _ _ _
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2582) (by omega) hpc dec_2582
      (pc_jal_bwd (idx := 2582) (off := 2094524) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2583) (rd := .x5) (addr := al.as18Base + 48) (by omega) hpc1 dec_2583
      (by rw [hx28_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lvl.toRead.1 hw_lvl.toRead.2.1 hw_lvl.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2584) (rd := .x6) (rs1 := .x0) (a := 0) (off := 28) (by omega) hpc2 dec_2584 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2585) (target := 2669) (by omega) hpc3 dec_2585 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 48 = al.as18Base + OFF_AS18_LVL from rfl,
              hlvl, show AS18_T - 0 = 28 by decide, hx6_3, show (0 + 28 : Nat) = 28 by decide,
              bv64_ult_false_of_ge (by decide) (by decide), hpc3]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2585) (off := 336) (target := 2669) (by decide) (by decide)))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1
    have hinv4 : OracleMemInv al pos m gen_id st s4 := by
      refine ⟨?_, hinv.hgen_pos, hinv.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rdW_of_mem_eq hm4_s]; exact hinv.hgen
      · rw [rdW_of_mem_eq hm4_s]; exact hinv.hpos
      · rw [rdW_of_mem_eq hm4_s]; exact hinv.hm_w
      · rw [rdW_of_mem_eq hm4_s]; exact hinv.hfound
      · rw [getS_of_mem_eq hm4_s]; exact hinv.hbestNorm
      · intro hf w; rw [rdW_of_mem_eq hm4_s]; exact hinv.hbestC hf w
      · intro t idx; rw [rdW_of_mem_eq hm4_s]; exact hinv.htable_le t idx
      · intro t idx
        have h := hinv.htable_eq t idx
        cases htab : st.table t idx <;> rw [htab] at h
        · rw [rdW_of_mem_eq hm4_s]; exact h
        · exact ⟨by rw [rdW_of_mem_eq hm4_s]; exact h.1,
                 fun w => by rw [rdW_of_mem_eq hm4_s]; exact h.2.1 w, h.2.2⟩
    exact ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide),
      hpc4, hregs4, MemExcept.of_mem_eq hm4_s _, hinv4⟩
  | succ rem ih =>
    intro st cur s hrem_le hcur_b hpc hregs hinv hlvl hcur hMU hD
    let lvl := AS18_T - (rem + 1)
    have hlvl_lt : lvl < AS18_T := by simp only [lvl, AS18_T] at *; omega
    let tFin : Fin AS18_T := ⟨lvl, hlvl_lt⟩
    -- 2582..2585: check lvl < 28 (branch NOT taken -> 2586)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2582) (by omega) hpc dec_2582
      (pc_jal_bwd (idx := 2582) (off := 2094524) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2583) (rd := .x5) (addr := al.as18Base + 48) (by omega) hpc1 dec_2583
      (by rw [hx28_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lvl.toRead.1 hw_lvl.toRead.2.1 hw_lvl.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2584) (rd := .x6) (rs1 := .x0) (a := 0) (off := 28) (by omega) hpc2 dec_2584 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2585) (target := 2586) (by omega) hpc3 dec_2585 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 48 = al.as18Base + OFF_AS18_LVL from rfl,
              hlvl, hx6_3, show (0 + 28 : Nat) = 28 by decide,
              bv64_ult_true_of_lt (by simp only [lvl, AS18_T] at *; omega) (by decide), hpc3]
          simp only [not_true_eq_false, ↓reduceIte]; rfl)
    -- 2586..2588: x6 = 0, x7 = 0, x29 = m
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_addi_nat_ex (regions := regions) (s := s4)
      (idx := 2586) (rd := .x6) (rs1 := .x0) (a := 0) (off := 0) (by omega) hpc4 dec_2586 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
      (idx := 2587) (rd := .x7) (rs1 := .x0) (a := 0) (off := 0) (by omega) hpc5 dec_2587 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))))
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 2588) (rd := .x29) (addr := al.as18Base + 64) (by omega) hpc6 dec_2588
      (by rw [hx28_6, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hregs7 : FPRegs al.bl.lay s7 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr7 r hnr.2.2.2).trans ((hr6 r hnr.2.2.1).trans ((hr5 r hnr.2.1).trans
        ((hr4 r).trans ((hr3 r hnr.2.1).trans (hr2 r hnr.1)))))) hregs1
    -- 2589..2597: or_coset_lp -> 2598 with x6 = cosetIdx m cur
    obtain ⟨s8, r8, hpc8, hm8, hregs8, hx28_8, hx6_8⟩ := or_coset_lp_spec al (cur := cur) hm m 0 s7 0
      (by omega) (by decide) hpc7 hregs7 ((hr7 .x28 (by decide)).trans hx28_6)
      (by rw [hx29_7, rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
              show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hinv.hm_w])
      ((hr7 .x7 (by decide)).trans hx7_6) ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))
      (fun w => by rw [rdW_of_mem_eq hm7_s]; exact hcur w)
    have hm8_s : s8.mem = s.mem := hm8.trans hm7_s
    let cidx := cosetIdx m cur
    have hcidx_lt : cidx < 2 ^ AS18_BETA :=
      lt_of_lt_of_le (cosetIdx_lt cur) (Nat.pow_le_pow_right (by decide) hm)
    let iFin : Fin (2 ^ AS18_BETA) := ⟨cidx, hcidx_lt⟩
    have hx6_8_val : s8.getReg .x6 = BitVec.ofNat 64 cidx := by
      rw [hx6_8]; congr 1; simp [cidx, cosetIdx]
    -- 2598..2609: compute slotAddr = al.slotGenAddr lvl cidx, save to SLOT_PTR, load slot gen & GEN_ID
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
      (idx := 2598) (rd := .x5) (addr := al.as18Base + 48) (by omega) hpc8 dec_2598
      (by rw [hx28_8, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lvl.toRead.1 hw_lvl.toRead.2.1 hw_lvl.toRead.2.2 (by decide)
    have hx5_9_val : s9.getReg .x5 = BitVec.ofNat 64 lvl := by
      rw [hx5_9, rdW_of_mem_eq hm8_s, show al.as18Base + 48 = al.as18Base + OFF_AS18_LVL from rfl, hlvl]
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_slli_bv_o (regions := regions) (s := s9)
      (idx := 2599) (rd := .x5) (rs1 := .x5) (sh := 44) (by omega) hpc9 dec_2599 (by decide)
    have hx5_10_val : s10.getReg .x5 = BitVec.ofNat 64 (lvl * 2 ^ AS18_BETA) := by
      rw [hx5_10, hx5_9_val]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (44 : BitVec 6).toNat = 44 by decide, Nat.shiftLeft_eq]
      have h1 : lvl < 2 ^ 64 := by simp only [lvl, AS18_T] at *; omega
      rw [Nat.mod_eq_of_lt h1]; rfl
    obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_add_bv_o (regions := regions) (s := s10)
      (idx := 2600) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (by omega) hpc10 dec_2600 (by decide)
    have hx5_11_val : s11.getReg .x5 = BitVec.ofNat 64 (lvl * 2 ^ AS18_BETA + cidx) := by
      rw [hx5_11, hx5_10_val, hr10 .x6 (by decide), hr9 .x6 (by decide), hx6_8_val, ← BitVec.ofNat_add]
    obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
      (idx := 2601) (rd := .x7) (rs1 := .x0) (a := 0) (off := 360) (by omega) hpc11 dec_2601 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_mul_bv_or (regions := regions) (s := s12)
      (idx := 2602) (rd := .x5) (rs1 := .x5) (rs2 := .x7) (by omega) hpc12 dec_2602 (by decide)
    have hx5_13_val : s13.getReg .x5 = BitVec.ofNat 64 ((lvl * 2 ^ AS18_BETA + cidx) * (8 * AS18_SLOT_WORDS)) := by
      rw [hx5_13, hr12 .x5 (by decide), hx5_11_val, hx7_12, show (0 + 360 : Nat) = 8 * AS18_SLOT_WORDS by decide,
          ← BitVec.ofNat_mul]
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_lui_ex (regions := regions) (s := s13)
      (idx := 2603) (rd := .x7) (imm := (1 : BitVec 20)) (val := BitVec.ofNat 64 4096) (by omega) hpc13 dec_2603
      (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_add_bv_o (regions := regions) (s := s14)
      (idx := 2604) (rd := .x5) (rs1 := .x5) (rs2 := .x7) (by omega) hpc14 dec_2604 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_add_bv_o (regions := regions) (s := s15)
      (idx := 2605) (rd := .x5) (rs1 := .x28) (rs2 := .x5) (by omega) hpc15 dec_2605 (by decide)
    have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans
        ((hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans
          ((hr9 .x28 (by decide)).trans hx28_8))))))
    have hx5_16_val : s16.getReg .x5 = BitVec.ofNat 64 (al.slotGenAddr lvl cidx) := by
      rw [hx5_16, hx28_15, hx5_15, hr14 .x5 (by decide), hx5_13_val, hx7_14,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; ring
    obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (regions := regions) (s := s16)
      (idx := 2606) (addr := al.as18Base + 112) (by omega) hpc16 dec_2606
      (by rw [hr16 .x28 (by decide), hx28_15, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl,
              bv64_add_sext12_nat (by decide)]) hw_sp.1 hw_sp.2.1 hw_sp.2.2
    have hw_sg := al.slotGen_word_ok hlvl_lt hcidx_lt
    have hm16_s : s16.mem = s.mem :=
      hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s)))))))
    obtain ⟨s18, r18, hpc18, hm18, hx6_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
      (idx := 2607) (rd := .x6) (addr := al.slotGenAddr lvl cidx) (by omega) hpc17 dec_2607
      (by rw [hr17 .x5, hx5_16_val, sext12_zero, BitVec.add_zero])
      hw_sg.toRead.1 hw_sg.toRead.2.1 hw_sg.toRead.2.2 (by decide)
    have hx6_18_val : s18.getReg .x6 = rdW s (al.slotGenAddr lvl cidx) := by
      rw [hx6_18, hfr17 _ (lt_pow64_of_mem hw_sg.1)
            (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega),
          rdW_of_mem_eq hm16_s]
    have hx28_18 : s18.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr18 .x28 (by decide)).trans ((hr17 .x28).trans ((hr16 .x28 (by decide)).trans hx28_15))
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 2608) (rd := .x7) (addr := al.as18Base + 16) (by omega) hpc18 dec_2608
      (by rw [hx28_18, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hw_gen.1 hw_gen.2.1 hw_gen.2.2 (by decide)
    have hx7_19_val : s19.getReg .x7 = BitVec.ofNat 64 gen_id := by
      rw [hx7_19, rdW_of_mem_eq hm18,
          hfr17 _ (as18_hdr_lt64 al (by decide)) (by omega),
          rdW_of_mem_eq hm16_s, show al.as18Base + 16 = al.as18Base + OFF_AS18_GEN_ID from rfl, hinv.hgen]
    have hregs19 : FPRegs al.bl.lay s19 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr19 r hnr.2.2).trans ((hr18 r hnr.2.1).trans ((hr17 r).trans ((hr16 r hnr.1).trans
        ((hr15 r hnr.1).trans ((hr14 r hnr.2.2).trans ((hr13 r hnr.1).trans ((hr12 r hnr.2.2).trans
          ((hr11 r hnr.1).trans ((hr10 r hnr.1).trans (hr9 r hnr.1))))))))))) hregs8
    have hmem19_s : MemExcept s s19 (fun a => a = al.as18Base + OFF_AS18_SLOT_PTR) := fun a ha hnot => by
      rw [rdW_of_mem_eq (hm19.trans hm18), hfr17 a ha (fun heq => hnot (by subst heq; rfl)), rdW_of_mem_eq hm16_s]
    have hx5_19 : s19.getReg .x5 = BitVec.ofNat 64 (al.slotGenAddr lvl cidx) :=
      (hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans ((hr17 .x5).trans hx5_16_val))
    have hx28_19 : s19.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr19 .x28 (by decide)).trans hx28_18
    have hr_pre : GuardedRunsLe regions s s19 500 550 := by
      have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8
      have hb := (((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        ((GuardedRunsLe.of_exact r17).thenDo ((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19))))
      exact (ha.thenDo hb).mono (by omega) (by omega)
    -- Split on whether slot `(tFin, iFin)` is empty (`none`) or occupied (`some slot`)!
    have htab_spec := hinv.htable_eq tFin iFin
    cases htab : st.table tFin iFin with
    | none =>
      rw [htab] at htab_spec
      -- Slot is empty: `x6.toNat < gen_id = x7.toNat`, so BEQ x6, x7 NOT taken -> 2610
      have hne_beq : (s19.getReg .x6 == s19.getReg .x7) = false := by
        rw [beq_eq_false_iff_ne, hr19 .x6 (by decide), hx6_18_val, hx7_19_val]
        intro heq
        have hto : (rdW s (al.slotGenAddr lvl cidx)).toNat = (BitVec.ofNat 64 gen_id).toNat :=
          congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hinv.hgen_lt; omega)] at hto
        exact absurd hto (Nat.ne_of_lt htab_spec)
      obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_br_ex (regions := regions) (s := s19)
        (idx := 2609) (target := 2610) (by omega) hpc19 dec_2609 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hne_beq, hpc19]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
      -- 2610: SD x5, x7, 0 (write gen_id to slotGenAddr)
      obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20)
        (idx := 2610) (addr := al.slotGenAddr lvl cidx) (by omega) hpc20 dec_2610
        (by rw [hr20 .x5, hx5_19, sext12_zero, BitVec.add_zero]) hw_sg.1 hw_sg.2.1 hw_sg.2.2
      -- 2611..2614: bi_copy(slotAddr + 8, curVecAddr 0, m) -> ret 2615
      obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
        (idx := 2611) (rd := .x10) (rs1 := .x5) (a := al.slotGenAddr lvl cidx) (off := 8)
        (by omega) hpc21 dec_2611 ((hr21 .x5).trans ((hr20 .x5).trans hx5_19)) (by decide) (by decide) (by decide)
      obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_addi_nat_ex (regions := regions) (s := s22)
        (idx := 2612) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 256)
        (by omega) hpc22 dec_2612 ((hr22 .x28 (by decide)).trans ((hr21 .x28).trans ((hr20 .x28).trans hx28_19)))
        (by decide) (by decide) (by decide)
      obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_ld_ex (regions := regions) (s := s23)
        (idx := 2613) (rd := .x12) (addr := al.as18Base + 64) (by omega) hpc23 dec_2613
        (by rw [hr23 .x28 (by decide), hr22 .x28 (by decide), hr21 .x28, hr20 .x28, hx28_19,
                show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
      obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (s := s24)
        (idx := 2614) (rd := .x1) (target := lbl_bi_copy) (off := (2087092 : BitVec 21))
        (by omega) hpc24 dec_2614
        (pc_jal_bwd (idx := 2614) (off := 2087092) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide))
        (by decide)
      have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
      have hbuf_sc := slotCoord_buf_ok al hlvl_lt hcidx_lt hm
      obtain ⟨s26, r26, hpc26, hr26, hmem26, hcp26⟩ := run_bi_copy_words (regions := regions) (s := s25)
        (dst := al.slotAddr lvl cidx + 8) (src := al.curVecAddr 0) (L := m) (ret := 2615)
        hbuf_sc hbuf_cv.toRead
        (Or.inr (by simp only [AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, AS18_HDR_WORDS, AS18_BETA] at *; omega))
        (by omega) (by omega) hpc25 hx1_25
        (by rw [hr25 .x10 (by decide), hr24 .x10 (by decide), hr23 .x10 (by decide), hx10_22]; rfl)
        (by rw [hr25 .x11 (by decide), hr24 .x11 (by decide), hx11_23]; rfl)
        (by rw [hr25 .x12 (by decide), hx12_24, rdW_of_mem_eq (hm23.trans hm22),
                hfr21 _ (as18_hdr_lt64 al (by decide))
                  (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega),
                rdW_of_mem_eq hm20, hmem19_s _ (as18_hdr_lt64 al (by decide))
                  (by unfold OFF_AS18_SLOT_PTR; omega),
                show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hinv.hm_w])
      -- 2615: JAL x0, 216 -> 2669 (lbl_or_samp_next)
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_j_ex (regions := regions) (s := s26)
        (idx := 2615) (target := 2669) (off := (216 : BitVec 21)) (by omega) hpc26 dec_2615
        (pc_jal_fwd (idx := 2615) (off := 216) (target := 2669) (by decide) (by decide))
      have hregs27 : FPRegs al.bl.lay s27 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr27 r).trans ((hr26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hr25 r hnr.1).trans ((hr24 r hnr.2.2.2).trans ((hr23 r hnr.2.2.1).trans
            ((hr22 r hnr.2.1).trans ((hr21 r).trans (hr20 r)))))))) hregs19
      have hmem27_s : MemExcept s s27 (fun a => a = al.as18Base + OFF_AS18_SLOT_PTR ∨
          InRange a (al.slotAddr lvl cidx) (al.slotAddr lvl cidx + 8 * AS18_SLOT_WORDS)) := by
        have hm_a : MemExcept s s21 (fun a => a = al.as18Base + OFF_AS18_SLOT_PTR ∨
            InRange a (al.slotAddr lvl cidx) (al.slotAddr lvl cidx + 8 * AS18_SLOT_WORDS)) :=
          (hmem19_s.mono fun a ha => Or.inl ha).trans
            (MemExcept.trans (MemExcept.of_mem_eq hm20 _) fun a ha hnot =>
              hfr21 a ha (fun heq => hnot (Or.inr (by subst heq; unfold InRange AS18Layout.slotGenAddr AS18_SLOT_WORDS AS18_BETA; omega))))
        have hm_b : MemExcept s21 s27 (fun a => a = al.as18Base + OFF_AS18_SLOT_PTR ∨
            InRange a (al.slotAddr lvl cidx) (al.slotAddr lvl cidx + 8 * AS18_SLOT_WORDS)) :=
          MemExcept.trans (MemExcept.of_mem_eq hm25_21 _)
            (MemExcept.trans ((MemExcept.of_memOnlyIn_range hmem26).mono fun a ha =>
              Or.inr (by simp only [InRange, AS18_SLOT_WORDS, AS18_BETA] at ha ⊢; omega))
              (MemExcept.of_mem_eq hm27 _))
        exact hm_a.trans hm_b
      have hmem27_lvl : MemExcept s s27 (OrLvlMod al) :=
        hmem27_s.mono fun a ha => by
          rcases ha with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
                simp only [InRange, AS18Layout.slotAddr, AS18Layout.as18End, AS18Layout.as18TableBase, AS18_EXTRA_WORDS, AS18_TABLE_WORDS] at h ⊢
                have hlin : (lvl * 2 ^ AS18_BETA + cidx + 1) * AS18_SLOT_WORDS ≤
                    AS18_T * 2 ^ AS18_BETA * AS18_SLOT_WORDS := by
                  have h1 : lvl * 2 ^ AS18_BETA + cidx < AS18_T * 2 ^ AS18_BETA := by
                    have h2 : (lvl + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA := Nat.mul_le_mul_right _ hlvl_lt
                    rw [Nat.add_mul, one_mul] at h2; omega
                  exact Nat.mul_le_mul_right _ h1
                rw [Nat.add_mul, one_mul] at hlin; omega)))))))))))))))
      have hinv27 : OracleMemInv al pos m gen_id (st.setSlot tFin iFin (some cur)) s27 := by
        have hslot_ge : al.as18Base + 8 * AS18_HDR_WORDS ≤ al.slotAddr lvl cidx := by
          unfold AS18Layout.slotAddr AS18Layout.as18TableBase; omega
        have hdisj_hdr : ∀ off < 8 * AS18_HDR_WORDS, off ≠ OFF_AS18_SLOT_PTR →
            rdW s27 (al.as18Base + off) = rdW s (al.as18Base + off) := fun off hoff hne =>
          hmem27_s _ (by simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h | h)
                · exact hne (by omega)
                · simp only [InRange] at h; omega)
        refine ⟨?_, hinv.hgen_pos, hinv.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdisj_hdr OFF_AS18_GEN_ID (by decide) (by decide)]; exact hinv.hgen
        · rw [hdisj_hdr OFF_AS18_POS (by decide) (by decide)]; exact hinv.hpos
        · rw [hdisj_hdr OFF_AS18_M (by decide) (by decide)]; exact hinv.hm_w
        · rw [hdisj_hdr OFF_AS18_FOUND (by decide) (by decide)]; exact hinv.hfound
        · exact (getS_eq_of_rdW_o (s2 := s) (a2 := al.bestNormAddr) fun j hj => by
            have heq : al.bestNormAddr + 8 * j = al.as18Base + (OFF_AS18_BEST_NORM + 8 * j) := by
              unfold AS18Layout.bestNormAddr; ring
            rw [heq]; exact hdisj_hdr _ (by simp only [OFF_AS18_BEST_NORM, FP_L_W, AS18_HDR_WORDS] at hj ⊢; omega)
              (by unfold OFF_AS18_BEST_NORM OFF_AS18_SLOT_PTR; omega)).trans hinv.hbestNorm
        · intro hf w
          rw [hmem27_s _ (as18_bestC_lt64 al (by omega))
                (by rintro (h | h)
                    · simp only [BkzLayout.bestCAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_BEST_C, BKZ_EXTRA_WORDS, OFF_AS18_SLOT_PTR, AS18_BETA] at h; omega
                    · simp only [InRange, BkzLayout.bestCAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_BEST_C, BKZ_EXTRA_WORDS, AS18_BETA] at h hslot_ge; omega)]
          exact hinv.hbestC hf w
        · intro t' idx'
          by_cases heq : t' = tFin ∧ idx' = iFin
          · rcases heq with ⟨rfl, rfl⟩
            have hgen_w : rdW s27 (al.slotGenAddr lvl cidx) = BitVec.ofNat 64 gen_id := by
              rw [rdW_of_mem_eq hm27,
                  hmem26.rdW_eq (lt_pow64_of_mem hw_sg.1)
                    (by unfold AS18Layout.slotGenAddr; omega),
                  rdW_of_mem_eq hm25_21, hwr21, hr20 .x7, hx7_19_val]
            rw [hgen_w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hinv.hgen_lt; omega)]
          · have hne : t'.val ≠ lvl ∨ idx'.val ≠ cidx := by
              by_contra h; push Not at h
              exact heq ⟨Fin.ext h.1, Fin.ext h.2⟩
            have hdisj := slotAddr_disj al t'.isLt idx'.isLt hlvl_lt hcidx_lt hne
            rw [hmem27_s _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                  (by rintro (h | h)
                      · simp only [AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                      · simp only [InRange, AS18Layout.slotGenAddr] at h; omega)]
            exact hinv.htable_le t' idx'
        · intro t' idx'
          dsimp only [OracleState.setSlot]
          by_cases heq : t' = tFin ∧ idx' = iFin
          · rw [if_pos heq]; rcases heq with ⟨rfl, rfl⟩
            refine ⟨?_, ?_, hcur_b⟩
            · rw [rdW_of_mem_eq hm27,
                  hmem26.rdW_eq (lt_pow64_of_mem hw_sg.1)
                    (by unfold AS18Layout.slotGenAddr; omega),
                  rdW_of_mem_eq hm25_21, hwr21, hr20 .x7, hx7_19_val]
            · intro w
              rw [rdW_of_mem_eq hm27]
              have heq_a : al.slotCoordAddr lvl cidx w.val = (al.slotAddr lvl cidx + 8) + 8 * w.val := by
                unfold AS18Layout.slotCoordAddr; ring
              have heq_c : al.curVecAddr 0 + 8 * w.val = al.curVecAddr w.val := by
                unfold AS18Layout.curVecAddr; ring
              rw [heq_a, hcp26 w.val w.isLt, heq_c, rdW_of_mem_eq hm25_21,
                  hfr21 _ (as18_curVec_lt64 al (by omega))
                    (by simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, AS18_HDR_WORDS, AS18_BETA] at hslot_ge ⊢;
                        unfold AS18Layout.slotGenAddr; omega),
                  rdW_of_mem_eq hm20, hmem19_s _ (as18_curVec_lt64 al (by omega))
                    (by unfold AS18Layout.curVecAddr OFF_AS18_CUR_VEC OFF_AS18_SLOT_PTR; omega)]
              exact hcur w
          · rw [if_neg heq]
            have hne : t'.val ≠ lvl ∨ idx'.val ≠ cidx := by
              by_contra h; push Not at h
              exact heq ⟨Fin.ext h.1, Fin.ext h.2⟩
            have hdisj := slotAddr_disj al t'.isLt idx'.isLt hlvl_lt hcidx_lt hne
            have hsg_eq : rdW s27 (al.slotGenAddr t'.val idx'.val) = rdW s (al.slotGenAddr t'.val idx'.val) :=
              hmem27_s _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                (by rintro (h | h)
                    · simp only [AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                    · simp only [InRange, AS18Layout.slotGenAddr] at h; omega)
            have h := hinv.htable_eq t' idx'
            cases htab' : st.table t' idx' <;> rw [htab'] at h
            · rw [hsg_eq]; exact h
            · refine ⟨by rw [hsg_eq]; exact h.1, fun w => ?_, h.2.2⟩
              rw [hmem27_s _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                    (by rintro (h | h)
                        · simp only [AS18Layout.slotCoordAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                        · simp only [InRange, AS18Layout.slotCoordAddr, AS18_SLOT_WORDS, AS18_BETA] at h hdisj hm ⊢; omega)]
              exact h.2.1 w
      have hr_tail := (((((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo
        (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
        (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26).thenDo
        (GuardedRunsLe.of_exact r27)
      refine ⟨s27, (hr_pre.thenDo hr_tail).mono (by unfold cyOrLvlStep; omega) (by unfold cyOrLvlStep; omega),
        hpc27, hregs27, hmem27_lvl, ?_⟩
      unfold oraclePush; rw [dif_pos hlvl_lt]; change OracleMemInv al pos m gen_id (match st.table tFin iFin with | _ => _) s27
      rw [htab]; exact hinv27
    | some slot =>
      rw [htab] at htab_spec
      obtain ⟨hslot_gen, hslot_vec, hslot_b⟩ := htab_spec
      -- Slot is occupied: `x6 = gen_id = x7`, so BEQ x6, x7 TAKEN -> 2616 (lbl_or_collide)
      have heq_beq : (s19.getReg .x6 == s19.getReg .x7) = true := by
        rw [beq_iff_eq, hr19 .x6 (by decide), hx6_18_val, hslot_gen, hx7_19_val]
      obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_br_ex (regions := regions) (s := s19)
        (idx := 2609) (target := 2616) (by omega) hpc19 dec_2609 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [heq_beq, hpc19]; simp only [↓reduceIte]
            exact congrArg s19.setPC (pc_branch_fwd (idx := 2609) (off := 28) (target := 2616) (by decide) (by decide)))
      -- 2616: SD x5, x0, 0 (clear slotGenAddr := 0)
      obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20)
        (idx := 2616) (addr := al.slotGenAddr lvl cidx) (by omega) hpc20 dec_2616
        (by rw [hr20 .x5, hx5_19, sext12_zero, BitVec.add_zero]) hw_sg.1 hw_sg.2.1 hw_sg.2.2
      -- 2617..2619: x6 = 0, x7 = 0, x29 = m
      obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
        (idx := 2617) (rd := .x6) (rs1 := .x0) (a := 0) (off := 0) (by omega) hpc21 dec_2617 (getReg_x0 _)
        (by decide) (by decide) (by decide)
      obtain ⟨s23, r23, hpc23, hm23, hx7_23, hr23⟩ := step_addi_nat_ex (regions := regions) (s := s22)
        (idx := 2618) (rd := .x7) (rs1 := .x0) (a := 0) (off := 0) (by omega) hpc22 dec_2618 (getReg_x0 _)
        (by decide) (by decide) (by decide)
      have hx28_23 : s23.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
        (hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans ((hr21 .x28).trans ((hr20 .x28).trans hx28_19)))
      obtain ⟨s24, r24, hpc24, hm24, hx29_24, hr24⟩ := step_ld_ex (regions := regions) (s := s23)
        (idx := 2619) (rd := .x29) (addr := al.as18Base + 64) (by omega) hpc23 dec_2619
        (by rw [hx28_23, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
      have hregs24 : FPRegs al.bl.lay s24 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr24 r hnr.2.2).trans ((hr23 r hnr.2.1).trans ((hr22 r hnr.1).trans ((hr21 r).trans (hr20 r))))) hregs19
      have hmem24_s : MemExcept s s24 (fun a => a = al.as18Base + OFF_AS18_SLOT_PTR ∨ a = al.slotGenAddr lvl cidx) :=
        (hmem19_s.mono fun a ha => Or.inl ha).trans
          (MemExcept.trans (MemExcept.of_mem_eq hm20 _)
            (MemExcept.trans (fun a ha hnot => hfr21 a ha (fun heq => hnot (Or.inr heq)))
              (MemExcept.of_mem_eq (hm24.trans (hm23.trans hm22)) _)))
      -- 2620..2634: or_avg_lp -> 2635
      let diff : Fin m → Int := fun w => (slot w - cur w) / 2
      let avg  : Fin m → Int := fun w => (slot w + cur w) / 2
      have hdiff_b : ∀ w : Fin m, |diff w| ≤ (2 : Int) ^ 60 := fun w => by
        have h1 := abs_le.mp (hslot_b w); have h2 := abs_le.mp (hcur_b w)
        dsimp only [diff]; rw [abs_le]; omega
      have havg_b : ∀ w : Fin m, |avg w| ≤ (2 : Int) ^ 60 := fun w => by
        have h1 := abs_le.mp (hslot_b w); have h2 := abs_le.mp (hcur_b w)
        dsimp only [avg]; rw [abs_le]; omega
      obtain ⟨s25, r25, hpc25, hregs25, hmem25, hx28_25, hnz25, hdiff25, havg25⟩ :=
        or_avg_lp_spec al (slot := slot) (cur := cur) hm hlvl_lt hcidx_lt hslot_b hcur_b m 0 s24 0
          (by omega) hpc24 hregs24 ((hr24 .x28 (by decide)).trans hx28_23)
          (by rw [hx29_24, rdW_of_mem_eq (hm23.trans hm22),
                  hfr21 _ (as18_hdr_lt64 al (by decide))
                    (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega),
                  rdW_of_mem_eq hm20, hmem19_s _ (as18_hdr_lt64 al (by decide))
                    (by unfold OFF_AS18_SLOT_PTR; omega),
                  show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hinv.hm_w])
          ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans
            ((hr21 .x5).trans ((hr20 .x5).trans hx5_19)))))
          ((hr24 .x7 (by decide)).trans hx7_23)
          ((hr24 .x6 (by decide)).trans ((hr23 .x6 (by decide)).trans hx6_22))
          (fun w => by
            rw [hmem24_s _ (as18_slotCoord_lt64 al hlvl_lt hcidx_lt (by omega))
                  (by rintro (h | h)
                      · simp only [AS18Layout.slotCoordAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                      · simp only [AS18Layout.slotCoordAddr, AS18Layout.slotGenAddr] at h; omega)]
            exact hslot_vec w)
          (fun w => by
            rw [hmem24_s _ (as18_curVec_lt64 al (by omega))
                  (by rintro (h | h)
                      · simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, OFF_AS18_SLOT_PTR] at h; omega
                      · simp only [AS18Layout.curVecAddr, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, OFF_AS18_CUR_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega)]
            exact hcur w)
      -- State `st1` has slot cleared; `s25` satisfies `OracleMemInv` for `st1`!
      let st1 := st.setSlot tFin iFin none
      have hmem25_s : MemExcept s s25 (fun a => a = al.as18Base + OFF_AS18_SLOT_PTR ∨
          a = al.slotGenAddr lvl cidx ∨ OrAvgModFrom al 0 a) :=
        (hmem24_s.mono fun a ha => by rcases ha with h|h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]).trans
          (hmem25.mono fun a ha => Or.inr (Or.inr ha))
      have hinv25 : OracleMemInv al pos m gen_id st1 s25 := by
        have hdisj_hdr : ∀ off < 640, off ≠ OFF_AS18_SLOT_PTR →
            rdW s25 (al.as18Base + off) = rdW s (al.as18Base + off) := fun off hoff hne =>
          hmem25_s _ (by simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h | h | h | h)
                · exact hne (by omega)
                · simp only [AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS] at h; omega
                · simp only [InRange, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC] at h; omega
                · simp only [InRange, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC] at h; omega)
        refine ⟨?_, hinv.hgen_pos, hinv.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdisj_hdr OFF_AS18_GEN_ID (by decide) (by decide)]; exact hinv.hgen
        · rw [hdisj_hdr OFF_AS18_POS (by decide) (by decide)]; exact hinv.hpos
        · rw [hdisj_hdr OFF_AS18_M (by decide) (by decide)]; exact hinv.hm_w
        · rw [hdisj_hdr OFF_AS18_FOUND (by decide) (by decide)]; exact hinv.hfound
        · exact (getS_eq_of_rdW_o (s2 := s) (a2 := al.bestNormAddr) fun j hj => by
            have heq : al.bestNormAddr + 8 * j = al.as18Base + (OFF_AS18_BEST_NORM + 8 * j) := by
              unfold AS18Layout.bestNormAddr; ring
            rw [heq]; exact hdisj_hdr _ (by simp only [OFF_AS18_BEST_NORM, FP_L_W] at hj ⊢; omega)
              (by unfold OFF_AS18_BEST_NORM OFF_AS18_SLOT_PTR; omega)).trans hinv.hbestNorm
        · intro hf w
          rw [hmem25_s _ (as18_bestC_lt64 al (by omega))
                (by have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
                      unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
                        OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
                    rintro (h | h | h | h)
                    · simp only [BkzLayout.bestCAddr] at h hbc_lt; omega
                    · simp only [BkzLayout.bestCAddr, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase] at h hbc_lt; omega
                    · simp only [InRange, BkzLayout.bestCAddr, AS18Layout.diffVecAddr] at h hbc_lt; omega
                    · simp only [InRange, BkzLayout.bestCAddr, AS18Layout.avgVecAddr] at h hbc_lt; omega)]
          exact hinv.hbestC hf w
        · intro t' idx'
          by_cases heq : t' = tFin ∧ idx' = iFin
          · rcases heq with ⟨rfl, rfl⟩
            have hz : rdW s25 (al.slotGenAddr lvl cidx) = 0#64 := by
              rw [hmem25 _ (lt_pow64_of_mem hw_sg.1)
                    (by rintro (h | h) <;> simp only [InRange, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.diffVecAddr, AS18Layout.avgVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, AS18_HDR_WORDS, AS18_BETA] at h <;> omega),
                  rdW_of_mem_eq (hm24.trans (hm23.trans hm22)), hwr21, getReg_x0]
            rw [hz]; simp
          · have hne : t'.val ≠ lvl ∨ idx'.val ≠ cidx := by
              by_contra h; push Not at h; exact heq ⟨Fin.ext h.1, Fin.ext h.2⟩
            have hdisj := slotAddr_disj al t'.isLt idx'.isLt hlvl_lt hcidx_lt hne
            rw [hmem25_s _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                  (by rintro (h | h | h | h)
                      · simp only [AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                      · simp only [AS18Layout.slotGenAddr, AS18_SLOT_WORDS, AS18_BETA] at h hdisj; omega
                      · simp only [InRange, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega
                      · simp only [InRange, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega)]
            exact hinv.htable_le t' idx'
        · intro t' idx'
          dsimp only [st1, OracleState.setSlot]
          by_cases heq : t' = tFin ∧ idx' = iFin
          · rw [if_pos heq]; rcases heq with ⟨rfl, rfl⟩
            have hz : rdW s25 (al.slotGenAddr lvl cidx) = 0#64 := by
              rw [hmem25 _ (lt_pow64_of_mem hw_sg.1)
                    (by rintro (h | h) <;> simp only [InRange, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.diffVecAddr, AS18Layout.avgVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, AS18_HDR_WORDS, AS18_BETA] at h <;> omega),
                  rdW_of_mem_eq (hm24.trans (hm23.trans hm22)), hwr21, getReg_x0]
            rw [hz]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; exact hinv.hgen_pos
          · rw [if_neg heq]
            have hne : t'.val ≠ lvl ∨ idx'.val ≠ cidx := by
              by_contra h; push Not at h; exact heq ⟨Fin.ext h.1, Fin.ext h.2⟩
            have hdisj := slotAddr_disj al t'.isLt idx'.isLt hlvl_lt hcidx_lt hne
            have hsg_eq : rdW s25 (al.slotGenAddr t'.val idx'.val) = rdW s (al.slotGenAddr t'.val idx'.val) :=
              hmem25_s _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                (by rintro (h | h | h | h)
                    · simp only [AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                    · simp only [AS18Layout.slotGenAddr, AS18_SLOT_WORDS, AS18_BETA] at h hdisj; omega
                    · simp only [InRange, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega
                    · simp only [InRange, AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega)
            have h := hinv.htable_eq t' idx'
            cases htab' : st.table t' idx' <;> rw [htab'] at h
            · rw [hsg_eq]; exact h
            · refine ⟨by rw [hsg_eq]; exact h.1, fun w => ?_, h.2.2⟩
              rw [hmem25_s _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                    (by rintro (h | h | h | h)
                        · simp only [AS18Layout.slotCoordAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18_HDR_WORDS, OFF_AS18_SLOT_PTR] at h; omega
                        · simp only [AS18Layout.slotCoordAddr, AS18Layout.slotGenAddr, AS18_SLOT_WORDS, AS18_BETA] at h hdisj; omega
                        · simp only [InRange, AS18Layout.slotCoordAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega
                        · simp only [InRange, AS18Layout.slotCoordAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, AS18_HDR_WORDS, AS18_BETA] at h; omega)]
              exact h.2.1 w
      -- Join at 2659 (lbl_or_push_avg) with state `st2`!
      let st2 :=
        if (∃ u : Fin m, diff u ≠ 0) ∧ as18ProjNorm MU D pos m diff < st1.bestNorm then
          { st1 with found := true, bestNorm := as18ProjNorm MU D pos m diff, bestC := diff }
        else st1
      have hjoin : ∃ sJ : State, GuardedRunsLe regions s25 sJ 2450000 2500000 ∧
          sJ.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_push_avg) ∧
          FPRegs al.bl.lay sJ ∧
          MemExcept s25 sJ (OrLvlMod al) ∧
          OracleMemInv al pos m gen_id st2 sJ ∧
          rdW sJ (al.as18Base + OFF_AS18_LVL) = BitVec.ofNat 64 lvl ∧
          (∀ w : Fin m, rdW sJ (al.avgVecAddr w.val) = BitVec.ofInt 64 (avg w)) := by
        have hlvl25 : rdW s25 (al.as18Base + OFF_AS18_LVL) = BitVec.ofNat 64 lvl := by
          rw [hmem25_s _ (as18_hdr_lt64 al (by decide))
                (by rintro (h | h | h | h)
                    · simp only [OFF_AS18_LVL, OFF_AS18_SLOT_PTR] at h; omega
                    · simp only [AS18Layout.slotGenAddr, AS18Layout.slotAddr, AS18Layout.as18TableBase, OFF_AS18_LVL, AS18_HDR_WORDS] at h; omega
                    · simp only [InRange, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_LVL] at h; omega
                    · simp only [InRange, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, OFF_AS18_LVL] at h; omega)]
          exact hlvl
        by_cases hnz : ∃ u : Fin m, diff u ≠ 0
        · -- diff ≠ 0: x6 ≠ 0, BEQ x6, x0 NOT taken -> 2636 (call as18_proj_norm)
          have hx6_ne0 : s25.getReg .x6 ≠ 0#64 := by
            intro h0
            have hall := (hnz25.mp h0).2
            obtain ⟨u, hu⟩ := hnz
            exact hu (hall u (Nat.zero_le _))
          obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_br_ex (regions := regions) (s := s25)
            (idx := 2635) (target := 2636) (by omega) hpc25 dec_2635 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [getReg_x0, beq_eq_false_iff_ne.mpr hx6_ne0, hpc25]
                simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
          obtain ⟨s27, r27, hpc27, hm27, hx1_27, hr27⟩ := step_jal_ex (regions := regions) (s := s26)
            (idx := 2636) (rd := .x1) (target := lbl_as18_proj_norm) (off := (2095748 : BitVec 21))
            (by omega) hpc26 dec_2636
            (pc_jal_bwd (idx := 2636) (off := 2095748) (target := lbl_as18_proj_norm) (by decide) (by decide) (by decide) (by decide))
            (by decide)
          have hm27_25 : s27.mem = s25.mem := hm27.trans hm26
          have hregs27 : FPRegs al.bl.lay s27 := FPRegs.of_sregs (fun r hr =>
            (hr27 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr26 r)) hregs25
          have hmem25_om : MemExcept s s25 (OracleMod al) :=
            hmem25_s.mono fun a ha => by
              rcases ha with h | h | h | h
              · exact Or.inl ⟨Or.inl (by subst h; unfold OFF_AS18_SLOT_PTR AS18Layout.as18End AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst h; unfold OFF_AS18_SLOT_PTR OFF_AS18_TOUR; omega⟩
              · exact Or.inl ⟨Or.inl (by
                  subst h
                  unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18Layout.as18End
                    AS18_EXTRA_WORDS AS18_TABLE_WORDS
                  have hlin : (lvl * 2 ^ AS18_BETA + cidx) * AS18_SLOT_WORDS < AS18_T * 2 ^ AS18_BETA * AS18_SLOT_WORDS := by
                    have h2 : lvl * 2 ^ AS18_BETA + cidx < AS18_T * 2 ^ AS18_BETA := by
                      have h3 : (lvl + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA := Nat.mul_le_mul_right _ hlvl_lt
                      rw [Nat.add_mul, one_mul] at h3; omega
                    exact Nat.mul_lt_mul_of_pos_right h2 (by unfold AS18_SLOT_WORDS AS18_BETA; decide)
                  omega), by subst h; unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS OFF_AS18_TOUR; omega⟩
              · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.diffVecAddr, AS18Layout.as18End, OFF_AS18_DIFF_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS, AS18_BETA] at h ⊢; omega), by simp only [InRange, AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_TOUR] at h ⊢; omega⟩
              · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.avgVecAddr, AS18Layout.as18End, OFF_AS18_AVG_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS, AS18_BETA] at h ⊢; omega), by simp only [InRange, AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, OFF_AS18_TOUR] at h ⊢; omega⟩
          obtain ⟨s28, r28, hpc28, hregs28, hmem28, hnorm28⟩ := run_as18_proj_norm al (c := diff)
            hk1 hstop hm (by omega) hMU_abs hD_bounds hdiff_b hpc27 hx1_27 hregs27
            (by rw [rdW_of_mem_eq hm27_25]; exact hinv25.hpos)
            (by rw [rdW_of_mem_eq hm27_25]; exact hinv25.hm_w)
            (fun w => by rw [rdW_of_mem_eq hm27_25]; exact hdiff25 w (Nat.zero_le _))
            (fun a b ha hb => (getS_eq_of_rdW_o (s2 := s) (a2 := al.bl.lay.muAddr a b) fun j hj => by
              rw [rdW_of_mem_eq hm27_25]
              exact hmem25_om _ (as18_muAddr_lt64 al ha hb hj)
                (oracleMod_disj_muAddr al ha hb hj)).trans (hMU a b ha hb))
            (fun j hj => (getS_eq_of_rdW_o (s2 := s) (a2 := al.bl.lay.dAddr j) fun t ht => by
              rw [rdW_of_mem_eq hm27_25]
              exact hmem25_om _ (as18_dAddr_lt64 al hj ht)
                (oracleMod_disj_dAddr al hj ht)).trans (hD j hj))
          -- 2637..2642: bi_cmp_s(NORM_ACC, BEST_NORM, 14) -> ret 2643
          obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := call_as18_get_base al hk1 (idx := 2637) (by omega) hpc28 dec_2637
            (pc_jal_bwd (idx := 2637) (off := 2094304) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs28
          have hregs29 := fpRegs_of_as18_get_base hr29 hregs28
          obtain ⟨s30, r30, hpc30, hm30, hx10_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
            (idx := 2638) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1952) (by omega) hpc29 dec_2638 (getReg_x0 _)
            (by decide) (by decide) (by decide)
          obtain ⟨s31, r31, hpc31, hm31, hx10_31, hr31⟩ := step_add_bv_o (regions := regions) (s := s30)
            (idx := 2639) (rd := .x10) (rs1 := .x28) (rs2 := .x10) (by omega) hpc30 dec_2639 (by decide)
          have hx10_31_val : s31.getReg .x10 = BitVec.ofNat 64 al.normAccAddr := by
            rw [hx10_31, hr30 .x28 (by decide), hx28_29, hx10_30, ← BitVec.ofNat_add]; rfl
          obtain ⟨s32, r32, hpc32, hm32, hx11_32, hr32⟩ := step_addi_nat_ex (regions := regions) (s := s31)
            (idx := 2640) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 128) (by omega) hpc31 dec_2640
            ((hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans hx28_29)) (by decide) (by decide) (by decide)
          obtain ⟨s33, r33, hpc33, hm33, hx12_33, hr33⟩ := step_addi_nat_ex (regions := regions) (s := s32)
            (idx := 2641) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc32 dec_2641 (getReg_x0 _)
            (by decide) (by decide) (by decide)
          obtain ⟨s34, r34, hpc34, hm34, hx1_34, hr34⟩ := step_jal_ex (regions := regions) (s := s33)
            (idx := 2642) (rd := .x1) (target := lbl_bi_cmp_s) (off := (2087308 : BitVec 21))
            (by omega) hpc33 dec_2642
            (pc_jal_bwd (idx := 2642) (off := 2087308) (target := lbl_bi_cmp_s) (by decide) (by decide) (by decide) (by decide))
            (by decide)
          have hm34_28 : s34.mem = s28.mem := hm34.trans (hm33.trans (hm32.trans (hm31.trans (hm30.trans hm29))))
          have hregs34 : FPRegs al.bl.lay s34 := FPRegs.of_sregs (fun r hr =>
            have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hr34 r hnr.1).trans ((hr33 r hnr.2.2.2).trans ((hr32 r hnr.2.2.1).trans
              ((hr31 r hnr.2.1).trans (hr30 r hnr.2.1))))) hregs29
          obtain ⟨s35, r35, hpc35, hm35, hr35, hx10_35⟩ := run_bi_cmp_s (regions := regions) (s := s34)
            (pa := al.normAccAddr) (pb := al.bestNormAddr) (L := 14) (ret := 2643)
            hbuf_na.toRead hbuf_bn.toRead (by decide) (by decide) (by decide) hpc34 hx1_34
            (by rw [hr34 .x10 (by decide), hr33 .x10 (by decide), hr32 .x10 (by decide), hx10_31_val])
            (by rw [hr34 .x11 (by decide), hr33 .x11 (by decide), hx11_32]; rfl)
            (by rw [hr34 .x12 (by decide), hx12_33])
          have hregs35 : FPRegs al.bl.lay s35 := FPRegs.of_sregs (fun r hr => hr35 r
            (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs34
          have hmem28_lvl : MemExcept s25 s35 (OrLvlMod al) := by
            have h1 : MemExcept s27 s28 (OrLvlMod al) := hmem28.mono fun a ha => by
              rcases ha with h|h|h|h|h|h|h|h|h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
                  exact ⟨mulsHdr_in_sb h, by unfold MulsHdr InRange at h; omega, by unfold MulsHdr InRange at h; omega⟩)))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by have := h.1; omega, h.2⟩))))))))))))))))
            exact (MemExcept.of_mem_eq hm27_25 _).trans (h1.trans (MemExcept.of_mem_eq (hm35.trans hm34_28) _))
          have hpn_disj_s25 : ∀ a < 2 ^ 64, ¬ ProjNormMod al a → rdW s35 a = rdW s25 a := fun a ha hnot => by
            rw [rdW_of_mem_eq (hm35.trans hm34_28), hmem28 a ha hnot, rdW_of_mem_eq hm27_25]
          have hinv35 : OracleMemInv al pos m gen_id st1 s35 := by
            have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
              unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                FPLayout.bBase FPLayout.tb; omega
            have htb_le : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
              unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                FPLayout.bBase FPLayout.tb FP_L_W; omega
            have hdisj_pn : ∀ a, al.as18Base ≤ a →
                (a < al.as18Base + 1952 ∧ a ≠ al.as18Base + 8 ∧ a ≠ al.as18Base + 96 ∧ a ≠ al.as18Base + 104 ∨
                 al.as18TableBase ≤ a) → ¬ ProjNormMod al a := by
              intro a ha1 ha2 hpn
              rcases hpn with h|h|h|h|h|h|h|h|h
              · simp only [OFF_AS18_RA_SUB] at h; rcases ha2 with ⟨_, hne, _, _⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · simp only [OFF_AS18_U] at h; rcases ha2 with ⟨_, _, hne, _⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · simp only [OFF_AS18_V] at h; rcases ha2 with ⟨_, _, _, hne⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · simp only [InRange, AS18Layout.normAccAddr, OFF_AS18_NORM_ACC, FP_L_W] at h; rcases ha2 with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, FP_L_W] at h; rcases ha2 with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, FP_L_W] at h; rcases ha2 with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, FP_L_W] at h; rcases ha2 with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
              · have hmh := mulsHdr_in_sb h; simp only [InRange] at hmh; omega
              · simp only [InRange] at h; omega
            refine ⟨?_, hinv25.hgen_pos, hinv25.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hpn_disj_s25 _ (as18_hdr_lt64 al (by decide))
                    (hdisj_pn _ (by omega) (Or.inl (by unfold OFF_AS18_GEN_ID; omega)))]; exact hinv25.hgen
            · rw [hpn_disj_s25 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
                    (hdisj_pn _ (by omega) (Or.inl (by unfold OFF_AS18_POS; omega)))]; exact hinv25.hpos
            · rw [hpn_disj_s25 _ (as18_hdr_lt64 al (by decide))
                    (hdisj_pn _ (by omega) (Or.inl (by unfold OFF_AS18_M; omega)))]; exact hinv25.hm_w
            · rw [hpn_disj_s25 _ (as18_hdr_lt64 al (by decide))
                    (hdisj_pn _ (by omega) (Or.inl (by unfold OFF_AS18_FOUND; omega)))]; exact hinv25.hfound
            · rw [getS_of_rdW_eq fun j hj => hpn_disj_s25 _
                (as18_bestNorm_lt64 al hj)
                (hdisj_pn _ (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)
                  (Or.inl (by simp only [AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at hj ⊢; omega)))]
              exact hinv25.hbestNorm
            · intro hf w
              rw [hpn_disj_s25 _ (as18_bestC_lt64 al (by omega))
                    (by have hbc_hi : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
                          unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
                            OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
                        have hsb_bc : al.bl.lay.sb + 256 ≤ al.bl.bestCAddr 0 := by
                          unfold BkzLayout.bestCAddr BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase
                            FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
                        have htb_bc : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.bestCAddr 0 := by
                          unfold BkzLayout.bestCAddr BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase
                            FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W; omega
                        rintro (h|h|h|h|h|h|h|h|h) <;>
                          try (simp only [BkzLayout.bestCAddr, AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, InRange] at h hbc_hi hsb_bc htb_bc; omega)
                        have hmh := mulsHdr_in_sb h; simp only [BkzLayout.bestCAddr, InRange] at hmh hsb_bc; omega)]
              exact hinv25.hbestC hf w
            · intro t' idx'
              rw [hpn_disj_s25 _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                    (hdisj_pn _ (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
                      (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr; omega)))]
              exact hinv25.htable_le t' idx'
            · intro t' idx'
              have hsg := hpn_disj_s25 _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                (hdisj_pn _ (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
                  (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr; omega)))
              have h := hinv25.htable_eq t' idx'
              cases htab' : st1.table t' idx' <;> rw [htab'] at h
              · rw [hsg]; exact h
              · refine ⟨by rw [hsg]; exact h.1, fun w => ?_, h.2.2⟩
                rw [hpn_disj_s25 _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                      (hdisj_pn _ (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
                        (Or.inr (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr; omega)))]
                exact h.2.1 w
          have havg35 : ∀ w : Fin m, rdW s35 (al.avgVecAddr w.val) = BitVec.ofInt 64 (avg w) := fun w => by
            rw [hpn_disj_s25 _ (as18_avgVec_lt64 al (by omega))
                  (by have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
                        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                          FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                          FPLayout.bBase FPLayout.tb; omega
                      have htb_le : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
                        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                          FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                          FPLayout.bBase FPLayout.tb FP_L_W; omega
                      rintro (h|h|h|h|h|h|h|h|h) <;>
                        try (simp only [AS18Layout.avgVecAddr, AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_AVG_VEC, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_NORM_ACC, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, InRange, AS18_BETA, FP_L_W] at h htb_le; omega)
                      have hmh := mulsHdr_in_sb h; simp only [AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC, InRange] at hmh; omega)]
            exact havg25 w (Nat.zero_le _)
          have hdiff35 : ∀ w : Fin m, rdW s35 (al.diffVecAddr w.val) = BitVec.ofInt 64 (diff w) := fun w => by
            rw [hpn_disj_s25 _ (as18_diffVec_lt64 al (by omega))
                  (by have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
                        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                          FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                          FPLayout.bBase FPLayout.tb; omega
                      have htb_le : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
                        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                          FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                          FPLayout.bBase FPLayout.tb FP_L_W; omega
                      rintro (h|h|h|h|h|h|h|h|h) <;>
                        try (simp only [AS18Layout.diffVecAddr, AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_DIFF_VEC, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_NORM_ACC, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, InRange, AS18_BETA, FP_L_W] at h htb_le; omega)
                      have hmh := mulsHdr_in_sb h; simp only [AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC, InRange] at hmh; omega)]
            exact hdiff25 w (Nat.zero_le _)
          have hnorm35 : getS s35 al.normAccAddr FP_L_W = as18ProjNorm MU D pos m diff := by
            rw [getS_of_mem_eq (hm35.trans hm34_28), hnorm28]
          have hx10_35_val : s35.getReg .x10 =
              if as18ProjNorm MU D pos m diff < st1.bestNorm then BitVec.ofInt 64 (-1)
              else if st1.bestNorm < as18ProjNorm MU D pos m diff then 1#64 else 0#64 := by
            rw [hx10_35, getS_of_mem_eq hm34_28, show (14 : Nat) = FP_L_W from rfl, hnorm28,
                ← getS_of_mem_eq hm35, hinv35.hbestNorm]
          have hr_pn : GuardedRunsLe regions s25 s35 2400000 2450000 := by
            have ha := (((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo r28)
            have hb := ((((((r29.thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
              (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
              (GuardedRunsLe.of_exact r34)).thenDo r35)
            exact (ha.thenDo hb).mono (by omega) (by omega)
          by_cases hlt : as18ProjNorm MU D pos m diff < st1.bestNorm
          · -- Strict improvement! x10 = -1, BGE x10, x0 NOT taken -> 2644..2658 -> 2659
            have hx10_neg : s35.getReg .x10 = BitVec.ofInt 64 (-1) := by rw [hx10_35_val, if_pos hlt]
            obtain ⟨s36, r36, hpc36, hm36, hr36⟩ := step_br_ex (regions := regions) (s := s35)
              (idx := 2643) (target := 2644) (by omega) hpc35 dec_2643 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
              (by dsimp only [execInstrBr]
                  rw [hx10_neg, getReg_x0, show (BitVec.ofInt 64 (-1)).slt 0#64 = true by decide, hpc35]
                  simp only [not_true_eq_false, ↓reduceIte]; rfl)
            have hregs36 : FPRegs al.bl.lay s36 := FPRegs.of_sregs (fun r _ => hr36 r) hregs35
            -- 2644..2649: bi_copy(BEST_NORM, NORM_ACC, 14) -> ret 2650
            obtain ⟨s37, r37, hpc37, hm37, hx28_37, hr37⟩ := call_as18_get_base al hk1 (idx := 2644) (by omega) hpc36 dec_2644
              (pc_jal_bwd (idx := 2644) (off := 2094276) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs36
            have hregs37 := fpRegs_of_as18_get_base hr37 hregs36
            obtain ⟨s38, r38, hpc38, hm38, hx10_38, hr38⟩ := step_addi_nat_ex (regions := regions) (s := s37)
              (idx := 2645) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 128) (by omega) hpc37 dec_2645
              hx28_37 (by decide) (by decide) (by decide)
            obtain ⟨s39, r39, hpc39, hm39, hx11_39, hr39⟩ := step_addi_nat_ex (regions := regions) (s := s38)
              (idx := 2646) (rd := .x11) (rs1 := .x0) (a := 0) (off := 1952) (by omega) hpc38 dec_2646 (getReg_x0 _)
              (by decide) (by decide) (by decide)
            obtain ⟨s40, r40, hpc40, hm40, hx11_40, hr40⟩ := step_add_bv_o (regions := regions) (s := s39)
              (idx := 2647) (rd := .x11) (rs1 := .x28) (rs2 := .x11) (by omega) hpc39 dec_2647 (by decide)
            have hx11_40_val : s40.getReg .x11 = BitVec.ofNat 64 al.normAccAddr := by
              rw [hx11_40, hr39 .x28 (by decide), hr38 .x28 (by decide), hx28_37, hx11_39, ← BitVec.ofNat_add]; rfl
            obtain ⟨s41, r41, hpc41, hm41, hx12_41, hr41⟩ := step_addi_nat_ex (regions := regions) (s := s40)
              (idx := 2648) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc40 dec_2648 (getReg_x0 _)
              (by decide) (by decide) (by decide)
            obtain ⟨s42, r42, hpc42, hm42, hx1_42, hr42⟩ := step_jal_ex (regions := regions) (s := s41)
              (idx := 2649) (rd := .x1) (target := lbl_bi_copy) (off := (2086952 : BitVec 21))
              (by omega) hpc41 dec_2649
              (pc_jal_bwd (idx := 2649) (off := 2086952) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide))
              (by decide)
            have hm42_35 : s42.mem = s35.mem := hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans (hm37.trans hm36)))))
            obtain ⟨s43, r43, hpc43, hr43, hmem43, hcp43⟩ := run_bi_copy_words (regions := regions) (s := s42)
              (dst := al.bestNormAddr) (src := al.normAccAddr) (L := 14) (ret := 2650)
              hbuf_bn hbuf_na.toRead
              (Or.inr (Or.inl (by simp only [AS18Layout.bestNormAddr, AS18Layout.normAccAddr, OFF_AS18_BEST_NORM, OFF_AS18_NORM_ACC, FP_L_W]; omega)))
              (by decide) (by decide) hpc42 hx1_42
              (by rw [hr42 .x10 (by decide), hr41 .x10 (by decide), hr40 .x10 (by decide), hr39 .x10 (by decide), hx10_38]; rfl)
              (by rw [hr42 .x11 (by decide), hr41 .x11 (by decide), hx11_40_val])
              (by rw [hr42 .x12 (by decide), hx12_41])
            have hregs43 : FPRegs al.bl.lay s43 := FPRegs.of_sregs (fun r hr =>
              have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              (hr43 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
                ((hr42 r hnr.1).trans ((hr41 r hnr.2.2.2).trans ((hr40 r hnr.2.2.1).trans
                  ((hr39 r hnr.2.2.1).trans (hr38 r hnr.2.1)))))) hregs37
            -- 2650..2652: FOUND := 1
            obtain ⟨s44, r44, hpc44, hm44, hx28_44, hr44⟩ := call_as18_get_base al hk1 (idx := 2650) (by omega) hpc43 dec_2650
              (pc_jal_bwd (idx := 2650) (off := 2094252) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs43
            have hregs44 := fpRegs_of_as18_get_base hr44 hregs43
            obtain ⟨s45, r45, hpc45, hm45, hx5_45, hr45⟩ := step_addi_nat_ex (regions := regions) (s := s44)
              (idx := 2651) (rd := .x5) (rs1 := .x0) (a := 0) (off := 1) (by omega) hpc44 dec_2651 (getReg_x0 _)
              (by decide) (by decide) (by decide)
            obtain ⟨s46, r46, hpc46, hwr46, hfr46, hr46⟩ := step_sd_ex (regions := regions) (s := s45)
              (idx := 2652) (addr := al.as18Base + 72) (by omega) hpc45 dec_2652
              (by rw [hr45 .x28 (by decide), hx28_44, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl,
                      bv64_add_sext12_nat (by decide)]) hw_fnd.1 hw_fnd.2.1 hw_fnd.2.2
            have hregs46 : FPRegs al.bl.lay s46 := FPRegs.of_sregs (fun r hr =>
              (hr46 r).trans (hr45 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs44
            -- 2653..2658: bi_copy(bestCAddr 0, diffVecAddr 0, m) -> ret 2659
            obtain ⟨s47, r47, hpc47, hm47, hx28_47, hr47⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2653) (by omega) hpc46 dec_2653
              (pc_jal_bwd (idx := 2653) (off := 2092320) (target := lbl_get_bkz_base) (by decide) (by decide) (by decide) (by decide)) hregs46
            have hregs47 : FPRegs al.bl.lay s47 := FPRegs.of_sregs (fun r hr => hr47 r
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs46
            obtain ⟨s48, r48, hpc48, hm48, hx10_48, hr48⟩ := step_addi_nat_ex (regions := regions) (s := s47)
              (idx := 2654) (rd := .x10) (rs1 := .x28) (a := al.bl.lay.sbEnd) (off := 336) (by omega) hpc47 dec_2654
              hx28_47 (by decide) (by decide) (by decide)
            have hregs48 : FPRegs al.bl.lay s48 := FPRegs.of_sregs (fun r hr =>
              hr48 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs47
            obtain ⟨s49, r49, hpc49, hm49, hx28_49, hr49⟩ := call_as18_get_base al hk1 (idx := 2655) (by omega) hpc48 dec_2655
              (pc_jal_bwd (idx := 2655) (off := 2094232) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs48
            have hregs49 := fpRegs_of_as18_get_base hr49 hregs48
            obtain ⟨s50, r50, hpc50, hm50, hx11_50, hr50⟩ := step_addi_nat_ex (regions := regions) (s := s49)
              (idx := 2656) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 640) (by omega) hpc49 dec_2656
              hx28_49 (by decide) (by decide) (by decide)
            obtain ⟨s51, r51, hpc51, hm51, hx12_51, hr51⟩ := step_ld_ex (regions := regions) (s := s50)
              (idx := 2657) (rd := .x12) (addr := al.as18Base + 64) (by omega) hpc50 dec_2657
              (by rw [hr50 .x28 (by decide), hx28_49, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl,
                      bv64_add_sext12_nat (by decide)]) hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
            obtain ⟨s52, r52, hpc52, hm52, hx1_52, hr52⟩ := step_jal_ex (regions := regions) (s := s51)
              (idx := 2658) (rd := .x1) (target := lbl_bi_copy) (off := (2086916 : BitVec 21))
              (by omega) hpc51 dec_2658
              (pc_jal_bwd (idx := 2658) (off := 2086916) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide))
              (by decide)
            have hm52_46 : s52.mem = s46.mem := hm52.trans (hm51.trans (hm50.trans (hm49.trans (hm48.trans hm47))))
            have hmem46_35 : MemExcept s35 s46 (fun a => InRange a al.bestNormAddr (al.bestNormAddr + 8 * FP_L_W) ∨
                a = al.as18Base + OFF_AS18_FOUND) :=
              MemExcept.trans (MemExcept.of_mem_eq hm42_35 _)
                (MemExcept.trans ((MemExcept.of_memOnlyIn_range hmem43).mono fun a ha => Or.inl ha)
                  (MemExcept.trans (MemExcept.of_mem_eq (hm45.trans hm44) _)
                    (fun a ha hnot => hfr46 a ha (fun heq => hnot (Or.inr (by subst heq; rfl))))))
            obtain ⟨s53, r53, hpc53, hr53, hmem53, hcp53⟩ := run_bi_copy_words (regions := regions) (s := s52)
              (dst := al.bl.bestCAddr 0) (src := al.diffVecAddr 0) (L := m) (ret := 2659)
              hbuf_bc hbuf_dv.toRead
              (Or.inr (Or.inl (by simp only [BkzLayout.bestCAddr, AS18Layout.diffVecAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_BEST_C, BKZ_EXTRA_WORDS, OFF_AS18_DIFF_VEC, AS18_BETA] at hm ⊢; omega)))
              (by omega) (by omega) hpc52 hx1_52
              (by rw [hr52 .x10 (by decide), hr51 .x10 (by decide), hr50 .x10 (by decide),
                      hr49 .x10 (by decide) (by decide) (by decide), hx10_48]; rfl)
              (by rw [hr52 .x11 (by decide), hr51 .x11 (by decide), hx11_50]; rfl)
              (by rw [hr52 .x12 (by decide), hx12_51, rdW_of_mem_eq (hm50.trans (hm49.trans (hm48.trans hm47))),
                      hmem46_35 _ (as18_hdr_lt64 al (by decide))
                        (by rintro (h|h) <;> simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, OFF_AS18_FOUND, FP_L_W] at h <;> omega),
                      show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hinv35.hm_w])
            have hregs53 : FPRegs al.bl.lay s53 := FPRegs.of_sregs (fun r hr =>
              have hnr : r ≠ .x1 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              (hr53 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
                ((hr52 r hnr.1).trans ((hr51 r hnr.2.2).trans (hr50 r hnr.2.1)))) hregs49
            have hmem53_35 : MemExcept s35 s53 (fun a => InRange a al.bestNormAddr (al.bestNormAddr + 8 * FP_L_W) ∨
                a = al.as18Base + OFF_AS18_FOUND ∨ InRange a (al.bl.bestCAddr 0) (al.bl.bestCAddr AS18_BETA)) :=
              (hmem46_35.mono fun a ha => by rcases ha with h|h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]).trans
                (MemExcept.trans (MemExcept.of_mem_eq hm52_46 _)
                  ((MemExcept.of_memOnlyIn_range hmem53).mono fun a ha =>
                    Or.inr (Or.inr (by simp only [InRange, BkzLayout.bestCAddr, AS18_BETA] at ha ⊢; omega))))
            have hmem53_lvl : MemExcept s25 s53 (OrLvlMod al) :=
              hmem28_lvl.trans (hmem53_35.mono fun a ha => by
                rcases ha with h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
            have hinv53 : OracleMemInv al pos m gen_id st2 s53 := by
              have hst2_eq : st2 = { st1 with found := true, bestNorm := as18ProjNorm MU D pos m diff, bestC := diff } := by
                dsimp only [st2]; rw [if_pos ⟨hnz, hlt⟩]
              rw [hst2_eq]
              have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
                unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
                  OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
              have hdisj_35 : ∀ a < 2 ^ 64, al.as18Base ≤ a →
                  (a < al.as18Base + 128 ∨ al.as18Base + 240 ≤ a) → a ≠ al.as18Base + 72 →
                  rdW s53 a = rdW s35 a := fun a ha hge hrg hne =>
                hmem53_35 a ha (by rintro (h|h|h)
                                   · simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at h; omega
                                   · exact hne h
                                   · simp only [InRange] at h; omega)
              refine ⟨?_, hinv35.hgen_pos, hinv35.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hdisj_35 _ (as18_hdr_lt64 al (by decide)) (by omega)
                      (Or.inl (by unfold OFF_AS18_GEN_ID; omega)) (by unfold OFF_AS18_GEN_ID; omega)]; exact hinv35.hgen
              · rw [hdisj_35 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by omega)
                      (Or.inl (by unfold OFF_AS18_POS; omega)) (by unfold OFF_AS18_POS; omega)]; exact hinv35.hpos
              · rw [hdisj_35 _ (as18_hdr_lt64 al (by decide)) (by omega)
                      (Or.inl (by unfold OFF_AS18_M; omega)) (by unfold OFF_AS18_M; omega)]; exact hinv35.hm_w
              · rw [hmem53.rdW_eq (as18_hdr_lt64 al (by decide))
                      (by simp only [BkzLayout.bestCAddr, OFF_AS18_FOUND] at hbc_lt ⊢; omega),
                    rdW_of_mem_eq hm52_46, show al.as18Base + OFF_AS18_FOUND = al.as18Base + 72 from rfl,
                    hwr46, hx5_45]; rfl
              · exact (getS_eq_of_rdW_o (s2 := s35) (a2 := al.normAccAddr) fun j hj => by
                  rw [hmem53.rdW_eq (as18_bestNorm_lt64 al hj)
                        (by simp only [AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, BkzLayout.bestCAddr] at hbc_lt ⊢; omega),
                      rdW_of_mem_eq hm52_46,
                      hfr46 _ (as18_bestNorm_lt64 al hj)
                        (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega),
                      rdW_of_mem_eq (hm45.trans hm44), hcp43 j hj, rdW_of_mem_eq hm42_35]).trans hnorm35
              · intro _ w
                have heq_bc : al.bl.bestCAddr w.val = al.bl.bestCAddr 0 + 8 * w.val := by
                  unfold BkzLayout.bestCAddr; ring
                have heq_dv : al.diffVecAddr 0 + 8 * w.val = al.diffVecAddr w.val := by
                  unfold AS18Layout.diffVecAddr; ring
                rw [heq_bc, hcp53 w.val w.isLt, rdW_of_mem_eq hm52_46, heq_dv,
                    hmem46_35 _ (as18_diffVec_lt64 al (by omega))
                      (by rintro (h|h) <;> simp only [InRange, AS18Layout.diffVecAddr, AS18Layout.bestNormAddr, OFF_AS18_DIFF_VEC, OFF_AS18_BEST_NORM, OFF_AS18_FOUND, FP_L_W] at h <;> omega)]
                exact hdiff35 w
              · intro t' idx'
                rw [hdisj_35 _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                      (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
                      (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
                      (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
                exact hinv35.htable_le t' idx'
              · intro t' idx'
                have hsg := hdisj_35 _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                  (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
                  (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
                  (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
                have h := hinv35.htable_eq t' idx'
                cases htab' : st1.table t' idx' <;> rw [htab'] at h
                · rw [hsg]; exact h
                · refine ⟨by rw [hsg]; exact h.1, fun w => ?_, h.2.2⟩
                  rw [hdisj_35 _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                        (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
                        (Or.inr (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
                        (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
                  exact h.2.1 w
            have havg53 : ∀ w : Fin m, rdW s53 (al.avgVecAddr w.val) = BitVec.ofInt 64 (avg w) := fun w => by
              rw [hmem53_35 _ (as18_avgVec_lt64 al (by omega))
                    (by have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
                          unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
                            OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
                        rintro (h|h|h) <;> simp only [InRange, AS18Layout.avgVecAddr, AS18Layout.bestNormAddr, OFF_AS18_AVG_VEC, OFF_AS18_BEST_NORM, OFF_AS18_FOUND, FP_L_W] at h <;> omega)]
              exact havg35 w
            have hr_upd : GuardedRunsLe regions s35 s53 1000 1100 := by
              have ha := (((((((GuardedRunsLe.of_exact r36).thenDo r37).thenDo (GuardedRunsLe.of_exact r38)).thenDo
                (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).thenDo
                (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo r43
              have hb := (((((r44.thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo
                r47).thenDo (GuardedRunsLe.of_exact r48)).thenDo r49).thenDo
                ((((GuardedRunsLe.of_exact r50).thenDo (GuardedRunsLe.of_exact r51)).thenDo
                  (GuardedRunsLe.of_exact r52)).thenDo r53)
              exact (ha.thenDo hb).mono (by omega) (by omega)
            exact ⟨s53, (hr_pn.thenDo hr_upd).mono (by omega) (by omega), hpc53, hregs53, hmem53_lvl, hinv53,
              by rw [hmem53_35 _ (as18_hdr_lt64 al (by decide))
                      (by have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
                            unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
                              OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
                          rintro (h|h|h) <;> simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, OFF_AS18_FOUND, OFF_AS18_LVL, FP_L_W] at h <;> omega),
                    hpn_disj_s25 _ (as18_hdr_lt64 al (by decide))
                      (by have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
                            unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                              FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                              FPLayout.bBase FPLayout.tb; omega
                          have htb_le : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
                            unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                              FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                              FPLayout.bBase FPLayout.tb FP_L_W; omega
                          rintro (h|h|h|h|h|h|h|h|h) <;>
                            try (simp only [AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_LVL, OFF_AS18_NORM_ACC, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, InRange, FP_L_W] at h htb_le; omega)
                          have hmh := mulsHdr_in_sb h; simp only [OFF_AS18_LVL, InRange] at hmh; omega),
                    hlvl25], havg53⟩
          · -- Not an improvement: x10 ∈ {0, 1}, BGE x10, x0 TAKEN -> 2659
            have hslt_f : (s35.getReg .x10).slt 0#64 = false := by
              rw [hx10_35_val, if_neg hlt]
              by_cases hgt : st1.bestNorm < as18ProjNorm MU D pos m diff
              · rw [if_pos hgt]; decide
              · rw [if_neg hgt]; decide
            obtain ⟨s36, r36, hpc36, hm36, hr36⟩ := step_br_ex (regions := regions) (s := s35)
              (idx := 2643) (target := 2659) (by omega) hpc35 dec_2643 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
              (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f, hpc35]
                  simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
                  exact congrArg s35.setPC (pc_branch_fwd (idx := 2643) (off := 64) (target := 2659) (by decide) (by decide)))
            have hst2_eq : st2 = st1 := by dsimp only [st2]; rw [if_neg (fun h => hlt h.2)]
            rw [hst2_eq]
            refine ⟨s36, (hr_pn.thenDo (GuardedRunsLe.of_exact r36)).mono (by omega) (by omega),
              hpc36, FPRegs.of_sregs (fun r _ => hr36 r) hregs35, hmem28_lvl.trans (MemExcept.of_mem_eq hm36 _),
              ?_, by rw [rdW_of_mem_eq hm36, hpn_disj_s25 _ (as18_hdr_lt64 al (by decide))
                      (by have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
                            unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                              FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                              FPLayout.bBase FPLayout.tb; omega
                          have htb_le : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
                            unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                              FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                              FPLayout.bBase FPLayout.tb FP_L_W; omega
                          rintro (h|h|h|h|h|h|h|h|h) <;>
                            try (simp only [AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_LVL, OFF_AS18_NORM_ACC, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, InRange, FP_L_W] at h htb_le; omega)
                          have hmh := mulsHdr_in_sb h; simp only [OFF_AS18_LVL, InRange] at hmh; omega),
                    hlvl25], fun w => by rw [rdW_of_mem_eq hm36]; exact havg35 w⟩
            refine ⟨by rw [rdW_of_mem_eq hm36]; exact hinv35.hgen, hinv35.hgen_pos, hinv35.hgen_lt,
              by rw [rdW_of_mem_eq hm36]; exact hinv35.hpos,
              by rw [rdW_of_mem_eq hm36]; exact hinv35.hm_w,
              by rw [rdW_of_mem_eq hm36]; exact hinv35.hfound,
              by rw [getS_of_mem_eq hm36]; exact hinv35.hbestNorm,
              fun hf w => by rw [rdW_of_mem_eq hm36]; exact hinv35.hbestC hf w,
              fun t' idx' => by rw [rdW_of_mem_eq hm36]; exact hinv35.htable_le t' idx',
              fun t' idx' => by
                have h := hinv35.htable_eq t' idx'
                cases htab' : st1.table t' idx' <;> rw [htab'] at h
                · rw [rdW_of_mem_eq hm36]; exact h
                · exact ⟨by rw [rdW_of_mem_eq hm36]; exact h.1,
                         fun w => by rw [rdW_of_mem_eq hm36]; exact h.2.1 w, h.2.2⟩⟩
        · -- diff = 0: x6 = 0, BEQ x6, x0 TAKEN -> 2659
          have hx6_eq0 : s25.getReg .x6 = 0#64 := hnz25.mpr ⟨rfl, fun w _ => by
            by_contra hne; exact hnz ⟨w, hne⟩⟩
          obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_br_ex (regions := regions) (s := s25)
            (idx := 2635) (target := 2659) (by omega) hpc25 dec_2635 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [hx6_eq0, getReg_x0, hpc25]
                simp only [beq_self_eq_true, ↓reduceIte]
                exact congrArg s25.setPC (pc_branch_fwd (idx := 2635) (off := 96) (target := 2659) (by decide) (by decide)))
          have hst2_eq : st2 = st1 := by dsimp only [st2]; rw [if_neg (fun h => hnz h.1)]
          rw [hst2_eq]
          refine ⟨s26, (GuardedRunsLe.of_exact r26).mono (by omega) (by omega),
            hpc26, FPRegs.of_sregs (fun r _ => hr26 r) hregs25, MemExcept.of_mem_eq hm26 _,
            ?_, by rw [rdW_of_mem_eq hm26]; exact hlvl25, fun w => by rw [rdW_of_mem_eq hm26]; exact havg25 w (Nat.zero_le _)⟩
          refine ⟨by rw [rdW_of_mem_eq hm26]; exact hinv25.hgen, hinv25.hgen_pos, hinv25.hgen_lt,
            by rw [rdW_of_mem_eq hm26]; exact hinv25.hpos,
            by rw [rdW_of_mem_eq hm26]; exact hinv25.hm_w,
            by rw [rdW_of_mem_eq hm26]; exact hinv25.hfound,
            by rw [getS_of_mem_eq hm26]; exact hinv25.hbestNorm,
            fun hf w => by rw [rdW_of_mem_eq hm26]; exact hinv25.hbestC hf w,
            fun t' idx' => by rw [rdW_of_mem_eq hm26]; exact hinv25.htable_le t' idx',
            fun t' idx' => by
              have h := hinv25.htable_eq t' idx'
              cases htab' : st1.table t' idx' <;> rw [htab'] at h
              · rw [rdW_of_mem_eq hm26]; exact h
              · exact ⟨by rw [rdW_of_mem_eq hm26]; exact h.1,
                       fun w => by rw [rdW_of_mem_eq hm26]; exact h.2.1 w, h.2.2⟩⟩
      -- 2659..2668: bi_copy(CUR_VEC, AVG_VEC, m); LVL += 1; J 2582 -> recurse with `ih`!
      obtain ⟨sJ, rJ, hpcJ, hregsJ, hmemJ, hinvJ, hlvlJ, havgJ⟩ := hjoin
      obtain ⟨s54, r54, hpc54, hm54, hx28_54, hr54⟩ := call_as18_get_base al hk1 (idx := 2659) (by omega) hpcJ dec_2659
        (pc_jal_bwd (idx := 2659) (off := 2094216) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregsJ
      have hregs54 := fpRegs_of_as18_get_base hr54 hregsJ
      obtain ⟨s55, r55, hpc55, hm55, hx10_55, hr55⟩ := step_addi_nat_ex (regions := regions) (s := s54)
        (idx := 2660) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 256) (by omega) hpc54 dec_2660
        hx28_54 (by decide) (by decide) (by decide)
      obtain ⟨s56, r56, hpc56, hm56, hx11_56, hr56⟩ := step_addi_nat_ex (regions := regions) (s := s55)
        (idx := 2661) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1024) (by omega) hpc55 dec_2661
        ((hr55 .x28 (by decide)).trans hx28_54) (by decide) (by decide) (by decide)
      obtain ⟨s57, r57, hpc57, hm57, hx12_57, hr57⟩ := step_ld_ex (regions := regions) (s := s56)
        (idx := 2662) (rd := .x12) (addr := al.as18Base + 64) (by omega) hpc56 dec_2662
        (by rw [hr56 .x28 (by decide), hr55 .x28 (by decide), hx28_54,
                show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
      obtain ⟨s58, r58, hpc58, hm58, hx1_58, hr58⟩ := step_jal_ex (regions := regions) (s := s57)
        (idx := 2663) (rd := .x1) (target := lbl_bi_copy) (off := (2086896 : BitVec 21))
        (by omega) hpc57 dec_2663
        (pc_jal_bwd (idx := 2663) (off := 2086896) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide))
        (by decide)
      have hm58_J : s58.mem = sJ.mem := hm58.trans (hm57.trans (hm56.trans (hm55.trans hm54)))
      obtain ⟨s59, r59, hpc59, hr59, hmem59, hcp59⟩ := run_bi_copy_words (regions := regions) (s := s58)
        (dst := al.curVecAddr 0) (src := al.avgVecAddr 0) (L := m) (ret := 2664)
        hbuf_cv hbuf_av.toRead
        (Or.inr (Or.inl (by simp only [AS18Layout.curVecAddr, AS18Layout.avgVecAddr, OFF_AS18_CUR_VEC, OFF_AS18_AVG_VEC, AS18_BETA] at hm ⊢; omega)))
        (by omega) (by omega) hpc58 hx1_58
        (by rw [hr58 .x10 (by decide), hr57 .x10 (by decide), hr56 .x10 (by decide), hx10_55]; rfl)
        (by rw [hr58 .x11 (by decide), hr57 .x11 (by decide), hx11_56]; rfl)
        (by rw [hr58 .x12 (by decide), hx12_57, rdW_of_mem_eq (hm56.trans (hm55.trans hm54)),
                show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hinvJ.hm_w])
      have hregs59 : FPRegs al.bl.lay s59 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr59 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hr58 r hnr.1).trans ((hr57 r hnr.2.2.2).trans ((hr56 r hnr.2.2.1).trans (hr55 r hnr.2.1))))) hregs54
      obtain ⟨s60, r60, hpc60, hm60, hx28_60, hr60⟩ := call_as18_get_base al hk1 (idx := 2664) (by omega) hpc59 dec_2664
        (pc_jal_bwd (idx := 2664) (off := 2094196) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs59
      have hregs60 := fpRegs_of_as18_get_base hr60 hregs59
      obtain ⟨s61, r61, hpc61, hm61, hx5_61, hr61⟩ := step_ld_ex (regions := regions) (s := s60)
        (idx := 2665) (rd := .x5) (addr := al.as18Base + 48) (by omega) hpc60 dec_2665
        (by rw [hx28_60, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
        hw_lvl.toRead.1 hw_lvl.toRead.2.1 hw_lvl.toRead.2.2 (by decide)
      have hx5_61_val : s61.getReg .x5 = BitVec.ofNat 64 lvl := by
        rw [hx5_61, rdW_of_mem_eq hm60,
            hmem59.rdW_eq (as18_hdr_lt64 al (by decide))
              (by unfold AS18Layout.curVecAddr OFF_AS18_CUR_VEC; omega),
            rdW_of_mem_eq hm58_J, show al.as18Base + 48 = al.as18Base + OFF_AS18_LVL from rfl, hlvlJ]
      obtain ⟨s62, r62, hpc62, hm62, hx5_62, hr62⟩ := step_addi_nat_ex (regions := regions) (s := s61)
        (idx := 2666) (rd := .x5) (rs1 := .x5) (a := lvl) (off := 1) (by omega) hpc61 dec_2666 hx5_61_val
        (by decide) (by decide) (by decide)
      obtain ⟨s63, r63, hpc63, hwr63, hfr63, hr63⟩ := step_sd_ex (regions := regions) (s := s62)
        (idx := 2667) (addr := al.as18Base + 48) (by omega) hpc62 dec_2667
        (by rw [hr62 .x28 (by decide), hr61 .x28 (by decide), hx28_60,
                show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
        hw_lvl.1 hw_lvl.2.1 hw_lvl.2.2
      obtain ⟨s64, r64, hpc64, hm64, hr64⟩ := step_j_ex (regions := regions) (s := s63)
        (idx := 2668) (target := 2582) (off := (2096808 : BitVec 21)) (by omega) hpc63 dec_2668
        (pc_jal_bwd (idx := 2668) (off := 2096808) (target := 2582) (by decide) (by decide) (by decide) (by decide))
      have hregs64 : FPRegs al.bl.lay s64 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr64 r).trans ((hr63 r).trans ((hr62 r hnr).trans (hr61 r hnr)))) hregs60
      have hmem64_J : MemExcept sJ s64 (fun a => InRange a (al.curVecAddr 0) (al.curVecAddr AS18_BETA) ∨
          a = al.as18Base + OFF_AS18_LVL) :=
        MemExcept.trans (MemExcept.of_mem_eq hm58_J _)
          (MemExcept.trans ((MemExcept.of_memOnlyIn_range hmem59).mono fun a ha =>
            Or.inl (by simp only [InRange, AS18Layout.curVecAddr, AS18_BETA] at ha ⊢; omega))
            (MemExcept.trans (MemExcept.of_mem_eq (hm62.trans (hm61.trans hm60)) _)
              (MemExcept.trans (fun a ha hnot => hfr63 a ha (fun heq => hnot (Or.inr (by subst heq; rfl))))
                (MemExcept.of_mem_eq hm64 _))))
      have hmem64_s : MemExcept s s64 (OrLvlMod al) := by
        have h1 : MemExcept s s25 (OrLvlMod al) := hmem25_s.mono fun a ha => by
          rcases ha with h|h|h|h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
                subst h; unfold InRange AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase
                  AS18Layout.as18End AS18_EXTRA_WORDS AS18_TABLE_WORDS
                have hlin : (lvl * 2 ^ AS18_BETA + cidx) * AS18_SLOT_WORDS < AS18_T * 2 ^ AS18_BETA * AS18_SLOT_WORDS := by
                  have h2 : lvl * 2 ^ AS18_BETA + cidx < AS18_T * 2 ^ AS18_BETA := by
                    have h3 : (lvl + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA := Nat.mul_le_mul_right _ hlvl_lt
                    rw [Nat.add_mul, one_mul] at h3; omega
                  exact Nat.mul_lt_mul_of_pos_right h2 (by unfold AS18_SLOT_WORDS AS18_BETA; decide)
                omega)))))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
        have h2 : MemExcept sJ s64 (OrLvlMod al) := hmem64_J.mono fun a ha => by
          rcases ha with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact Or.inr (Or.inl h)
        exact h1.trans (hmemJ.trans h2)
      have hinv64 : OracleMemInv al pos m gen_id st2 s64 := by
        have hdisj : ∀ a < 2 ^ 64, (a < al.as18Base + 256 ∨ al.as18Base + 640 ≤ a) → a ≠ al.as18Base + 48 →
            rdW s64 a = rdW sJ a := fun a ha hrg hne =>
          hmem64_J a ha (by rintro (h | h)
                            · simp only [InRange, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, AS18_BETA] at h; omega
                            · exact hne h)
        have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
          unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
            OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
        refine ⟨?_, hinvJ.hgen_pos, hinvJ.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdisj _ (as18_hdr_lt64 al (by decide)) (Or.inl (by unfold OFF_AS18_GEN_ID; omega)) (by unfold OFF_AS18_GEN_ID; omega)]; exact hinvJ.hgen
        · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (Or.inl (by unfold OFF_AS18_POS; omega)) (by unfold OFF_AS18_POS; omega)]; exact hinvJ.hpos
        · rw [hdisj _ (as18_hdr_lt64 al (by decide)) (Or.inl (by unfold OFF_AS18_M; omega)) (by unfold OFF_AS18_M; omega)]; exact hinvJ.hm_w
        · rw [hdisj _ (as18_hdr_lt64 al (by decide)) (Or.inl (by unfold OFF_AS18_FOUND; omega)) (by unfold OFF_AS18_FOUND; omega)]; exact hinvJ.hfound
        · rw [getS_of_rdW_eq fun j hj => hdisj _ (as18_bestNorm_lt64 al hj)
            (Or.inl (by simp only [AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at hj ⊢; omega))
            (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)]; exact hinvJ.hbestNorm
        · intro hf w
          rw [hdisj _ (as18_bestC_lt64 al (by omega))
                (Or.inl (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega))
                (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega)]; exact hinvJ.hbestC hf w
        · intro t' idx'
          rw [hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
                (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
                (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
          exact hinvJ.htable_le t' idx'
        · intro t' idx'
          have hsg := hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
            (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
            (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
          have h := hinvJ.htable_eq t' idx'
          cases htab' : st2.table t' idx' <;> rw [htab'] at h
          · rw [hsg]; exact h
          · refine ⟨by rw [hsg]; exact h.1, fun w => ?_, h.2.2⟩
            rw [hdisj _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                  (Or.inr (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
                  (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
            exact h.2.1 w
      have hcur64 : ∀ w : Fin m, rdW s64 (al.curVecAddr w.val) = BitVec.ofInt 64 (avg w) := fun w => by
        rw [rdW_of_mem_eq hm64,
            hfr63 _ (as18_curVec_lt64 al (by omega))
              (by unfold AS18Layout.curVecAddr OFF_AS18_CUR_VEC; omega),
            rdW_of_mem_eq (hm62.trans (hm61.trans hm60))]
        have heq_c : al.curVecAddr w.val = al.curVecAddr 0 + 8 * w.val := by unfold AS18Layout.curVecAddr; ring
        have heq_a : al.avgVecAddr 0 + 8 * w.val = al.avgVecAddr w.val := by unfold AS18Layout.avgVecAddr; ring
        rw [heq_c, hcp59 w.val w.isLt, rdW_of_mem_eq hm58_J, heq_a]; exact havgJ w
      have hmem64_om : MemExcept s s64 (OracleMod al) := hmem64_s.mono fun _ h => orLvlMod_subset_oracleMod al h
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hinvf⟩ := ih st2 avg s64 (by omega) havg_b hpc64 hregs64 hinv64
        (by rw [rdW_of_mem_eq hm64, show al.as18Base + OFF_AS18_LVL = al.as18Base + 48 from rfl, hwr63, hx5_62]
            congr 1; simp only [lvl, AS18_T] at *; omega)
        hcur64
        (fun a b ha hb => by
          rw [getS_of_rdW_eq fun j hj => hmem64_om _
            (as18_muAddr_lt64 al ha hb hj)
            (oracleMod_disj_muAddr al ha hb hj)]
          exact hMU a b ha hb)
        (fun j hj => by
          rw [getS_of_rdW_eq fun t ht => hmem64_om _
            (as18_dAddr_lt64 al hj ht)
            (oracleMod_disj_dAddr al hj ht)]
          exact hD j hj)
      have hr_mid : GuardedRunsLe regions s19 s25 800 850 :=
        ((((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo
          (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
          (GuardedRunsLe.of_exact r24)).thenDo r25).mono (by omega) (by omega)
      have hr_post : GuardedRunsLe regions sJ s64 600 650 :=
        ((((((r54.thenDo (GuardedRunsLe.of_exact r55)).thenDo (GuardedRunsLe.of_exact r56)).thenDo
          (GuardedRunsLe.of_exact r57)).thenDo (GuardedRunsLe.of_exact r58)).thenDo r59).thenDo
          ((((r60.thenDo (GuardedRunsLe.of_exact r61)).thenDo (GuardedRunsLe.of_exact r62)).thenDo
            (GuardedRunsLe.of_exact r63)).thenDo (GuardedRunsLe.of_exact r64))).mono (by omega) (by omega)
      refine ⟨sf, ((((hr_pre.thenDo hr_mid).thenDo rJ).thenDo hr_post).thenDo rf).mono
        (by unfold cyOrLvlStep; omega) (by unfold cyOrLvlStep; omega),
        hpcf, hregsf, hmem64_s.trans hmemf, ?_⟩
      unfold oraclePush; rw [dif_pos hlvl_lt]
      change OracleMemInv al pos m gen_id (match st.table tFin iFin with | _ => _) sf
      rw [htab]; exact hinvf

-- =====================================================================
-- 3. `or_samp_lp_spec` (`2570..2677` → `2678`): `K = 2^114` Sample Loop
-- =====================================================================

/-- Memory modified by `or_samp_lp`: `OrLvlMod`, `KlMod`, `SAMPLE_LO`, `SAMPLE_HI`. -/
def OrSampMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  OrLvlMod al a ∨ KlMod al a ∨ a = al.as18Base + OFF_AS18_SAMPLE_LO ∨ a = al.as18Base + OFF_AS18_SAMPLE_HI

private theorem orSampMod_subset_oracleMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : OrSampMod al a) : OracleMod al a := by
  have h1 : al.as18Base + 8 * AS18_HDR_WORDS ≤ al.as18End := by
    unfold AS18Layout.as18End AS18_EXTRA_WORDS; omega
  rcases h with h | h | h | h
  · exact orLvlMod_subset_oracleMod al h
  · rcases h with h|h|h|h|h|h|h|h|h
    · exact Or.inl ⟨Or.inl (by subst h; simp only [InRange, OFF_AS18_RA_SUB, AS18_HDR_WORDS] at h1 ⊢; omega), by subst h; unfold OFF_AS18_RA_SUB OFF_AS18_TOUR; omega⟩
    · exact Or.inl ⟨Or.inl (by subst h; simp only [InRange, OFF_AS18_U, AS18_HDR_WORDS] at h1 ⊢; omega), by subst h; unfold OFF_AS18_U OFF_AS18_TOUR; omega⟩
    · exact Or.inl ⟨Or.inl (by subst h; simp only [InRange, OFF_AS18_V, AS18_HDR_WORDS] at h1 ⊢; omega), by subst h; unfold OFF_AS18_V OFF_AS18_TOUR; omega⟩
    · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, AS18_BETA, AS18_HDR_WORDS] at h h1 ⊢; omega), by simp only [InRange, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, OFF_AS18_TOUR] at h ⊢; omega⟩
    · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.expBufAddr, OFF_AS18_EXP_BUF, AS18_HDR_WORDS] at h h1 ⊢; omega), by simp only [InRange, AS18Layout.expBufAddr, OFF_AS18_EXP_BUF, OFF_AS18_TOUR] at h ⊢; omega⟩
    · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, FP_L_W, AS18_HDR_WORDS] at h h1 ⊢; omega), by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, OFF_AS18_TOUR] at h ⊢; omega⟩
    · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, FP_L_W, AS18_HDR_WORDS] at h h1 ⊢; omega), by simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, OFF_AS18_TOUR] at h ⊢; omega⟩
    · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, FP_L_W, AS18_HDR_WORDS] at h h1 ⊢; omega), by simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, OFF_AS18_TOUR] at h ⊢; omega⟩
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl ⟨Or.inl (by subst h; simp only [InRange, OFF_AS18_SAMPLE_LO, AS18_HDR_WORDS] at h1 ⊢; omega), by subst h; unfold OFF_AS18_SAMPLE_LO OFF_AS18_TOUR; omega⟩
  · exact Or.inl ⟨Or.inl (by subst h; simp only [InRange, OFF_AS18_SAMPLE_HI, AS18_HDR_WORDS] at h1 ⊢; omega), by subst h; unfold OFF_AS18_SAMPLE_HI OFF_AS18_TOUR; omega⟩

private theorem klMod_disj_inv {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {pos m gen_id : Nat} (hm : m ≤ AS18_BETA) {st : OracleState m} {s s' : State}
    (hinv : OracleMemInv al pos m gen_id st s) (hmem : MemExcept s s' (KlMod al)) :
    OracleMemInv al pos m gen_id st s' := by
  have hlt_as18 := al.has18_lt
  have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
      FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      FPLayout.bBase FPLayout.tb; omega
  have htb_le : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
      FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      FPLayout.bBase FPLayout.tb FP_L_W; omega
  have hdisj_as18 : ∀ a < 2 ^ 64, al.as18Base ≤ a →
      (a < al.as18Base + 256 ∧ a ≠ al.as18Base + 8 ∧ a ≠ al.as18Base + 96 ∧ a ≠ al.as18Base + 104 ∨
       al.as18TableBase ≤ a) → rdW s' a = rdW s a := fun a ha hge hrg =>
    hmem a ha (by
      rintro (h|h|h|h|h|h|h|h|h)
      · simp only [OFF_AS18_RA_SUB] at h; rcases hrg with ⟨_, hne, _, _⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [OFF_AS18_U] at h; rcases hrg with ⟨_, _, hne, _⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [OFF_AS18_V] at h; rcases hrg with ⟨_, _, _, hne⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [InRange, AS18Layout.curVecAddr, OFF_AS18_CUR_VEC, AS18_BETA] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [InRange, AS18Layout.expBufAddr, OFF_AS18_EXP_BUF] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
      · simp only [InRange] at h; omega)
  refine ⟨?_, hinv.hgen_pos, hinv.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdisj_as18 _ (by simp only [AS18Layout.as18Base, OFF_AS18_GEN_ID, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by omega)
          (Or.inl (by unfold OFF_AS18_GEN_ID; omega))]; exact hinv.hgen
  · rw [hdisj_as18 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by omega)
          (Or.inl (by unfold OFF_AS18_POS; omega))]; exact hinv.hpos
  · rw [hdisj_as18 _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by omega)
          (Or.inl (by unfold OFF_AS18_M; omega))]; exact hinv.hm_w
  · rw [hdisj_as18 _ (by simp only [AS18Layout.as18Base, OFF_AS18_FOUND, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by omega)
          (Or.inl (by unfold OFF_AS18_FOUND; omega))]; exact hinv.hfound
  · rw [getS_of_rdW_eq fun j hj => hdisj_as18 _
      (as18_bestNorm_lt64 al hj)
      (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)
      (Or.inl (by simp only [AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at hj ⊢; omega))]; exact hinv.hbestNorm
  · intro hf w
    have hbc_lt : al.bl.bestCAddr w.val < al.as18Base := by
      simp only [AS18Layout.as18Base, BkzLayout.bestCAddr, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_BEST_C, BKZ_EXTRA_WORDS, AS18_BETA] at *; omega
    have hsb_bc : al.bl.lay.sb + 256 ≤ al.bl.bestCAddr w.val := by
      unfold BkzLayout.bestCAddr BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
        FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
    have htb_bc : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.bestCAddr w.val := by
      unfold BkzLayout.bestCAddr BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
        FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W; omega
    rw [hmem _ (as18_bestC_lt64 al (by omega))
          (by rintro (h|h|h|h|h|h|h|h|h) <;>
                ((try simp only [AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, InRange] at h); omega))]
    exact hinv.hbestC hf w
  · intro t' idx'
    rw [hdisj_as18 _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
          (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
          (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr; omega))]
    exact hinv.htable_le t' idx'
  · intro t' idx'
    have hsg := hdisj_as18 _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
      (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
      (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr; omega))
    have h := hinv.htable_eq t' idx'
    cases htab' : st.table t' idx' <;> rw [htab'] at h
    · rw [hsg]; exact h
    · refine ⟨by rw [hsg]; exact h.1, fun w => ?_, h.2.2⟩
      rw [hdisj_as18 _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
            (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
            (Or.inr (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr; omega))]
      exact h.2.1 w

private theorem klMod_disj_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 56 ∨ off = 64 ∨
            (1920 ≤ off ∧ off < 1952)) :
    ¬ KlMod al (al.as18Base + off) := by
  have hsb : al.bl.lay.sb + 256 ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
      FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      FPLayout.bBase FPLayout.tb; omega
  have htb : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
      FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      FPLayout.bBase FPLayout.tb FP_L_W; omega
  rintro (h|h|h|h|h|h|h|h|h) <;>
    (simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr,
      AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V,
      OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2,
      FP_L_W, AS18_BETA] at h; rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨_, _⟩ <;> omega)

/-- Cycle bound per sample of `or_samp_lp` (`Klein` + `28`-level streaming push). -/
def cyOrSampStep (m : Nat) : Nat := cyKlein m + AS18_T * cyOrLvlStep + 200

theorem or_samp_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {MU : Nat → Nat → Int} {pi_over_s2 pos m gen_id : Nat}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ AS18_BETA)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hD_bounds : ∀ j < k, 0 ≤ D j ∧ D j < (2 : Int) ^ 600) :
    ∀ (rem : Nat) (hi lo : Nat) (st : OracleState m) (s : State),
      lo < 2 ^ 64 →
      hi * 2 ^ 64 + lo + rem = AS18_ORACLE_K →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_samp_lp) →
      FPRegs al.bl.lay s →
      OracleMemInv al pos m gen_id st s →
      rdW s (al.as18Base + OFF_AS18_SAMPLE_LO) = BitVec.ofNat 64 lo →
      rdW s (al.as18Base + OFF_AS18_SAMPLE_HI) = BitVec.ofNat 64 hi →
      getU s al.piOverS2Addr 4 = pi_over_s2 →
      (∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) →
      RandSpec regions s (30 + rem * cyOrSampStep m) (35 + rem * cyOrSampStep m)
        (oracleLadder D MU pi_over_s2 pos m hm rem st)
        (fun stf sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lad_next) ∧
          FPRegs al.bl.lay sf ∧
          MemExcept s sf (OrSampMod al) ∧
          OracleMemInv al pos m gen_id stf sf) := by
  have hlt_as18 := al.has18_lt
  have hw_lo  := al.hdr_word_ok (w := 4) (by unfold AS18_HDR_WORDS; omega)
  have hw_hi  := al.hdr_word_ok (w := 5) (by unfold AS18_HDR_WORDS; omega)
  have hw_lvl := al.hdr_word_ok (w := 6) (by unfold AS18_HDR_WORDS; omega)
  have hMU_420 : ∀ a b, a < k → b < a → |MU a b| < (2 : Int) ^ 420 := fun a b ha hb =>
    lt_of_le_of_lt (hMU_abs a b ha hb) (two_pow_lt_int_o (by decide))
  have hD_nn : ∀ u < m, 0 ≤ D (pos + u) := fun u hu => (hD_bounds (pos + u) (by omega)).1
  have hD_lt : ∀ u < m, D (pos + u) < (2 : Int) ^ (64 * FP_L_W - 1) := fun u hu =>
    lt_trans (hD_bounds (pos + u) (by omega)).2 (two_pow_lt_int_o (by decide))
  intro rem
  induction rem with
  | zero =>
    intro hi lo st s hlo_lt hsum hpc hregs hinv hlo hhi _ _ _
    have hhi_eq : hi = 2 ^ 50 := by
      have hK : AS18_ORACLE_K = 2 ^ 50 * 2 ^ 64 := by unfold AS18_ORACLE_K AS18_ORACLE_K_SHIFT; ring
      omega
    have hlo_eq : lo = 0 := by
      have hK : AS18_ORACLE_K = 2 ^ 50 * 2 ^ 64 := by unfold AS18_ORACLE_K AS18_ORACLE_K_SHIFT; ring
      omega
    subst hhi_eq; subst hlo_eq
    -- 2570..2578: hi = 2^50, lo = 0 -> BLTU not taken, BNE not taken, BGEU taken -> 2678!
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2570) (by omega) hpc dec_2570
      (pc_jal_bwd (idx := 2570) (off := 2094572) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2571) (rd := .x5) (addr := al.as18Base + 40) (by omega) hpc1 dec_2571
      (by rw [hx28_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hw_hi.toRead.1 hw_hi.toRead.2.1 hw_hi.toRead.2.2 (by decide)
    have hx5_2_val : s2.getReg .x5 = BitVec.ofNat 64 (2 ^ 50) := by
      rw [hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 40 = al.as18Base + OFF_AS18_SAMPLE_HI from rfl, hhi]
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2572) (rd := .x6) (rs1 := .x0) (a := 0) (off := 1) (by omega) hpc2 dec_2572 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_slli_bv_o (regions := regions) (s := s3)
      (idx := 2573) (rd := .x6) (rs1 := .x6) (sh := 50) (by omega) hpc3 dec_2573 (by decide)
    have hx6_4_val : s4.getReg .x6 = BitVec.ofNat 64 (2 ^ 50) := by rw [hx6_4, hx6_3]; decide
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (2 ^ 50) :=
      (hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2_val)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 2574) (target := 2575) (by omega) hpc4 dec_2574 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_4, hx6_4_val, bv64_ult_false_of_ge (by decide) (by decide), hpc4]
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_br_ex (regions := regions) (s := s5)
      (idx := 2575) (target := 2576) (by omega) hpc5 dec_2575 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hr5 .x5, hr5 .x6, hx5_4, hx6_4_val, hpc5]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl)
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr6 .x28).trans ((hr5 .x28).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans
        ((hr2 .x28 (by decide)).trans hx28_1))))
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 2576) (rd := .x5) (addr := al.as18Base + 32) (by omega) hpc6 dec_2576
      (by rw [hx28_6, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lo.toRead.1 hw_lo.toRead.2.1 hw_lo.toRead.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7)
      (idx := 2577) (rd := .x6) (rs1 := .x0) (a := 0) (off := 0) (by omega) hpc7 dec_2577 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 2578) (target := 2678) (by omega) hpc8 dec_2578 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr8 .x5 (by decide), hx5_7, rdW_of_mem_eq hm6_s, show al.as18Base + 32 = al.as18Base + OFF_AS18_SAMPLE_LO from rfl,
              hlo, hx6_8, show (0 + 0 : Nat) = 0 by decide, bv64_ult_false_of_ge (by decide) (by decide), hpc8]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s8.setPC (pc_branch_fwd (idx := 2578) (off := 400) (target := 2678) (by decide) (by decide)))
    have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans hm6_s))
    have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr9 r).trans ((hr8 r hnr.2).trans ((hr7 r hnr.1).trans ((hr6 r).trans ((hr5 r).trans
        ((hr4 r hnr.2).trans ((hr3 r hnr.2).trans (hr2 r hnr.1)))))))) hregs1
    have hdet : GuardedRunsLe regions s s9 30 35 :=
      ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by decide) (by decide)
    unfold oracleLadder
    exact (hdet.toRandSpec.map (fun _ => st)).weaken (by omega) (by omega) fun a sf ⟨_, hst_eq, hsf⟩ => by
      subst hst_eq; subst hsf
      refine ⟨hpc9, hregs9, MemExcept.of_mem_eq hm9_s _, ?_⟩
      exact klMod_disj_inv al hm hinv (MemExcept.of_mem_eq hm9_s _)
  | succ rem ih =>
    intro hi lo st s hlo_lt hsum hpc hregs hinv hlo hhi hpi hMU hD
    have hhi_lt : hi < 2 ^ 50 := by
      have hK : AS18_ORACLE_K = 2 ^ 50 * 2 ^ 64 := by unfold AS18_ORACLE_K AS18_ORACLE_K_SHIFT; ring
      omega
    -- 2570..2574: hi < 2^50 -> BLTU taken -> 2579 (lbl_or_samp_body)
    obtain ⟨s1, r1, hpc1, hm1_eq, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2570) (by omega) hpc dec_2570
      (pc_jal_bwd (idx := 2570) (off := 2094572) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2571) (rd := .x5) (addr := al.as18Base + 40) (by omega) hpc1 dec_2571
      (by rw [hx28_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hw_hi.toRead.1 hw_hi.toRead.2.1 hw_hi.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2572) (rd := .x6) (rs1 := .x0) (a := 0) (off := 1) (by omega) hpc2 dec_2572 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_slli_bv_o (regions := regions) (s := s3)
      (idx := 2573) (rd := .x6) (rs1 := .x6) (sh := 50) (by omega) hpc3 dec_2573 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 2574) (target := 2579) (by omega) hpc4 dec_2574 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1_eq,
              show al.as18Base + 40 = al.as18Base + OFF_AS18_SAMPLE_HI from rfl, hhi,
              hx6_4, hx6_3, show (BitVec.ofNat 64 (0 + 1) <<< BitVec.toNat (50 : BitVec 6)) = BitVec.ofNat 64 (2 ^ 50) by decide,
              bv64_ult_true_of_lt hhi_lt (by decide), hpc4]
          simp only [↓reduceIte]
          exact congrArg s4.setPC (pc_branch_fwd (idx := 2574) (off := 20) (target := 2579) (by decide) (by decide)))
    -- 2579: JAL x1, as18_klein_sample (ret = 2580)
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
      (idx := 2579) (rd := .x1) (target := lbl_as18_klein_sample) (off := (2095416 : BitVec 21))
      (by omega) hpc5 dec_2579
      (pc_jal_bwd (idx := 2579) (off := 2095416) (target := lbl_as18_klein_sample) (by decide) (by decide) (by decide) (by decide))
      (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1_eq))))
    have hregs6 : FPRegs al.bl.lay s6 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr6 r hnr.1).trans ((hr5 r).trans ((hr4 r hnr.2.2).trans ((hr3 r hnr.2.2).trans (hr2 r hnr.2.1))))) hregs1
    have hr_pre : GuardedRunsLe regions s s6 18 20 :=
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).mono (by decide) (by decide)
    -- Call `run_as18_klein_sample`!
    have hkl := run_as18_klein_sample al (pi_over_s2 := pi_over_s2) (ret := 2580)
      hk1 hstop hm1 hm (by decide) hD_nn hD_lt hMU_abs hpc6 hx1_6 hregs6
      (by rw [rdW_of_mem_eq hm6_s]; exact hinv.hpos)
      (by rw [rdW_of_mem_eq hm6_s]; exact hinv.hm_w)
      (by rw [getU_of_mem_eq hm6_s]; exact hpi)
      (fun u hu => by rw [getS_of_mem_eq hm6_s]; exact hD (pos + u) (by omega))
      (fun a b ha hb => by rw [getS_of_mem_eq hm6_s]; exact hMU a b ha hb)
    have hkl_full := hr_pre.thenRand hkl
    -- Bind continuation: 2580..2581 (LVL := 0) + or_lvl_lp_spec + 2669..2677 (128-bit inc) + ih!
    unfold oracleLadder
    refine (hkl_full.bind (S2 := 30 + rem * cyOrSampStep m + (AS18_T * cyOrLvlStep + 100))
      (C2 := 35 + rem * cyOrSampStep m + (AS18_T * cyOrLvlStep + 100))
      (comp2 := fun x => oracleLadder D MU pi_over_s2 pos m hm rem (oraclePush D MU pos m hm AS18_T st x))
      (Post2 := fun _ stf sf => sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lad_next) ∧
          FPRegs al.bl.lay sf ∧ MemExcept s sf (OrSampMod al) ∧ OracleMemInv al pos m gen_id stf sf)
      ?_).weaken (by unfold cyOrSampStep; rw [Nat.succ_mul]; omega) (by unfold cyOrSampStep; rw [Nat.succ_mul]; omega)
      (fun stf sf ⟨_, h⟩ => h)
    intro x sK ⟨hpcK, hregsK, hmemK, hcurK, habsK⟩
    have hmemK_s : MemExcept s sK (KlMod al) := (MemExcept.of_mem_eq hm6_s _).trans hmemK
    have hinvK : OracleMemInv al pos m gen_id st sK := klMod_disj_inv al hm hinv hmemK_s
    have hcurK_60 : ∀ w : Fin m, |x w| ≤ (2 : Int) ^ 60 := fun w => by
      have h1 := habsK w
      have hpow : (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val) ≤ (2 : Int) ^ 60 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by decide) (by simp only [AS18_BETA] at hm; omega)
      exact h1.trans hpow
    -- 2580..2581: LVL := 0
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := call_as18_get_base al hk1 (idx := 2580) (by omega) hpcK dec_2580
      (pc_jal_bwd (idx := 2580) (off := 2094532) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregsK
    have hregs7 := fpRegs_of_as18_get_base hr7 hregsK
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
      (idx := 2581) (addr := al.as18Base + 48) (by omega) hpc7 dec_2581
      (by rw [hx28_7, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lvl.1 hw_lvl.2.1 hw_lvl.2.2
    have hregs8 : FPRegs al.bl.lay s8 := FPRegs.of_sregs (fun r _ => hr8 r) hregs7
    have hmem8_K : MemExcept sK s8 (fun a => a = al.as18Base + OFF_AS18_LVL) :=
      (MemExcept.of_mem_eq hm7 _).trans fun a ha hnot => hfr8 a ha (fun heq => hnot (by subst heq; rfl))
    have hmem8_om : MemExcept s s8 (OracleMod al) :=
      (hmemK_s.mono fun _ h => orSampMod_subset_oracleMod al (Or.inr (Or.inl h))).trans
        (hmem8_K.mono fun a ha => orLvlMod_subset_oracleMod al (Or.inr (Or.inl ha)))
    have hinv8 : OracleMemInv al pos m gen_id st s8 := by
      have hdisj : ∀ a < 2 ^ 64, a ≠ al.as18Base + 48 → rdW s8 a = rdW sK a := fun a ha hne =>
        hmem8_K a ha hne
      have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
          OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
      refine ⟨?_, hinvK.hgen_pos, hinvK.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_GEN_ID, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_GEN_ID; omega)]; exact hinvK.hgen
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_POS; omega)]; exact hinvK.hpos
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_M; omega)]; exact hinvK.hm_w
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_FOUND, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_FOUND; omega)]; exact hinvK.hfound
      · rw [getS_of_rdW_eq fun j hj => hdisj _ (as18_bestNorm_lt64 al hj)
          (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)]; exact hinvK.hbestNorm
      · intro hf w
        rw [hdisj _ (as18_bestC_lt64 al (by omega))
              (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega)]; exact hinvK.hbestC hf w
      · intro t' idx'
        rw [hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
        exact hinvK.htable_le t' idx'
      · intro t' idx'
        have hsg := hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
          (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
        have h := hinvK.htable_eq t' idx'
        cases htab' : st.table t' idx' <;> rw [htab'] at h
        · rw [hsg]; exact h
        · refine ⟨by rw [hsg]; exact h.1, fun w => ?_, h.2.2⟩
          rw [hdisj _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
          exact h.2.1 w
    -- 2582..2668: or_lvl_lp_spec -> 2669
    obtain ⟨s9, r9, hpc9, hregs9, hmem9, hinv9⟩ := or_lvl_lp_spec al hk1 hstop hm hMU_420 hD_bounds
      AS18_T st x s8 le_rfl hcurK_60 hpc8 hregs8 hinv8
      (by rw [show al.as18Base + OFF_AS18_LVL = al.as18Base + 48 from rfl, hwr8, getReg_x0]; rfl)
      (fun w => by
        rw [hmem8_K _ (as18_curVec_lt64 al (by omega))
              (by unfold AS18Layout.curVecAddr OFF_AS18_CUR_VEC OFF_AS18_LVL; omega)]
        exact hcurK w)
      (fun a b ha hb => by
        rw [getS_of_rdW_eq fun j hj => hmem8_om _
          (as18_muAddr_lt64 al ha hb hj)
          (oracleMod_disj_muAddr al ha hb hj)]
        exact hMU a b ha hb)
      (fun j hj => by
        rw [getS_of_rdW_eq fun t ht => hmem8_om _
          (as18_dAddr_lt64 al hj ht)
          (oracleMod_disj_dAddr al hj ht)]
        exact hD j hj)
    have hmem9_s : MemExcept s s9 (fun a => OrLvlMod al a ∨ KlMod al a) :=
      (hmemK_s.mono fun _ h => Or.inr h).trans
        ((hmem8_K.mono fun _ h => Or.inl (Or.inr (Or.inl h))).trans (hmem9.mono fun _ h => Or.inl h))
    -- 2669..2677: 128-bit increment `(hi, lo) → (hi', lo')` -> 2570
    let lo' := (lo + 1) % 2 ^ 64
    let hi' := if lo + 1 < 2 ^ 64 then hi else hi + 1
    have hinc : ∃ sI : State, GuardedRunsLe regions s9 sI 25 30 ∧
        sI.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_samp_lp) ∧
        FPRegs al.bl.lay sI ∧
        MemExcept s9 sI (fun a => a = al.as18Base + OFF_AS18_SAMPLE_LO ∨ a = al.as18Base + OFF_AS18_SAMPLE_HI) ∧
        rdW sI (al.as18Base + OFF_AS18_SAMPLE_LO) = BitVec.ofNat 64 lo' ∧
        rdW sI (al.as18Base + OFF_AS18_SAMPLE_HI) = BitVec.ofNat 64 hi' := by
      obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := call_as18_get_base al hk1 (idx := 2669) (by omega) hpc9 dec_2669
        (pc_jal_bwd (idx := 2669) (off := 2094176) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs9
      have hregs10 := fpRegs_of_as18_get_base hr10 hregs9
      obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
        (idx := 2670) (rd := .x5) (addr := al.as18Base + 32) (by omega) hpc10 dec_2670
        (by rw [hx28_10, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
        hw_lo.toRead.1 hw_lo.toRead.2.1 hw_lo.toRead.2.2 (by decide)
      have hx5_11_val : s11.getReg .x5 = BitVec.ofNat 64 lo := by
        rw [hx5_11, rdW_of_mem_eq hm10,
            hmem9_s _ (as18_hdr_lt64 al (by decide))
              (by rintro (h | h)
                  · exact orLvlMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
                  · exact klMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h),
            show al.as18Base + 32 = al.as18Base + OFF_AS18_SAMPLE_LO from rfl, hlo]
      obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
        (idx := 2671) (rd := .x5) (rs1 := .x5) (a := lo) (off := 1) (by omega) hpc11 dec_2671 hx5_11_val
        (by decide) (by decide) (by decide)
      have hx5_12_mod : s12.getReg .x5 = BitVec.ofNat 64 lo' := by
        rw [hx5_12]; apply BitVec.eq_of_toNat_eq; simp [lo', BitVec.toNat_ofNat]
      obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
        (idx := 2672) (addr := al.as18Base + 32) (by omega) hpc12 dec_2672
        (by rw [hr12 .x28 (by decide), hr11 .x28 (by decide), hx28_10,
                show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
        hw_lo.1 hw_lo.2.1 hw_lo.2.2
      have hregs13 : FPRegs al.bl.lay s13 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr13 r).trans ((hr12 r hnr).trans (hr11 r hnr))) hregs10
      have hmem13_9 : MemExcept s9 s13 (fun a => a = al.as18Base + OFF_AS18_SAMPLE_LO ∨ a = al.as18Base + OFF_AS18_SAMPLE_HI) :=
        (MemExcept.of_mem_eq (hm12.trans (hm11.trans hm10)) _).trans fun a ha hnot =>
          hfr13 a ha (fun heq => hnot (Or.inl (by subst heq; rfl)))
      have hr13_pre := (((r10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13))
      by_cases hwrap : lo + 1 < 2 ^ 64
      · -- No wrap: lo' = lo + 1 ≠ 0, BNE x5, x0 TAKEN -> 2570!
        have hne0 : (s13.getReg .x5 != 0#64) = true := by
          rw [bne_iff_ne, hr13 .x5, hx5_12_mod]
          intro heq
          have hto := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 by decide] at hto
          dsimp only [lo'] at hto; rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt hwrap] at hto; omega
        obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_br_ex (regions := regions) (s := s13)
          (idx := 2673) (target := 2570) (by omega) hpc13 dec_2673 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [getReg_x0, hne0, hpc13]; simp only [↓reduceIte]
              exact congrArg s13.setPC (pc_branch_bwd (idx := 2673) (off := 7780) (target := 2570) (by decide) (by decide) (by decide) (by decide)))
        refine ⟨s14, (hr13_pre.thenDo (GuardedRunsLe.of_exact r14)).mono (by decide) (by decide),
          hpc14, FPRegs.of_sregs (fun r _ => hr14 r) hregs13, hmem13_9.trans (MemExcept.of_mem_eq hm14 _),
          by rw [rdW_of_mem_eq hm14, show al.as18Base + OFF_AS18_SAMPLE_LO = al.as18Base + 32 from rfl, hwr13, hx5_12_mod], ?_⟩
        rw [rdW_of_mem_eq hm14, hfr13 _ (as18_hdr_lt64 al (by decide)) (by unfold OFF_AS18_SAMPLE_HI; omega),
            rdW_of_mem_eq (hm12.trans (hm11.trans hm10)),
            hmem9_s _ (as18_hdr_lt64 al (by decide))
              (by rintro (h | h)
                  · exact orLvlMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
                  · exact klMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h),
            hhi]
        dsimp only [hi']; rw [if_pos hwrap]
      · -- Wrap: lo + 1 = 2^64, lo' = 0, BNE NOT taken -> increment HI, J 2570!
        have heq0 : s13.getReg .x5 = 0#64 := by
          rw [hr13 .x5, hx5_12_mod]; dsimp only [lo']
          have : lo + 1 = 2 ^ 64 := by omega
          rw [this, Nat.mod_self]
        obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_br_ex (regions := regions) (s := s13)
          (idx := 2673) (target := 2674) (by omega) hpc13 dec_2673 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [heq0, getReg_x0, hpc13]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl)
        have hx28_14 : s14.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
          (hr14 .x28).trans ((hr13 .x28).trans ((hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans hx28_10)))
        obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_ld_ex (regions := regions) (s := s14)
          (idx := 2674) (rd := .x6) (addr := al.as18Base + 40) (by omega) hpc14 dec_2674
          (by rw [hx28_14, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hw_hi.toRead.1 hw_hi.toRead.2.1 hw_hi.toRead.2.2 (by decide)
        have hx6_15_val : s15.getReg .x6 = BitVec.ofNat 64 hi := by
          rw [hx6_15, rdW_of_mem_eq hm14, hfr13 _ (as18_hdr_lt64 al (by decide)) (by omega),
              rdW_of_mem_eq (hm12.trans (hm11.trans hm10)),
              hmem9_s _ (as18_hdr_lt64 al (by decide))
                (by rintro (h | h)
                    · exact orLvlMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
                    · exact klMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h),
              show al.as18Base + 40 = al.as18Base + OFF_AS18_SAMPLE_HI from rfl, hhi]
        obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_addi_nat_ex (regions := regions) (s := s15)
          (idx := 2675) (rd := .x6) (rs1 := .x6) (a := hi) (off := 1) (by omega) hpc15 dec_2675 hx6_15_val
          (by decide) (by decide) (by decide)
        obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (regions := regions) (s := s16)
          (idx := 2676) (addr := al.as18Base + 40) (by omega) hpc16 dec_2676
          (by rw [hr16 .x28 (by decide), hr15 .x28 (by decide), hx28_14,
                  show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hw_hi.1 hw_hi.2.1 hw_hi.2.2
        obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (regions := regions) (s := s17)
          (idx := 2677) (target := 2570) (off := (2096724 : BitVec 21)) (by omega) hpc17 dec_2677
          (pc_jal_bwd (idx := 2677) (off := 2096724) (target := 2570) (by decide) (by decide) (by decide) (by decide))
        have hregs18 : FPRegs al.bl.lay s18 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr18 r).trans ((hr17 r).trans ((hr16 r hnr).trans ((hr15 r hnr).trans (hr14 r))))) hregs13
        have hmem18_9 : MemExcept s9 s18 (fun a => a = al.as18Base + OFF_AS18_SAMPLE_LO ∨ a = al.as18Base + OFF_AS18_SAMPLE_HI) :=
          hmem13_9.trans (MemExcept.trans (MemExcept.of_mem_eq (hm16.trans (hm15.trans hm14)) _)
            (MemExcept.trans (fun a ha hnot => hfr17 a ha (fun heq => hnot (Or.inr (by subst heq; rfl))))
              (MemExcept.of_mem_eq hm18 _)))
        have hr_w := (((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18))
        refine ⟨s18, (hr13_pre.thenDo hr_w).mono (by decide) (by decide), hpc18, hregs18, hmem18_9, ?_, ?_⟩
        · rw [rdW_of_mem_eq hm18, hfr17 _ (as18_hdr_lt64 al (by decide)) (by unfold OFF_AS18_SAMPLE_LO; omega),
              rdW_of_mem_eq (hm16.trans (hm15.trans hm14)), show al.as18Base + OFF_AS18_SAMPLE_LO = al.as18Base + 32 from rfl,
              hwr13, hx5_12_mod]
        · rw [rdW_of_mem_eq hm18, show al.as18Base + OFF_AS18_SAMPLE_HI = al.as18Base + 40 from rfl, hwr17, hx6_16]
          dsimp only [hi']; rw [if_neg hwrap]
    obtain ⟨sI, rI, hpcI, hregsI, hmemI, hloI, hhiI⟩ := hinc
    have hmemI_s : MemExcept s sI (OrSampMod al) :=
      (hmem9_s.mono fun _ h => by rcases h with h|h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]).trans
        (hmemI.mono fun _ h => by rcases h with h|h <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))])
    have hmemI_om : MemExcept s sI (OracleMod al) := hmemI_s.mono fun _ h => orSampMod_subset_oracleMod al h
    have hinvI : OracleMemInv al pos m gen_id (oraclePush D MU pos m hm AS18_T st x) sI := by
      have hdisj : ∀ a < 2 ^ 64, a ≠ al.as18Base + 32 → a ≠ al.as18Base + 40 → rdW sI a = rdW s9 a := fun a ha h1 h2 =>
        hmemI a ha (by rintro (h|h); exact h1 h; exact h2 h)
      have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
          OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
      refine ⟨?_, hinv9.hgen_pos, hinv9.hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_GEN_ID, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_GEN_ID; omega) (by unfold OFF_AS18_GEN_ID; omega)]; exact hinv9.hgen
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega)]; exact hinv9.hpos
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega)]; exact hinv9.hm_w
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_FOUND, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_FOUND; omega) (by unfold OFF_AS18_FOUND; omega)]; exact hinv9.hfound
      · rw [getS_of_rdW_eq fun j hj => hdisj _ (as18_bestNorm_lt64 al hj)
          (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega) (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)]; exact hinv9.hbestNorm
      · intro hf w
        rw [hdisj _ (as18_bestC_lt64 al (by omega))
              (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega) (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega)]; exact hinv9.hbestC hf w
      · intro t' idx'
        rw [hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
        exact hinv9.htable_le t' idx'
      · intro t' idx'
        have hsg := hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
          (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
          (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
        have h := hinv9.htable_eq t' idx'
        cases htab' : (oraclePush D MU pos m hm AS18_T st x).table t' idx' <;> rw [htab'] at h
        · rw [hsg]; exact h
        · refine ⟨by rw [hsg]; exact h.1, fun w => ?_, h.2.2⟩
          rw [hdisj _ (as18_slotCoord_lt64 al t'.isLt idx'.isLt (by omega))
                (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
                (by unfold AS18Layout.slotCoordAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
          exact h.2.1 w
    have hsum' : hi' * 2 ^ 64 + lo' + rem = AS18_ORACLE_K := by
      dsimp only [hi', lo']; split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]; linarith
      · have : lo + 1 = 2 ^ 64 := by linarith
        rw [this, Nat.mod_self]; linarith
    have hr_det : GuardedRunsLe regions sK sI (AS18_T * cyOrLvlStep + 100) (AS18_T * cyOrLvlStep + 100) :=
      (((r7.thenDo (GuardedRunsLe.of_exact r8)).thenDo r9).thenDo rI).mono (by omega) (by omega)
    have hih := ih hi' lo' (oraclePush D MU pos m hm AS18_T st x) sI
      (Nat.mod_lt _ (by decide)) hsum' hpcI hregsI hinvI hloI hhiI
      ((getU_eq_of_rdW_o (s2 := s) (a2 := al.piOverS2Addr) fun j hj => by
            have heq : al.piOverS2Addr + 8 * j = al.as18Base + (1920 + 8 * j) := by
              unfold AS18Layout.piOverS2Addr OFF_AS18_PI_OVER_S2; ring
            rw [heq]
            exact hmemI_s _ (as18_hdr_lt64 al (by unfold AS18_HDR_WORDS; omega))
              (by rintro (h | h | h | h)
                  · exact orLvlMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))) h
                  · exact klMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))) h
                  · simp only [OFF_AS18_SAMPLE_LO] at h; omega
                  · simp only [OFF_AS18_SAMPLE_HI] at h; omega)).trans hpi)
      (fun a b ha hb => by
        rw [getS_of_rdW_eq fun j hj => hmemI_om _
          (as18_muAddr_lt64 al ha hb hj)
          (oracleMod_disj_muAddr al ha hb hj)]
        exact hMU a b ha hb)
      (fun j hj => by
        rw [getS_of_rdW_eq fun t ht => hmemI_om _
          (as18_dAddr_lt64 al hj ht)
          (oracleMod_disj_dAddr al hj ht)]
        exact hD j hj)
    exact (hr_det.thenRand hih).weaken (by omega) (by omega) fun stf sf ⟨hpcf, hregsf, hmemf, hinvf⟩ =>
      ⟨hpcf, hregsf, hmemI_s.trans hmemf, hinvf⟩

-- =====================================================================
-- 4. `or_lad_lp_spec` (`2561..2710` → `2711`): 4-Ladder Loop
-- =====================================================================

/-- Cycle bound per ladder (`K = 2^114` samples + `or_lad_next`). -/
def cyOrLadStep (m : Nat) : Nat := AS18_ORACLE_K * cyOrSampStep m + 1000

theorem or_lad_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {MU : Nat → Nat → Int} {pos m : Nat}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ AS18_BETA)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hD_bounds : ∀ j < k, 0 ≤ D j ∧ D j < (2 : Int) ^ 600) :
    ∀ (rem : Nat) (pi gen_id : Nat) (st : OracleState m) (s : State),
      rem ≤ AS18_ORACLE_LADDERS →
      gen_id + rem < 2 ^ 63 →
      pi * 4871 ^ rem < 2 ^ 256 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lad_lp) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_LADDER) = BitVec.ofNat 64 (AS18_ORACLE_LADDERS - rem) →
      rdW s (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      rdW s (al.as18Base + OFF_AS18_FOUND) = BitVec.ofNat 64 (if st.found then 1 else 0) →
      getS s al.bestNormAddr FP_L_W = st.bestNorm →
      (st.found = true → ∀ w : Fin m, rdW s (al.bl.bestCAddr w.val) = BitVec.ofInt 64 (st.bestC w)) →
      (∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW s (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id) →
      getU s al.piOverS2Addr 4 = pi →
      (∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) →
      RandSpec regions s (25 + rem * cyOrLadStep m) (30 + rem * cyOrLadStep m)
        (oracleLadders D MU pos m hm rem pi st)
        (fun stf sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_done) ∧
          FPRegs al.bl.lay sf ∧
          sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
          MemExcept s sf (fun a => OrSampMod al a ∨ OrLadNextMod al a ∨ a = al.as18Base + OFF_AS18_GEN_ID) ∧
          rdW sf (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 (gen_id + rem) ∧
          rdW sf (al.as18Base + OFF_AS18_FOUND) = BitVec.ofNat 64 (if stf.found then 1 else 0) ∧
          (stf.found = true → ∀ w : Fin m, rdW sf (al.bl.bestCAddr w.val) = BitVec.ofInt 64 (stf.bestC w)) ∧
          (∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW sf (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id + rem)) := by
  have hlt_as18 := al.has18_lt
  have hw_gen := al.hdr_word_ok (w := 2) (by unfold AS18_HDR_WORDS; omega)
  have hw_lad := al.hdr_word_ok (w := 3) (by unfold AS18_HDR_WORDS; omega)
  have hw_lo  := al.hdr_word_ok (w := 4) (by unfold AS18_HDR_WORDS; omega)
  have hw_hi  := al.hdr_word_ok (w := 5) (by unfold AS18_HDR_WORDS; omega)
  intro rem
  induction rem with
  | zero =>
    intro pi gen_id st s _ _ _ hpc hregs hlad hgen _ _ hfound _ hbestC htle _ _ _
    obtain ⟨s1, r1, hpc1, hm1_s, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2561) (by omega) hpc dec_2561
      (pc_jal_bwd (idx := 2561) (off := 2094608) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2562) (rd := .x5) (addr := al.as18Base + 24) (by omega) hpc1 dec_2562
      (by rw [hx28_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lad.toRead.1 hw_lad.toRead.2.1 hw_lad.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2563) (rd := .x6) (rs1 := .x0) (a := 0) (off := 4) (by omega) hpc2 dec_2563 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2564) (target := 2711) (by omega) hpc3 dec_2564 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1_s, show al.as18Base + 24 = al.as18Base + OFF_AS18_LADDER from rfl,
              hlad, show AS18_ORACLE_LADDERS - 0 = 4 by decide, hx6_3, show (0 + 4 : Nat) = 4 by decide,
              bv64_ult_false_of_ge (by decide) (by decide), hpc3]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2564) (off := 588) (target := 2711) (by decide) (by decide)))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1_s))
    have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1
    have hdet : GuardedRunsLe regions s s4 25 30 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide)
    unfold oracleLadders
    exact (hdet.toRandSpec.map (fun _ => st)).weaken (by omega) (by omega) fun a sf ⟨_, hst_eq, hsf⟩ => by
      subst hst_eq; subst hsf
      exact ⟨hpc4, hregs4, (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)),
        MemExcept.of_mem_eq hm4_s _, by rw [rdW_of_mem_eq hm4_s, Nat.add_zero]; exact hgen,
        by rw [rdW_of_mem_eq hm4_s]; exact hfound, fun hf w => by rw [rdW_of_mem_eq hm4_s]; exact hbestC hf w,
        fun t idx => by rw [rdW_of_mem_eq hm4_s, Nat.add_zero]; exact htle t idx⟩
  | succ rem ih =>
    intro pi gen_id st s hrem_le hgen_lt hpi_b hpc hregs hlad hgen hpos hm_w hfound hbn hbestC htle hpi hMU hD
    let lad := AS18_ORACLE_LADDERS - (rem + 1)
    have hlad_lt : lad < AS18_ORACLE_LADDERS := by simp only [lad, AS18_ORACLE_LADDERS] at *; omega
    -- 2561..2569: lad < 4, GEN_ID += 1, SAMPLE_LO := 0, SAMPLE_HI := 0 -> 2570
    obtain ⟨s1, r1, hpc1, hm1_s, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2561) (by omega) hpc dec_2561
      (pc_jal_bwd (idx := 2561) (off := 2094608) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2562) (rd := .x5) (addr := al.as18Base + 24) (by omega) hpc1 dec_2562
      (by rw [hx28_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lad.toRead.1 hw_lad.toRead.2.1 hw_lad.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2563) (rd := .x6) (rs1 := .x0) (a := 0) (off := 4) (by omega) hpc2 dec_2563 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2564) (target := 2565) (by omega) hpc3 dec_2564 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1_s, show al.as18Base + 24 = al.as18Base + OFF_AS18_LADDER from rfl,
              hlad, hx6_3, show (0 + 4 : Nat) = 4 by decide,
              bv64_ult_true_of_lt (by simp only [lad, AS18_ORACLE_LADDERS] at *; omega) (by decide), hpc3]
          simp only [not_true_eq_false, ↓reduceIte]; rfl)
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1_s))
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 2565) (rd := .x5) (addr := al.as18Base + 16) (by omega) hpc4 dec_2565
      (by rw [hx28_4, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hw_gen.toRead.1 hw_gen.toRead.2.1 hw_gen.toRead.2.2 (by decide)
    have hx5_5_val : s5.getReg .x5 = BitVec.ofNat 64 gen_id := by
      rw [hx5_5, rdW_of_mem_eq hm4_s, show al.as18Base + 16 = al.as18Base + OFF_AS18_GEN_ID from rfl, hgen]
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
      (idx := 2566) (rd := .x5) (rs1 := .x5) (a := gen_id) (off := 1) (by omega) hpc5 dec_2566 hx5_5_val
      (by decide) (by decide) (by decide)
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 2567) (addr := al.as18Base + 16) (by omega) hpc6 dec_2567
      (by rw [hx28_6, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hw_gen.1 hw_gen.2.1 hw_gen.2.2
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
      (idx := 2568) (addr := al.as18Base + 32) (by omega) hpc7 dec_2568
      (by rw [hr7 .x28, hx28_6, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hw_lo.1 hw_lo.2.1 hw_lo.2.2
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
      (idx := 2569) (addr := al.as18Base + 40) (by omega) hpc8 dec_2569
      (by rw [hr8 .x28, hr7 .x28, hx28_6, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hw_hi.1 hw_hi.2.1 hw_hi.2.2
    have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r hnr.1).trans ((hr5 r hnr.1).trans
        ((hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1)))))))) hregs1
    have hmem9_s : MemExcept s s9 (fun a => a = al.as18Base + 16 ∨ a = al.as18Base + 32 ∨ a = al.as18Base + 40) := fun a ha hnot => by
      rw [hfr9 a ha (fun h => hnot (Or.inr (Or.inr h))),
          hfr8 a ha (fun h => hnot (Or.inr (Or.inl h))),
          hfr7 a ha (fun h => hnot (Or.inl h)),
          rdW_of_mem_eq (hm6.trans (hm5.trans hm4_s))]
    have hmem9_om : MemExcept s s9 (OracleMod al) := hmem9_s.mono fun a ha =>
      Or.inl ⟨Or.inl (by
        clear hD_bounds hMU_abs hpi_b
        have h1 : al.as18Base + 40 < al.as18End := by
          unfold AS18Layout.as18End AS18_EXTRA_WORDS AS18_HDR_WORDS; omega
        rcases ha with rfl|rfl|rfl <;> exact ⟨by omega, by omega⟩),
        by unfold OFF_AS18_TOUR; rcases ha with rfl|rfl|rfl <;> omega⟩
    -- O(1) table clear: `OracleMemInv` holds immediately for `st.clearTable` at `gen_id + 1`!
    have hinv9 : OracleMemInv al pos m (gen_id + 1) st.clearTable s9 := by
      clear ih hD_bounds hMU_abs hpi_b
      have hdisj : ∀ a < 2 ^ 64, a ≠ al.as18Base + 16 → a ≠ al.as18Base + 32 → a ≠ al.as18Base + 40 →
          rdW s9 a = rdW s a := fun a ha h1 h2 h3 => hmem9_s a ha (fun h => h.elim h1 (fun h => h.elim h2 h3))
      have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
          OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
      refine ⟨?_, Nat.succ_pos _, lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) gen_id) hgen_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show al.as18Base + OFF_AS18_GEN_ID = al.as18Base + 16 from rfl,
            hfr9 _ (as18_hdr_lt64 al (by decide)) (by omega),
            hfr8 _ (as18_hdr_lt64 al (by decide)) (by omega), hwr7, hx5_6]
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega)]; exact hpos
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega)]; exact hm_w
      · rw [hdisj _ (by simp only [AS18Layout.as18Base, OFF_AS18_FOUND, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_FOUND; omega) (by unfold OFF_AS18_FOUND; omega) (by unfold OFF_AS18_FOUND; omega)]; exact hfound
      · rw [getS_of_rdW_eq fun j hj => hdisj _ (as18_bestNorm_lt64 al hj)
          (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega) (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega) (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)]; exact hbn
      · intro hf w
        rw [hdisj _ (as18_bestC_lt64 al (by omega))
              (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega) (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega) (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega)]; exact hbestC hf w
      · intro t' idx'
        rw [hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
        exact Nat.le_succ_of_le (htle t' idx')
      · intro t' idx'
        dsimp only [OracleState.clearTable]
        rw [hdisj _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
        exact Nat.lt_succ_of_le (htle t' idx')
    have hr_pre : GuardedRunsLe regions s s9 25 30 :=
      ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by decide) (by decide)
    -- Call `or_samp_lp_spec` (`K = 2^114` samples)!
    have hsamp := or_samp_lp_spec al (pi_over_s2 := pi) (gen_id := gen_id + 1) hk1 hstop hm1 hm hMU_abs hD_bounds
      AS18_ORACLE_K 0 0 st.clearTable s9 (by decide) (by simp) hpc9 hregs9 hinv9
      (by rw [show al.as18Base + OFF_AS18_SAMPLE_LO = al.as18Base + 32 from rfl,
              hfr9 _ (as18_hdr_lt64 al (by decide)) (by omega), hwr8, getReg_x0])
      (by rw [show al.as18Base + OFF_AS18_SAMPLE_HI = al.as18Base + 40 from rfl, hwr9, getReg_x0])
      (by rw [getU_of_rdW_eq fun j hj => hmem9_s _ (as18_piOverS2_lt64 al hj)
            (by unfold AS18Layout.piOverS2Addr OFF_AS18_PI_OVER_S2; omega)]; exact hpi)
      (fun a b ha hb => by
        rw [getS_of_rdW_eq fun j hj => hmem9_om _
          (as18_muAddr_lt64 al ha hb hj)
          (oracleMod_disj_muAddr al ha hb hj)]
        exact hMU a b ha hb)
      (fun j hj => by
        rw [getS_of_rdW_eq fun t ht => hmem9_om _
          (as18_dAddr_lt64 al hj ht)
          (oracleMod_disj_dAddr al hj ht)]
        exact hD j hj)
    have hsamp_full := hr_pre.thenRand hsamp
    unfold oracleLadders
    refine (hsamp_full.bind (S2 := 700 + (25 + rem * cyOrLadStep m)) (C2 := 700 + (30 + rem * cyOrLadStep m))
      (comp2 := fun st' => oracleLadders D MU pos m hm rem (oracleScalePi pi) st')
      (Post2 := fun _ stf sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_done) ∧
          FPRegs al.bl.lay sf ∧
          sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
          MemExcept s sf (fun a => OrSampMod al a ∨ OrLadNextMod al a ∨ a = al.as18Base + OFF_AS18_GEN_ID) ∧
          rdW sf (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 (gen_id + (rem + 1)) ∧
          rdW sf (al.as18Base + OFF_AS18_FOUND) = BitVec.ofNat 64 (if stf.found then 1 else 0) ∧
          (stf.found = true → ∀ w : Fin m, rdW sf (al.bl.bestCAddr w.val) = BitVec.ofInt 64 (stf.bestC w)) ∧
          (∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW sf (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id + (rem + 1)))
      ?_).weaken (by unfold cyOrLadStep; rw [Nat.succ_mul]; omega) (by unfold cyOrLadStep; rw [Nat.succ_mul]; omega)
      (fun stf sf ⟨_, h⟩ => h)
    intro st' sS ⟨hpcS, hregsS, hmemS, hinvS⟩
    have hmemS_om : MemExcept s sS (OracleMod al) :=
      hmem9_om.trans (hmemS.mono fun _ h => orSampMod_subset_oracleMod al h)
    have hpi_4871 : pi * 4871 < 2 ^ (64 * 4) := by
      have h1 : 1 ≤ 4871 ^ rem := Nat.one_le_pow _ _ (by decide)
      have h2 : pi * 4871 ≤ pi * 4871 ^ (rem + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_left pi (Nat.le_mul_of_pos_right 4871 h1)
      exact lt_of_le_of_lt h2 hpi_b
    have hpiS : getU sS al.piOverS2Addr 4 = pi :=
      (getU_eq_of_rdW_o (s2 := s) (a2 := al.piOverS2Addr) fun j hj => by
            have heq : al.piOverS2Addr + 8 * j = al.as18Base + (1920 + 8 * j) := by
              unfold AS18Layout.piOverS2Addr OFF_AS18_PI_OVER_S2; ring
            rw [heq]
            rw [hmemS _ (as18_hdr_lt64 al (by unfold AS18_HDR_WORDS; omega))
                  (by rintro (h | h | h | h)
                      · exact orLvlMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))) h
                      · exact klMod_disj_hdr al (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))) h
                      · simp only [OFF_AS18_SAMPLE_LO] at h; omega
                      · simp only [OFF_AS18_SAMPLE_HI] at h; omega),
                hmem9_s _ (as18_hdr_lt64 al (by unfold AS18_HDR_WORDS; omega)) (by omega)]).trans hpi
    have hladS : rdW sS (al.as18Base + OFF_AS18_LADDER) = BitVec.ofNat 64 lad := by
      rw [hmemS _ (as18_hdr_lt64 al (by decide))
            (by rintro (h | h | h | h)
                · exact orLvlMod_disj_hdr al (Or.inr (Or.inr (Or.inl rfl))) h
                · exact klMod_disj_hdr al (Or.inr (Or.inr (Or.inl rfl))) h
                · simp only [OFF_AS18_LADDER, OFF_AS18_SAMPLE_LO] at h; omega
                · simp only [OFF_AS18_LADDER, OFF_AS18_SAMPLE_HI] at h; omega),
          hmem9_s _ (as18_hdr_lt64 al (by decide)) (by unfold OFF_AS18_LADDER; omega)]
      exact hlad
    -- 2678..2710: or_lad_next_spec -> 2561
    obtain ⟨sN, rN, hpcN, hregsN, hmemN, hpiN, hladN⟩ :=
      or_lad_next_spec al hk1 hpi_4871 hlad_lt hpcS hregsS hpiS hladS
    have hmemN_om : MemExcept s sN (OracleMod al) :=
      hmemS_om.trans (hmemN.mono fun a ha => Or.inl ⟨Or.inl (by
        rcases ha with h | h
        · simp only [InRange, AS18Layout.piOverS2Addr, AS18Layout.as18End, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega
        · subst h; unfold AS18Layout.as18End OFF_AS18_LADDER AS18_EXTRA_WORDS AS18_HDR_WORDS; omega),
        by rcases ha with h | h
           · simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_TOUR] at h ⊢; omega
           · subst h; unfold OFF_AS18_LADDER OFF_AS18_TOUR; omega⟩)
    have hdisjN : ∀ a < 2 ^ 64, (a < al.as18Base + 1920 ∨ al.as18Base + 1952 ≤ a) → a ≠ al.as18Base + 24 →
        rdW sN a = rdW sS a := fun a ha hrg hne =>
      hmemN a ha (by rintro (h|h)
                     · simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2] at h; omega
                     · exact hne h)
    have hbc_lt : al.bl.bestCAddr AS18_BETA ≤ al.as18Base := by
      unfold AS18Layout.as18Base BkzLayout.bestCAddr BkzLayout.bkzEnd BkzLayout.bkzBase
        OFF_BEST_C BKZ_EXTRA_WORDS AS18_BETA; omega
    have hpi'_b : oracleScalePi pi * 4871 ^ rem < 2 ^ 256 := by
      unfold oracleScalePi
      have h1 : (pi * 4871) / 4096 ≤ pi * 4871 := Nat.div_le_self _ _
      have h2 : ((pi * 4871) / 4096) * 4871 ^ rem ≤ (pi * 4871) * 4871 ^ rem := Nat.mul_le_mul_right _ h1
      have h3 : (pi * 4871) * 4871 ^ rem = pi * 4871 ^ (rem + 1) := by rw [pow_succ', mul_assoc]
      exact lt_of_le_of_lt (h3 ▸ h2) hpi_b
    have hih := ih (oracleScalePi pi) (gen_id + 1) st' sN (Nat.le_of_succ_le hrem_le)
      (by rw [Nat.add_assoc, Nat.add_comm 1 rem]; exact hgen_lt) hpi'_b hpcN hregsN
      (by rw [hladN]; exact congrArg (BitVec.ofNat 64) (by dsimp only [lad]; rw [Nat.sub_add_eq]; exact Nat.sub_add_cancel (Nat.le_sub_of_add_le' hrem_le)))
      (by rw [hdisjN _ (as18_hdr_lt64 al (by decide)) (Or.inl (by unfold OFF_AS18_GEN_ID; omega)) (by unfold OFF_AS18_GEN_ID; omega)]; exact hinvS.hgen)
      (by rw [hdisjN _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (Or.inl (by unfold OFF_AS18_POS; omega)) (by unfold OFF_AS18_POS; omega)]; exact hinvS.hpos)
      (by rw [hdisjN _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (Or.inl (by unfold OFF_AS18_M; omega)) (by unfold OFF_AS18_M; omega)]; exact hinvS.hm_w)
      (by rw [hdisjN _ (by simp only [AS18Layout.as18Base, OFF_AS18_FOUND, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (Or.inl (by unfold OFF_AS18_FOUND; omega)) (by unfold OFF_AS18_FOUND; omega)]; exact hinvS.hfound)
      (by rw [getS_of_rdW_eq fun j hj => hdisjN _ (as18_bestNorm_lt64 al hj)
            (Or.inl (by simp only [AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at hj ⊢; omega))
            (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega)]; exact hinvS.hbestNorm)
      (fun hf w => by
        rw [hdisjN _ (as18_bestC_lt64 al (by omega))
              (Or.inl (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega)) (by simp only [BkzLayout.bestCAddr] at hbc_lt ⊢; omega)]
        exact hinvS.hbestC hf w)
      (fun t' idx' => by
        rw [hdisjN _ (as18_slotGen_lt64 al t'.isLt idx'.isLt)
              (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega))
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
        exact hinvS.htable_le t' idx')
      hpiN
      (fun a b ha hb => by
        rw [getS_of_rdW_eq fun j hj => hmemN_om _
          (as18_muAddr_lt64 al ha hb hj)
          (oracleMod_disj_muAddr al ha hb hj)]
        exact hMU a b ha hb)
      (fun j hj => by
        rw [getS_of_rdW_eq fun t ht => hmemN_om _
          (as18_dAddr_lt64 al hj ht)
          (oracleMod_disj_dAddr al hj ht)]
        exact hD j hj)
    have hmemN_lad : MemExcept s sN (fun a => OrSampMod al a ∨ OrLadNextMod al a ∨ a = al.as18Base + OFF_AS18_GEN_ID) :=
      (hmem9_s.mono fun a ha => by
        rcases ha with h|h|h
        · exact Or.inr (Or.inr (by subst h; rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl (by subst h; rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (by subst h; rfl))))) |>.trans
        ((hmemS.mono fun _ h => Or.inl h).trans (hmemN.mono fun _ h => Or.inr (Or.inl h)))
    exact (rN.thenRand hih).weaken (Nat.add_le_add_right (by decide : 600 ≤ 700) _) le_rfl fun stf sf ⟨hpcf, hregsf, hx28f, hmemf, hgenf, hfoundf, hbestCf, htlef⟩ =>
      ⟨hpcf, hregsf, hx28f, hmemN_lad.trans hmemf,
        by rw [hgenf]; exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_assoc, Nat.add_comm 1 rem]), hfoundf, hbestCf,
        fun t idx => by have := htlef t idx; rw [Nat.add_assoc, Nat.add_comm 1 rem] at this; exact this⟩

-- =====================================================================
-- 5. Top-Level `run_as18_oracle` (`2435..2713` → `ret`)
-- =====================================================================

/-- Total cycle budget of `as18_oracle` (`4` ladders × `2^114` samples + setup). -/
def cyAS18Oracle (m : Nat) : Nat := AS18_ORACLE_LADDERS * cyOrLadStep m + 400000

/-- **Certified RV64IM `as18_oracle` (`2435..2713`)**:
Exact `RandSpec` equivalence to `rv64AS18Oracle D MU pos m hm`, returning `x10 = found`
(`0` or `1`), writing `m' = oracleTrim D pos m` to `bkzBase + OFF_BKZ_M` (when `m' ≥ 2`)
and `bestC` to `al.bl.bestCAddr` (when `found = true`), advancing `GEN_ID` by at most `4`,
preserving `FPRegs` and all `B`/`D`/`MU` arrays, and bounded by `cyAS18Oracle m` cycles
on ALL execution paths! -/
theorem run_as18_oracle {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {D : Nat → Int} {MU : Nat → Nat → Int} {pos m gen_id ret : Nat}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ AS18_BETA)
    (hgen_lt : gen_id + AS18_ORACLE_LADDERS < 2 ^ 63)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hD_bounds : ∀ j < k, 0 < D j ∧ D j < (2 : Int) ^ 600)
    (hD_pi_b : (2 : Int) ^ 366 ≤ D pos)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_oracle))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hregs : FPRegs al.bl.lay s)
    (hgen : rdW s (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id)
    (htle : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW s (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id)
    (hMU : ∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b)
    (hD : ∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) :
    RandSpec regions s (cyAS18Oracle m) (cyAS18Oracle m)
      (rv64AS18Oracle D MU pos m hm)
      (fun res sf =>
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (OracleMod al) ∧
        sf.getReg .x10 = BitVec.ofNat 64 (if res.2.1 then 1 else 0) ∧
        res.1 = oracleTrim D pos m ∧
        (res.2.1 = true → 2 ≤ res.1 ∧
          rdW sf (al.bl.bkzBase + OFF_BKZ_M) = BitVec.ofNat 64 res.1 ∧
          ∀ w : Fin (oracleTrim D pos m), rdW sf (al.bl.bestCAddr w.val) = BitVec.ofInt 64 (res.2.2 w)) ∧
        ∃ gen_id', gen_id' ≤ gen_id + AS18_ORACLE_LADDERS ∧
          rdW sf (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id' ∧
          (∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW sf (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id')) := by
  have hlt_as18 := al.has18_lt
  have hw_ra  := al.hdr_word_ok (w := 0) (by unfold AS18_HDR_WORDS; omega)
  have hw_gen := al.hdr_word_ok (w := 2) (by unfold AS18_HDR_WORDS; omega)
  have hw_pos := al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)
  have hw_m   := al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)
  have hw_fnd := al.hdr_word_ok (w := 9) (by unfold AS18_HDR_WORDS; omega)
  have hw_u   := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  have hw_bkzm := al.bl.hbkz_ok.word (i := 4) (by unfold BKZ_EXTRA_WORDS; decide)
  have hD_nn_bounds : ∀ j < k, 0 ≤ D j ∧ D j < (2 : Int) ^ 600 := fun j hj =>
    ⟨(hD_bounds j hj).1.le, (hD_bounds j hj).2⟩
  -- 2435..2439: save ra, pos, m, found=0 -> 2440
  obtain ⟨s1, r1, hpc1, hm1_eq, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2435) (by omega) hpc dec_2435
    (pc_jal_bwd (idx := 2435) (off := 2095112) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2436) (addr := al.as18Base + 0) (by omega) hpc1 dec_2436
    (by rw [hx28_1, sext12_zero, BitVec.add_zero]; simp) hw_ra.1 hw_ra.2.1 hw_ra.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 2437) (addr := al.as18Base + 56) (by omega) hpc2 dec_2437
    (by rw [hr2 .x28, hx28_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    hw_pos.1 hw_pos.2.1 hw_pos.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 2438) (addr := al.as18Base + 64) (by omega) hpc3 dec_2438
    (by rw [hr3 .x28, hr2 .x28, hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hw_m.1 hw_m.2.1 hw_m.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4)
    (idx := 2439) (addr := al.as18Base + 72) (by omega) hpc4 dec_2439
    (by rw [hr4 .x28, hr3 .x28, hr2 .x28, hx28_1, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hw_fnd.1 hw_fnd.2.1 hw_fnd.2.2
  have hregs5 : FPRegs al.bl.lay s5 := FPRegs.of_sregs (fun r _ => (hr5 r).trans ((hr4 r).trans ((hr3 r).trans (hr2 r)))) hregs1
  have hmem5_s : MemExcept s s5 (fun a => a = al.as18Base + 0 ∨ a = al.as18Base + 56 ∨ a = al.as18Base + 64 ∨ a = al.as18Base + 72) := fun a ha hnot => by
    rw [hfr5 a ha (fun h => hnot (Or.inr (Or.inr (Or.inr h)))),
        hfr4 a ha (fun h => hnot (Or.inr (Or.inr (Or.inl h)))),
        hfr3 a ha (fun h => hnot (Or.inr (Or.inl h))),
        hfr2 a ha (fun h => hnot (Or.inl h)),
        rdW_of_mem_eq hm1_eq]
  have hmem5_om : MemExcept s s5 (OracleMod al) := hmem5_s.mono fun a ha =>
    Or.inl ⟨Or.inl (by unfold AS18Layout.as18End AS18_EXTRA_WORDS AS18_HDR_WORDS; rcases ha with rfl|rfl|rfl|rfl <;> omega),
      by unfold OFF_AS18_TOUR; rcases ha with rfl|rfl|rfl|rfl <;> omega⟩
  -- 2440..2459: or_trim_lp_spec -> 2460 (M = m' = oracleTrim D pos m)
  obtain ⟨s6, r6, hpc6, hregs6, hmem6, hm6_w⟩ := or_trim_lp_spec al (D := D) (pos := pos) hk1 m s5 hstop hm hpc5 hregs5
    (by rw [show al.as18Base + OFF_AS18_POS = al.as18Base + 56 from rfl,
            hfr5 _ (as18_hdr_lt64 al (by decide)) (by omega),
            hfr4 _ (as18_hdr_lt64 al (by decide)) (by omega),
            hwr3, hr2 .x10, hr1 .x10 (by decide) (by decide) (by decide), hx10])
    (by rw [show al.as18Base + OFF_AS18_M = al.as18Base + 64 from rfl,
            hfr5 _ (as18_hdr_lt64 al (by decide)) (by omega),
            hwr4, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11])
    (fun j hj => by
      rw [getS_of_rdW_eq fun t ht => hmem5_om _
        (as18_dAddr_lt64 al hj ht)
        (oracleMod_disj_dAddr al hj ht)]
      exact hD j hj)
  have hmem6_om : MemExcept s s6 (OracleMod al) :=
    hmem5_om.trans (hmem6.mono fun a ha => Or.inl ⟨Or.inl (by subst ha; unfold AS18Layout.as18End OFF_AS18_M AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst ha; unfold OFF_AS18_M OFF_AS18_TOUR; omega⟩)
  let m' := oracleTrim D pos m
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hm'_pos : 1 ≤ m' := oracleTrim_pos D pos m hm1
  have hm'_44 : m' ≤ AS18_BETA := hm'_le.trans hm
  -- 2460..2463: load m', check m' < 2
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := call_as18_get_base al hk1 (idx := 2460) (by omega) hpc6 dec_2460
    (pc_jal_bwd (idx := 2460) (off := 2095012) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs6
  have hregs7 := fpRegs_of_as18_get_base hr7 hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 2461) (rd := .x5) (addr := al.as18Base + 64) (by omega) hpc7 dec_2461
    (by rw [hx28_7, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hw_m.toRead.1 hw_m.toRead.2.1 hw_m.toRead.2.2 (by decide)
  have hx5_8_val : s8.getReg .x5 = BitVec.ofNat 64 m' := by
    rw [hx5_8, rdW_of_mem_eq hm7, show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hm6_w]
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
    (idx := 2462) (rd := .x6) (rs1 := .x0) (a := 0) (off := 2) (by omega) hpc8 dec_2462 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  have hm9_6 : s9.mem = s6.mem := hm9.trans (hm8.trans hm7)
  have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr9 r hnr.2).trans (hr8 r hnr.1)) hregs7
  have hr_pre9 : GuardedRunsLe regions s s9 10000 11000 :=
    ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
      r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono
      (by simp only [AS18_BETA] at hm; omega) (by simp only [AS18_BETA] at hm; omega)
  have hra_6 : rdW s6 (al.as18Base + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem6 _ (as18_hdr_lt64 al (by decide)) (by unfold OrTrimMod OFF_AS18_M; omega),
        hfr5 _ (as18_hdr_lt64 al (by decide)) (by omega),
        hfr4 _ (as18_hdr_lt64 al (by decide)) (by omega),
        hfr3 _ (as18_hdr_lt64 al (by decide)) (by omega),
        hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  have hfound_6 : rdW s6 (al.as18Base + OFF_AS18_FOUND) = BitVec.ofNat 64 0 := by
    rw [hmem6 _ (as18_hdr_lt64 al (by decide)) (by unfold OrTrimMod OFF_AS18_FOUND OFF_AS18_M; omega),
        show al.as18Base + OFF_AS18_FOUND = al.as18Base + 72 from rfl, hwr5, getReg_x0]
  have hgen_6 : rdW s6 (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id := by
    rw [hmem6 _ (as18_hdr_lt64 al (by decide)) (by unfold OrTrimMod OFF_AS18_GEN_ID OFF_AS18_M; omega),
        hmem5_s _ (as18_hdr_lt64 al (by decide)) (by unfold OFF_AS18_GEN_ID; omega)]
    exact hgen
  have htle_6 : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW s6 (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id := fun t idx => by
    rw [hmem6 _ (as18_slotGen_lt64 al t.isLt idx.isLt)
          (by unfold OrTrimMod AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase OFF_AS18_M AS18_HDR_WORDS; omega),
        hmem5_s _ (as18_slotGen_lt64 al t.isLt idx.isLt)
          (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS; omega)]
    exact htle t idx
  have hx28_9 : s9.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans hx28_7)
  unfold rv64AS18Oracle
  dsimp only
  by_cases hm2 : m' < 2
  · -- Early exit: m' < 2 -> BLT taken -> 2711..2713 (return 0)!
    rw [dif_pos hm2]
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
      (idx := 2463) (target := 2711) (by omega) hpc9 dec_2463 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr9 .x5 (by decide), hx5_8_val, hx6_9, show (0 + 2 : Nat) = 2 by decide,
              bv64_slt_true_of_lt hm2 (by decide), hpc9]
          simp only [↓reduceIte]
          exact congrArg s9.setPC (pc_branch_fwd (idx := 2463) (off := 992) (target := 2711) (by decide) (by decide)))
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
      (idx := 2711) (rd := .x10) (addr := al.as18Base + 72) (by omega) hpc10 dec_2711
      (by rw [hr10 .x28, hx28_9, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hw_fnd.toRead.1 hw_fnd.toRead.2.1 hw_fnd.toRead.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11)
      (idx := 2712) (rd := .x1) (addr := al.as18Base + 0) (by omega) hpc11 dec_2712
      (by rw [hr11 .x28 (by decide), hr10 .x28, hx28_9, sext12_zero, BitVec.add_zero]; simp)
      hw_ra.toRead.1 hw_ra.toRead.2.1 hw_ra.toRead.2.2 (by decide)
    have hm12_6 : s12.mem = s6.mem := hm12.trans (hm11.trans (hm10.trans hm9_6))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s12)
      (idx := 2713) (target := ret) (by omega) hpc12 dec_2713
      (by rw [hx1_12, rdW_of_mem_eq (hm11.trans (hm10.trans hm9_6)), hra_6]) hret
    have hregsf : FPRegs al.bl.lay sf := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hrf r).trans ((hr12 r hnr.1).trans ((hr11 r hnr.2).trans (hr10 r)))) hregs9
    have hdet : GuardedRunsLe regions s sf (cyAS18Oracle m) (cyAS18Oracle m) :=
      ((((hr_pre9.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact rf)).mono
        (by unfold cyAS18Oracle; omega) (by unfold cyAS18Oracle; omega)
    exact (hdet.toRandSpec.map (fun _ => (m', false, fun _ => 0))).weaken le_rfl le_rfl fun res s' ⟨_, hres, hs'⟩ => by
      subst hres; subst hs'
      refine ⟨hpcf, hregsf, hmem6_om.trans (MemExcept.of_mem_eq (hmf.trans hm12_6) _), ?_, rfl,
        (fun h => by cases h), ⟨gen_id, by omega, by rw [rdW_of_mem_eq (hmf.trans hm12_6)]; exact hgen_6,
          fun t idx => by rw [rdW_of_mem_eq (hmf.trans hm12_6)]; exact htle_6 t idx⟩⟩
      rw [hrf .x10, hr12 .x10 (by decide), hx10_11, rdW_of_mem_eq (hm10.trans hm9_6),
          show al.as18Base + 72 = al.as18Base + OFF_AS18_FOUND from rfl, hfound_6]; rfl
  · -- Main path: m' ≥ 2!
    rw [dif_neg hm2]
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
      (idx := 2463) (target := 2464) (by omega) hpc9 dec_2463 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr9 .x5 (by decide), hx5_8_val, hx6_9, show (0 + 2 : Nat) = 2 by decide,
              bv64_slt_false_of_ge (by omega) (by simp only [AS18_BETA] at hm'_44; omega), hpc9]
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
    have hregs10 : FPRegs al.bl.lay s10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
    -- 2464..2465: bkzBase + OFF_BKZ_M := m'
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2464) (by omega) hpc10 dec_2464
      (pc_jal_bwd (idx := 2464) (off := 2093076) (target := lbl_get_bkz_base) (by decide) (by decide) (by decide) (by decide)) hregs10
    have hregs11 : FPRegs al.bl.lay s11 := FPRegs.of_sregs (fun r hr => hr11 r
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs10
    obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
      (idx := 2465) (addr := al.bl.bkzBase + 32) (by omega) hpc11 dec_2465
      (by rw [hx28_11, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw_bkzm.1 hw_bkzm.2.1 hw_bkzm.2.2
    have hbkzm_12 : rdW s12 (al.bl.bkzBase + OFF_BKZ_M) = BitVec.ofNat 64 m' := by
      rw [show OFF_BKZ_M = 32 from rfl, hwr12, hr11 .x5 (by decide) (by decide) (by decide), hr10 .x5, hr9 .x5 (by decide), hx5_8_val]
    have hregs12 : FPRegs al.bl.lay s12 := FPRegs.of_sregs (fun r _ => hr12 r) hregs11
    -- 2466..2473: bi_copy(BEST_NORM, D[pos], 14) -> 2474
    obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := call_as18_get_base al hk1 (idx := 2466) (by omega) hpc12 dec_2466
      (pc_jal_bwd (idx := 2466) (off := 2094988) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs12
    have hregs13 := fpRegs_of_as18_get_base hr13 hregs12
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
      (idx := 2467) (rd := .x5) (addr := al.as18Base + 56) (by omega) hpc13 dec_2467
      (by rw [hx28_13, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hw_pos.toRead.1 hw_pos.toRead.2.1 hw_pos.toRead.2.2 (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_addi_nat_ex (regions := regions) (s := s14)
      (idx := 2468) (rd := .x6) (rs1 := .x0) (a := 0) (off := 112) (by omega) hpc14 dec_2468 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_mul_bv_or (regions := regions) (s := s15)
      (idx := 2469) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (by omega) hpc15 dec_2469 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_add_bv_o (regions := regions) (s := s16)
      (idx := 2470) (rd := .x11) (rs1 := .x23) (rs2 := .x5) (by omega) hpc16 dec_2470 (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
      (idx := 2471) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 128) (by omega) hpc17 dec_2471
      ((hr17 .x28 (by decide)).trans ((hr16 .x28 (by decide)).trans ((hr15 .x28 (by decide)).trans
        ((hr14 .x28 (by decide)).trans hx28_13)))) (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
      (idx := 2472) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc18 dec_2472 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (s := s19)
      (idx := 2473) (rd := .x1) (target := lbl_bi_copy) (off := (2087656 : BitVec 21))
      (by omega) hpc19 dec_2473
      (pc_jal_bwd (idx := 2473) (off := 2087656) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide))
      (by decide)
    have hmem12_6 : MemExcept s6 s12 (fun a => a = al.bl.bkzBase + OFF_BKZ_M) :=
      (MemExcept.of_mem_eq (hm11.trans (hm10.trans hm9_6)) _).trans fun a ha hnot =>
        hfr12 a ha (fun heq => hnot (by subst heq; rfl))
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hpos_6 : rdW s6 (al.as18Base + 56) = BitVec.ofNat 64 pos := by
      rw [hmem6 _ (as18_hdr_lt64 al (by decide)) (by unfold OrTrimMod OFF_AS18_M; omega),
          hfr5 _ (as18_hdr_lt64 al (by decide)) (by omega),
          hfr4 _ (as18_hdr_lt64 al (by decide)) (by omega),
          hwr3, hr2 .x10, hr1 .x10 (by decide) (by decide) (by decide), hx10]
    have hx11_17_val : s17.getReg .x11 = BitVec.ofNat 64 (al.bl.lay.dAddr pos) := by
      have hx5_14_val : s14.getReg .x5 = BitVec.ofNat 64 pos := by
        rw [hx5_14, rdW_of_mem_eq hm13, hmem12_6 _ (as18_hdr_lt64 al (by decide))
              (by unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS OFF_BKZ_M; omega), hpos_6]
      have hx23_16 : s16.getReg .x23 = BitVec.ofNat 64 al.bl.lay.dBase :=
        (hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23))
      rw [hx11_17, hx23_16, hx5_16, hr15 .x5 (by decide), hx5_14_val, hx6_15,
          show (0 + 112 : Nat) = 8 * FP_L_W by decide, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; rfl
    have hbuf_dp := (al.bl.lay.dAddr_ok (by omega : pos < k)).toRead
    have hd_end_pos : al.bl.lay.dAddr pos + 8 * FP_L_W ≤ al.as18Base := by
      have h1 : al.bl.lay.dAddr pos + 8 * FP_L_W ≤ al.bl.lay.sbEnd := by
        unfold FPLayout.dAddr FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
        have h2 : (pos + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h2; omega
      unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase; omega
    obtain ⟨s21, r21, hpc21, hr21, hmem21, hcp21⟩ := run_bi_copy_words (regions := regions) (s := s20)
      (dst := al.bestNormAddr) (src := al.bl.lay.dAddr pos) (L := 14) (ret := 2474)
      al.bestNorm_ok hbuf_dp
      (Or.inr (by simp only [AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at hd_end_pos ⊢; omega))
      (by decide) (by decide) hpc20 hx1_20
      (by rw [hr20 .x10 (by decide), hr19 .x10 (by decide), hx10_18]; rfl)
      (by rw [hr20 .x11 (by decide), hr19 .x11 (by decide), hr18 .x11 (by decide), hx11_17_val])
      (by rw [hr20 .x12 (by decide), hx12_19])
    have hregs21 : FPRegs al.bl.lay s21 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr21 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hr20 r hnr.1).trans ((hr19 r hnr.2.2.2.2.2).trans ((hr18 r hnr.2.2.2.1).trans
          ((hr17 r hnr.2.2.2.2.1).trans ((hr16 r hnr.2.1).trans ((hr15 r hnr.2.2.1).trans (hr14 r hnr.2.1)))))))) hregs13
    have hbn21 : getS s21 al.bestNormAddr FP_L_W = D pos := by
      have hmem20_om : MemExcept s s20 (OracleMod al) :=
        hmem6_om.trans ((hmem12_6.mono fun _ h => Or.inr (Or.inl h)).trans (MemExcept.of_mem_eq hm20_12 _))
      exact (getS_eq_of_rdW_o (s2 := s) (a2 := al.bl.lay.dAddr pos) fun j hj => by
        rw [hcp21 j hj, hmem20_om _ (as18_dAddr_lt64 al (by omega) hj)
              (oracleMod_disj_dAddr al (by omega) hj)]).trans (hD pos (by omega))
    -- 2474..2483: bi_copy(CENTER, BEST_NORM, 14); U := 1 -> 2484
    obtain ⟨s22, r22, hpc22, hm22, hx28_22, hr22⟩ := call_as18_get_base al hk1 (idx := 2474) (by omega) hpc21 dec_2474
      (pc_jal_bwd (idx := 2474) (off := 2094956) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs21
    have hregs22 := fpRegs_of_as18_get_base hr22 hregs21
    obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_lui1_addi_add_ex (regions := regions) (s := s22)
      (idx := 2475) (base := al.as18Base) (imm := OFF_AS18_CENTER) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc22 hx28_22 dec_2475 dec_2476 dec_2477
    obtain ⟨s24, r24, hpc24, hm24, hx11_24, hr24⟩ := step_addi_nat_ex (regions := regions) (s := s23)
      (idx := 2478) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 128) (by omega) hpc23 dec_2478
      ((hr23 .x28 (by decide)).trans hx28_22) (by decide) (by decide) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_addi_nat_ex (regions := regions) (s := s24)
      (idx := 2479) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc24 dec_2479 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (regions := regions) (s := s25)
      (idx := 2480) (rd := .x1) (target := lbl_bi_copy) (off := (2087628 : BitVec 21))
      (by omega) hpc25 dec_2480
      (pc_jal_bwd (idx := 2480) (off := 2087628) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide))
      (by decide)
    have hm26_21 : s26.mem = s21.mem := hm26.trans (hm25.trans (hm24.trans (hm23.trans hm22)))
    obtain ⟨s27, r27, hpc27, hr27, hmem27, hcp27⟩ := run_bi_copy_words (regions := regions) (s := s26)
      (dst := al.centerAddr) (src := al.bestNormAddr) (L := 14) (ret := 2481)
      al.center_ok al.bestNorm_ok.toRead
      (Or.inr (Or.inr (by simp only [AS18Layout.centerAddr, AS18Layout.bestNormAddr, OFF_AS18_CENTER, OFF_AS18_BEST_NORM, FP_L_W]; omega)))
      (by decide) (by decide) hpc26 hx1_26
      (by rw [hr26 .x10 (by decide), hr25 .x10 (by decide), hr24 .x10 (by decide), hx10_23]; rfl)
      (by rw [hr26 .x11 (by decide), hr25 .x11 (by decide), hx11_24]; rfl)
      (by rw [hr26 .x12 (by decide), hx12_25])
    have hregs27 : FPRegs al.bl.lay s27 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr27 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hr26 r hnr.1).trans ((hr25 r hnr.2.2.2).trans ((hr24 r hnr.2.2.1).trans (hr23 r hnr.2.1))))) hregs22
    obtain ⟨s28, r28, hpc28, hm28, hx28_28, hr28⟩ := call_as18_get_base al hk1 (idx := 2481) (by omega) hpc27 dec_2481
      (pc_jal_bwd (idx := 2481) (off := 2094928) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs27
    have hregs28 := fpRegs_of_as18_get_base hr28 hregs27
    obtain ⟨s29, r29, hpc29, hm29, hx5_29, hr29⟩ := step_addi_nat_ex (regions := regions) (s := s28)
      (idx := 2482) (rd := .x5) (rs1 := .x0) (a := 0) (off := 1) (by omega) hpc28 dec_2482 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (regions := regions) (s := s29)
      (idx := 2483) (addr := al.as18Base + 96) (by omega) hpc29 dec_2483
      (by rw [hr29 .x28 (by decide), hx28_28, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hw_u.1 hw_u.2.1 hw_u.2.2
    have hregs30 : FPRegs al.bl.lay s30 := FPRegs.of_sregs (fun r hr =>
      (hr30 r).trans (hr29 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs28
    have hmem30_6 : MemExcept s6 s30 (fun a => a = al.bl.bkzBase + OFF_BKZ_M ∨
        InRange a al.bestNormAddr (al.bestNormAddr + 8 * FP_L_W) ∨
        InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
        a = al.as18Base + OFF_AS18_U) := by
      let P : Nat → Prop := fun a => a = al.bl.bkzBase + OFF_BKZ_M ∨
        InRange a al.bestNormAddr (al.bestNormAddr + 8 * FP_L_W) ∨
        InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
        a = al.as18Base + OFF_AS18_U
      have h1 : MemExcept s6 s20 P := (hmem12_6.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hm20_12 P)
      have h2 : MemExcept s20 s26 P := ((MemExcept.of_memOnlyIn_range hmem21).mono fun _ h => Or.inr (Or.inl h)).trans (MemExcept.of_mem_eq hm26_21 P)
      have h3 : MemExcept s26 s30 P := ((MemExcept.of_memOnlyIn_range hmem27).mono fun _ h => Or.inr (Or.inr (Or.inl h))).trans
        (MemExcept.trans (MemExcept.of_mem_eq (hm29.trans hm28) P)
          fun a ha hnot => hfr30 a ha (fun heq => hnot (Or.inr (Or.inr (Or.inr (by subst heq; rfl))))))
      exact h1.trans (h2.trans h3)
    have hmem30_om : MemExcept s s30 (OracleMod al) :=
      hmem6_om.trans (hmem30_6.mono fun a ha => by
        rcases ha with h|h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.bestNormAddr, AS18Layout.as18End, OFF_AS18_BEST_NORM, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, OFF_AS18_TOUR] at h ⊢; omega⟩
        · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.centerAddr, AS18Layout.as18End, OFF_AS18_CENTER, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, OFF_AS18_TOUR] at h ⊢; omega⟩
        · exact Or.inl ⟨Or.inl (by subst h; unfold AS18Layout.as18End OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst h; unfold OFF_AS18_U OFF_AS18_TOUR; omega⟩)
    -- 2484..2515: or_dmax_lp_spec (rem = m' - 1, u = 1, acc = D pos) -> 2516
    obtain ⟨s31, r31, hpc31, hregs31, hmem31, hctr31⟩ := or_dmax_lp_spec al (D := D) (pos := pos) (m := m')
      hk1 (by omega) hm'_44 (m' - 1) 1 s30 (D pos) (by omega) hpc30 hregs30
      (by rw [hmem30_6 _ (as18_hdr_lt64 al (by decide))
                (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.bestNormAddr, AS18Layout.centerAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, BKZ_EXTRA_WORDS, OFF_BKZ_M, OFF_AS18_POS, OFF_AS18_BEST_NORM, OFF_AS18_CENTER, OFF_AS18_U, FP_L_W] at h <;> omega)]
          exact hpos_6)
      (by rw [hmem30_6 _ (as18_hdr_lt64 al (by decide))
                (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.bestNormAddr, AS18Layout.centerAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, BKZ_EXTRA_WORDS, OFF_BKZ_M, OFF_AS18_M, OFF_AS18_BEST_NORM, OFF_AS18_CENTER, OFF_AS18_U, FP_L_W] at h <;> omega)]
          exact hm6_w)
      (by rw [show al.as18Base + OFF_AS18_U = al.as18Base + 96 from rfl, hwr30, hx5_29])
      ((getS_eq_of_rdW_o (s2 := s21) (a2 := al.bestNormAddr) fun j hj => by
            rw [hfr30 _ (as18_center_lt64 al hj)
                  (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega),
                rdW_of_mem_eq (hm29.trans hm28), hcp27 j hj, rdW_of_mem_eq hm26_21]).trans hbn21)
      (fun j hj => by
        rw [getS_of_rdW_eq fun t ht => hmem30_om _
          (as18_dAddr_lt64 al hj ht)
          (oracleMod_disj_dAddr al hj ht)]
        exact hD j hj)
    -- Show `Finset.fold max (D pos) (fun t => D (pos + (1 + t))) (range (m' - 1)) = oracleDMax D pos m'`!
    have hdmax_eq : (Finset.range (m' - 1)).fold max (D pos) (fun t => D (pos + (1 + t))) = oracleDMax D pos m' := by
      have hfold_loop : ∀ n, (Finset.range n).fold max (D pos) (fun t => D (pos + (1 + t))) =
          oracleDMaxLoop D pos (n + 1) (D pos) := by
        intro n; induction n with
        | zero => simp [oracleDMaxLoop]
        | succ n ih =>
          rw [Finset.range_add_one, Finset.fold_insert (by simp), ih]
          rw [show pos + (1 + n) = pos + (n + 1) by omega]
          conv_rhs => rw [oracleDMaxLoop]
          split_ifs with h
          · exact max_eq_left (le_of_lt h)
          · exact max_eq_right (not_lt.mp h)
      have hm'_eq : (m' - 1) + 1 = m' := by omega
      rw [hfold_loop (m' - 1), hm'_eq]; rfl
    rw [hdmax_eq] at hctr31
    obtain ⟨u_dm, hu_dm, hdmax_mem⟩ := oracleDMax_mem D pos m' hm'_pos
    have hdmax_pos : 0 < oracleDMax D pos m' := by rw [hdmax_mem]; exact (hD_bounds (pos + u_dm) (by omega)).1
    have hdmax_lt640 : oracleDMax D pos m' < (2 : Int) ^ 640 := by
      rw [hdmax_mem]; exact lt_trans (hD_bounds (pos + u_dm) (by omega)).2 (two_pow_lt_int_o (by decide))
    have hdmax_ge366 : (2 : Int) ^ 366 ≤ oracleDMax D pos m' := by
      have hle : D pos ≤ oracleDMax D pos m' := by
        rw [← hdmax_eq]
        generalize (m' - 1) = n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.range_add_one, Finset.fold_insert (by simp)]
          exact ih.trans (le_max_right _ _)
      exact hD_pi_b.trans hle
    -- 2516..2560: or_init_pi_spec -> 2561
    obtain ⟨s32, r32, hpc32, hregs32, hmem32, hpi32, hlad32⟩ :=
      or_init_pi_spec al hk1 hdmax_pos hdmax_lt640 hpc31 hregs31 hctr31
    have hpi0_lt : oracleInitPi (oracleDMax D pos m') * 4871 ^ AS18_ORACLE_LADDERS < 2 ^ 256 := by
      unfold oracleInitPi AS18_ORACLE_LADDERS
      have hdm_nat : 2 ^ 366 ≤ (oracleDMax D pos m').toNat :=
        (Int.le_toNat (le_of_lt hdmax_pos)).mpr (by exact_mod_cast hdmax_ge366)
      have hdiv : (AS18_PI81_W64 * 2 ^ 512) / (oracleDMax D pos m').toNat ≤ (AS18_PI81_W64 * 2 ^ 512) / 2 ^ 366 :=
        Nat.div_le_div_left hdm_nat (by positivity)
      have hnum : ((AS18_PI81_W64 * 2 ^ 512) / 2 ^ 366) * 4871 ^ 4 < 2 ^ 256 := by
        rw [show AS18_PI81_W64 * 2 ^ 512 = (AS18_PI81_W64 * 2 ^ 146) * 2 ^ 366 by rw [mul_assoc, ← pow_add],
            Nat.mul_div_cancel _ (by positivity)]
        unfold AS18_PI81_W64 AS18_PI81_HI AS18_PI81_LO; decide
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hdiv) hnum
    have hpi32_eq : getU s32 al.piOverS2Addr 4 = oracleInitPi (oracleDMax D pos m') := by
      rw [hpi32, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide)) hpi0_lt)]
    have hmem32_30 : MemExcept s30 s32 (fun a => OrDMaxMod al a ∨ OrInitPiMod al a) :=
      (hmem31.mono fun _ h => Or.inl h).trans (hmem32.mono fun _ h => Or.inr h)
    have hmem32_om : MemExcept s s32 (OracleMod al) :=
      hmem30_om.trans (hmem32_30.mono fun a ha => by
        rcases ha with (h|h) | (h|h|h|h|h)
        · exact Or.inl ⟨Or.inl (by subst h; unfold AS18Layout.as18End OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst h; unfold OFF_AS18_U OFF_AS18_TOUR; omega⟩
        · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.centerAddr, AS18Layout.as18End, OFF_AS18_CENTER, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, OFF_AS18_TOUR] at h ⊢; omega⟩
        · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.tmp1Addr, AS18Layout.as18End, OFF_AS18_TMP1, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, OFF_AS18_TOUR] at h ⊢; omega⟩
        · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, AS18Layout.as18End, OFF_AS18_TMP2, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, OFF_AS18_TOUR] at h ⊢; omega⟩
        · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.piOverS2Addr, AS18Layout.as18End, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_TOUR] at h ⊢; omega⟩
        · exact Or.inl ⟨Or.inl (by subst h; unfold AS18Layout.as18End OFF_AS18_LADDER AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst h; unfold OFF_AS18_LADDER OFF_AS18_TOUR; omega⟩
        · exact Or.inr (Or.inr (Or.inl h)))
    have hdisj32_6 : ∀ a < 2 ^ 64, al.as18Base ≤ a →
        (a < al.as18Base + 96 ∧ a ≠ al.as18Base + 24 ∨ al.as18TableBase ≤ a) →
        rdW s32 a = rdW s6 a := fun a ha hge hrg => by
      have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
          FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
          FPLayout.bBase FPLayout.tb; omega
      rw [hmem32_30 a ha (by
            rintro ((h|h) | (h|h|h|h|h))
            · simp only [OFF_AS18_U] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [InRange, AS18Layout.tmp1Addr, OFF_AS18_TMP1, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [InRange, AS18Layout.tmp2Addr, OFF_AS18_TMP2, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [OFF_AS18_LADDER] at h; rcases hrg with ⟨_, hne⟩ | ht; exact hne h; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [InRange] at h; omega),
          hmem30_6 a ha (by
            rintro (h|h|h|h)
            · simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, BKZ_EXTRA_WORDS, OFF_BKZ_M] at h hge; omega
            · simp only [InRange, AS18Layout.bestNormAddr, OFF_AS18_BEST_NORM, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER, FP_L_W] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega
            · simp only [OFF_AS18_U] at h; rcases hrg with ⟨hlt, _⟩ | ht; omega; simp only [AS18Layout.as18TableBase, AS18_HDR_WORDS] at ht; omega)]
    have hbn32 : getS s32 al.bestNormAddr FP_L_W = D pos := by
      have hsb_le : al.bl.lay.sb + 256 ≤ al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
          FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
          FPLayout.bBase FPLayout.tb; omega
      exact (getS_eq_of_rdW_o (s2 := s21) (a2 := al.bestNormAddr) fun j hj => by
            rw [hmem32_30 _ (as18_bestNorm_lt64 al hj)
                  (by rintro ((h|h) | (h|h|h|h|h)) <;>
                        simp only [InRange, AS18Layout.bestNormAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.piOverS2Addr, OFF_AS18_BEST_NORM, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, OFF_AS18_PI_OVER_S2, OFF_AS18_U, OFF_AS18_LADDER, FP_L_W] at h hj ⊢ <;> omega),
                hfr30 _ (as18_bestNorm_lt64 al hj)
                  (by unfold AS18Layout.bestNormAddr OFF_AS18_BEST_NORM; omega),
                rdW_of_mem_eq (hm29.trans hm28),
                hmem27.rdW_eq (as18_bestNorm_lt64 al hj)
                  (by simp only [AS18Layout.bestNormAddr, AS18Layout.centerAddr, OFF_AS18_BEST_NORM, OFF_AS18_CENTER, FP_L_W] at hj ⊢; omega),
                rdW_of_mem_eq hm26_21]).trans hbn21
    have hbkzm32 : rdW s32 (al.bl.bkzBase + OFF_BKZ_M) = BitVec.ofNat 64 m' := by
      have hsb_bkz : al.bl.lay.sb + 256 ≤ al.bl.bkzBase := by
        unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
          FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
      have hbkz_lt : al.bl.bkzBase + OFF_BKZ_M < al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS OFF_BKZ_M; omega
      rw [hmem32_30 _ (as18_bkzm_lt64 al)
            (by rintro ((h|h) | (h|h|h|h|h)) <;>
                  ((try simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.piOverS2Addr] at h); omega)),
          hfr30 _ (as18_bkzm_lt64 al) (by omega),
          rdW_of_mem_eq (hm29.trans hm28),
          hmem27.rdW_eq (as18_bkzm_lt64 al)
            (by unfold AS18Layout.centerAddr; omega),
          rdW_of_mem_eq hm26_21,
          hmem21.rdW_eq (as18_bkzm_lt64 al)
            (by unfold AS18Layout.bestNormAddr; omega),
          rdW_of_mem_eq hm20_12]
      exact hbkzm_12
    have hr_setup : GuardedRunsLe regions s s32 340000 350000 := by
      have ha := (((hr_pre9.thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo (GuardedRunsLe.of_exact r12))
      have hb := ((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
        (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21)
      have hc := (((((((((r22.thenDo r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo
        (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo r27).thenDo
        r28).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (r31.thenDo r32))
      exact ((ha.thenDo hb).thenDo hc).mono (by simp only [AS18_BETA] at hm'_44; omega) (by simp only [AS18_BETA] at hm'_44; omega)
    -- Call `or_lad_lp_spec` (4 ladders) -> 2711!
    let st0 : OracleState m' := { table := fun _ _ => none, found := false, bestNorm := D pos, bestC := fun _ => 0 }
    have hlad_spec := or_lad_lp_spec al (pos := pos) (m := m') hk1 (by omega) hm'_pos hm'_44 hMU_abs hD_nn_bounds
      AS18_ORACLE_LADDERS (oracleInitPi (oracleDMax D pos m')) gen_id st0 s32 le_rfl hgen_lt hpi0_lt hpc32 hregs32
      (by rw [hlad32]; rfl)
      (by rw [hdisj32_6 _ (as18_hdr_lt64 al (by decide)) (by omega)
                (Or.inl (by unfold OFF_AS18_GEN_ID; omega))]; exact hgen_6)
      (by rw [hdisj32_6 _ (as18_hdr_lt64 al (by decide)) (by omega)
                (Or.inl (by unfold OFF_AS18_POS; omega))]; exact hpos_6)
      (by rw [hdisj32_6 _ (as18_hdr_lt64 al (by decide)) (by omega)
                (Or.inl (by unfold OFF_AS18_M; omega))]; exact hm6_w)
      (by rw [hdisj32_6 _ (as18_hdr_lt64 al (by decide)) (by omega)
                (Or.inl (by unfold OFF_AS18_FOUND; omega))]; exact hfound_6)
      hbn32 (fun hf => by cases hf)
      (fun t idx => by
        rw [hdisj32_6 _ (as18_slotGen_lt64 al t.isLt idx.isLt)
              (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega)
              (Or.inr (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr; omega))]
        exact htle_6 t idx)
      hpi32_eq
      (fun a b ha hb => by
        rw [getS_of_rdW_eq fun j hj => hmem32_om _
          (as18_muAddr_lt64 al ha hb hj)
          (oracleMod_disj_muAddr al ha hb hj)]
        exact hMU a b ha hb)
      (fun j hj => by
        rw [getS_of_rdW_eq fun t ht => hmem32_om _
          (as18_dAddr_lt64 al hj ht)
          (oracleMod_disj_dAddr al hj ht)]
        exact hD j hj)
    have hcomp_lad := hr_setup.thenRand hlad_spec
    -- 2711..2713: LD x10, x28, 72; LD x1, x28, 0; JALR x0, x1, 0 -> return!
    refine (hcomp_lad.bind (S2 := 10) (C2 := 10)
      (comp2 := fun stf => pure ((m', stf.found, stf.bestC) : Nat × Bool × (Fin m' → Int)))
      (Post2 := fun _ (res : Nat × Bool × (Fin m' → Int)) sf =>
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (OracleMod al) ∧
        sf.getReg .x10 = BitVec.ofNat 64 (if res.2.1 then 1 else 0) ∧
        res.1 = oracleTrim D pos m ∧
        (res.2.1 = true → 2 ≤ res.1 ∧
          rdW sf (al.bl.bkzBase + OFF_BKZ_M) = BitVec.ofNat 64 res.1 ∧
          ∀ w : Fin (oracleTrim D pos m), rdW sf (al.bl.bestCAddr w.val) = BitVec.ofInt 64 (res.2.2 w)) ∧
        ∃ gen_id', gen_id' ≤ gen_id + AS18_ORACLE_LADDERS ∧
          rdW sf (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id' ∧
          (∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW sf (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id'))
      ?_).weaken (S' := cyAS18Oracle m) (C' := cyAS18Oracle m)
      (by unfold cyAS18Oracle
          have hkl : cyKlein m' ≤ cyKlein m := by
            unfold cyKlein cyKleinStep
            exact Nat.add_le_add_left (Nat.mul_le_mul hm'_le (by omega)) _
          have hle : cyOrLadStep m' ≤ cyOrLadStep m := by
            unfold cyOrLadStep cyOrSampStep
            exact Nat.add_le_add_right (Nat.mul_le_mul_left AS18_ORACLE_K (by omega)) _
          have h4 := Nat.mul_le_mul_left AS18_ORACLE_LADDERS hle; omega)
      (by unfold cyAS18Oracle
          have hkl : cyKlein m' ≤ cyKlein m := by
            unfold cyKlein cyKleinStep
            exact Nat.add_le_add_left (Nat.mul_le_mul hm'_le (by omega)) _
          have hle : cyOrLadStep m' ≤ cyOrLadStep m := by
            unfold cyOrLadStep cyOrSampStep
            exact Nat.add_le_add_right (Nat.mul_le_mul_left AS18_ORACLE_K (by omega)) _
          have h4 := Nat.mul_le_mul_left AS18_ORACLE_LADDERS hle; omega)
      (fun res sf ⟨_, h⟩ => h)
    intro stf sL ⟨hpcL, hregsL, hx28L, hmemL, hgenL, hfoundL, hbestCL, htleL⟩
    have hmemL_om : MemExcept s sL (OracleMod al) :=
      hmem32_om.trans (hmemL.mono fun a ha => by
        rcases ha with h | h | h
        · exact orSampMod_subset_oracleMod al h
        · rcases h with h | h
          · exact Or.inl ⟨Or.inl (by simp only [InRange, AS18Layout.piOverS2Addr, AS18Layout.as18End, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at h ⊢; omega), by simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_TOUR] at h ⊢; omega⟩
          · exact Or.inl ⟨Or.inl (by subst h; unfold AS18Layout.as18End OFF_AS18_LADDER AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst h; unfold OFF_AS18_LADDER OFF_AS18_TOUR; omega⟩
        · exact Or.inl ⟨Or.inl (by subst h; unfold AS18Layout.as18End OFF_AS18_GEN_ID AS18_EXTRA_WORDS AS18_HDR_WORDS; omega), by subst h; unfold OFF_AS18_GEN_ID OFF_AS18_TOUR; omega⟩)
    have hraL : rdW sL (al.as18Base + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hmemL _ (as18_hdr_lt64 al (by decide))
            (by rintro ((h|h|h|h) | (h|h) | h)
                · exact orLvlMod_disj_hdr al (Or.inl rfl) h
                · exact klMod_disj_hdr al (Or.inl rfl) h
                · simp only [OFF_AS18_SAMPLE_LO] at h; omega
                · simp only [OFF_AS18_SAMPLE_HI] at h; omega
                · simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2] at h; omega
                · simp only [OFF_AS18_LADDER] at h; omega
                · simp only [OFF_AS18_GEN_ID] at h; omega),
          hdisj32_6 _ (as18_hdr_lt64 al (by decide)) (by omega) (Or.inl (by omega)),
          hra_6]
    have hbkzmL : rdW sL (al.bl.bkzBase + OFF_BKZ_M) = BitVec.ofNat 64 m' := by
      have hsb_bkz : al.bl.lay.sb + 256 ≤ al.bl.bkzBase := by
        unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
          FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
      have htb_bkz : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.bkzBase := by
        unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
          FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W; omega
      have hbkz_lt : al.bl.bkzBase + OFF_BKZ_M < al.as18Base := by
        unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS OFF_BKZ_M; omega
      rw [hmemL _ (as18_bkzm_lt64 al)
            (by rintro ((h|h|h|h) | (h|h) | h)
                · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
                    try (simp only [InRange, AS18Layout.bestNormAddr, AS18Layout.curVecAddr, AS18Layout.diffVecAddr, AS18Layout.avgVecAddr, AS18Layout.normAccAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.as18TableBase, BkzLayout.bestCAddr, OFF_BEST_C, OFF_BKZ_M] at h hbkz_lt hsb_bkz htb_bkz; omega)
                · rcases h with h|h|h|h|h|h|h|h|h <;>
                    ((try simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr] at h hbkz_lt hsb_bkz htb_bkz); omega)
                · omega
                · omega
                · simp only [InRange, AS18Layout.piOverS2Addr] at h; omega
                · omega
                · omega),
          hbkzm32]
    obtain ⟨s33, r33, hpc33, hm33, hx10_33, hr33⟩ := step_ld_ex (regions := regions) (s := sL)
      (idx := 2711) (rd := .x10) (addr := al.as18Base + 72) (by omega) hpcL dec_2711
      (by rw [hx28L, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hw_fnd.toRead.1 hw_fnd.toRead.2.1 hw_fnd.toRead.2.2 (by decide)
    obtain ⟨s34, r34, hpc34, hm34, hx1_34, hr34⟩ := step_ld_ex (regions := regions) (s := s33)
      (idx := 2712) (rd := .x1) (addr := al.as18Base + 0) (by omega) hpc33 dec_2712
      (by rw [hr33 .x28 (by decide), hx28L, sext12_zero, BitVec.add_zero]; simp)
      hw_ra.toRead.1 hw_ra.toRead.2.1 hw_ra.toRead.2.2 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s34)
      (idx := 2713) (target := ret) (by omega) hpc34 dec_2713
      (by rw [hx1_34, rdW_of_mem_eq hm33, hraL]) hret
    have hmf_L : sf.mem = sL.mem := hmf.trans (hm34.trans hm33)
    have hregsf : FPRegs al.bl.lay sf := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hrf r).trans ((hr34 r hnr.1).trans (hr33 r hnr.2))) hregsL
    have hdet : GuardedRunsLe regions sL sf 10 10 :=
      (((GuardedRunsLe.of_exact r33).thenDo (GuardedRunsLe.of_exact r34)).thenDo
        (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide)
    exact (hdet.toRandSpec.map (fun _ => (m', stf.found, stf.bestC))).weaken le_rfl le_rfl fun res s' ⟨_, hres, hs'⟩ => by
      subst hres; subst hs'
      refine ⟨hpcf, hregsf, hmemL_om.trans (MemExcept.of_mem_eq hmf_L _),
        by rw [hrf .x10, hr34 .x10 (by decide), hx10_33, show al.as18Base + 72 = al.as18Base + OFF_AS18_FOUND from rfl, hfoundL],
        rfl,
        fun hf => ⟨by omega, by rw [rdW_of_mem_eq hmf_L]; exact hbkzmL,
          fun w => by rw [rdW_of_mem_eq hmf_L]; exact hbestCL hf w⟩,
        ⟨gen_id + AS18_ORACLE_LADDERS, le_rfl,
          by rw [rdW_of_mem_eq hmf_L]; exact hgenL,
          fun t idx => by rw [rdW_of_mem_eq hmf_L]; exact htleL t idx⟩⟩

end HermiteSVP.Gen

