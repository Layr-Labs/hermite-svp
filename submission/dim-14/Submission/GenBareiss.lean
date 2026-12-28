import Submission.BigIntOps3
import Submission.LLLMathGen2

/-!
# Verified Exact Bareiss Gram-Schmidt (`bareiss_gs`, 773..1001)

Computes exact lower-triangular Bareiss minors `M[i][j] = minorB (gramMat B) j i j`
for all `0 ≤ j ≤ i < k` in `L`-limb two's-complement arithmetic, given:
- `hdet : (Matrix.of B).det ≠ 0` (so every `bD (gramMat B) m > 0`),
- `hmbnd : ∀ m i j, m ≤ k → i < k → j < k → |minorB (gramMat B) m i j| < 2 ^ (64 * L - 1)`,
- `hpbnd : ∀ i j s, i < k → j < k → s ≤ k → |∑ t : Fin k, if t.val < s then B i t * B j t else 0| < 2 ^ (64 * L - 1)`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Lower-triangular slot index `i * (i + 1) / 2 + j`. -/
def triIdx (i j : Nat) : Nat := i * (i + 1) / 2 + j

/-- Memory address of `M[i][j]` (`L` limbs). -/
def triAddr (mBase L i j : Nat) : Nat := mBase + triIdx i j * (8 * L)

/-- Memory address of `B[i][t]` (row-major `i64` array). -/
def bAddr (bBase k i t : Nat) : Nat := bBase + (i * (8 * k) + 8 * t)

/-- Read `k × k` signed `i64` row-basis matrix `B` from `bBase`. -/
def readB (s : State) (bBase k : Nat) : Fin k → Fin k → Int :=
  fun i t => (rdW s (bAddr bBase k i.val t.val)).toInt

/-- Header slots modified by `bareiss_gs`. -/
def BareissHdr (sb a : Nat) : Prop :=
  a = sb + 16 ∨ a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨
  a = sb + 88 ∨ a = sb + 96 ∨ a = sb + 104 ∨ InRange a (sb + 128) (sb + 216)

/-- Complete memory footprint modified by `bareiss_gs`. -/
def BareissMod (mBase k L sb tb : Nat) (a : Nat) : Prop :=
  InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
  InRange a tb (tb + 16 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
  InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
  BareissHdr sb a

/-- `triIdx` monotonicity / injectivity for lower triangle `0 ≤ j ≤ i < k`. -/
theorem triIdx_lt {k i j : Nat} (hi : i < k) (hj : j ≤ i) :
    triIdx i j < k * (k + 1) / 2 := by
  unfold triIdx
  have h1 : i * (i + 1) / 2 + i + 1 = (i + 1) * (i + 2) / 2 := by
    have hev : Even (i * (i + 1)) := Nat.even_mul_succ_self i
    have hmul : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; omega
  have h2 : (i + 1) * (i + 2) ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (i + 1) * (i + 2) / 2 ≤ k * (k + 1) / 2 := Nat.div_le_div_right h2
  omega

theorem triIdx_ne {i1 j1 i2 j2 : Nat} (hj1 : j1 ≤ i1) (hj2 : j2 ≤ i2)
    (hne : i1 ≠ i2 ∨ j1 ≠ j2) : triIdx i1 j1 ≠ triIdx i2 j2 := by
  unfold triIdx
  have hlt_row : ∀ {a b : Nat}, a < b → a * (a + 1) / 2 + a < b * (b + 1) / 2 := by
    intro a b hab
    have hstep : a * (a + 1) / 2 + a + 1 = (a + 1) * (a + 2) / 2 := by
      have hmul : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; omega
    have hle : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  intro heq
  rcases hne with hi | hj
  · rcases Nat.lt_or_gt_of_ne hi with h | h
    · have := hlt_row h; omega
    · have := hlt_row h; omega
  · have hi : i1 = i2 := by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := hlt_row h; omega
      · have := hlt_row h; omega
    subst hi; omega

theorem triAddr_disj {mBase L i1 j1 i2 j2 : Nat} (hj1 : j1 ≤ i1) (hj2 : j2 ≤ i2)
    (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    triAddr mBase L i1 j1 + 8 * L ≤ triAddr mBase L i2 j2 ∨
    triAddr mBase L i2 j2 + 8 * L ≤ triAddr mBase L i1 j1 := by
  have ht := triIdx_ne hj1 hj2 hne
  unfold triAddr
  rcases Nat.lt_or_gt_of_ne ht with h | h
  · left; have : (triIdx i1 j1 + 1) * (8 * L) ≤ triIdx i2 j2 * (8 * L) := Nat.mul_le_mul_right _ h; nlinarith
  · right; have : (triIdx i2 j2 + 1) * (8 * L) ≤ triIdx i1 j1 * (8 * L) := Nat.mul_le_mul_right _ h; nlinarith

theorem triAddr_buf {regions : MemoryRegions} {mBase k L i j : Nat} {w : Bool}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) w) (hi : i < k) (hj : j ≤ i) :
    BufOk regions (triAddr mBase L i j) L w := by
  have ht := triIdx_lt hi hj
  have hlt := hm.lt_pow64
  have h1 := hm.sub (off := triIdx i j * L) (n := L) (by
    have : (triIdx i j + 1) * L ≤ k * (k + 1) / 2 * L := Nat.mul_le_mul_right _ ht; nlinarith)
  simpa [triAddr, show 8 * (triIdx i j * L) = triIdx i j * (8 * L) by ring] using h1

theorem triAddr_ge (mBase L i j : Nat) : mBase ≤ triAddr mBase L i j :=
  Nat.le_add_right _ _

theorem triAddr_le_end {mBase k L i j : Nat} (hi : i < k) (hj : j ≤ i) :
    triAddr mBase L i j + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := by
  have ht := triIdx_lt hi hj
  have : (triIdx i j + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ ht
  unfold triAddr; nlinarith

theorem bv64_triIdx_mul8L {i j L : Nat} (hi : i < 2 ^ 30) (hj : j ≤ i) (hL : L < 2 ^ 50) :
    ((BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) *
      BitVec.ofNat 64 (8 * L) = BitVec.ofNat 64 (triIdx i j * (8 * L)) := by
  have h1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := bv64_add_one (by omega)
  have h2 : BitVec.ofNat 64 i * BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 (i * (i + 1)) := (BitVec.ofNat_mul _ _).symm
  have h3 : BitVec.ofNat 64 (i * (i + 1)) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (i * (i + 1) / 2) := by
    apply BitVec.eq_of_toNat_eq
    have hmul_lt : i * (i + 1) < 2 ^ 64 := by nlinarith
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow,
        bv64_toNat_eq hmul_lt, bv64_toNat_eq (by omega)]
  rw [h1, h2, h3, bv64_add, ← BitVec.ofNat_mul]; rfl

theorem bv64_slot_addr {base slot L : Nat} (h : base + slot * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 slot * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (base + slot * (8 * L)) := by
  rw [← BitVec.ofNat_mul, bv64_add]

theorem getS_set_i64_val {w : BitVec 64} {s' : State} {dst L : Nat} (hLpos : 0 < L)
    (heq : getS s' dst L = w.toInt) : getS s' dst L = w.toInt := heq

theorem getS_trunc_eq {s : State} {ptr L : Nat} {v : Int} (hLpos : 0 < L)
    (h2 : getS s ptr (2 * L) = v)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ v) (hhi : v < 2 ^ (64 * L - 1)) :
    getS s ptr L = v := by
  have hsplit : ∀ m, getU s ptr (L + m) = getU s ptr L + (∑ j ∈ Finset.range m, (rdW s (ptr + 8 * (L + j))).toNat * 2 ^ (64 * j)) * 2 ^ (64 * L) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show L + (m + 1) = (L + m) + 1 by omega, getU_succ, ih, Finset.sum_range_succ,
          show 64 * (L + m) = 64 * m + 64 * L by omega, Nat.pow_add]; ring
  have h2L : getU s ptr (2 * L) = getU s ptr L + (∑ j ∈ Finset.range L, (rdW s (ptr + 8 * (L + j))).toNat * 2 ^ (64 * j)) * 2 ^ (64 * L) := by
    simpa [two_mul] using hsplit L
  have hmod : getU s ptr L = getU s ptr (2 * L) % 2 ^ (64 * L) := by
    rw [h2L, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (getU_lt s ptr L)]
  have hv_mod : (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) = v % (2 ^ (64 * L) : Int) := by
    have hdvd : (2 ^ (64 * L) : Int) ∣ (2 ^ (64 * (2 * L)) : Int) := pow_dvd_pow 2 (by omega)
    unfold getS at h2; dsimp only at h2
    split_ifs at h2
    · rw [h2]
    · rw [← h2]; simp [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd]
  apply getS_eq_val_of_getU hLpos hlo hhi
  have : ((getU s ptr L : Nat) : Int) = (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) := by
    exact_mod_cast hmod
  rw [this, hv_mod]; simp [Int.sub_emod]

theorem getS_add_of_getU {s s' : State} {dst pa pb L : Nat} (hLpos : 0 < L)
    (hu : getU s' dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  apply getS_eq_val_of_getU hLpos hlo hhi
  have ha : (getU s pa L : Int) % (2 ^ (64 * L) : Int) = getS s pa L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hb : (getU s pb L : Int) % (2 ^ (64 * L) : Int) = getS s pb L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have : (getU s' dst L : Int) = ((getU s pa L : Int) + (getU s pb L : Int)) % (2 ^ (64 * L) : Int) := by
    exact_mod_cast hu
  rw [this, Int.add_emod, ha, hb, ← Int.add_emod]; simp [Int.sub_emod]

theorem getS_sub_of_getU {s s' : State} {dst pa pb L : Nat} (hLpos : 0 < L)
    (hu : getU s' dst L = (getU s pa L + (2 ^ (64 * L) - getU s pb L)) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  apply getS_eq_val_of_getU hLpos hlo hhi
  have ha : (getU s pa L : Int) % (2 ^ (64 * L) : Int) = getS s pa L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hb : (getU s pb L : Int) % (2 ^ (64 * L) : Int) = getS s pb L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hltb := getU_lt s pb L
  have : (getU s' dst L : Int) = ((getU s pa L : Int) + ((2 ^ (64 * L) : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) := by
    rw [hu]; push_cast [hltb.le]; rfl
  rw [this, show ((getU s pa L : Int) + ((2 ^ (64 * L) : Int) - (getU s pb L : Int))) =
      (getU s pa L : Int) - (getU s pb L : Int) + (2 ^ (64 * L) : Int) by ring,
      Int.add_emod_right]
  have hsub : ((getU s pa L : Int) - (getU s pb L : Int)) % (2 ^ (64 * L) : Int) =
      (getS s pa L - getS s pb L) % (2 ^ (64 * L) : Int) := by
    rw [Int.sub_emod, ha, hb, ← Int.sub_emod]
  rw [hsub]; simp [Int.sub_emod]

/-- Helper: body of `bg_gt_loop` (792..823) computing `T_A := B[i][t] * B[j][t]`. -/
private theorem bg_gt_load_mul {regions : MemoryRegions} {s0 : State} {bBase k L sb tb i j t : Nat}
    (hb : BufOk regions bBase (k * k) false)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 50) (hk : k < 2 ^ 20)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 41 * (8 * L) ≤ bBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hi : i < k) (hj : j ≤ i) (ht_lt : t < k)
    (htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64)
    {s2 : State}
    (hpc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 792))
    (hx8 : s2.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s2.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s2.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s2.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s2.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s2.getReg .x22 = BitVec.ofNat 64 tb)
    (hx27 : s2.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h96 : rdW s2 (sb + 96) = BitVec.ofNat 64 i)
    (h104 : rdW s2 (sb + 104) = BitVec.ofNat 64 j)
    (h88 : rdW s2 (sb + 88) = BitVec.ofNat 64 t)
    (hx7 : s2.getReg .x7 = BitVec.ofNat 64 t)
    (hb_eq : ∀ r c, r < k → c < k → rdW s2 (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c)) :
    ∃ ms : State, GuardedRunsLe regions s2 ms
        (165 + 76 * L + L * (13 + 21 * L)) (169 + 76 * L + L * (13 + 21 * L)) ∧
      ms.pc = BitVec.ofNat 64 (4096 + 4 * 824) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → ms.getReg r = s2.getReg r) ∧
      MemExcept s2 ms (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208) ∧
      getS ms tb L = readB s0 bBase k ⟨i, hi⟩ ⟨t, ht_lt⟩ * readB s0 bBase k ⟨j, by omega⟩ ⟨t, ht_lt⟩ := by
  have hLpos : 0 < L := by omega
  let ta := tb
  let tsd := tb + 13 * (8 * L)
  let tse := tb + 14 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have h88r := hhdr.toRead.word (show 11 < 32 by decide)
  let bi_t := readB s0 bBase k ⟨i, hi⟩ ⟨t, ht_lt⟩
  let bj_t := readB s0 bBase k ⟨j, by omega⟩ ⟨t, ht_lt⟩
  -- 792..802: T_SD := B[i][t]
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 792) (addr := sb + 96) (by omega) hpc2 dec_792 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
  have hbi_w := hb.word (i := i * k + t) (by nlinarith)
  have hbi_a : i * (8 * k) + 8 * t = 8 * (i * k + t) := by ring
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 793) (rd := .x28) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpc3 dec_793 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_3, h96, (hr3 .x27 (by decide)).trans hx27, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 794) (rd := .x29) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpc4 dec_794 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans hx7), slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 795) (rd := .x28) (val := BitVec.ofNat 64 (i * (8 * k) + 8 * t)) (by omega) hpc5 dec_795 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr5 .x28 (by decide)).trans hx28_4, hx29_5, bv64_add]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 796) (rd := .x28) (val := BitVec.ofNat 64 (bAddr bBase k i t)) (by omega) hpc6 dec_796 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans hx19))), hx28_6, bv64_add]; rfl) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7) (idx := 797) (addr := bAddr bBase k i t) (by omega) hpc7 dec_797 (by rw [hx28_7, sext12_zero, BitVec.add_zero]) (by simpa [bAddr, hbi_a] using hbi_w.1) (by simpa [bAddr, hbi_a] using hbi_w.2.1) (by simpa [bAddr, hbi_a] using hbi_w.2.2) (by decide)
  have hms8_s : s8.mem = s2.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3))))
  have hx11_bi : s8.getReg .x11 = rdW s0 (bAddr bBase k i t) := by
    rw [hx11_8, show rdW s7 (bAddr bBase k i t) = rdW s2 (bAddr bBase k i t) by simp [rdW, MachineState.getMem, hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3)))]]
    exact hb_eq i t hi ht_lt
  have hcs8 : ∀ r, IsCalleeSaved r → s8.getReg r = s2.getReg r := fun r hr => by
    have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 r hn.2.1).trans ((hr7 r hn.2.2.1).trans ((hr6 r hn.2.2.1).trans ((hr5 r hn.2.2.2).trans ((hr4 r hn.2.2.1).trans (hr3 r hn.1)))))
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 798) (rd := .x10) (val := 13#64) (by omega) hpc8 dec_798 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 799) (rd := .x10) (val := BitVec.ofNat 64 (13 * (8 * L))) (by omega) hpc9 dec_799 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_9, (hr9 .x18 (by decide)).trans ((hcs8 .x18 (by simp [IsCalleeSaved])).trans hx18), show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 800) (rd := .x10) (val := BitVec.ofNat 64 tsd) (by omega) hpc10 dec_800 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hcs8 .x22 (by simp [IsCalleeSaved])).trans hx22)), hx10_10, bv64_add]) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 801) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpc11 dec_801 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hcs8 .x9 (by simp [IsCalleeSaved])).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12) (idx := 802) (target := lbl_bi_set_i64) (by omega) hpc12 dec_802 (pc_jal_bwd (off := 2094380) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hms13_s : s13.mem = s2.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hms8_s))))
  obtain ⟨sd1, rsd1, hpc_sd1, hreg_sd1, hmem_sd1, hS_sd1⟩ :=
    run_bi_set_i64 h_tsd hLpos (by omega) (by omega) hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
      ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_bi)))))
      ((hr13 .x12 (by decide)).trans hx12_12)
  have hcs_sd1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sd1.getReg r = s2.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_sd1 r hn.1).trans ((hr13 r h1).trans ((hr12 r hn.2.2).trans ((hr11 r hn.2.1).trans ((hr10 r hn.2.1).trans ((hr9 r hn.2.1).trans (hcs8 r hr))))))
  -- 803..814: T_SE := B[j][t]
  have h21_sd1 := (hcs_sd1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h27_sd1 := (hcs_sd1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27
  have h19_sd1 := (hcs_sd1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19
  have h18_sd1 := (hcs_sd1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h22_sd1 := (hcs_sd1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h9_sd1 := (hcs_sd1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have hsd1_hdr : ∀ off, (off = 88 ∨ off = 104) → rdW sd1 (sb + off) = rdW s2 (sb + off) := fun off hoff => by
    rw [hmem_sd1.rdW_eq (by rcases hoff with rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hms13_s]
  obtain ⟨u1, ru1, hpcu1, hmu1, hx6_u1, hru1⟩ := step_ld_ex (regions := regions) (s := sd1) (idx := 803) (addr := sb + 104) (by omega) hpc_sd1 dec_803 (by rw [h21_sd1, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx28_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 804) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k))) (by omega) hpcu1 dec_804 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_u1, (hsd1_hdr 104 (Or.inr rfl)).trans h104, (hru1 .x27 (by decide)).trans h27_sd1, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx7_u3, hru3⟩ := step_ld_ex (regions := regions) (s := u2) (idx := 805) (addr := sb + 88) (by omega) hpcu2 dec_805 (by rw [(hru2 .x21 (by decide)).trans ((hru1 .x21 (by decide)).trans h21_sd1), show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx29_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 806) (rd := .x29) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpcu3 dec_806 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx7_u3, show rdW u2 (sb + 88) = rdW sd1 (sb + 88) by simp [rdW, MachineState.getMem, hmu2, hmu1], (hsd1_hdr 88 (Or.inl rfl)).trans h88, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx28_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 807) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k) + 8 * t)) (by omega) hpcu4 dec_807 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru4 .x28 (by decide)).trans ((hru3 .x28 (by decide)).trans hx28_u2), hx29_u4, bv64_add]) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx28_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 808) (rd := .x28) (val := BitVec.ofNat 64 (bAddr bBase k j t)) (by omega) hpcu5 dec_808 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru5 .x19 (by decide)).trans ((hru4 .x19 (by decide)).trans ((hru3 .x19 (by decide)).trans ((hru2 .x19 (by decide)).trans ((hru1 .x19 (by decide)).trans h19_sd1)))), hx28_u5, bv64_add]; rfl) (by decide)
  have hbj_lt : j * k + t < k * k := by nlinarith
  have hbj_a : j * (8 * k) + 8 * t = 8 * (j * k + t) := by ring
  have hbj_w := hb.word (i := j * k + t) hbj_lt
  obtain ⟨u7, ru7, hpcu7, hmu7, hx11_u7, hru7⟩ := step_ld_ex (regions := regions) (s := u6) (idx := 809) (addr := bAddr bBase k j t) (by omega) hpcu6 dec_809 (by rw [hx28_u6, sext12_zero, BitVec.add_zero]) (by simpa [bAddr, hbj_a] using hbj_w.1) (by simpa [bAddr, hbj_a] using hbj_w.2.1) (by simpa [bAddr, hbj_a] using hbj_w.2.2) (by decide)
  have hmu7_sd1 : u7.mem = sd1.mem := hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))
  have hx11_bj : u7.getReg .x11 = rdW s0 (bAddr bBase k j t) := by
    rw [hx11_u7, show rdW u6 (bAddr bBase k j t) = rdW sd1 (bAddr bBase k j t) by simp [rdW, MachineState.getMem, hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))]]
    rw [hmem_sd1.rdW_eq (by unfold bAddr; rw [hbj_a]; omega) (by unfold bAddr; rw [hbj_a]; rcases hb_tb with h|h <;> omega), show rdW s13 (bAddr bBase k j t) = rdW s2 (bAddr bBase k j t) by simp [rdW, MachineState.getMem, hms13_s]]
    exact hb_eq j t (by omega) ht_lt
  have hcs_u7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u7.getReg r = s2.getReg r := fun r hr h1 => by
    have hn : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hru7 r hn.2.2.1).trans ((hru6 r hn.2.2.2.1).trans ((hru5 r hn.2.2.2.1).trans ((hru4 r hn.2.2.2.2).trans ((hru3 r hn.2.1).trans ((hru2 r hn.2.2.2.1).trans ((hru1 r hn.1).trans (hcs_sd1 r hr h1)))))))
  obtain ⟨u8, ru8, hpcu8, hmu8, hx10_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 810) (rd := .x10) (val := 14#64) (by omega) hpcu7 dec_810 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx10_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 811) (rd := .x10) (val := BitVec.ofNat 64 (14 * (8 * L))) (by omega) hpcu8 dec_811 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u8, (hru8 .x18 (by decide)).trans ((hcs_u7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx10_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 812) (rd := .x10) (val := BitVec.ofNat 64 tse) (by omega) hpcu9 dec_812 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x22 (by decide)).trans ((hru8 .x22 (by decide)).trans ((hcs_u7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_u9, bv64_add]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx12_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 813) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcu10 dec_813 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru10 .x9 (by decide)).trans ((hru9 .x9 (by decide)).trans ((hru8 .x9 (by decide)).trans ((hcs_u7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx1_u12, hru12⟩ := step_jal_ex (regions := regions) (s := u11) (idx := 814) (target := lbl_bi_set_i64) (by omega) hpcu11 dec_814 (pc_jal_bwd (off := 2094332) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hmu12_sd1 : u12.mem = sd1.mem := hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans hmu7_sd1))))
  obtain ⟨se1, rse1, hpc_se1, hreg_se1, hmem_se1, hS_se1⟩ :=
    run_bi_set_i64 h_tse hLpos (by omega) (by omega) hpcu12 hx1_u12
      ((hru12 .x10 (by decide)).trans ((hru11 .x10 (by decide)).trans hx10_u10))
      ((hru12 .x11 (by decide)).trans ((hru11 .x11 (by decide)).trans ((hru10 .x11 (by decide)).trans ((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans hx11_bj)))))
      ((hru12 .x12 (by decide)).trans hx12_u11)
  have hcs_se1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → se1.getReg r = s2.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_se1 r hn.1).trans ((hru12 r h1).trans ((hru11 r hn.2.2).trans ((hru10 r hn.2.1).trans ((hru9 r hn.2.1).trans ((hru8 r hn.2.1).trans (hcs_u7 r hr h1))))))
  -- 815..823: bi_mul_s(T_A, T_SD, T_SE, L)
  have h22_se1 := (hcs_se1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_se1 := (hcs_se1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_se1 := (hcs_se1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h21_se1 := (hcs_se1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := se1) (idx := 815) (rd := .x10) (val := BitVec.ofNat 64 ta) (by omega) hpc_se1 dec_815 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h22_se1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx11_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 816) (rd := .x11) (val := 13#64) (by omega) hpcm1 dec_816 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx11_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 817) (rd := .x11) (val := BitVec.ofNat 64 (13 * (8 * L))) (by omega) hpcm2 dec_817 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m2, (hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_se1), show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 818) (rd := .x11) (val := BitVec.ofNat 64 tsd) (by omega) hpcm3 dec_818 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_se1)), hx11_m3, bv64_add]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 819) (rd := .x12) (val := 14#64) (by omega) hpcm4 dec_819 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx12_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 820) (rd := .x12) (val := BitVec.ofNat 64 (14 * (8 * L))) (by omega) hpcm5 dec_820 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_se1)))), show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 821) (rd := .x12) (val := BitVec.ofNat 64 tse) (by omega) hpcm6 dec_821 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_se1))))), hx12_m6, bv64_add]) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx13_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 822) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm7 dec_822 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans h9_se1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx1_m9, hrm9⟩ := step_jal_ex (regions := regions) (s := m8) (idx := 823) (target := lbl_bi_mul_s) (by omega) hpcm8 dec_823 (pc_jal_bwd (off := 2094936) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm9_se1 : m9.mem = se1.mem := hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))
  obtain ⟨ms, rms, hpcms, hregms, hmemms, hSms⟩ :=
    run_bi_mul_s h_ta h_tsd.toRead h_tse.toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by rcases htb_hdr with h|h <;> omega) (by rcases htb_hdr with h|h <;> omega)
      (by rcases htb_hdr with h|h <;> omega) (by rcases htb_hdr with h|h <;> omega) (by rcases htb_hdr with h|h <;> omega)
      hpcm9 hx1_m9
      ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans ((hrm3 .x10 (by decide)).trans ((hrm2 .x10 (by decide)).trans hx10_m1))))))))
      ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4)))))
      ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans hx12_m7))
      ((hrm9 .x13 (by decide)).trans hx13_m8)
      ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_se1)))))))))
      ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans h21_se1)))))))))
      ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_se1)))))))))
  have hprod_ta : getS ms ta (2 * L) = bi_t * bj_t := by
    rw [hSms, show getS m9 tsd L = getS se1 tsd L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmm9_se1],
        show getS m9 tse L = getS se1 tse L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmm9_se1],
        show getS se1 tsd L = getS sd1 tsd L from getS_congr fun l hl => by
          rw [hmem_se1.rdW_eq (by omega) (Or.inl (by omega))]
          simp [rdW, MachineState.getMem, hmu12_sd1], hS_sd1, hS_se1]
    rfl
  have hta_L : getS ms ta L = bi_t * bj_t := by
    have hbi_abs : |bi_t| ≤ 2 ^ 63 := by
      have h := (rdW s0 (bAddr bBase k i t)).toInt_lt
      have h2 := (rdW s0 (bAddr bBase k i t)).le_toInt
      dsimp [bi_t, readB]; rw [abs_le]; constructor <;> omega
    have hbj_abs : |bj_t| ≤ 2 ^ 63 := by
      have h := (rdW s0 (bAddr bBase k j t)).toInt_lt
      have h2 := (rdW s0 (bAddr bBase k j t)).le_toInt
      dsimp [bj_t, readB]; rw [abs_le]; constructor <;> omega
    have hprod_abs : |bi_t * bj_t| < 2 ^ (64 * L - 1) := by
      rw [abs_mul]
      have hle : |bi_t| * |bj_t| ≤ 2 ^ 126 := by
        calc |bi_t| * |bj_t| ≤ 2 ^ 63 * 2 ^ 63 := mul_le_mul hbi_abs hbj_abs (abs_nonneg _) (by positivity)
          _ = 2 ^ 126 := by norm_num
      have hltp : (2 ^ 126 : Int) < 2 ^ (64 * L - 1) := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 126 < 64 * L - 1)
      omega
    exact getS_trunc_eq hLpos hprod_ta (by have := abs_lt.mp hprod_abs; omega) (abs_lt.mp hprod_abs).2
  have hcs_ms : ∀ r, IsCalleeSaved r → r ≠ .x1 → ms.getReg r = s2.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregms r hr).trans ((hrm9 r h1).trans ((hrm8 r hn.2.2.2).trans ((hrm7 r hn.2.2.1).trans
      ((hrm6 r hn.2.2.1).trans ((hrm5 r hn.2.2.1).trans ((hrm4 r hn.2.1).trans ((hrm3 r hn.2.1).trans
        ((hrm2 r hn.2.1).trans ((hrm1 r hn.1).trans (hcs_se1 r hr h1))))))))))
  have hmem_ms : MemExcept s2 ms (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
      InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
      InRange a (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
      a = sb + 24 ∨ a = sb + 32 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208) :=
    (MemExcept.of_mem_eq hms13_s _).trans ((MemExcept.of_memOnlyIn hmem_sd1 fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))).trans
      ((MemExcept.of_mem_eq hmu12_sd1 _).trans ((MemExcept.of_memOnlyIn hmem_se1 fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((MemExcept.of_mem_eq hmm9_se1 _).trans (hmemms.mono fun a ha => by
          rcases ha with h|h|h
          · exact Or.inl ⟨h.1, by have := h.2; omega⟩
          · rcases h with rfl|rfl|h|rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          · exact Or.inr (Or.inl h))))))
  have r_s1_le : GuardedRunsLe regions s2 sd1 (18 + 6 * L) (19 + 6 * L) :=
    ((GuardedRunsLe.of_exact ((((((((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)).thenDo rsd1).mono (by omega) (by simp only [instructionCycles]; omega)
  have r_s2_le : GuardedRunsLe regions sd1 se1 (18 + 6 * L) (19 + 6 * L) :=
    ((GuardedRunsLe.of_exact (((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)).thenDo rse1).mono (by omega) (by simp only [instructionCycles]; omega)
  have r_s3_le : GuardedRunsLe regions se1 ms (129 + 64 * L + L * (13 + 21 * L)) (131 + 64 * L + L * (13 + 21 * L)) :=
    ((GuardedRunsLe.of_exact ((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9)).thenDo rms).mono (by omega) (by simp only [instructionCycles]; omega)
  exact ⟨ms, ((r_s1_le.thenDo r_s2_le).thenDo r_s3_le).mono (by omega) (by omega), hpcms, hcs_ms, hmem_ms, hta_L⟩

/-- Helper: partial Gram dot product loop `bg_gt` (790..834). -/
private theorem bg_gt_loop {regions : MemoryRegions} {s0 : State} {bBase mBase k L sb tb : Nat}
    (hb : BufOk regions bBase (k * k) false)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 50) (hk : k < 2 ^ 20)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 41 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {i j : Nat} (hi : i < k) (hj : j ≤ i)
    (hpbnd : ∀ n, n ≤ k →
      |∑ t : Fin k, if t.val < n then
        (readB s0 bBase k ⟨i, hi⟩ t) * (readB s0 bBase k ⟨j, by omega⟩ t) else 0| < 2 ^ (64 * L - 1)) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 790) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 16) = rdW s0 (sb + 16) →
      rdW s (sb + 96) = BitVec.ofNat 64 i →
      rdW s (sb + 104) = BitVec.ofNat 64 j →
      rdW s (sb + 88) = BitVec.ofNat 64 t →
      (∀ r c, r < k → c < k → rdW s (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c)) →
      getS s (tb + 40 * (8 * L)) L =
        (∑ c : Fin k, if c.val < t then readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c else (0 : Int)) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (2 + rem * (180 + 110 * L + L * (13 + 21 * L)))
          (2 + rem * (230 + 120 * L + L * (13 + 21 * L))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 835) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
          InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
          InRange a (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
          InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
          a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 88 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208) ∧
        getS sf (tb + 40 * (8 * L)) L =
          ∑ c : Fin k, readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c := by
  have hLpos : 0 < L := by omega
  let ta := tb
  let tsd := tb + 13 * (8 * L)
  let tse := tb + 14 * (8 * L)
  let bars := tb + 40 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64 := by have := h_bars.lt_pow64; omega
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have h88r := hhdr.toRead.word (show 11 < 32 by decide)
  have h88w := hhdr.word (show 11 < 32 by decide)
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx27 h16 h96 h104 h88 hb_eq hacc
    have ht : t = k := by omega
    subst ht
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 790) (addr := sb + 88) (by omega) hpc dec_790 (by rw [hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    have hge := bv64_bge_true_of_ge (i := t) (L := t) le_rfl (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 791) (target := 835) (by omega) hpc1 dec_791 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_1, h88, (hr1 .x8 (by decide)).trans hx8, hge, hpc1]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (176 : BitVec 13) = BitVec.ofNat 13 176 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 791) (target := 835) (off := 176) (by decide) (by decide)))
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r hr _ => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)),
      MemExcept.of_mem_eq (hm2.trans hm1) _, ?_⟩
    rw [show getS s2 (tb + 40 * (8 * L)) L = getS s (tb + 40 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hm2.trans hm1], hacc]
    exact Finset.sum_congr rfl fun c _ => by simp [c.isLt]
  | succ rem ih =>
    intro t s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx27 h16 h96 h104 h88 hb_eq hacc
    have ht_lt : t < k := by omega
    have hlt := bv64_bge_false_of_lt (i := t) (L := k) ht_lt (by omega)
    let bi_t := readB s0 bBase k ⟨i, hi⟩ ⟨t, ht_lt⟩
    let bj_t := readB s0 bBase k ⟨j, by omega⟩ ⟨t, ht_lt⟩
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 790) (addr := sb + 88) (by omega) hpc dec_790 (by rw [hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 791) (target := 792) (by omega) hpc1 dec_791 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [hx7_1, h88, (hr1 .x8 (by decide)).trans hx8, hlt]; simp only [hpc1]; exact congrArg s1.setPC (pc_add4 791))
    have hm2_s : s2.mem = s.mem := hm2.trans hm1
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    obtain ⟨ms, rms, hpcms, hcs_ms2, hmem_ms2, hta_L⟩ :=
      bg_gt_load_mul (s0 := s0) hb h_ta h_tsd h_tse h_sa h_sb hhdr hL2 hL hk hb_tb htb_hdr hi hj ht_lt htb_lt hpc2
        ((hcs2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs2 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs2 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        (by simp [rdW, MachineState.getMem, hm2_s]; exact h96)
        (by simp [rdW, MachineState.getMem, hm2_s]; exact h104)
        (by simp [rdW, MachineState.getMem, hm2_s]; exact h88)
        ((hr2 .x7).trans (hx7_1.trans h88))
        (fun r c hr hc => by simp [rdW, MachineState.getMem, hm2_s]; exact hb_eq r c hr hc)
    -- 824..834: bi_add(T_BARS, T_BARS, T_A, L); t += 1; loop
    have hcs_ms : ∀ r, IsCalleeSaved r → r ≠ .x1 → ms.getReg r = s.getReg r := fun r hr h1 => (hcs_ms2 r hr h1).trans (hcs2 r hr h1)
    have h22_ms := (hcs_ms .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h18_ms := (hcs_ms .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_ms := (hcs_ms .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    have h21_ms := (hcs_ms .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := ms) (idx := 824) (rd := .x10) (val := 40#64) (by omega) hpcms dec_824 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 825) (rd := .x10) (val := BitVec.ofNat 64 (40 * (8 * L))) (by omega) hpca1 dec_825 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans h18_ms, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 826) (rd := .x10) (val := BitVec.ofNat 64 bars) (by omega) hpca2 dec_826 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans h22_ms), hx10_a2, bv64_add]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 827) (rd := .x11) (val := BitVec.ofNat 64 bars) (by omega) hpca3 dec_827 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 828) (rd := .x12) (val := BitVec.ofNat 64 ta) (by omega) hpca4 dec_828 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans h22_ms))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx13_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 829) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca5 dec_829 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans h9_ms)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 830) (target := lbl_bi_add) (by omega) hpca6 dec_830 (pc_jal_bwd (off := 2094364) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
    have hma7_ms : a7.mem = ms.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    have h_ta_L : BufOk regions ta L false := h_ta.toRead.sub (off := 0) (n := L) (by omega) |> fun h => by simpa using h
    obtain ⟨ad, rad, hpc_ad, hreg_ad, hmem_ad, hU_ad⟩ :=
      run_bi_add h_bars h_bars.toRead h_ta_L (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca7 hx1_a7
        ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))
        ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))
        ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans hx12_a5))
        ((hra7 .x13 (by decide)).trans hx13_a6)
    have hmem_ms_s : MemExcept s ms (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 88 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208) :=
      (MemExcept.of_mem_eq hm2_s _).trans (hmem_ms2.mono fun a ha => by
        rcases ha with h|h|h|rfl|rfl|h|rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    have hsum_succ : (∑ c : Fin k, if c.val < t then readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c else 0) +
        bi_t * bj_t = ∑ c : Fin k, if c.val < t + 1 then readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c else 0 := by
      have hdiff : (∑ c : Fin k, if c.val < t + 1 then readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c else 0) -
          (∑ c : Fin k, if c.val < t then readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c else 0) = bi_t * bj_t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨t, ht_lt⟩]
        · simp [bi_t, bj_t]
        · intro c _ hne; have : c.val ≠ t := fun h => hne (Fin.ext h)
          by_cases hc : c.val < t <;> simp [hc, show c.val < t + 1 ↔ c.val < t by omega]
        · simp
      linarith
    have hbars_ad : getS ad bars L = ∑ c : Fin k, if c.val < t + 1 then readB s0 bBase k ⟨i, hi⟩ c * readB s0 bBase k ⟨j, by omega⟩ c else 0 := by
      have hbars_a7 : getS a7 bars L = getS s bars L := getS_congr fun l hl => by
        rw [show rdW a7 (bars + 8 * l) = rdW ms (bars + 8 * l) by simp [rdW, MachineState.getMem, hma7_ms]]
        rw [hmem_ms2 (bars + 8 * l) (by omega) (by simp only [InRange]; push Not; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega)⟩)]
        simp [rdW, MachineState.getMem, hm2_s]
      have hta_a7 : getS a7 ta L = bi_t * bj_t := by
        rw [show getS a7 ta L = getS ms ta L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma7_ms]]; exact hta_L
      have hbd := abs_lt.mp (hpbnd (t + 1) (by omega))
      rw [← hsum_succ, ← hacc, ← hbars_a7, ← hta_a7]
      exact getS_add_of_getU hLpos hU_ad (by rw [hbars_a7, hacc, hta_a7, hsum_succ]; omega) (by rw [hbars_a7, hacc, hta_a7, hsum_succ]; omega)
    have hcs_ad : ∀ r, IsCalleeSaved r → r ≠ .x1 → ad.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_ad r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.2.2).trans ((hra5 r hn.2.2.2.1).trans
        ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r hn.2.1).trans (hcs_ms r hr h1))))))))
    have h21_ad := (hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨n1, rn1, hpcn1, hmn1, hx7_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := ad) (idx := 831) (addr := sb + 88) (by omega) hpc_ad dec_831 (by rw [h21_ad, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    have had_hdr : ∀ off, (off = 16 ∨ off = 88 ∨ off = 96 ∨ off = 104) → rdW ad (sb + off) = rdW s (sb + off) := fun off hoff => by
      rw [hmem_ad.rdW_eq (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl|rfl|rfl <;> omega)]
      rw [show rdW a7 (sb + off) = rdW ms (sb + off) by simp [rdW, MachineState.getMem, hma7_ms]]
      rw [hmem_ms2 (sb + off) (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (by
        simp only [InRange]; push Not
        rcases hoff with rfl|rfl|rfl|rfl <;>
          exact ⟨htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                 htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                 htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                 by omega, by omega, fun _ => by omega, by omega⟩)]
      simp [rdW, MachineState.getMem, hm2_s]
    have h88_ad : rdW ad (sb + 88) = BitVec.ofNat 64 t := (had_hdr 88 (Or.inr (Or.inl rfl))).trans h88
    have ht1_64 : t + 1 < 2 ^ 64 := by omega
    obtain ⟨n2, rn2, hpcn2, hmn2, hx7_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 832) (rd := .x7) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcn1 dec_832 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx7_n1, h88_ad, bv64_add_one ht1_64]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 833) (addr := sb + 88) (by omega) hpcn2 dec_833 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_ad), show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88w.1 h88w.2.1 h88w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 834) (target := 790) (by omega) hpcn3 dec_834 (pc_jal_bwd (idx := 834) (target := 790) (off := 2096976) (by decide) (by decide) (by omega) (by omega))
    have hmem_n4_ad : MemExcept ad n4 (fun a => a = sb + 88) := fun a ha hne => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfrn3 a ha (by omega)]
      simp [rdW, MachineState.getMem, hmn2, hmn1]
    have hmem_n4_s : MemExcept s n4 (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 88 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208) :=
      hmem_ms_s.trans ((MemExcept.of_mem_eq hma7_ms _).trans ((MemExcept.of_memOnlyIn hmem_ad fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))).trans
        (hmem_n4_ad.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))))
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h7).trans ((hrn1 r h7).trans (hcs_ad r hr h1))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hres⟩ := ih (t + 1) n4 (by omega) hpcn4
      ((hcs_n4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs_n4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_n4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_n4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs_n4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_n4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_n4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      ((hmem_n4_ad (sb + 16) (by omega) (by omega)).trans ((had_hdr 16 (Or.inl rfl)).trans h16))
      ((hmem_n4_ad (sb + 96) (by omega) (by omega)).trans ((had_hdr 96 (Or.inr (Or.inr (Or.inl rfl)))).trans h96))
      ((hmem_n4_ad (sb + 104) (by omega) (by omega)).trans ((had_hdr 104 (Or.inr (Or.inr (Or.inr rfl)))).trans h104))
      (by rw [show rdW n4 (sb + 88) = rdW n3 (sb + 88) by simp [rdW, MachineState.getMem, hmn4], hwrn3, hx7_n2])
      (fun r c hr hc => by
        have hlt_rc : r * k + c < k * k := by nlinarith
        have hrc_eq : bAddr bBase k r c = bBase + 8 * (r * k + c) := by unfold bAddr; ring
        rw [hmem_n4_s (bAddr bBase k r c) (by rw [hrc_eq]; omega)
          (by rw [hrc_eq]; rcases hb_tb with h|h <;> rcases hb_hdr with h2|h2 <;> simp [InRange] <;> omega)]
        exact hb_eq r c hr hc)
      (by rw [show getS n4 bars L = getS ad bars L from getS_congr fun l hl => hmem_n4_ad (bars + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> omega)]; exact hbars_ad)
    have r_pre_le : GuardedRunsLe regions s ms (167 + 76 * L + L * (13 + 21 * L)) (171 + 76 * L + L * (13 + 21 * L)) :=
      ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rms).mono (by omega) (by omega)
    have r_s4_le : GuardedRunsLe regions ms n4 (15 + 15 * L) (16 + 15 * L) :=
      (((GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo rad).thenDo (GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4))).mono (by omega) (by simp only [instructionCycles]; omega)
    refine ⟨sf, ((r_pre_le.thenDo r_s4_le).thenDo rf).mono (by simp only [Nat.succ_mul]; omega) (by simp only [Nat.succ_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1), hmem_n4_s.trans hmemf, hres⟩

/-- Helper: copy `T_BARS` to `M[i][j]` and advance `j` (`835..851`). -/
private theorem bg_gj_copy_inc {regions : MemoryRegions} {mBase k L sb tb i j : Nat}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 50) (hk : k < 2 ^ 20)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hi : i < k) (hj_le : j ≤ i)
    {gt : State}
    (hpc_gt : gt.pc = BitVec.ofNat 64 (4096 + 4 * 835))
    (hx9 : gt.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : gt.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : gt.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : gt.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : gt.getReg .x24 = BitVec.ofNat 64 mBase)
    (h96_gt : rdW gt (sb + 96) = BitVec.ofNat 64 i)
    (h104_gt : rdW gt (sb + 104) = BitVec.ofNat 64 j) :
    ∃ n4 : State, GuardedRunsLe regions gt n4 (20 + 8 * L) (24 + 8 * L) ∧
      n4.pc = BitVec.ofNat 64 (4096 + 4 * 780) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = gt.getReg r) ∧
      MemExcept gt n4 (fun a => InRange a (triAddr mBase L i j) (triAddr mBase L i j + 8 * L) ∨ a = sb + 104) ∧
      rdW n4 (sb + 104) = BitVec.ofNat 64 (j + 1) ∧
      getS n4 (triAddr mBase L i j) L = getS gt (tb + 40 * (8 * L)) L := by
  let bars := tb + 40 * (8 * L)
  have hh_lt := hhdr.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64 := by have := h_bars.lt_pow64; omega
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have h104w := hhdr.word (show 13 < 32 by decide)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := gt) (idx := 835) (addr := sb + 96) (by omega) hpc_gt dec_835 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_ld_ex (regions := regions) (s := c1) (idx := 836) (addr := sb + 104) (by omega) hpcc1 dec_836 (by rw [(hrc1 .x21 (by decide)).trans hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 837) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcc2 dec_837 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x5 (by decide)).trans (hx5_c1.trans h96_gt), sext12_one]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 838) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcc3 dec_838 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc3 .x5 (by decide)).trans ((hrc2 .x5 (by decide)).trans (hx5_c1.trans h96_gt)), hx28_c3]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 839) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcc4 dec_839 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c4]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx28_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 840) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpcc5 dec_840 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c5, (hrc5 .x6 (by decide)).trans ((hrc4 .x6 (by decide)).trans ((hrc3 .x6 (by decide)).trans (hx6_c2.trans (by simp [rdW, MachineState.getMem, hmc1]; exact h104_gt))))]) (by decide)
  have htri_ge : mBase ≤ triAddr mBase L i j := triAddr_ge mBase L i j
  have htri_end : triAddr mBase L i j + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end (mBase := mBase) (L := L) hi hj_le
  have htri_addr_lt : mBase + triIdx i j * (8 * L) < 2 ^ 64 := by unfold triAddr at htri_end; omega
  obtain ⟨c7, rc7, hpcc7, hmc7, hx28_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 841) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i j * (8 * L))) (by omega) hpcc6 dec_841 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c6, (hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) hj_le (by omega)]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx10_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 842) (rd := .x10) (val := BitVec.ofNat 64 (triAddr mBase L i j)) (by omega) hpcc7 dec_842 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc7 .x24 (by decide)).trans ((hrc6 .x24 (by decide)).trans ((hrc5 .x24 (by decide)).trans ((hrc4 .x24 (by decide)).trans ((hrc3 .x24 (by decide)).trans ((hrc2 .x24 (by decide)).trans ((hrc1 .x24 (by decide)).trans hx24)))))), hx28_c7, bv64_add]; rfl) (by decide)
  have hcs_c8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c8.getReg r = gt.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrc8 r hn.2.2.1).trans ((hrc7 r hn.2.2.2).trans ((hrc6 r hn.2.2.2).trans ((hrc5 r hn.2.2.2).trans ((hrc4 r hn.2.2.2).trans ((hrc3 r hn.2.2.2).trans ((hrc2 r hn.2.1).trans (hrc1 r hn.1)))))))
  obtain ⟨c9, rc9, hpcc9, hmc9, hx11_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 843) (rd := .x11) (val := BitVec.ofNat 64 40) (by omega) hpcc8 dec_843 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 40 : BitVec 64) = 40#64 by decide]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx11_c10, hrc10⟩ := step_alu_ex (regions := regions) (s := c9) (idx := 844) (rd := .x11) (val := BitVec.ofNat 64 (40 * (8 * L))) (by omega) hpcc9 dec_844 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c9, (hrc9 .x18 (by decide)).trans ((hcs_c8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx11_c11, hrc11⟩ := step_alu_ex (regions := regions) (s := c10) (idx := 845) (rd := .x11) (val := BitVec.ofNat 64 bars) (by omega) hpcc10 dec_845 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc10 .x22 (by decide)).trans ((hrc9 .x22 (by decide)).trans ((hcs_c8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx11_c10, bv64_add]) (by decide)
  obtain ⟨c12, rc12, hpcc12, hmc12, hx12_c12, hrc12⟩ := step_alu_ex (regions := regions) (s := c11) (idx := 846) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc11 dec_846 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc11 .x9 (by decide)).trans ((hrc10 .x9 (by decide)).trans ((hrc9 .x9 (by decide)).trans ((hcs_c8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c13, rc13, hpcc13, hmc13, hx1_c13, hrc13⟩ := step_jal_ex (regions := regions) (s := c12) (idx := 847) (target := lbl_bi_copy) (by omega) hpcc12 dec_847 (pc_jal_bwd (off := 2094160) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmc13_gt : c13.mem = gt.mem := hmc13.trans (hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))))))))))
  obtain ⟨cf, rcf, hpc_cf, hreg_cf, hmem_cf, _, hS_cf⟩ := run_bi_copy (triAddr_buf hm hi hj_le) h_bars.toRead
    (Or.inr (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
    (by omega) (by omega) hpcc13 hx1_c13
    ((hrc13 .x10 (by decide)).trans ((hrc12 .x10 (by decide)).trans ((hrc11 .x10 (by decide)).trans ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans hx10_c8)))))
    ((hrc13 .x11 (by decide)).trans ((hrc12 .x11 (by decide)).trans hx11_c11))
    ((hrc13 .x12 (by decide)).trans hx12_c12)
  have hcs_cf : ∀ r, IsCalleeSaved r → r ≠ .x1 → cf.getReg r = gt.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_cf r hn.1).trans ((hrc13 r h1).trans ((hrc12 r hn.2.2).trans ((hrc11 r hn.2.1).trans ((hrc10 r hn.2.1).trans ((hrc9 r hn.2.1).trans (hcs_c8 r hr h1))))))
  have h21_cf := (hcs_cf .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h104_cf : rdW cf (sb + 104) = BitVec.ofNat 64 j := by
    rw [hmem_cf.rdW_eq (by omega) (hm_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
    simp [rdW, MachineState.getMem, hmc13_gt]; exact h104_gt
  obtain ⟨n1, rn1, hpcn1, hmn1, hx6_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := cf) (idx := 848) (addr := sb + 104) (by omega) hpc_cf dec_848 (by rw [h21_cf, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx6_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 849) (rd := .x6) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcn1 dec_849 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_n1, h104_cf, bv64_add_one (by omega)]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 850) (addr := sb + 104) (by omega) hpcn2 dec_850 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_cf), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104w.1 h104w.2.1 h104w.2.2
  obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 851) (target := 780) (by omega) hpcn3 dec_851 (pc_jal_bwd (off := 2096868) (by decide) (by decide) (by omega) (by decide))
  have hmem_n4_gt : MemExcept gt n4 (fun a => InRange a (triAddr mBase L i j) (triAddr mBase L i j + 8 * L) ∨ a = sb + 104) :=
    (MemExcept.of_mem_eq hmc13_gt _).trans ((MemExcept.of_memOnlyIn hmem_cf fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
      ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans (fun a ha hn => by
        rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfr_n3 a ha (fun he => hn (Or.inr he))])))
  have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = gt.getReg r := fun r hr h1 => by
    have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h6).trans ((hrn1 r h6).trans (hcs_cf r hr h1))))
  have hM_n4 : getS n4 (triAddr mBase L i j) L = getS gt bars L := by
    rw [show getS n4 (triAddr mBase L i j) L = getS cf (triAddr mBase L i j) L from getS_congr fun l hl => by
      rw [show rdW n4 (triAddr mBase L i j + 8 * l) = rdW n3 (triAddr mBase L i j + 8 * l) by simp [rdW, MachineState.getMem, hmn4],
          hfr_n3 (triAddr mBase L i j + 8 * l) (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega))]
      simp [rdW, MachineState.getMem, hmn2, hmn1],
      hS_cf]; exact getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmc13_gt]
  have r_s4_le : GuardedRunsLe regions gt n4 (20 + 8 * L) (24 + 8 * L) :=
    (((GuardedRunsLe.of_exact ((((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11).thenDo rc12).thenDo rc13)).thenDo rcf).thenDo (GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4))).mono (by omega) (by simp only [instructionCycles]; omega)
  exact ⟨n4, r_s4_le, hpcn4, hcs_n4, hmem_n4_gt, by simp [rdW, MachineState.getMem, hmn4]; exact hwr_n3.trans hx6_n2, hM_n4⟩

/-- Helper: `Gram` inner `j` loop `bg_gj` (780..851), filling `M[i][j] = gramMat B i j` for `0 ≤ j ≤ i`. -/
private theorem bg_gj_loop {regions : MemoryRegions} {s0 : State} {bBase mBase k L sb tb : Nat}
    (hb : BufOk regions bBase (k * k) false)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 50) (hk : k < 2 ^ 20)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 41 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {i : Nat} (hi : i < k)
    (hpbnd : ∀ j n, (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then
        (readB s0 bBase k ⟨i, hi⟩ t) * (readB s0 bBase k ⟨j, by omega⟩ t) else 0| < 2 ^ (64 * L - 1)) :
    ∀ (rem j : Nat) (s : State),
      j + rem = i + 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 780) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 16) = rdW s0 (sb + 16) →
      rdW s (sb + 96) = BitVec.ofNat 64 i →
      rdW s (sb + 104) = BitVec.ofNat 64 j →
      (∀ r c, r < k → c < k → rdW s (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c)) →
      (∀ i' j', (hi' : i' < k) → (hj' : j' ≤ i') → (i' < i ∨ (i' = i ∧ j' < j)) →
        getS s (triAddr mBase L i' j') L = gramMat (readB s0 bBase k) ⟨i', by omega⟩ ⟨j', by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (3 + rem * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L))))
          (3 + rem * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 852) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (BareissMod mBase k L sb tb) ∧
        rdW sf (sb + 16) = rdW s0 (sb + 16) ∧
        rdW sf (sb + 96) = BitVec.ofNat 64 i ∧
        (∀ r c, r < k → c < k → rdW sf (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c)) ∧
        (∀ i' j', (hi' : i' < k) → (hj' : j' ≤ i') → (i' < i ∨ i' = i) →
          getS sf (triAddr mBase L i' j') L = gramMat (readB s0 bBase k) ⟨i', by omega⟩ ⟨j', by omega⟩) := by
  have hLpos : 0 < L := by omega
  let bars := tb + 40 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64 := by have := h_bars.lt_pow64; omega
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have h104w := hhdr.word (show 13 < 32 by decide)
  have h88w := hhdr.word (show 11 < 32 by decide)
  intro rem
  induction rem with
  | zero =>
    intro j s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h16 h96 h104 hb_eq hM_eq
    have hj_eq : j = i + 1 := by omega
    subst hj_eq
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 780) (addr := sb + 96) (by omega) hpc dec_780 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 781) (addr := sb + 104) (by omega) hpc1 dec_781 (by rw [(hr1 .x21 (by decide)).trans hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := i) (L := i + 1) (by omega) (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 782) (target := 852) (by omega) hpc2 dec_782 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h96), hx6_2, show rdW s1 (sb + 104) = rdW s (sb + 104) by simp [rdW, MachineState.getMem, hm1], h104, hlt]
          simp only [ite_true, hpc2]
          rw [show (280 : BitVec 13) = BitVec.ofNat 13 280 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 782) (target := 852) (off := 280) (by decide) (by decide)))
    have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega),
      hpc3, fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
      MemExcept.of_mem_eq hmeq _,
      by simp [rdW, MachineState.getMem, hmeq]; exact h16,
      by simp [rdW, MachineState.getMem, hmeq]; exact h96,
      fun r c hr hc => by simp [rdW, MachineState.getMem, hmeq]; exact hb_eq r c hr hc,
      fun i' j' hi' hj' hcond => by
        rw [show getS s3 (triAddr mBase L i' j') L = getS s (triAddr mBase L i' j') L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq]]
        exact hM_eq i' j' hi' hj' (hcond.imp id fun h => ⟨h, by omega⟩)⟩
  | succ rem ih =>
    intro j s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h16 h96 h104 hb_eq hM_eq
    have hj_le : j ≤ i := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 780) (addr := sb + 96) (by omega) hpc dec_780 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 781) (addr := sb + 104) (by omega) hpc1 dec_781 (by rw [(hr1 .x21 (by decide)).trans hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
    have hnlt := bv64_bge_true_of_ge (i := i) (L := j) hj_le (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 782) (target := 783) (by omega) hpc2 dec_782 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h96), hx6_2, show rdW s1 (sb + 104) = rdW s (sb + 104) by simp [rdW, MachineState.getMem, hm1], h104, hnlt]
          simp only [Bool.false_eq_true, ite_false, hpc2]
          exact congrArg s2.setPC (pc_add4 782))
    have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hr3 r).trans ((hr2 r hn.2).trans (hr1 r hn.1))
    -- 783..787: bi_zero bars L
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 783) (rd := .x10) (val := BitVec.ofNat 64 40) (by omega) hpc3 dec_783 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 40 : BitVec 64) = 40#64 by decide]) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 784) (rd := .x10) (val := BitVec.ofNat 64 (40 * (8 * L))) (by omega) hpcz1 dec_784 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 785) (rd := .x10) (val := BitVec.ofNat 64 bars) (by omega) hpcz2 dec_785 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_z2, bv64_add]) (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 786) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_786 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 787) (target := lbl_bi_zero) (by omega) hpcz4 dec_787 (pc_jal_bwd (off := 2094368) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    obtain ⟨zf, rzf, hpc_zf, hreg_zf, hmem_zf, hU_zf⟩ := run_bi_zero h_bars (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
    have hcs_zf : ∀ r, IsCalleeSaved r → r ≠ .x1 → zf.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_zf r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs3 r hr h1))))))
    have hm_z5_s : z5.mem = s.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans (hm3.trans (hm2.trans hm1))))))
    -- 788..789: sd 0 to sb+88
    obtain ⟨t1, rt1, hpct1, hmt1, hx7_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := zf) (idx := 788) (rd := .x7) (val := 0#64) (by omega) hpc_zf dec_788 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t2, rt2, hpct2, hwr_t2, hfr_t2, hrt2⟩ := step_sd_ex (regions := regions) (s := t1) (idx := 789) (addr := sb + 88) (by omega) hpct1 dec_789 (by rw [(hrt1 .x21 (by decide)).trans ((hcs_zf .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88w.1 h88w.2.1 h88w.2.2
    have hmem_t2_s : MemExcept s t2 (fun a => InRange a bars (bars + 8 * L) ∨ a = sb + 88) := fun a ha hnot => by
      simp only [InRange] at hnot; push Not at hnot
      rw [hfr_t2 a ha (by omega), show rdW t1 a = rdW zf a by simp [rdW, MachineState.getMem, hmt1],
          hmem_zf.rdW_eq ha (by omega), show rdW z5 a = rdW s a by simp [rdW, MachineState.getMem, hm_z5_s]]
    have hcs_t2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t2.getReg r = s.getReg r := fun r hr h1 => by
      have h7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrt2 r).trans ((hrt1 r h7).trans (hcs_zf r hr h1))
    -- 790..834: bg_gt_loop
    have hb_t2 : ∀ r c, r < k → c < k → rdW t2 (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c) := fun r c hr hc => by
      have hlt_rc : r * (8 * k) + 8 * c + 8 ≤ 8 * (k * k) := by
        have : r * k + c < k * k := by nlinarith
        nlinarith
      rw [hmem_t2_s (bAddr bBase k r c) (by unfold bAddr; omega) (by unfold bAddr; rcases hb_tb with h|h <;> rcases hb_hdr with h2|h2 <;> simp [InRange] <;> omega)]
      exact hb_eq r c hr hc
    have hS_t2 : getS t2 bars L = 0 := by
      have hU0 : getU t2 bars L = 0 := by
        rw [show getU t2 bars L = getU zf bars L from getU_congr fun l hl => by rw [hfr_t2 (bars + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> omega)]; simp [rdW, MachineState.getMem, hmt1], hU_zf]
      unfold getS; dsimp only; rw [hU0, ite_eq_left (by positivity)]; rfl
    obtain ⟨gt, rgt, hpc_gt, hreg_gt, hmem_gt, hdot_gt⟩ :=
      bg_gt_loop (s0 := s0) (mBase := mBase) hb h_ta h_tsd h_tse h_bars h_sa h_sb hhdr hL2 hL hk hb_tb hb_hdr htb_hdr hi hj_le
        (fun n hn => by
          have := hpbnd j n hj_le hn
          exact this)
        k 0 t2 (by omega) hpct2
        ((hcs_t2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_t2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_t2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_t2 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_t2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_t2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_t2 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_t2_s (sb + 16) (by omega) (by rcases htb_hdr with h|h <;> simp [InRange] <;> omega)).trans h16)
        ((hmem_t2_s (sb + 96) (by omega) (by rcases htb_hdr with h|h <;> simp [InRange] <;> omega)).trans h96)
        ((hmem_t2_s (sb + 104) (by omega) (by rcases htb_hdr with h|h <;> simp [InRange] <;> omega)).trans h104)
        (by rw [show rdW t2 (sb + 88) = rdW t2 (sb + 88) from rfl, hwr_t2, hx7_t1])
        hb_t2 (by simpa using hS_t2)
    have hmem_gt_s : MemExcept s gt (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 88 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208) :=
      (hmem_t2_s.mono fun a ha => by
        rcases ha with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))).trans hmem_gt
    have hcs_gt : ∀ r, IsCalleeSaved r → r ≠ .x1 → gt.getReg r = s.getReg r := fun r hr h1 =>
      (hreg_gt r hr h1).trans (hcs_t2 r hr h1)
    have h96_gt : rdW gt (sb + 96) = BitVec.ofNat 64 i :=
      (hmem_gt_s (sb + 96) (by omega) (by rcases htb_hdr with h|h <;> simp [InRange] <;> omega)).trans h96
    have h104_gt : rdW gt (sb + 104) = BitVec.ofNat 64 j :=
      (hmem_gt_s (sb + 104) (by omega) (by rcases htb_hdr with h|h <;> simp [InRange] <;> omega)).trans h104
    -- 835..851: copy T_BARS to M[i][j] and advance j
    obtain ⟨n4, r_s4_le, hpcn4, hcs_n4_gt, hmem_n4_gt, h104_n4, hS_n4⟩ :=
      bg_gj_copy_inc hm h_bars hhdr hL2 hL hk hm_tb hm_hdr htb_hdr hi hj_le hpc_gt
        ((hcs_gt .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_gt .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_gt .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_gt .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_gt .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        h96_gt h104_gt
    have htri_ge : mBase ≤ triAddr mBase L i j := triAddr_ge mBase L i j
    have htri_end : triAddr mBase L i j + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end (mBase := mBase) (L := L) hi hj_le
    have hmem_n4_s : MemExcept s n4 (BareissMod mBase k L sb tb) :=
      (hmem_gt_s.mono fun a ha => by
        rcases ha with h|h|h|h|rfl|rfl|rfl|h|rfl
        · exact Or.inr (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)
        · exact Or.inr (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)
        · exact Or.inr (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by have := h.2; omega⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))))))
      ).trans (hmem_n4_gt.mono fun a ha => by
        rcases ha with h|h
        · exact Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))) )
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 =>
      (hcs_n4_gt r hr h1).trans (hcs_gt r hr h1)
    have hM_n4 : ∀ i' j', (hi' : i' < k) → (hj' : j' ≤ i') → (i' < i ∨ (i' = i ∧ j' < j + 1)) →
        getS n4 (triAddr mBase L i' j') L = gramMat (readB s0 bBase k) ⟨i', hi'⟩ ⟨j', Nat.lt_of_le_of_lt hj' hi'⟩ := by
      intro i' j' hi' hj' hcond
      have htri'_ge : mBase ≤ triAddr mBase L i' j' := triAddr_ge mBase L i' j'
      have htri'_end : triAddr mBase L i' j' + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end (mBase := mBase) (L := L) hi' hj'
      have hlt' : triAddr mBase L i' j' + 8 * L ≤ 2 ^ 64 := by omega
      by_cases heq : i' = i ∧ j' = j
      · rcases heq with ⟨rfl, rfl⟩
        rw [hS_n4, hdot_gt]
        simp [gramMat]
      · have hne : i' ≠ i ∨ j' ≠ j := by omega
        have hdisj := triAddr_disj (mBase := mBase) (L := L) hj' hj_le hne
        rw [show getS n4 (triAddr mBase L i' j') L = getS gt (triAddr mBase L i' j') L from getS_congr fun l hl =>
          hmem_n4_gt (triAddr mBase L i' j' + 8 * l) (by omega) (by
            rintro (h|h)
            · rcases hdisj with hd|hd <;> (have := h.1; have := h.2; omega)
            · rcases hm_hdr with hh|hh <;> omega)]
        rw [show getS gt (triAddr mBase L i' j') L = getS s (triAddr mBase L i' j') L from getS_congr fun l hl =>
          hmem_gt_s (triAddr mBase L i' j' + 8 * l) (by omega) (by
            rintro (h|h|h|h|h|h|h|h|h)
            · rcases hm_tb with ht|ht <;> (have := h.1; have := h.2; omega)
            · rcases hm_tb with ht|ht <;> (have := h.1; have := h.2; omega)
            · rcases hm_tb with ht|ht <;> (have := h.1; have := h.2; omega)
            · rcases hm_tb with ht|ht <;> (have := h.1; have := h.2; omega)
            · rcases hm_hdr with hh|hh <;> omega
            · rcases hm_hdr with hh|hh <;> omega
            · rcases hm_hdr with hh|hh <;> omega
            · rcases hm_hdr with hh|hh <;> (have := h.1; have := h.2; omega)
            · rcases hm_hdr with hh|hh <;> omega)]
        exact hM_eq i' j' hi' hj' (by omega)
    have hnot_gt : ∀ x, x < 128 → x ≠ 24 → x ≠ 32 → x ≠ 88 →
        ¬(InRange (sb + x) tb (tb + 2 * (8 * L)) ∨
          InRange (sb + x) (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
          InRange (sb + x) (tb + 13 * (8 * L)) (tb + 15 * (8 * L)) ∨
          InRange (sb + x) (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
          sb + x = sb + 24 ∨ sb + x = sb + 32 ∨ sb + x = sb + 88 ∨
          InRange (sb + x) (sb + 128) (sb + 160) ∨ sb + x = sb + 208) := by
      intro x hx h24 h32 h88
      have htb_ne : ¬(tb ≤ sb + x ∧ sb + x < tb + 41 * (8 * L)) := by
        rcases htb_hdr with h|h <;> omega
      intro hbad
      rcases hbad with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|h|h|h|⟨h1, h2⟩|h
      · exact htb_ne ⟨h1, Nat.lt_of_lt_of_le h2 (by omega)⟩
      · exact htb_ne ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.lt_of_lt_of_le h2 (by omega)⟩
      · exact htb_ne ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.lt_of_lt_of_le h2 (by omega)⟩
      · exact htb_ne ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩
      · exact h24 (by omega)
      · exact h32 (by omega)
      · exact h88 (by omega)
      · omega
      · omega
    have hhdr_n4 : ∀ x, x < 128 → x ≠ 24 → x ≠ 32 → x ≠ 88 → x ≠ 104 →
        rdW n4 (sb + x) = rdW s (sb + x) := by
      intro x hx h24 h32 h88 h104
      rw [hmem_n4_gt (sb + x) (by omega) (by
            rintro (h|h)
            · rcases hm_hdr with hh|hh <;> (have := h.1; have := h.2; omega)
            · omega),
          hmem_gt_s (sb + x) (by omega) (hnot_gt x hx h24 h32 h88)]
    have h16_n4 : rdW n4 (sb + 16) = rdW s0 (sb + 16) :=
      (hhdr_n4 16 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h16
    have h96_n4 : rdW n4 (sb + 96) = BitVec.ofNat 64 i :=
      (hhdr_n4 96 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h96
    obtain ⟨sf, rf, hpcf, hregf, hmemf, h16f, h96f, hbf, hMf⟩ := ih (j + 1) n4 (by omega) hpcn4
      ((hcs_n4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs_n4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_n4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_n4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs_n4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_n4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_n4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs_n4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      h16_n4 h96_n4 h104_n4
      (fun r c hr hc => by
        have hlt_rc : r * (8 * k) + 8 * c + 8 ≤ 8 * (k * k) := by
          have h1 : r * k + c + 1 ≤ k * k := by nlinarith
          have h2 : r * (8 * k) + 8 * c + 8 = 8 * (r * k + c + 1) := by ring
          have h3 := Nat.mul_le_mul_left 8 h1
          omega
        have hnot_bm : ¬BareissMod mBase k L sb tb (bAddr bBase k r c) := by
          unfold bAddr
          rintro (h|h|h|h|h)
          · rcases hb_m with hm'|hm' <;> (have := h.1; have := h.2; omega)
          · rcases hb_tb with ht'|ht' <;> (have := h.1; have := h.2; omega)
          · rcases hb_tb with ht'|ht' <;> (have := h.1; have := h.2; omega)
          · rcases hb_tb with ht'|ht' <;> (have := h.1; have := h.2; omega)
          · rcases h with h|h|h|h|h|h|h|h <;>
              rcases hb_hdr with hh'|hh' <;>
              first | omega | (have := h.1; have := h.2; omega)
        rw [hmem_n4_s (bAddr bBase k r c) (by unfold bAddr; omega) hnot_bm]
        exact hb_eq r c hr hc)
      hM_n4
    have r_s1_le : GuardedRunsLe regions s s3 3 3 := (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega)
    have r_s2_le : GuardedRunsLe regions s3 zf (9 + 6 * L) (11 + 6 * L) := ((GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo rzf).mono (by omega) (by simp only [instructionCycles]; omega)
    have r_s3_le : GuardedRunsLe regions zf gt (4 + k * (180 + 110 * L + L * (13 + 21 * L))) (4 + k * (230 + 120 * L + L * (13 + 21 * L))) := ((GuardedRunsLe.of_exact (rt1.thenDo rt2)).thenDo rgt).mono (by omega) (by simp only [instructionCycles]; omega)
    have hmul_gt : k * (180 + 110 * L + L * (13 + 21 * L)) ≤ k * (230 + 120 * L + L * (13 + 21 * L)) := Nat.mul_le_mul_left k (by omega)
    refine ⟨sf, ((((r_s1_le.thenDo r_s2_le).thenDo r_s3_le).thenDo r_s4_le).thenDo rf).mono (by rw [Nat.succ_mul rem]; omega) (by rw [Nat.succ_mul rem]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1), hmem_n4_s.trans hmemf, h16f, h96f, hbf, hMf⟩

/-- Helper: `Gram` outer `i` loop `bg_gi` (776..855), filling entire lower triangle `M[i][j] = gramMat B i j`. -/
private theorem bg_gi_loop {regions : MemoryRegions} {s0 : State} {bBase mBase k L sb tb : Nat}
    (hb : BufOk regions bBase (k * k) false)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 50) (hk : k < 2 ^ 20)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 41 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hpbnd : ∀ i j n, (hi : i < k) → (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then
        (readB s0 bBase k ⟨i, hi⟩ t) * (readB s0 bBase k ⟨j, by omega⟩ t) else 0| < 2 ^ (64 * L - 1)) :
    ∀ (rem i : Nat) (s : State),
      (hsum : i + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 776) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 16) = rdW s0 (sb + 16) →
      rdW s (sb + 96) = BitVec.ofNat 64 i →
      (∀ r c, r < k → c < k → rdW s (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c)) →
      (∀ i' j', (hi' : i' < i) → (hj' : j' ≤ i') →
        getS s (triAddr mBase L i' j') L = gramMat (readB s0 bBase k) ⟨i', by omega⟩ ⟨j', by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (2 + rem * (12 + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))))
          (2 + rem * (12 + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L))))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 856) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (BareissMod mBase k L sb tb) ∧
        rdW sf (sb + 16) = rdW s0 (sb + 16) ∧
        (∀ r c, r < k → c < k → rdW sf (bAddr bBase k r c) = rdW s0 (bAddr bBase k r c)) ∧
        (∀ i' j', (hi' : i' < k) → (hj' : j' ≤ i') →
          getS sf (triAddr mBase L i' j') L = gramMat (readB s0 bBase k) ⟨i', by omega⟩ ⟨j', by omega⟩) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := hm.lt_pow64; nlinarith
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h96w := hhdr.word (show 12 < 32 by decide)
  have h104w := hhdr.word (show 13 < 32 by decide)
  intro rem
  induction rem with
  | zero =>
    intro i s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h16 h96 hb_eq hM_eq
    have hi_eq : i = k := by omega
    subst hi_eq
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 776) (addr := sb + 96) (by omega) hpc dec_776 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 777) (target := 856) (by omega) hpc1 dec_777 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h96, (hr1 .x8 (by decide)).trans hx8, hge]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (316 : BitVec 13) = BitVec.ofNat 13 316 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 777) (target := 856) (off := 316) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega),
      hpc2, fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _,
      by simp [rdW, MachineState.getMem, hmeq]; exact h16,
      fun r c hr hc => by simp [rdW, MachineState.getMem, hmeq]; exact hb_eq r c hr hc,
      fun i' j' hi' hj' => by
        rw [show getS s2 (triAddr mBase L i' j') L = getS s (triAddr mBase L i' j') L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq]]
        exact hM_eq i' j' hi' hj'⟩
  | succ rem ih =>
    intro i s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx27 h16 h96 hb_eq hM_eq
    have hi_lt : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 776) (addr := sb + 96) (by omega) hpc dec_776 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := i) (L := k) hi_lt (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 777) (target := 778) (by omega) hpc1 dec_777 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h96, (hr1 .x8 (by decide)).trans hx8, hlt]
          simp only [not_true_eq_false, ite_false, hpc1]
          exact congrArg s1.setPC (pc_add4 777))
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 778) (rd := .x6) (val := 0#64) (by omega) hpc2 dec_778 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 779) (addr := sb + 104) (by omega) hpc3 dec_779 (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21)), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104w.1 h104w.2.1 h104w.2.2
    have hcs4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s4.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hr4 r).trans ((hr3 r hn.2).trans ((hr2 r).trans (hr1 r hn.1)))
    have hmem_s4 : MemExcept s s4 (fun a => a = sb + 104) := fun a ha hne => by
      rw [hfr4 a ha (by omega)]; simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    obtain ⟨gj, rgj, hpc_gj, hreg_gj, hmem_gj, h16_gj, h96_gj, hb_gj, hM_gj⟩ :=
      bg_gj_loop (s0 := s0) hb hm h_ta h_tsd h_tse h_bars h_sa h_sb hhdr hL2 hL hk
        hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hi_lt
        (fun j n hj hn => hpbnd i j n hi_lt hj hn)
        (i + 1) 0 s4 (by omega) hpc4
        ((hcs4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hcs4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        ((hmem_s4 (sb + 16) (by omega) (by omega)).trans h16)
        ((hmem_s4 (sb + 96) (by omega) (by omega)).trans h96)
        (hwr4.trans hx6_3)
        (fun r c hr hc => by
          have hlt_rc : r * (8 * k) + 8 * c + 8 ≤ 8 * (k * k) := by
            have : r * k + c < k * k := by nlinarith
            nlinarith
          rw [hmem_s4 (bAddr bBase k r c) (by unfold bAddr; omega) (by unfold bAddr; rcases hb_hdr with h|h <;> omega)]
          exact hb_eq r c hr hc)
        (fun i' j' hi' hj' hcond => by
          have hi'_lt : i' < i := by omega
          have htri'_ge : mBase ≤ triAddr mBase L i' j' := triAddr_ge mBase L i' j'
          have htri'_end : triAddr mBase L i' j' + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end hi' hj'
          rw [show getS s4 (triAddr mBase L i' j') L = getS s (triAddr mBase L i' j') L from getS_congr fun l hl => hmem_s4 (triAddr mBase L i' j' + 8 * l) (by omega) (by rcases hm_hdr with h|h <;> omega)]
          exact hM_eq i' j' hi'_lt hj')
    have h21_gj := (hreg_gj .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := gj) (idx := 852) (addr := sb + 96) (by omega) hpc_gj dec_852 (by rw [h21_gj, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 853) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcn1 dec_853 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h96_gj, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 854) (addr := sb + 96) (by omega) hpcn2 dec_854 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_gj), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96w.1 h96w.2.1 h96w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 855) (target := 776) (by omega) hpcn3 dec_855 (pc_jal_bwd (off := 2096836) (by decide) (by decide) (by omega) (by decide))
    have hmem_n4_gj : MemExcept gj n4 (fun a => a = sb + 96) := fun a ha hne => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfr_n3 a ha (by omega)]
      simp [rdW, MachineState.getMem, hmn2, hmn1]
    have hmem_n4_s : MemExcept s n4 (BareissMod mBase k L sb tb) :=
      (hmem_s4.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))))))).trans
        (hmem_gj.trans (hmem_n4_gj.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))))))
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h5).trans ((hrn1 r h5).trans ((hreg_gj r hr h1).trans (hcs4 r hr h1)))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, h16f, hbf, hMf⟩ := ih (i + 1) n4 (by omega) hpcn4
      ((hcs_n4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs_n4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_n4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_n4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs_n4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_n4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_n4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs_n4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      ((hmem_n4_gj (sb + 16) (by omega) (by omega)).trans h16_gj)
      (by rw [show rdW n4 (sb + 96) = rdW n3 (sb + 96) by simp [rdW, MachineState.getMem, hmn4], hwr_n3, hx5_n2])
      (fun r c hr hc => by
        have hlt_rc : r * (8 * k) + 8 * c + 8 ≤ 8 * (k * k) := by
          have : r * k + c < k * k := by nlinarith
          nlinarith
        rw [hmem_n4_gj (bAddr bBase k r c) (by unfold bAddr; omega) (by unfold bAddr; rcases hb_hdr with h|h <;> omega)]
        exact hb_gj r c hr hc)
      (fun i' j' hi' hj' => by
        have htri'_ge : mBase ≤ triAddr mBase L i' j' := triAddr_ge mBase L i' j'
        have htri'_end : triAddr mBase L i' j' + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end (by omega) hj'
        rw [show getS n4 (triAddr mBase L i' j') L = getS gj (triAddr mBase L i' j') L from getS_congr fun l hl => hmem_n4_gj (triAddr mBase L i' j' + 8 * l) (by omega) (by rcases hm_hdr with h|h <;> omega)]
        exact hM_gj i' j' (by omega) hj' (by omega))
    have r_pre := GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)
    have r_post := GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4)
    have hmul_gj : (i + 1) * (230 + 120 * L + L * (13 + 21 * L)) ≤
        k * (230 + 120 * L + L * (13 + 21 * L)) := Nat.mul_le_mul_right _ (by omega)
    have hmul_le : (i + 1) * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L))) ≤
        k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L))) := Nat.mul_le_mul_right _ (by omega)
    have hstep_le : (i + 1) * (42 + 14 * L + (i + 1) * (230 + 120 * L + L * (13 + 21 * L))) ≤
        k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L))) :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmul_gj _)).trans hmul_le
    refine ⟨sf, (((r_pre.thenDo rgj).thenDo r_post).thenDo rf).mono (by rw [Nat.succ_mul rem]; omega) (by rw [Nat.succ_mul rem]; simp only [instructionCycles]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1), hmem_n4_s.trans hmemf, h16f, hbf, hMf⟩

/-- First half of Bareiss inner step (919..956):
`T_MJM := M[j][m]`, `T_A := T_DM1 * M[i][j]`, `T_B := T_MIM * T_MJM`. -/
private theorem bm_j_step1 {regions : MemoryRegions} {mBase k L sb tb m i j : Nat}
    {vDM vDM1 vMIM vMJM vMij : Int}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L false)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L false)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 50) (hk : k < 2 ^ 20)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hmi : m < i) (hij : j ≤ i) (hmj : m < j) (hi : i < k)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 919))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h88 : rdW s (sb + 88) = BitVec.ofNat 64 m)
    (h96 : rdW s (sb + 96) = BitVec.ofNat 64 i)
    (h104 : rdW s (sb + 104) = BitVec.ofNat 64 j)
    (hvDM : getS s (tb + 31 * (8 * L)) L = vDM)
    (hvDM1 : getS s (tb + 32 * (8 * L)) L = vDM1)
    (hvMIM : getS s (tb + 33 * (8 * L)) L = vMIM)
    (hvMJM : getS s (triAddr mBase L j m) L = vMJM)
    (hvMij : getS s (triAddr mBase L i j) L = vMij) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (295 + 136 * L + 2 * L * (13 + 21 * L)) (295 + 136 * L + 2 * L * (13 + 21 * L)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 957) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => InRange a tb (tb + 4 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 34 * (8 * L)) (tb + 35 * (8 * L)) ∨
        MulsHdr sb a) ∧
      getS sf tb (2 * L) = vDM1 * vMij ∧
      getS sf (tb + 2 * (8 * L)) (2 * L) = vMIM * vMJM ∧
      getS sf (tb + 31 * (8 * L)) L = vDM := by
  let ta := tb
  let tb_buf := tb + 2 * (8 * L)
  let tdm := tb + 31 * (8 * L)
  let tdm1 := tb + 32 * (8 * L)
  let tmim := tb + 33 * (8 * L)
  let tmjm := tb + 34 * (8 * L)
  have hh_lt := hhdr.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 35 * (8 * L) ≤ 2 ^ 64 := by have := h_mjm.lt_pow64; omega
  have h88r := hhdr.toRead.word (show 11 < 32 by decide)
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hj_lt : j < k := by omega
  have htm_lt_jm : triIdx j m < k * (k + 1) / 2 := triIdx_lt hj_lt (by omega)
  have htm_lt_ij : triIdx i j < k * (k + 1) / 2 := triIdx_lt hi hij
  have htri_jm_ge : mBase ≤ triAddr mBase L j m := triAddr_ge mBase L j m
  have htri_ij_ge : mBase ≤ triAddr mBase L i j := triAddr_ge mBase L i j
  have htri_jm : triAddr mBase L j m + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end hj_lt (by omega)
  have htri_ij : triAddr mBase L i j + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := triAddr_le_end hi hij
  have hjm_lt_64 : triAddr mBase L j m + 8 * L ≤ 2 ^ 64 := by omega
  have hij_lt_64 : triAddr mBase L i j + 8 * L ≤ 2 ^ 64 := by omega
  -- 919..931: bi_copy T_MJM M[j][m] L
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 919) (addr := sb + 104) (by omega) hpc dec_919 (by rw [hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_ld_ex (regions := regions) (s := a1) (idx := 920) (addr := sb + 88) (by omega) hpca1 dec_920 (by rw [(hra1 .x21 (by decide)).trans hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 921) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpca2 dec_921 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x5 (by decide)).trans (hx5_a1.trans h104), sext12_one]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 922) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpca3 dec_922 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h104)), hx28_a3]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 923) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca4 dec_923 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 924) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 m) (by omega) hpca5 dec_924 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5, (hra5 .x6 (by decide)).trans ((hra4 .x6 (by decide)).trans ((hra3 .x6 (by decide)).trans (hx6_a2.trans (by simp [rdW, MachineState.getMem, hma1]; exact h88))))]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 925) (rd := .x28) (val := BitVec.ofNat 64 (triIdx j m * (8 * L))) (by omega) hpca6 dec_925 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx11_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 926) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L j m)) (by omega) hpca7 dec_926 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans hx24)))))), hx28_a7, bv64_add]; rfl) (by decide)
  have hcs_a8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hra8 r hn.2.2.1).trans ((hra7 r hn.2.2.2).trans ((hra6 r hn.2.2.2).trans ((hra5 r hn.2.2.2).trans ((hra4 r hn.2.2.2).trans ((hra3 r hn.2.2.2).trans ((hra2 r hn.2.1).trans (hra1 r hn.1)))))))
  obtain ⟨a9, ra9, hpca9, hma9, hx10_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 927) (rd := .x10) (val := 34#64) (by omega) hpca8 dec_927 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 34 : BitVec 64) = 34#64 by decide]) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx10_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 928) (rd := .x10) (val := BitVec.ofNat 64 (34 * (8 * L))) (by omega) hpca9 dec_928 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a9, (hra9 .x18 (by decide)).trans ((hcs_a8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; exact congrArg (fun v => (a9.setReg .x10 v).setPC (a9.pc + 4)) (BitVec.ofNat_mul 34 (8 * L)).symm) (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx10_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 929) (rd := .x10) (val := BitVec.ofNat 64 tmjm) (by omega) hpca10 dec_929 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hcs_a8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a10, bv64_add]) (by decide)
  obtain ⟨a12, ra12, hpca12, hma12, hx12_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 930) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca11 dec_930 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hcs_a8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a13, ra13, hpca13, hma13, hx1_a13, hra13⟩ := step_jal_ex (regions := regions) (s := a12) (idx := 931) (target := lbl_bi_copy) (by omega) hpca12 dec_931 (pc_jal_bwd (off := 2093824) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hma13_eq : a13.mem = s.mem := hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))))
  obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
    run_bi_copy h_mjm (triAddr_buf hm hj_lt (by omega)).toRead
      (Or.inr (by rcases hm_tb with h|h <;> [right; left] <;> omega))
      (by omega) (by omega) hpca13 hx1_a13
      ((hra13 .x10 (by decide)).trans ((hra12 .x10 (by decide)).trans hx10_a11))
      ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans hx11_a8)))))
      ((hra13 .x12 (by decide)).trans hx12_a12)
  have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_cp r hn.1).trans ((hra13 r h1).trans ((hra12 r hn.2.2).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.1).trans ((hra9 r hn.2.1).trans (hcs_a8 r hr h1))))))
  have hmjm_cp : getS cp tmjm L = vMJM := by
    rw [hS_cp, show getS a13 (triAddr mBase L j m) L = getS s (triAddr mBase L j m) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma13_eq], hvMJM]
  have h96_cp : rdW cp (sb + 96) = BitVec.ofNat 64 i := by
    rw [hmem_cp.rdW_eq (by omega) (by rcases htb_hdr with h|h <;> omega)]; simp [rdW, MachineState.getMem, hma13_eq]; exact h96
  have h104_cp : rdW cp (sb + 104) = BitVec.ofNat 64 j := by
    rw [hmem_cp.rdW_eq (by omega) (by rcases htb_hdr with h|h <;> omega)]; simp [rdW, MachineState.getMem, hma13_eq]; exact h104
  have h21_cp := (hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_cp := (hcs_cp .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h24_cp := (hcs_cp .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  have h18_cp := (hcs_cp .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_cp := (hcs_cp .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  -- 932..945: bi_mul_s T_A T_DM1 M[i][j] L
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 932) (addr := sb + 96) (by omega) hpc_cp dec_932 (by rw [h21_cp, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 933) (addr := sb + 104) (by omega) hpcb1 dec_933 (by rw [(hrb1 .x21 (by decide)).trans h21_cp, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx28_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 934) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcb2 dec_934 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x5 (by decide)).trans (hx5_b1.trans h96_cp), sext12_one]) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx28_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 935) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcb3 dec_935 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb3 .x5 (by decide)).trans ((hrb2 .x5 (by decide)).trans (hx5_b1.trans h96_cp)), hx28_b3]) (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx28_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 936) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcb4 dec_936 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b4]) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx28_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 937) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpcb5 dec_937 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b5, (hrb5 .x6 (by decide)).trans ((hrb4 .x6 (by decide)).trans ((hrb3 .x6 (by decide)).trans (hx6_b2.trans (by simp [rdW, MachineState.getMem, hmb1]; exact h104_cp))))]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx28_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 938) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i j * (8 * L))) (by omega) hpcb6 dec_938 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b6, (hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18_cp))))), bv64_triIdx_mul8L (by omega) hij (by omega)]) (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx12_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 939) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L i j)) (by omega) hpcb7 dec_939 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb7 .x24 (by decide)).trans ((hrb6 .x24 (by decide)).trans ((hrb5 .x24 (by decide)).trans ((hrb4 .x24 (by decide)).trans ((hrb3 .x24 (by decide)).trans ((hrb2 .x24 (by decide)).trans ((hrb1 .x24 (by decide)).trans h24_cp)))))), hx28_b7, bv64_add]; rfl) (by decide)
  have hcs_b8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrb8 r hn.2.2.1).trans ((hrb7 r hn.2.2.2).trans ((hrb6 r hn.2.2.2).trans ((hrb5 r hn.2.2.2).trans ((hrb4 r hn.2.2.2).trans ((hrb3 r hn.2.2.2).trans ((hrb2 r hn.2.1).trans ((hrb1 r hn.1).trans (hcs_cp r hr h1))))))))
  obtain ⟨b9, rb9, hpcb9, hmb9, hx10_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 940) (rd := .x10) (val := BitVec.ofNat 64 ta) (by omega) hpcb8 dec_940 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_b8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b10, rb10, hpcb10, hmb10, hx11_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 941) (rd := .x11) (val := 32#64) (by omega) hpcb9 dec_941 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 32 : BitVec 64) = 32#64 by decide]) (by decide)
  obtain ⟨b11, rb11, hpcb11, hmb11, hx11_b11, hrb11⟩ := step_alu_ex (regions := regions) (s := b10) (idx := 942) (rd := .x11) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcb10 dec_942 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_b10, (hrb10 .x18 (by decide)).trans ((hrb9 .x18 (by decide)).trans ((hcs_b8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))]; exact congrArg (fun v => (b10.setReg .x11 v).setPC (b10.pc + 4)) (BitVec.ofNat_mul 32 (8 * L)).symm) (by decide)
  obtain ⟨b12, rb12, hpcb12, hmb12, hx11_b12, hrb12⟩ := step_alu_ex (regions := regions) (s := b11) (idx := 943) (rd := .x11) (val := BitVec.ofNat 64 tdm1) (by omega) hpcb11 dec_943 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb11 .x22 (by decide)).trans ((hrb10 .x22 (by decide)).trans ((hrb9 .x22 (by decide)).trans ((hcs_b8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), hx11_b11, bv64_add]) (by decide)
  obtain ⟨b13, rb13, hpcb13, hmb13, hx13_b13, hrb13⟩ := step_alu_ex (regions := regions) (s := b12) (idx := 944) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcb12 dec_944 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb12 .x9 (by decide)).trans ((hrb11 .x9 (by decide)).trans ((hrb10 .x9 (by decide)).trans ((hrb9 .x9 (by decide)).trans ((hcs_b8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b14, rb14, hpcb14, hmb14, hx1_b14, hrb14⟩ := step_jal_ex (regions := regions) (s := b13) (idx := 945) (target := lbl_bi_mul_s) (by omega) hpcb13 dec_945 (pc_jal_bwd (off := 2094448) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmb14_eq : b14.mem = cp.mem := hmb14.trans (hmb13.trans (hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))))))))
  obtain ⟨m1, rm1, hpc_m1, hreg_m1, hmem_m1, hS_m1⟩ :=
    run_bi_mul_s h_ta h_dm1 (triAddr_buf hm hi hij).toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (by rcases hm_tb with h|h <;> [right; left] <;> omega)
      (by rcases hm_tb with h|h <;> [right; left] <;> omega)
      (by rcases htb_hdr with h|h <;> [left; right] <;> omega) (by rcases htb_hdr with h|h <;> [left; right] <;> omega)
      (by rcases htb_hdr with h|h <;> [left; right] <;> omega) (by rcases htb_hdr with h|h <;> [left; right] <;> omega)
      (by rcases hm_hdr with h|h <;> [left; right] <;> omega)
      hpcb14 hx1_b14
      ((hrb14 .x10 (by decide)).trans ((hrb13 .x10 (by decide)).trans ((hrb12 .x10 (by decide)).trans ((hrb11 .x10 (by decide)).trans ((hrb10 .x10 (by decide)).trans hx10_b9)))))
      ((hrb14 .x11 (by decide)).trans ((hrb13 .x11 (by decide)).trans hx11_b12))
      ((hrb14 .x12 (by decide)).trans ((hrb13 .x12 (by decide)).trans ((hrb12 .x12 (by decide)).trans ((hrb11 .x12 (by decide)).trans ((hrb10 .x12 (by decide)).trans ((hrb9 .x12 (by decide)).trans hx12_b8))))))
      ((hrb14 .x13 (by decide)).trans hx13_b13)
      ((hrb14 .x18 (by decide)).trans ((hrb13 .x18 (by decide)).trans ((hrb12 .x18 (by decide)).trans ((hrb11 .x18 (by decide)).trans ((hrb10 .x18 (by decide)).trans ((hrb9 .x18 (by decide)).trans ((hcs_b8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))))))
      ((hrb14 .x21 (by decide)).trans ((hrb13 .x21 (by decide)).trans ((hrb12 .x21 (by decide)).trans ((hrb11 .x21 (by decide)).trans ((hrb10 .x21 (by decide)).trans ((hrb9 .x21 (by decide)).trans ((hcs_b8 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)))))))
      ((hrb14 .x22 (by decide)).trans ((hrb13 .x22 (by decide)).trans ((hrb12 .x22 (by decide)).trans ((hrb11 .x22 (by decide)).trans ((hrb10 .x22 (by decide)).trans ((hrb9 .x22 (by decide)).trans ((hcs_b8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))))
  have hcs_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_m1 r hr).trans ((hrb14 r h1).trans ((hrb13 r hn.2.2).trans ((hrb12 r hn.2.1).trans ((hrb11 r hn.2.1).trans ((hrb10 r hn.2.1).trans ((hrb9 r hn.1).trans (hcs_b8 r hr h1)))))))
  have hta_m1 : getS m1 ta (2 * L) = vDM1 * vMij := by
    rw [hS_m1, show getS b14 tdm1 L = getS cp tdm1 L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb14_eq],
        show getS b14 (triAddr mBase L i j) L = getS cp (triAddr mBase L i j) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb14_eq],
        show getS cp tdm1 L = getS a13 tdm1 L from getS_congr fun l hl => hmem_cp.rdW_eq (by omega) (Or.inl (by omega)),
        show getS a13 tdm1 L = getS s tdm1 L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma13_eq],
        show getS cp (triAddr mBase L i j) L = getS a13 (triAddr mBase L i j) L from getS_congr fun l hl => hmem_cp.rdW_eq (by omega) (by rcases hm_tb with h|h <;> [left; right] <;> omega),
        show getS a13 (triAddr mBase L i j) L = getS s (triAddr mBase L i j) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma13_eq], hvDM1, hvMij]
  -- 946..956: bi_mul_s T_B T_MIM T_MJM L
  have h18_m1 := (hcs_m1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h21_m1 := (hcs_m1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_m1 := (hcs_m1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h9_m1 := (hcs_m1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 946) (rd := .x10) (val := 2#64) (by omega) hpc_m1 dec_946 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 2 : BitVec 64) = 2#64 by decide]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 947) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcc1 dec_947 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans h18_m1]; exact congrArg (fun v => (c1.setReg .x10 v).setPC (c1.pc + 4)) (BitVec.ofNat_mul 2 (8 * L)).symm) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 948) (rd := .x10) (val := BitVec.ofNat 64 tb_buf) (by omega) hpcc2 dec_948 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_m1), hx10_c2, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 949) (rd := .x11) (val := 33#64) (by omega) hpcc3 dec_949 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 33 : BitVec 64) = 33#64 by decide]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 950) (rd := .x11) (val := BitVec.ofNat 64 (33 * (8 * L))) (by omega) hpcc4 dec_950 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_m1)))]; exact congrArg (fun v => (c4.setReg .x11 v).setPC (c4.pc + 4)) (BitVec.ofNat_mul 33 (8 * L)).symm) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 951) (rd := .x11) (val := BitVec.ofNat 64 tmim) (by omega) hpcc5 dec_951 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_m1)))), hx11_c5, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 952) (rd := .x12) (val := 34#64) (by omega) hpcc6 dec_952 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 34 : BitVec 64) = 34#64 by decide]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx12_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 953) (rd := .x12) (val := BitVec.ofNat 64 (34 * (8 * L))) (by omega) hpcc7 dec_953 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_c7, (hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_m1))))))]; exact congrArg (fun v => (c7.setReg .x12 v).setPC (c7.pc + 4)) (BitVec.ofNat_mul 34 (8 * L)).symm) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 954) (rd := .x12) (val := BitVec.ofNat 64 tmjm) (by omega) hpcc8 dec_954 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_m1))))))), hx12_c8, bv64_add]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx13_c10, hrc10⟩ := step_alu_ex (regions := regions) (s := c9) (idx := 955) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcc9 dec_955 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc9 .x9 (by decide)).trans ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans h9_m1)))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx1_c11, hrc11⟩ := step_jal_ex (regions := regions) (s := c10) (idx := 956) (target := lbl_bi_mul_s) (by omega) hpcc10 dec_956 (pc_jal_bwd (off := 2094404) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmc11_eq : c11.mem = m1.mem := hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))))))))
  obtain ⟨m2, rm2, hpc_m2, hreg_m2, hmem_m2, hS_m2⟩ :=
    run_bi_mul_s h_tb h_mim h_mjm.toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by rcases htb_hdr with h|h <;> [left; right] <;> omega) (by rcases htb_hdr with h|h <;> [left; right] <;> omega)
      (by rcases htb_hdr with h|h <;> [left; right] <;> omega) (by rcases htb_hdr with h|h <;> [left; right] <;> omega)
      (by rcases htb_hdr with h|h <;> [left; right] <;> omega)
      hpcc11 hx1_c11
      ((hrc11 .x10 (by decide)).trans ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3))))))))
      ((hrc11 .x11 (by decide)).trans ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6)))))
      ((hrc11 .x12 (by decide)).trans ((hrc10 .x12 (by decide)).trans hx12_c9))
      ((hrc11 .x13 (by decide)).trans hx13_c10)
      ((hrc11 .x18 (by decide)).trans ((hrc10 .x18 (by decide)).trans ((hrc9 .x18 (by decide)).trans ((hrc8 .x18 (by decide)).trans ((hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_m1)))))))))))
      ((hrc11 .x21 (by decide)).trans ((hrc10 .x21 (by decide)).trans ((hrc9 .x21 (by decide)).trans ((hrc8 .x21 (by decide)).trans ((hrc7 .x21 (by decide)).trans ((hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_m1)))))))))))
      ((hrc11 .x22 (by decide)).trans ((hrc10 .x22 (by decide)).trans ((hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_m1)))))))))))
  have hmem_m2_s : MemExcept s m2 (fun a => InRange a tb (tb + 4 * (8 * L)) ∨
      InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
      InRange a (tb + 34 * (8 * L)) (tb + 35 * (8 * L)) ∨ MulsHdr sb a) :=
    (MemExcept.of_mem_eq hma13_eq _).trans ((MemExcept.of_memOnlyIn hmem_cp fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))).trans
      ((MemExcept.of_mem_eq hmb14_eq _).trans ((hmem_m1.mono fun a ha => by
          rcases ha with h|h|h
          · exact Or.inl ⟨h.1, by have := h.2; omega⟩
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)).trans
        ((MemExcept.of_mem_eq hmc11_eq _).trans (hmem_m2.mono fun a ha => by
          rcases ha with h|h|h
          · exact Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h))))))
  have hcs_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_m2 r hr).trans ((hrc11 r h1).trans ((hrc10 r hn.2.2.2).trans ((hrc9 r hn.2.2.1).trans ((hrc8 r hn.2.2.1).trans
      ((hrc7 r hn.2.2.1).trans ((hrc6 r hn.2.1).trans ((hrc5 r hn.2.1).trans ((hrc4 r hn.2.1).trans ((hrc3 r hn.1).trans
        ((hrc2 r hn.1).trans ((hrc1 r hn.1).trans (hcs_m1 r hr h1))))))))))))
  have r_1 := (GuardedRunsLe.of_exact ((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13)).thenDo rcp
  have r_2 := (GuardedRunsLe.of_exact (((((((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10).thenDo rb11).thenDo rb12).thenDo rb13).thenDo rb14)).thenDo rm1
  have r_3 := (GuardedRunsLe.of_exact ((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11)).thenDo rm2
  have h2Lmul : L * (13 + 21 * L) + L * (13 + 21 * L) = 2 * L * (13 + 21 * L) := by ring
  refine ⟨m2, ((r_1.thenDo r_2).thenDo r_3).mono (by omega) (by simp only [instructionCycles]; omega),
    hpc_m2, hcs_m2, hmem_m2_s,
    by rw [show getS m2 ta (2 * L) = getS c11 ta (2 * L) from getS_congr fun l hl => hmem_m2 (ta + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> simp [MulsHdr, InRange] <;> omega),
           show getS c11 ta (2 * L) = getS m1 ta (2 * L) from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmc11_eq], hta_m1],
    by rw [hS_m2, show getS c11 tmim L = getS m1 tmim L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmc11_eq],
           show getS c11 tmjm L = getS m1 tmjm L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmc11_eq],
           show getS m1 tmim L = getS b14 tmim L from getS_congr fun l hl => hmem_m1 (tmim + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> simp [MulsHdr, InRange] <;> omega),
           show getS b14 tmim L = getS cp tmim L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb14_eq],
           show getS cp tmim L = getS a13 tmim L from getS_congr fun l hl => hmem_cp.rdW_eq (by omega) (Or.inl (by omega)),
           show getS a13 tmim L = getS s tmim L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma13_eq],
           hvMIM,
           show getS m1 tmjm L = getS b14 tmjm L from getS_congr fun l hl => hmem_m1 (tmjm + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> simp [MulsHdr, InRange] <;> omega),
           show getS b14 tmjm L = getS cp tmjm L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb14_eq], hmjm_cp],
    by rw [show getS m2 tdm L = getS s tdm L from getS_congr fun l hl => hmem_m2_s (tdm + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> simp [MulsHdr, InRange] <;> omega), hvDM]⟩

/-- Second half of Bareiss inner step (957..991):
`T_A := T_A - T_B`, `T_Q := T_A / T_DM` (exact), `M[i][j] := T_Q[0..L-1]`, `j++`, `j bm_j`. -/
private theorem bm_j_step2 {regions : MemoryRegions} {mBase k L sb tb i j : Nat}
    {vDM vA vB : Int}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) false)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L false)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 49) (hk : k < 2 ^ 20)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hi : i < k) (hij : j ≤ i)
    (hvDM_pos : 0 < vDM)
    (hdiff_lo : -(2 ^ (64 * (2 * L) - 1) : Int) < vA - vB)
    (hdiff_hi : vA - vB < 2 ^ (64 * (2 * L) - 1))
    (hdvd : vDM ∣ vA - vB)
    (hres_lo : -(2 ^ (64 * L - 1) : Int) ≤ (vA - vB) / vDM)
    (hres_hi : (vA - vB) / vDM < 2 ^ (64 * L - 1))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 957))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h96 : rdW s (sb + 96) = BitVec.ofNat 64 i)
    (h104 : rdW s (sb + 104) = BitVec.ofNat 64 j)
    (hvA : getS s tb (2 * L) = vA)
    (hvB : getS s (tb + 2 * (8 * L)) (2 * L) = vB)
    (hvDM : getS s (tb + 31 * (8 * L)) L = vDM) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (185 + 175 * L + 128 * L * (76 + 40 * L)) (185 + 175 * L + 128 * L * (76 + 40 * L)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 916) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => InRange a (triAddr mBase L i j) (triAddr mBase L i j + 8 * L) ∨
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 4 * (8 * L)) (tb + 6 * (8 * L)) ∨
        InRange a (tb + 6 * (8 * L)) (tb + 7 * (8 * L) + 8) ∨
        InRange a (tb + 11 * (8 * L)) (tb + 13 * (8 * L)) ∨
        a = sb + 104 ∨ SdivHdr sb a) ∧
      rdW sf (sb + 104) = BitVec.ofNat 64 (j + 1) ∧
      getS sf (triAddr mBase L i j) L = (vA - vB) / vDM := by
  let ta := tb
  let tb_buf := tb + 2 * (8 * L)
  let tq := tb + 4 * (8 * L)
  let tr := tb + 6 * (8 * L)
  let tdm := tb + 31 * (8 * L)
  have hLpos : 0 < L := by omega
  have hh_lt := hhdr.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 32 * (8 * L) ≤ 2 ^ 64 := by have := h_tdm.lt_pow64; omega
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have h104w := hhdr.word (show 13 < 32 by decide)
  have htm_lt_ij : triIdx i j < k * (k + 1) / 2 := triIdx_lt hi hij
  have hij_lt_64 : triAddr mBase L i j + 8 * L ≤ 2 ^ 64 := by
    have : (triIdx i j + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ htm_lt_ij
    unfold triAddr; nlinarith
  -- 957..963: bi_sub(T_A, T_A, T_B, 2*L)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 957) (rd := .x10) (val := BitVec.ofNat 64 ta) (by omega) hpc dec_957 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx22, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 958) (rd := .x11) (val := BitVec.ofNat 64 ta) (by omega) hpca1 dec_958 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 959) (rd := .x12) (val := 2#64) (by omega) hpca2 dec_959 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx12_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 960) (rd := .x12) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpca3 dec_960 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a3, (hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hx18))]; exact congrArg (fun v => (a3.setReg .x12 v).setPC (a3.pc + 4)) (BitVec.ofNat_mul 2 (8 * L)).symm) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 961) (rd := .x12) (val := BitVec.ofNat 64 tb_buf) (by omega) hpca4 dec_961 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hx22))), hx12_a4, bv64_add]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx13_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 962) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpca5 dec_962 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hx9)))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 963) (target := lbl_bi_sub) (by omega) hpca6 dec_963 (pc_jal_bwd (off := 2093904) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hma7_eq : a7.mem = s.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
  obtain ⟨sb1, rsb1, hpc_sb1, hreg_sb1, hmem_sb1, hsub_mod⟩ :=
    run_bi_sub h_ta h_ta.toRead h_tb (Or.inl rfl) (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpca7 hx1_a7
      ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans hx10_a1))))))
      ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans hx11_a2)))))
      ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans hx12_a5))
      ((hra7 .x13 (by decide)).trans hx13_a6)
  have hta_sb1 : getS sb1 ta (2 * L) = vA - vB := by
    have hta_a7 : getS a7 ta (2 * L) = vA := by rw [show getS a7 ta (2 * L) = getS s ta (2 * L) from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma7_eq], hvA]
    have htb_a7 : getS a7 tb_buf (2 * L) = vB := by rw [show getS a7 tb_buf (2 * L) = getS s tb_buf (2 * L) from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma7_eq], hvB]
    have hu_eq : getU sb1 ta (2 * L) = (getU a7 ta (2 * L) + (2 ^ (64 * (2 * L)) - getU a7 tb_buf (2 * L))) % 2 ^ (64 * (2 * L)) := by
      have hM : (0 : Int) < 2 ^ (64 * (2 * L)) := by positivity
      have hlt_sb := getU_lt sb1 ta (2 * L)
      have hlt_b := getU_lt a7 tb_buf (2 * L)
      have hmod_z : (getU sb1 ta (2 * L) : Int) = ((getU a7 ta (2 * L) : Int) + ((2 ^ (64 * (2 * L)) : Int) - (getU a7 tb_buf (2 * L) : Int))) % (2 ^ (64 * (2 * L)) : Int) := by
        have h1 : (getU sb1 ta (2 * L) : Int) % (2 ^ (64 * (2 * L)) : Int) = ((getU a7 ta (2 * L) : Int) - (getU a7 tb_buf (2 * L) : Int)) % (2 ^ (64 * (2 * L)) : Int) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub_mod
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt_sb)] at h1
        rw [h1]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
          rw [show (getU a7 ta (2 * L) : Int) - (getU a7 tb_buf (2 * L) : Int) -
              ((getU a7 ta (2 * L) : Int) + ((2 ^ (64 * (2 * L)) : Int) - (getU a7 tb_buf (2 * L) : Int))) =
              -(2 ^ (64 * (2 * L)) : Int) by ring]
          simp)
      have : (getU sb1 ta (2 * L) : Int) = (((getU a7 ta (2 * L) + (2 ^ (64 * (2 * L)) - getU a7 tb_buf (2 * L))) % 2 ^ (64 * (2 * L)) : Nat) : Int) := by
        rw [hmod_z]; push_cast [hlt_b.le]; rfl
      exact_mod_cast this
    rw [getS_sub_of_getU (by omega) hu_eq (by rw [hta_a7, htb_a7]; omega) (by rw [hta_a7, htb_a7]; omega), hta_a7, htb_a7]
  have hcs_sb1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sb1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_sb1 r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.2.2).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.2.1).trans ((hra3 r hn.2.2.2.1).trans ((hra2 r hn.2.2.1).trans (hra1 r hn.2.1)))))))
  have htdm_sb1 : getS sb1 tdm L = vDM := by
    rw [show getS sb1 tdm L = getS a7 tdm L from getS_congr fun l hl => hmem_sb1.rdW_eq (by omega) (Or.inr (by omega)),
        show getS a7 tdm L = getS s tdm L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma7_eq], hvDM]
  have h22_sb1 := (hcs_sb1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_sb1 := (hcs_sb1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h21_sb1 := (hcs_sb1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h9_sb1 := (hcs_sb1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h24_sb1 := (hcs_sb1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  -- 964..974: bi_sdiv_pos(T_Q, T_R, T_A, T_DM)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := sb1) (idx := 964) (rd := .x10) (val := 4#64) (by omega) hpc_sb1 dec_964 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 965) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcb1 dec_965 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b1, (hrb1 .x18 (by decide)).trans h18_sb1]; exact congrArg (fun v => (b1.setReg .x10 v).setPC (b1.pc + 4)) (BitVec.ofNat_mul 4 (8 * L)).symm) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 966) (rd := .x10) (val := BitVec.ofNat 64 tq) (by omega) hpcb2 dec_966 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans h22_sb1), hx10_b2, bv64_add]) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 967) (rd := .x11) (val := 6#64) (by omega) hpcb3 dec_967 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 968) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcb4 dec_968 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_b4, (hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18_sb1)))]; exact congrArg (fun v => (b4.setReg .x11 v).setPC (b4.pc + 4)) (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx11_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 969) (rd := .x11) (val := BitVec.ofNat 64 tr) (by omega) hpcb5 dec_969 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans h22_sb1)))), hx11_b5, bv64_add]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 970) (rd := .x12) (val := BitVec.ofNat 64 ta) (by omega) hpcb6 dec_970 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans h22_sb1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx13_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 971) (rd := .x13) (val := 31#64) (by omega) hpcb7 dec_971 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b9, rb9, hpcb9, hmb9, hx13_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 972) (rd := .x13) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpcb8 dec_972 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx13_b8, (hrb8 .x18 (by decide)).trans ((hrb7 .x18 (by decide)).trans ((hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18_sb1)))))))]; exact congrArg (fun v => (b8.setReg .x13 v).setPC (b8.pc + 4)) (BitVec.ofNat_mul 31 (8 * L)).symm) (by decide)
  obtain ⟨b10, rb10, hpcb10, hmb10, hx13_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 973) (rd := .x13) (val := BitVec.ofNat 64 tdm) (by omega) hpcb9 dec_973 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb9 .x22 (by decide)).trans ((hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans h22_sb1)))))))), hx13_b9, bv64_add]) (by decide)
  obtain ⟨b11, rb11, hpcb11, hmb11, hx1_b11, hrb11⟩ := step_jal_ex (regions := regions) (s := b10) (idx := 974) (target := lbl_bi_sdiv_pos) (by omega) hpcb10 dec_974 (pc_jal_bwd (off := 2094968) (by decide) (by decide) (by omega) (by simp [lbl_bi_sdiv_pos])) (by decide)
  have hmb11_eq : b11.mem = sb1.mem := hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))))
  have hta_b11 : getS b11 ta (2 * L) = vA - vB := by rw [show getS b11 ta (2 * L) = getS sb1 ta (2 * L) from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb11_eq], hta_sb1]
  have htdm_b11 : getS b11 tdm L = vDM := by rw [show getS b11 tdm L = getS sb1 tdm L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb11_eq], htdm_sb1]
  obtain ⟨sd, rsd, hpcsd, hcssd, hmemsd, hdiv_sd, hrem_sd, _, _⟩ :=
    run_bi_sdiv_pos h_tq h_tr h_ta.toRead h_tdm h_tsc hhdr hLpos hL (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [htdm_b11]; exact hvDM_pos) (by rw [hta_b11]; exact hdiff_lo) hpcb11 hx1_b11
      ((hrb11 .x10 (by decide)).trans ((hrb10 .x10 (by decide)).trans ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))))))))
      ((hrb11 .x11 (by decide)).trans ((hrb10 .x11 (by decide)).trans ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans hx11_b6)))))
      ((hrb11 .x12 (by decide)).trans ((hrb10 .x12 (by decide)).trans ((hrb9 .x12 (by decide)).trans ((hrb8 .x12 (by decide)).trans hx12_b7))))
      ((hrb11 .x13 (by decide)).trans hx13_b10)
      ((hrb11 .x18 (by decide)).trans ((hrb10 .x18 (by decide)).trans ((hrb9 .x18 (by decide)).trans ((hrb8 .x18 (by decide)).trans ((hrb7 .x18 (by decide)).trans ((hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18_sb1)))))))))))
      ((hrb11 .x9 (by decide)).trans ((hrb10 .x9 (by decide)).trans ((hrb9 .x9 (by decide)).trans ((hrb8 .x9 (by decide)).trans ((hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans h9_sb1)))))))))))
      ((hrb11 .x21 (by decide)).trans ((hrb10 .x21 (by decide)).trans ((hrb9 .x21 (by decide)).trans ((hrb8 .x21 (by decide)).trans ((hrb7 .x21 (by decide)).trans ((hrb6 .x21 (by decide)).trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21_sb1)))))))))))
      ((hrb11 .x22 (by decide)).trans ((hrb10 .x22 (by decide)).trans ((hrb9 .x22 (by decide)).trans ((hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans h22_sb1)))))))))))
  have hq_exact : getS sd tq (2 * L) = (vA - vB) / vDM := by
    have hdiv_sd' : vA - vB = vDM * getS sd tq (2 * L) + getS sd tr (L + 1) := by rwa [hta_b11, htdm_b11] at hdiv_sd
    have hrem_sd' : |getS sd tr (L + 1)| < vDM := by rwa [htdm_b11] at hrem_sd
    obtain ⟨t, ht⟩ := hdvd
    have hrem_dvd : vDM ∣ getS sd tr (L + 1) := ⟨t - getS sd tq (2 * L), by linarith⟩
    have hr0 : getS sd tr (L + 1) = 0 := by
      obtain ⟨c, hc⟩ := hrem_dvd
      have hc0 : c = 0 := by
        rw [hc, abs_mul, abs_of_pos hvDM_pos] at hrem_sd'
        have hc_abs : |c| < 1 := by
          by_contra hge
          have h1 : 1 ≤ |c| := by omega
          have h2 : vDM * 1 ≤ vDM * |c| := Int.mul_le_mul_of_nonneg_left h1 hvDM_pos.le
          rw [mul_one] at h2
          exact (not_lt_of_ge h2) hrem_sd'
        have hlt := abs_lt.mp hc_abs
        exact le_antisymm (by omega) (by omega)
      rw [hc, hc0, mul_zero]
    rw [hr0, add_zero] at hdiv_sd'
    rw [hdiv_sd', Int.mul_ediv_cancel_left _ (ne_of_gt hvDM_pos)]
  have hcs_sd : ∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hcssd r hr).trans ((hrb11 r h1).trans ((hrb10 r hn.2.2.2).trans ((hrb9 r hn.2.2.2).trans ((hrb8 r hn.2.2.2).trans ((hrb7 r hn.2.2.1).trans ((hrb6 r hn.2.1).trans ((hrb5 r hn.2.1).trans ((hrb4 r hn.2.1).trans ((hrb3 r hn.1).trans ((hrb2 r hn.1).trans ((hrb1 r hn.1).trans (hcs_sb1 r hr h1))))))))))))
  have hmem_sd_s : MemExcept s sd (fun a => InRange a ta (ta + 2 * (8 * L)) ∨ InRange a tq (tq + 16 * L) ∨ InRange a tr (tr + 8 * (L + 1)) ∨ InRange a (tb + 11 * (8 * L)) (tb + 13 * (8 * L)) ∨ SdivHdr sb a) :=
    (MemExcept.of_mem_eq hma7_eq _).trans ((MemExcept.of_memOnlyIn hmem_sb1 fun a h1 h2 => Or.inl ⟨h1, by dsimp [ta]; omega⟩).trans
      ((MemExcept.of_mem_eq hmb11_eq _).trans (hmemsd.mono fun a ha => by
        simp only [SdivMod] at ha
        rcases ha with h|h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))))))
  have h96_sd : rdW sd (sb + 96) = BitVec.ofNat 64 i := by
    rw [hmem_sd_s (sb + 96) (by omega) (by simp only [SdivHdr, InRange]; push Not; exact ⟨htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), by omega, by omega, fun _ => by omega⟩), h96]
  have h104_sd : rdW sd (sb + 104) = BitVec.ofNat 64 j := by
    rw [hmem_sd_s (sb + 104) (by omega) (by simp only [SdivHdr, InRange]; push Not; exact ⟨htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), by omega, by omega, fun _ => by omega⟩), h104]
  have h21_sd := (hcs_sd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_sd := (hcs_sd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h24_sd := (hcs_sd .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  have h18_sd := (hcs_sd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sd := (hcs_sd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  -- 975..987: bi_copy(M[i][j], T_Q, L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := sd) (idx := 975) (addr := sb + 96) (by omega) hpcsd dec_975 (by rw [h21_sd, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_ld_ex (regions := regions) (s := c1) (idx := 976) (addr := sb + 104) (by omega) hpcc1 dec_976 (by rw [(hrc1 .x21 (by decide)).trans h21_sd, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 977) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcc2 dec_977 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x5 (by decide)).trans (hx5_c1.trans h96_sd), sext12_one]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 978) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcc3 dec_978 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc3 .x5 (by decide)).trans ((hrc2 .x5 (by decide)).trans (hx5_c1.trans h96_sd)), hx28_c3]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 979) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcc4 dec_979 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c4]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx28_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 980) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpcc5 dec_980 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c5, (hrc5 .x6 (by decide)).trans ((hrc4 .x6 (by decide)).trans ((hrc3 .x6 (by decide)).trans (hx6_c2.trans (by simp [rdW, MachineState.getMem, hmc1]; exact h104_sd))))]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx28_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 981) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i j * (8 * L))) (by omega) hpcc6 dec_981 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c6, (hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_sd))))), bv64_triIdx_mul8L (by omega) hij (by omega)]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx10_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 982) (rd := .x10) (val := BitVec.ofNat 64 (triAddr mBase L i j)) (by omega) hpcc7 dec_982 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc7 .x24 (by decide)).trans ((hrc6 .x24 (by decide)).trans ((hrc5 .x24 (by decide)).trans ((hrc4 .x24 (by decide)).trans ((hrc3 .x24 (by decide)).trans ((hrc2 .x24 (by decide)).trans ((hrc1 .x24 (by decide)).trans h24_sd)))))), hx28_c7, bv64_add]; rfl) (by decide)
  have hcs_c8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrc8 r hn.2.2.1).trans ((hrc7 r hn.2.2.2).trans ((hrc6 r hn.2.2.2).trans ((hrc5 r hn.2.2.2).trans ((hrc4 r hn.2.2.2).trans ((hrc3 r hn.2.2.2).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.1).trans (hcs_sd r hr h1))))))))
  obtain ⟨c9, rc9, hpcc9, hmc9, hx11_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 983) (rd := .x11) (val := 4#64) (by omega) hpcc8 dec_983 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx11_c10, hrc10⟩ := step_alu_ex (regions := regions) (s := c9) (idx := 984) (rd := .x11) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcc9 dec_984 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c9, (hrc9 .x18 (by decide)).trans ((hcs_c8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; exact congrArg (fun v => (c9.setReg .x11 v).setPC (c9.pc + 4)) (BitVec.ofNat_mul 4 (8 * L)).symm) (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx11_c11, hrc11⟩ := step_alu_ex (regions := regions) (s := c10) (idx := 985) (rd := .x11) (val := BitVec.ofNat 64 tq) (by omega) hpcc10 dec_985 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc10 .x22 (by decide)).trans ((hrc9 .x22 (by decide)).trans ((hcs_c8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx11_c10, bv64_add]) (by decide)
  obtain ⟨c12, rc12, hpcc12, hmc12, hx12_c12, hrc12⟩ := step_alu_ex (regions := regions) (s := c11) (idx := 986) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc11 dec_986 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc11 .x9 (by decide)).trans ((hrc10 .x9 (by decide)).trans ((hrc9 .x9 (by decide)).trans ((hcs_c8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c13, rc13, hpcc13, hmc13, hx1_c13, hrc13⟩ := step_jal_ex (regions := regions) (s := c12) (idx := 987) (target := lbl_bi_copy) (by omega) hpcc12 dec_987 (pc_jal_bwd (off := 2093600) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmc13_eq : c13.mem = sd.mem := hmc13.trans (hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))))))))))
  obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, hU_cp, _⟩ :=
    run_bi_copy (triAddr_buf hm hi hij) (h_tq.toRead.sub (off := 0) (n := L) (by omega) |> fun h => by simpa using h)
      (Or.inr (by dsimp only [tq]; have := triAddr_le_end (mBase := mBase) (L := L) hi hij; have := triAddr_ge mBase L i j; rcases hm_tb with h|h; exact Or.inl (by omega); exact Or.inr (by omega)))
      (by omega) (by omega) hpcc13 hx1_c13
      ((hrc13 .x10 (by decide)).trans ((hrc12 .x10 (by decide)).trans ((hrc11 .x10 (by decide)).trans ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans hx10_c8)))))
      ((hrc13 .x11 (by decide)).trans ((hrc12 .x11 (by decide)).trans hx11_c11))
      ((hrc13 .x12 (by decide)).trans hx12_c12)
  have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_cp r hn.1).trans ((hrc13 r h1).trans ((hrc12 r hn.2.2).trans ((hrc11 r hn.2.1).trans ((hrc10 r hn.2.1).trans ((hrc9 r hn.2.1).trans (hcs_c8 r hr h1))))))
  have h104_cp : rdW cp (sb + 104) = BitVec.ofNat 64 j := by
    have := triAddr_ge mBase L i j
    have := triAddr_le_end (mBase := mBase) (L := L) hi hij
    rw [hmem_cp.rdW_eq (by omega) (hm_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
    rw [show rdW c13 (sb + 104) = rdW sd (sb + 104) by simp [rdW, MachineState.getMem, hmc13_eq], h104_sd]
  -- 988..991: j := j + 1; j bm_j (916)
  have h21_cp := (hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  obtain ⟨n1, rn1, hpcn1, hmn1, hx6_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 988) (addr := sb + 104) (by omega) hpc_cp dec_988 (by rw [h21_cp, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx6_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 989) (rd := .x6) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcn1 dec_989 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_n1, h104_cp, bv64_add_one (by omega)]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 990) (addr := sb + 104) (by omega) hpcn2 dec_990 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_cp), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104w.1 h104w.2.1 h104w.2.2
  obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 991) (target := 916) (by omega) hpcn3 dec_991 (pc_jal_bwd (off := 2096852) (by decide) (by decide) (by omega) (by decide))
  let P_n4 : Nat → Prop := fun a => InRange a (triAddr mBase L i j) (triAddr mBase L i j + 8 * L) ∨
      InRange a tb (tb + 2 * (8 * L)) ∨ InRange a (tb + 4 * (8 * L)) (tb + 6 * (8 * L)) ∨
      InRange a (tb + 6 * (8 * L)) (tb + 7 * (8 * L) + 8) ∨ InRange a (tb + 11 * (8 * L)) (tb + 13 * (8 * L)) ∨
      a = sb + 104 ∨ SdivHdr sb a
  have hmem_n4_s : MemExcept s n4 P_n4 :=
    (hmem_sd_s.mono fun a ha => by
        dsimp only [ta, tq, tr] at ha
        rcases ha with h|h|h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, by dsimp only [InRange] at h; omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by dsimp only [InRange] at h; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))).trans
      ((MemExcept.of_mem_eq hmc13_eq P_n4).trans ((MemExcept.of_memOnlyIn hmem_cp fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
        ((MemExcept.of_mem_eq (hmn2.trans hmn1) P_n4).trans (fun a ha hn => by
          rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfr_n3 a ha (fun he => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))]))))
  have hM_n4 : getS n4 (triAddr mBase L i j) L = (vA - vB) / vDM := by
    have hM_cp : getS cp (triAddr mBase L i j) L = (vA - vB) / vDM := by
      have hU_eq : getU cp (triAddr mBase L i j) L = getU sd tq L := by
        rw [hU_cp]; exact getU_congr fun l _ => by simp [rdW, MachineState.getMem, hmc13_eq]
      have h2L : getS cp (triAddr mBase L i j) L = getS sd tq L := by unfold getS; dsimp only; rw [hU_eq]
      rw [h2L]; exact getS_trunc_eq hLpos hq_exact hres_lo hres_hi
    rw [show getS n4 (triAddr mBase L i j) L = getS cp (triAddr mBase L i j) L from getS_congr fun l hl => by
      have hge := triAddr_ge mBase L i j
      have hend := triAddr_le_end (mBase := mBase) (L := L) hi hij
      rw [show rdW n4 (triAddr mBase L i j + 8 * l) = rdW n3 (triAddr mBase L i j + 8 * l) by simp [rdW, MachineState.getMem, hmn4],
          hfr_n3 (triAddr mBase L i j + 8 * l) (by omega) (by rcases hm_hdr with h|h <;> omega)]
      simp [rdW, MachineState.getMem, hmn2, hmn1]]
    exact hM_cp
  have r_1 := (GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo rsb1
  have r_2 := (GuardedRunsLe.of_exact ((((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10).thenDo rb11)).thenDo rsd
  have r_3 := (GuardedRunsLe.of_exact ((((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11).thenDo rc12).thenDo rc13)).thenDo rcp
  have r_4 := GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4)
  refine ⟨n4, (((r_1.thenDo r_2).thenDo r_3).thenDo r_4).mono (by omega) (by simp only [instructionCycles]; omega),
    hpcn4, fun r hr h1 => by
      have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h6).trans ((hrn1 r h6).trans (hcs_cp r hr h1)))),
    hmem_n4_s,
    by rw [show rdW n4 (sb + 104) = rdW n3 (sb + 104) by simp [rdW, MachineState.getMem, hmn4], hwr_n3, hx6_n2],
    hM_n4⟩

/-- Inner `j` loop `bm_j` (916..991) for stage `m`, row `i`, iterating `j` from start to `i`. -/
private theorem bm_j_loop {regions : MemoryRegions} {mBase k L sb tb m i : Nat}
    {G : Matrix (Fin k) (Fin k) Int}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L false)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L false)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L false)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 49) (hk : k < 2 ^ 20)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hGsym : G.IsSymm)
    (hbD_pos : ∀ t, t ≤ k → 0 < bD G t)
    (hmbnd : ∀ t r c, t ≤ k → r < k → c < k → |minorB G t r c| < 2 ^ (64 * L - 1))
    (hmi : m < i) (hi : i < k) :
    ∀ (rem j : Nat) (s : State),
      m + 1 ≤ j → j + rem = i + 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 916) →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      rdW s (sb + 88) = BitVec.ofNat 64 m →
      rdW s (sb + 96) = BitVec.ofNat 64 i →
      rdW s (sb + 104) = BitVec.ofNat 64 j →
      getS s (tb + 31 * (8 * L)) L = bD G m →
      getS s (tb + 32 * (8 * L)) L = bD G (m + 1) →
      getS s (tb + 33 * (8 * L)) L = minorB G m i m →
      (∀ r c, r < k → c ≤ r →
        getS s (triAddr mBase L r c) L =
          if c < m then minorB G c r c
          else if m < c ∧ (r < i ∨ (r = i ∧ c < j)) then minorB G (m + 1) r c
          else minorB G m r c) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (3 + rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)))
          (3 + rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 992) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a =>
          InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
          InRange a tb (tb + 13 * (8 * L)) ∨
          InRange a (tb + 34 * (8 * L)) (tb + 35 * (8 * L)) ∨
          a = sb + 104 ∨ a = sb + 32 ∨ SdivHdr sb a) ∧
        rdW sf (sb + 88) = BitVec.ofNat 64 m ∧
        rdW sf (sb + 96) = BitVec.ofNat 64 i ∧
        getS sf (tb + 31 * (8 * L)) L = bD G m ∧
        getS sf (tb + 32 * (8 * L)) L = bD G (m + 1) ∧
        getS sf (tb + 33 * (8 * L)) L = minorB G m i m ∧
        (∀ r c, r < k → c ≤ r →
          getS sf (triAddr mBase L r c) L =
            if c < m then minorB G c r c
            else if m < c ∧ r < i + 1 then minorB G (m + 1) r c
            else minorB G m r c) := by
  have hh_lt := hhdr.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 35 * (8 * L) ≤ 2 ^ 64 := by have := h_mjm.lt_pow64; omega
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hLpos : 0 < L := by omega
  intro rem
  induction rem with
  | zero =>
    intro j s hmj hsum hpc hx9 hx18 hx21 hx22 hx24 h88 h96 h104 hdm hdm1 hmim hM
    have hj_eq : j = i + 1 := by omega
    subst hj_eq
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 916) (addr := sb + 96) (by omega) hpc dec_916 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 917) (addr := sb + 104) (by omega) hpc1 dec_917 (by rw [(hr1 .x21 (by decide)).trans hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := i) (L := i + 1) (by omega) (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 918) (target := 992) (by omega) hpc2 dec_918 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h96), hx6_2, show rdW s1 (sb + 104) = rdW s (sb + 104) by simp [rdW, MachineState.getMem, hm1], h104, hlt]
          simp only [ite_true, hpc2]
          rw [show (296 : BitVec 13) = BitVec.ofNat 13 296 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 918) (target := 992) (off := 296) (by decide) (by decide)))
    have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega),
      hpc3, fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
      MemExcept.of_mem_eq hmeq _,
      by simp [rdW, MachineState.getMem, hmeq]; exact h88,
      by simp [rdW, MachineState.getMem, hmeq]; exact h96,
      by rw [show getS s3 (tb + 31 * (8 * L)) L = getS s (tb + 31 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hdm],
      by rw [show getS s3 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hdm1],
      by rw [show getS s3 (tb + 33 * (8 * L)) L = getS s (tb + 33 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hmim],
      fun r c hr hc => by
        rw [show getS s3 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hM r c hr hc]
        have heq_cond : (m < c ∧ (r < i ∨ (r = i ∧ c < i + 1))) ↔ (m < c ∧ r < i + 1) := by omega
        simp only [heq_cond]⟩
  | succ rem ih =>
    intro j s hmj hsum hpc hx9 hx18 hx21 hx22 hx24 h88 h96 h104 hdm hdm1 hmim hM
    have hij : j ≤ i := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 916) (addr := sb + 96) (by omega) hpc dec_916 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 917) (addr := sb + 104) (by omega) hpc1 dec_917 (by rw [(hr1 .x21 (by decide)).trans hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
    have hge := bv64_bge_true_of_ge (i := i) (L := j) hij (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 918) (target := 919) (by omega) hpc2 dec_918 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h96), hx6_2, show rdW s1 (sb + 104) = rdW s (sb + 104) by simp [rdW, MachineState.getMem, hm1], h104, hge]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, hpc2]
          exact congrArg s2.setPC (pc_add4 918))
    have hm3_eq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 =>
      (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)))
    have hvMJM : getS s3 (triAddr mBase L j m) L = minorB G m m j := by
      rw [show getS s3 (triAddr mBase L j m) L = getS s (triAddr mBase L j m) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hm3_eq],
          hM j m (by omega) (by omega)]
      simp [show ¬(m < m) by omega, minorB_symm G hGsym m j m]
    have hvMij : getS s3 (triAddr mBase L i j) L = minorB G m i j := by
      rw [show getS s3 (triAddr mBase L i j) L = getS s (triAddr mBase L i j) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hm3_eq],
          hM i j hi hij]
      simp [show ¬(j < m) by omega, show ¬(i < i ∨ (i = i ∧ j < j)) by omega]
    obtain ⟨m1, rm1, hpcm1, hregm1, hmemm1, hta1, htb1, htdm1⟩ :=
      bm_j_step1 hm h_ta h_tb h_sa h_sb h_dm1 h_mim h_mjm hhdr hLpos (by omega) hk hm_tb hm_hdr htb_hdr hmi hij (by omega) hi hpc3
        ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        (by simp [rdW, MachineState.getMem, hm3_eq]; exact h88)
        (by simp [rdW, MachineState.getMem, hm3_eq]; exact h96)
        (by simp [rdW, MachineState.getMem, hm3_eq]; exact h104)
        (by rw [show getS s3 (tb + 31 * (8 * L)) L = getS s (tb + 31 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hm3_eq], hdm])
        (by rw [show getS s3 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hm3_eq], hdm1])
        (by rw [show getS s3 (tb + 33 * (8 * L)) L = getS s (tb + 33 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hm3_eq], hmim])
        hvMJM hvMij
    have hstep := bareiss_step G (show m < k by omega) hi (show j < k by omega) (ne_of_gt (hbD_pos m (by omega)))
    have hdiff_eq : bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j = bD G m * minorB G (m + 1) i j := hstep.symm
    have hpow2 : (2 : Int) ^ (64 * L - 1) * 2 ^ (64 * L - 1) = 2 ^ (64 * (2 * L) - 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow2L : 2 * (2 : Int) ^ (64 * (2 * L) - 2) = 2 ^ (64 * (2 * L) - 1) := by
      calc 2 * (2 : Int) ^ (64 * (2 * L) - 2) = (2 : Int) ^ 1 * (2 : Int) ^ (64 * (2 * L) - 2) := by simp
        _ = (2 : Int) ^ (1 + (64 * (2 * L) - 2)) := (pow_add _ _ _).symm
        _ = (2 : Int) ^ (64 * (2 * L) - 1) := by congr 1; omega
    have hprod_bnd : ∀ a b : Int, |a| < 2 ^ (64 * L - 1) → |b| < 2 ^ (64 * L - 1) → |a * b| < 2 ^ (64 * (2 * L) - 2) := by
      intro a b ha hb; rw [abs_mul, ← hpow2]; exact mul_lt_mul' (le_of_lt ha) hb (abs_nonneg b) (by positivity)
    have hA_b : |bD G (m + 1) * minorB G m i j| < 2 ^ (64 * (2 * L) - 2) := by
      rw [← minorB_diag G (show m < k by omega)]
      exact hprod_bnd _ _ (hmbnd m m m (by omega) (by omega) (by omega)) (hmbnd m i j (by omega) hi (by omega))
    have hB_b : |minorB G m i m * minorB G m m j| < 2 ^ (64 * (2 * L) - 2) :=
      hprod_bnd _ _ (hmbnd m i m (by omega) hi (by omega)) (hmbnd m m j (by omega) (by omega) (by omega))
    have hdiff_abs : |bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j| < 2 ^ (64 * (2 * L) - 1) := by
      have htri := abs_sub (bD G (m + 1) * minorB G m i j) (minorB G m i m * minorB G m m j)
      linarith
    have hdiv_eq : (bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j) / bD G m = minorB G (m + 1) i j := by
      rw [hdiff_eq, Int.mul_ediv_cancel_left _ (ne_of_gt (hbD_pos m (by omega)))]
    have hres_abs := abs_lt.mp (hmbnd (m + 1) i j (by omega) hi (by omega))
    have hhdr_m1 : ∀ off ∈ [96, 104], rdW m1 (sb + off) = rdW s (sb + off) := fun off hoff => by
      have hoff_eq : off = 96 ∨ off = 104 := by simpa using hoff
      rw [hmemm1 (sb + off) (by rcases hoff_eq with rfl|rfl <;> omega) (by simp only [MulsHdr, InRange]; push Not; rcases hoff_eq with rfl|rfl <;> exact ⟨htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), by omega, by omega, fun _ => by omega, by omega⟩)]
      simp [rdW, MachineState.getMem, hm3_eq]
    obtain ⟨m2, rm2, hpcm2, hregm2, hmemm2, h104_m2, hMij_m2⟩ :=
      bm_j_step2 hm h_ta h_tb.toRead h_tq h_tr h_tsc h_tdm hhdr hL2 hL hk hm_tb hm_hdr htb_hdr hi hij (hbD_pos m (by omega))
        (abs_lt.mp hdiff_abs).1 (abs_lt.mp hdiff_abs).2 ⟨minorB G (m + 1) i j, hdiff_eq⟩
        (by rw [hdiv_eq]; exact le_of_lt hres_abs.1) (by rw [hdiv_eq]; exact hres_abs.2) hpcm1
        ((hregm1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))
        ((hregm1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))
        ((hregm1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
        ((hregm1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))
        ((hregm1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24))
        ((hhdr_m1 96 (by decide)).trans h96) ((hhdr_m1 104 (by decide)).trans h104) hta1 htb1 htdm1
    have hmem_m2_s : MemExcept s m2 (fun a =>
        InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
        InRange a tb (tb + 13 * (8 * L)) ∨
        InRange a (tb + 34 * (8 * L)) (tb + 35 * (8 * L)) ∨
        a = sb + 104 ∨ a = sb + 32 ∨ SdivHdr sb a) :=
      (MemExcept.of_mem_eq hm3_eq _).trans ((hmemm1.mono fun a ha => by
          rcases ha with h|h|h|h
          · exact Or.inr (Or.inl ⟨h.1, by dsimp [InRange] at h; omega⟩)
          · exact Or.inr (Or.inl ⟨by dsimp [InRange] at h; omega, by dsimp [InRange] at h; omega⟩)
          · exact Or.inr (Or.inr (Or.inl h))
          · rcases h with rfl|rfl|h|rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [InRange] at h; omega, by dsimp [InRange] at h; omega⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))).trans
        (hmemm2.mono fun a ha => by
          have htri_ge := triAddr_ge mBase L i j
          have htri_end := triAddr_le_end (mBase := mBase) (L := L) hi hij
          rcases ha with h|h|h|h|h|h|h
          · exact Or.inl ⟨by dsimp [InRange] at h; omega, by dsimp [InRange] at h; omega⟩
          · exact Or.inr (Or.inl ⟨h.1, by dsimp [InRange] at h; omega⟩)
          · exact Or.inr (Or.inl ⟨by dsimp [InRange] at h; omega, by dsimp [InRange] at h; omega⟩)
          · exact Or.inr (Or.inl ⟨by dsimp [InRange] at h; omega, by dsimp [InRange] at h; omega⟩)
          · exact Or.inr (Or.inl ⟨by dsimp [InRange] at h; omega, by dsimp [InRange] at h; omega⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    have hcs_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = s.getReg r := fun r hr h1 =>
      (hregm2 r hr h1).trans ((hregm1 r hr h1).trans (hcs3 r hr h1))
    have hno_slot : ∀ slot, (slot = 31 ∨ slot = 32 ∨ slot = 33) →
        ∀ l, l < L → m2.mem (BitVec.ofNat 64 (tb + slot * (8 * L) + 8 * l)) = s.mem (BitVec.ofNat 64 (tb + slot * (8 * L) + 8 * l)) := fun slot hslot l hl =>
      hmem_m2_s (tb + slot * (8 * L) + 8 * l) (by rcases hslot with rfl|rfl|rfl <;> omega) (by
        simp only [SdivHdr, InRange]; push Not
        rcases hslot with rfl|rfl|rfl <;>
          refine ⟨hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), fun _ => by omega, fun _ => by omega,
                  htb_hdr.elim (fun h => by omega) (fun h => by omega),
                  htb_hdr.elim (fun h => by omega) (fun h => by omega),
                  htb_hdr.elim (fun h => by omega) (fun h => by omega),
                  htb_hdr.elim (fun h => by omega) (fun h => by omega),
                  htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega)⟩)
    have hno_hdr : ∀ off, (off = 88 ∨ off = 96) → rdW m2 (sb + off) = rdW s (sb + off) := fun off hoff =>
      hmem_m2_s (sb + off) (by rcases hoff with rfl|rfl <;> omega) (by
        simp only [SdivHdr, InRange]; push Not
        rcases hoff with rfl|rfl <;>
          refine ⟨hm_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                  htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                  htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                  by omega, by omega, by omega, by omega, fun _ => by omega⟩)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, h88f, h96f, hdmf, hdm1f, hmimf, hMf⟩ :=
      ih (j + 1) m2 (by omega) (by omega) hpcm2
        ((hcs_m2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_m2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_m2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_m2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_m2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hno_hdr 88 (Or.inl rfl)).trans h88)
        ((hno_hdr 96 (Or.inr rfl)).trans h96)
        h104_m2
        (by rw [show getS m2 (tb + 31 * (8 * L)) L = getS s (tb + 31 * (8 * L)) L from getS_congr fun l hl => hno_slot 31 (Or.inl rfl) l hl, hdm])
        (by rw [show getS m2 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l hl => hno_slot 32 (Or.inr (Or.inl rfl)) l hl, hdm1])
        (by rw [show getS m2 (tb + 33 * (8 * L)) L = getS s (tb + 33 * (8 * L)) L from getS_congr fun l hl => hno_slot 33 (Or.inr (Or.inr rfl)) l hl, hmim])
        (fun r c hr hc => by
          by_cases heq : r = i ∧ c = j
          · rcases heq with ⟨rfl, rfl⟩
            rw [hMij_m2, hdiv_eq]; simp [show ¬(c < m) by omega, show m < c by omega]
          · have hne : r ≠ i ∨ c ≠ j := by
              by_cases h1 : r = i
              · exact Or.inr fun h2 => heq ⟨h1, h2⟩
              · exact Or.inl h1
            have hdisj := triAddr_disj (mBase := mBase) (L := L) hc hij hne
            have hrc_ge := triAddr_ge mBase L r c
            have hrc_end := triAddr_le_end (mBase := mBase) (L := L) hr hc
            have hrc_lt : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by omega
            have hrc_eq : getS m2 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L :=
              getS_congr fun l hl => by
                rw [show rdW m2 _ = rdW m1 _ from hmemm2 _ (by omega) (by
                  simp only [SdivHdr, InRange]; push Not
                  refine ⟨hdisj.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_hdr.elim (fun h => by omega) (fun h => by omega),
                          hm_hdr.elim (fun h => by omega) (fun h => by omega),
                          hm_hdr.elim (fun h => by omega) (fun h => by omega),
                          hm_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega)⟩)]
                rw [show rdW m1 _ = rdW s3 _ from hmemm1 _ (by omega) (by
                  simp only [MulsHdr, InRange]; push Not
                  refine ⟨hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_hdr.elim (fun h => by omega) (fun h => by omega),
                          hm_hdr.elim (fun h => by omega) (fun h => by omega),
                          hm_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
                          hm_hdr.elim (fun h => by omega) (fun h => by omega)⟩)]
                simp [rdW, MachineState.getMem, hm3_eq]
            rw [hrc_eq, hM r c hr hc]
            have hiff : (m < c ∧ (r < i ∨ (r = i ∧ c < j))) ↔ (m < c ∧ (r < i ∨ (r = i ∧ c < j + 1))) := by omega
            simp only [hiff])
    have r_pre := GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)
    refine ⟨sf, (((r_pre.thenDo rm1).thenDo rm2).thenDo rf).mono (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_m2 r hr h1), hmem_m2_s.trans hmemf, h88f, h96f, hdmf, hdm1f, hmimf, hMf⟩

/-- Exact sum of inner `j` iteration counts `(i - m)` for `i = start .. start + rem - 1`. -/
def bmJSum (m start rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 => (start - m) + bmJSum m (start + 1) rem'

/-- Exact sum of middle `i` iteration counts `(k - (m + 1))` for `m = start .. start + rem - 1`. -/
def bmISum (k start rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 => (k - (start + 1)) + bmISum k (start + 1) rem'

/-- Exact sum of inner `(i, j)` iteration counts for `m = start .. start + rem - 1`. -/
def bmLSum (k start rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 => bmJSum start (start + 1) (k - (start + 1)) + bmLSum k (start + 1) rem'

/-- Middle `i` loop `bm_i` (898..995) for stage `m`, iterating `i` from `m+1` to `k-1`. -/
private theorem bm_i_loop {regions : MemoryRegions} {mBase k L sb tb m : Nat}
    {G : Matrix (Fin k) (Fin k) Int}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L false)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L false)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 49) (hk : k < 2 ^ 20)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hGsym : G.IsSymm)
    (hbD_pos : ∀ t, t ≤ k → 0 < bD G t)
    (hmbnd : ∀ t r c, t ≤ k → r < k → c < k → |minorB G t r c| < 2 ^ (64 * L - 1))
    (hm_lt_k : m < k) :
    ∀ (rem i : Nat) (s : State),
      m + 1 ≤ i → i + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 898) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      rdW s (sb + 88) = BitVec.ofNat 64 m →
      rdW s (sb + 96) = BitVec.ofNat 64 i →
      getS s (tb + 31 * (8 * L)) L = bD G m →
      getS s (tb + 32 * (8 * L)) L = bD G (m + 1) →
      (∀ r c, r < k → c ≤ r →
        getS s (triAddr mBase L r c) L =
          if c < m then minorB G c r c
          else if r < i ∧ m < c then minorB G (m + 1) r c
          else minorB G m r c) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (2 + rem * (32 + 8 * L) + bmJSum m i rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)))
          (2 + rem * (32 + 8 * L) + bmJSum m i rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 996) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a =>
          InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
          InRange a tb (tb + 13 * (8 * L)) ∨
          InRange a (tb + 33 * (8 * L)) (tb + 35 * (8 * L)) ∨
          a = sb + 96 ∨ a = sb + 104 ∨ a = sb + 32 ∨ SdivHdr sb a) ∧
        rdW sf (sb + 88) = BitVec.ofNat 64 m ∧
        getS sf (tb + 31 * (8 * L)) L = bD G m ∧
        getS sf (tb + 32 * (8 * L)) L = bD G (m + 1) ∧
        (∀ r c, r < k → c ≤ r →
          getS sf (triAddr mBase L r c) L =
            if c < m + 1 then minorB G c r c
            else minorB G (m + 1) r c) := by
  have hh_lt := hhdr.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 35 * (8 * L) ≤ 2 ^ 64 := by have := h_mjm.lt_pow64; omega
  have h88r := hhdr.toRead.word (show 11 < 32 by decide)
  have h96r := hhdr.toRead.word (show 12 < 32 by decide)
  have h96w := hhdr.word (show 12 < 32 by decide)
  have h104w := hhdr.word (show 13 < 32 by decide)
  have hLpos : 0 < L := by omega
  intro rem
  induction rem with
  | zero =>
    intro i s hmi hsum hpc hx8 hx9 hx18 hx21 hx22 hx24 h88 h96 hdm hdm1 hM
    have hi_eq : i = k := by omega
    subst hi_eq
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 898) (addr := sb + 96) (by omega) hpc dec_898 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 899) (target := 996) (by omega) hpc1 dec_899 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h96, (hr1 .x8 (by decide)).trans hx8, hge]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (388 : BitVec 13) = BitVec.ofNat 13 388 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 899) (target := 996) (off := 388) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega),
      hpc2, fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _,
      by simp [rdW, MachineState.getMem, hmeq]; exact h88,
      by rw [show getS s2 (tb + 31 * (8 * L)) L = getS s (tb + 31 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hdm],
      by rw [show getS s2 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hdm1],
      fun r c hr hc => by
        rw [show getS s2 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hM r c hr hc]
        by_cases h1 : c < m
        · simp [h1, show c < m + 1 by omega]
        · by_cases h2 : c = m
          · subst h2; simp [h1, show c < c + 1 by omega]
          · simp [h1, show ¬(c < m + 1) by omega, hr, show m < c by omega]⟩
  | succ rem ih =>
    intro i s hmi hsum hpc hx8 hx9 hx18 hx21 hx22 hx24 h88 h96 hdm hdm1 hM
    have hi_lt : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 898) (addr := sb + 96) (by omega) hpc dec_898 (by rw [hx21, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := i) (L := k) hi_lt (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 899) (target := 900) (by omega) hpc1 dec_899 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h96, (hr1 .x8 (by decide)).trans hx8, hlt]
          simp only [not_true_eq_false, ite_false, hpc1]
          exact congrArg s1.setPC (pc_add4 899))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    -- 900..912: bi_copy(T_MIM, M[i][m], L)
    have h21_2 := (hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_2 := (hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h24_2 := (hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
    have h18_2 := (hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_2 := (hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    have hm2_eq : s2.mem = s.mem := hm2.trans hm1
    obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 900) (addr := sb + 96) (by omega) hpc2 dec_900 (by rw [h21_2, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_ld_ex (regions := regions) (s := a1) (idx := 901) (addr := sb + 88) (by omega) hpca1 dec_901 (by rw [(hra1 .x21 (by decide)).trans h21_2, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 902) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpca2 dec_902 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x5 (by decide)).trans (hx5_a1.trans (by simp [rdW, MachineState.getMem, hm2_eq]; exact h96)), sext12_one]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 903) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpca3 dec_903 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans (by simp [rdW, MachineState.getMem, hm2_eq]; exact h96))), hx28_a3]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 904) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca4 dec_904 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 905) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 m) (by omega) hpca5 dec_905 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5, (hra5 .x6 (by decide)).trans ((hra4 .x6 (by decide)).trans ((hra3 .x6 (by decide)).trans (hx6_a2.trans (by simp [rdW, MachineState.getMem, hma1, hm2_eq]; exact h88))))]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 906) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i m * (8 * L))) (by omega) hpca6 dec_906 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans h18_2))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx11_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 907) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i m)) (by omega) hpca7 dec_907 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans h24_2)))))), hx28_a7, bv64_add]; rfl) (by decide)
    have hcs_a8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a8.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra8 r hn.2.2.1).trans ((hra7 r hn.2.2.2).trans ((hra6 r hn.2.2.2).trans ((hra5 r hn.2.2.2).trans ((hra4 r hn.2.2.2).trans ((hra3 r hn.2.2.2).trans ((hra2 r hn.2.1).trans ((hra1 r hn.1).trans (hcs2 r hr h1))))))))
    obtain ⟨a9, ra9, hpca9, hma9, hx10_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 908) (rd := .x10) (val := 33#64) (by omega) hpca8 dec_908 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a10, ra10, hpca10, hma10, hx10_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 909) (rd := .x10) (val := BitVec.ofNat 64 (33 * (8 * L))) (by omega) hpca9 dec_909 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a9, (hra9 .x18 (by decide)).trans ((hcs_a8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; exact congrArg (fun v => (a9.setReg .x10 v).setPC (a9.pc + 4)) (BitVec.ofNat_mul 33 (8 * L)).symm) (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx10_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 910) (rd := .x10) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpca10 dec_910 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hcs_a8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a10, bv64_add]) (by decide)
    obtain ⟨a12, ra12, hpca12, hma12, hx12_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 911) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca11 dec_911 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hcs_a8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a13, ra13, hpca13, hma13, hx1_a13, hra13⟩ := step_jal_ex (regions := regions) (s := a12) (idx := 912) (target := lbl_bi_copy) (by omega) hpca12 dec_912 (pc_jal_bwd (off := 2093900) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hma13_eq : a13.mem = s.mem := (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))))).trans hm2_eq
    have htm_im := triIdx_lt hi_lt (by omega : m ≤ i)
    obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
      run_bi_copy h_mim (triAddr_buf hm hi_lt (by omega)).toRead
        (hm_tb.elim (fun h => Or.inr (Or.inr (by have := triAddr_le_end (mBase := mBase) (L := L) hi_lt (by omega : m ≤ i); omega)))
                    (fun h => Or.inr (Or.inl (by have := triAddr_ge mBase L i m; omega))))
        (by omega) (by omega) hpca13 hx1_a13
        ((hra13 .x10 (by decide)).trans ((hra12 .x10 (by decide)).trans hx10_a11))
        ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans hx11_a8)))))
        ((hra13 .x12 (by decide)).trans hx12_a12)
    have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_cp r hn.1).trans ((hra13 r h1).trans ((hra12 r hn.2.2).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.1).trans ((hra9 r hn.2.1).trans (hcs_a8 r hr h1))))))
    have hmim_cp : getS cp (tb + 33 * (8 * L)) L = minorB G m i m := by
      rw [hS_cp, show getS a13 (triAddr mBase L i m) L = getS s (triAddr mBase L i m) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma13_eq], hM i m hi_lt (by omega)]
      simp [show ¬(m < m) by omega, show ¬(i < i ∧ m < m) by omega]
    have h88_cp : rdW cp (sb + 88) = BitVec.ofNat 64 m := by
      rw [hmem_cp.rdW_eq (by omega) (by rcases htb_hdr with h|h <;> omega), show rdW a13 (sb + 88) = rdW s (sb + 88) by simp [rdW, MachineState.getMem, hma13_eq], h88]
    have h96_cp : rdW cp (sb + 96) = BitVec.ofNat 64 i := by
      rw [hmem_cp.rdW_eq (by omega) (by rcases htb_hdr with h|h <;> omega), show rdW a13 (sb + 96) = rdW s (sb + 96) by simp [rdW, MachineState.getMem, hma13_eq], h96]
    -- 913..915: j := m + 1; sd[sb+104] := j
    have h21_cp := (hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨p1, rp1, hpcp1, hmp1, hx6_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 913) (addr := sb + 88) (by omega) hpc_cp dec_913 (by rw [h21_cp, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    obtain ⟨p2, rp2, hpcp2, hmp2, hx6_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 914) (rd := .x6) (val := BitVec.ofNat 64 (m + 1)) (by omega) hpcp1 dec_914 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_p1, h88_cp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨p3, rp3, hpcp3, hwr_p3, hfr_p3, hrp3⟩ := step_sd_ex (regions := regions) (s := p2) (idx := 915) (addr := sb + 104) (by omega) hpcp2 dec_915 (by rw [(hrp2 .x21 (by decide)).trans ((hrp1 .x21 (by decide)).trans h21_cp), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)]) h104w.1 h104w.2.1 h104w.2.2
    have hcs_p3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p3.getReg r = s.getReg r := fun r hr h1 => by
      have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrp3 r).trans ((hrp2 r h6).trans ((hrp1 r h6).trans (hcs_cp r hr h1)))
    have hmem_p3_s : MemExcept s p3 (fun a => InRange a (tb + 33 * (8 * L)) (tb + 34 * (8 * L)) ∨ a = sb + 104) :=
      (MemExcept.of_mem_eq hma13_eq _).trans ((MemExcept.of_memOnlyIn hmem_cp fun a h1 h2 => Or.inl ⟨h1, by omega⟩).trans
        ((MemExcept.of_mem_eq (hmp2.trans hmp1) _).trans (fun a ha hn => hfr_p3 a ha (by omega))))
    obtain ⟨bj, rbj, hpc_bj, hreg_bj, hmem_bj, h88_bj, h96_bj, hdm_bj, hdm1_bj, _, hM_bj⟩ :=
      bm_j_loop hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tdm h_dm1 h_mim.toRead h_mjm hhdr hL2 hL hk hm_tb hm_hdr htb_hdr hGsym hbD_pos hmbnd hmi hi_lt
        (i - m) (m + 1) p3 (by omega) (by omega) hpcp3
        ((hcs_p3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_p3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_p3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_p3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_p3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        (by rw [hfr_p3 _ (by omega) (by omega), show rdW p2 (sb + 88) = rdW cp (sb + 88) by simp [rdW, MachineState.getMem, hmp2, hmp1], h88_cp])
        (by rw [hfr_p3 _ (by omega) (by omega), show rdW p2 (sb + 96) = rdW cp (sb + 96) by simp [rdW, MachineState.getMem, hmp2, hmp1], h96_cp])
        (hwr_p3.trans hx6_p2)
        (by rw [show getS p3 (tb + 31 * (8 * L)) L = getS s (tb + 31 * (8 * L)) L from getS_congr fun l hl => hmem_p3_s _ (by omega) (by simp [InRange]; exact ⟨by omega, htb_hdr.elim (fun h => by omega) (fun h => by omega)⟩), hdm])
        (by rw [show getS p3 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l hl => hmem_p3_s _ (by omega) (by simp [InRange]; exact ⟨by omega, htb_hdr.elim (fun h => by omega) (fun h => by omega)⟩), hdm1])
        (by rw [show getS p3 (tb + 33 * (8 * L)) L = getS cp (tb + 33 * (8 * L)) L from getS_congr fun l hl => by rw [hfr_p3 _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmp2, hmp1], hmim_cp])
        (fun r c hr hc => by
          have hrc_lt : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by
            have : (triIdx r c + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ (triIdx_lt hr hc)
            unfold triAddr; nlinarith
          have hrc_eq : getS p3 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L :=
            getS_congr fun l hl => hmem_p3_s _ (by omega) (by
              have hge := triAddr_ge mBase L r c
              have hend := triAddr_le_end (mBase := mBase) (L := L) hr hc
              simp only [InRange]; push Not; exact ⟨hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), hm_hdr.elim (fun h => by omega) (fun h => by omega)⟩)
          rw [hrc_eq, hM r c hr hc]
          by_cases hcm : c < m
          · simp [hcm]
          · by_cases hmc : m < c
            · by_cases hri : r < i
              · simp [hcm, hmc, hri]
              · simp [hcm, hmc, hri]
            · simp [hcm, hmc])
    -- 992..995: i := i + 1; j bm_i (898)
    have h21_bj := (hreg_bj .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs_p3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := bj) (idx := 992) (addr := sb + 96) (by omega) hpc_bj dec_992 (by rw [h21_bj, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 993) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcn1 dec_993 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h96_bj, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 994) (addr := sb + 96) (by omega) hpcn2 dec_994 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_bj), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96w.1 h96w.2.1 h96w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 995) (target := 898) (by omega) hpcn3 dec_995 (pc_jal_bwd (off := 2096764) (by decide) (by decide) (by omega) (by decide))
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h5).trans ((hrn1 r h5).trans ((hreg_bj r hr h1).trans (hcs_p3 r hr h1)))))
    have hmem_n4_bj : MemExcept bj n4 (fun a => a = sb + 96) := fun a ha hn => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfr_n3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmn2, hmn1]
    have hmem_n4_s : MemExcept s n4 (fun a =>
        InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
        InRange a tb (tb + 13 * (8 * L)) ∨
        InRange a (tb + 33 * (8 * L)) (tb + 35 * (8 * L)) ∨
        a = sb + 96 ∨ a = sb + 104 ∨ a = sb + 32 ∨ SdivHdr sb a) :=
      (hmem_p3_s.mono fun a ha => by rcases ha with h|h; exact Or.inr (Or.inr (Or.inl ⟨h.1, by dsimp [InRange] at h; omega⟩)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))).trans
        ((hmem_bj.mono fun a ha => by rcases ha with h|h|h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl ⟨by dsimp [InRange] at h; omega, h.2⟩)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))).trans
          (hmem_n4_bj.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inl ha)))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, h88f, hdmf, hdm1f, hMf⟩ :=
      ih (i + 1) n4 (by omega) (by omega) hpcn4
        ((hcs_n4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_n4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_n4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_n4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_n4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_n4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        ((hmem_n4_bj (sb + 88) (by omega) (by omega)).trans h88_bj)
        (by rw [show rdW n4 (sb + 96) = rdW n3 (sb + 96) by simp [rdW, MachineState.getMem, hmn4], hwr_n3, hx5_n2])
        (by rw [show getS n4 (tb + 31 * (8 * L)) L = getS bj (tb + 31 * (8 * L)) L from getS_congr fun l hl => hmem_n4_bj _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), hdm_bj])
        (by rw [show getS n4 (tb + 32 * (8 * L)) L = getS bj (tb + 32 * (8 * L)) L from getS_congr fun l hl => hmem_n4_bj _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), hdm1_bj])
        (fun r c hr hc => by
          have hrc_lt : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by
            have : (triIdx r c + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ (triIdx_lt hr hc)
            unfold triAddr; nlinarith
          rw [show getS n4 (triAddr mBase L r c) L = getS bj (triAddr mBase L r c) L from getS_congr fun l hl => hmem_n4_bj _ (by omega) (by
            have hge := triAddr_ge mBase L r c
            have hend := triAddr_le_end (mBase := mBase) (L := L) hr hc
            exact hm_hdr.elim (fun h => by omega) (fun h => by omega)), hM_bj r c hr hc]
          by_cases hcm : c < m
          · simp [hcm]
          · by_cases hmc : m < c
            · by_cases hri : r < i + 1
              · simp [hcm, hmc, hri]
              · simp [hcm, hmc, hri]
            · simp [hcm, hmc])
    have r_pre := GuardedRunsLe.of_exact (r1.thenDo r2)
    have r_cp := (GuardedRunsLe.of_exact ((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13)).thenDo rcp
    have r_p := GuardedRunsLe.of_exact ((rp1.thenDo rp2).thenDo rp3)
    have r_n := GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4)
    have hstep_j : bmJSum m i (rem + 1) = (i - m) + bmJSum m (i + 1) rem := rfl
    have hmul_j : bmJSum m i (rem + 1) * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) =
        (i - m) * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) +
        bmJSum m (i + 1) rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) := by rw [hstep_j, Nat.add_mul]
    have h8L : 7 * L + L = 8 * L := by omega
    refine ⟨sf, (((((r_pre.thenDo r_cp).thenDo r_p).thenDo rbj).thenDo r_n).thenDo rf).mono (by rw [Nat.succ_mul rem, hmul_j]; omega) (by rw [Nat.succ_mul rem, hmul_j]; simp only [instructionCycles]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1), hmem_n4_s.trans hmemf, h88f, hdmf, hdm1f, hMf⟩

/-- Outer Bareiss elimination loop `bm_l` (858..999), iterating `m` from start to `k-1`. -/
private theorem bm_l_loop {regions : MemoryRegions} {mBase k L sb tb : Nat}
    {G : Matrix (Fin k) (Fin k) Int}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 49) (hk : k < 2 ^ 20)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hGsym : G.IsSymm)
    (hbD_pos : ∀ t, t ≤ k → 0 < bD G t)
    (hmbnd : ∀ t r c, t ≤ k → r < k → c < k → |minorB G t r c| < 2 ^ (64 * L - 1)) :
    ∀ (rem m : Nat) (s : State),
      m + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 858) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      rdW s (sb + 88) = BitVec.ofNat 64 m →
      getS s (tb + 30 * (8 * L)) L = 1 →
      (∀ r c, r < k → c ≤ r →
        getS s (triAddr mBase L r c) L = if c < m then minorB G c r c else minorB G m r c) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (2 + rem * (64 + 16 * L) + bmISum k m rem * (32 + 8 * L) + bmLSum k m rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)))
          (2 + rem * (64 + 16 * L) + bmISum k m rem * (32 + 8 * L) + bmLSum k m rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1000) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a =>
          InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
          InRange a tb (tb + 13 * (8 * L)) ∨
          InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
          a = sb + 88 ∨ a = sb + 96 ∨ a = sb + 104 ∨ a = sb + 32 ∨ SdivHdr sb a) ∧
        (∀ r c, r < k → c ≤ r → getS sf (triAddr mBase L r c) L = minorB G c r c) := by
  have hh_lt := hhdr.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 35 * (8 * L) ≤ 2 ^ 64 := by have := h_mjm.lt_pow64; omega
  have h88r := hhdr.toRead.word (show 11 < 32 by decide)
  have h88w := hhdr.word (show 11 < 32 by decide)
  have h96w := hhdr.word (show 12 < 32 by decide)
  have hLpos : 0 < L := by omega
  intro rem
  induction rem with
  | zero =>
    intro m s hsum hpc hx8 hx9 hx18 hx21 hx22 hx24 h88 htone hM
    have hm_eq : m = k := by omega
    subst hm_eq
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 858) (addr := sb + 88) (by omega) hpc dec_858 (by rw [hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    have hge := bv64_bge_true_of_ge (i := m) (L := m) le_rfl (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 859) (target := 1000) (by omega) hpc1 dec_859 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h88, (hr1 .x8 (by decide)).trans hx8, hge]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (564 : BitVec 13) = BitVec.ofNat 13 564 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 859) (target := 1000) (off := 564) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega),
      hpc2, fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _,
      fun r c hr hc => by
        rw [show getS s2 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmeq], hM r c hr hc]
        simp [show c < m by omega]⟩
  | succ rem ih =>
    intro m s hsum hpc hx8 hx9 hx18 hx21 hx22 hx24 h88 htone hM
    have hm_lt_k : m < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 858) (addr := sb + 88) (by omega) hpc dec_858 (by rw [hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := m) (L := k) hm_lt_k (by omega)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 859) (target := 860) (by omega) hpc1 dec_859 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h88, (hr1 .x8 (by decide)).trans hx8, hlt]
          simp only [not_true_eq_false, ite_false, hpc1]
          exact congrArg s1.setPC (pc_add4 859))
    have hm2_eq : s2.mem = s.mem := hm2.trans hm1
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    have h21_2 := (hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_2 := (hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h24_2 := (hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
    have h18_2 := (hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_2 := (hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    -- 860..882: T_DM := bD G m
    have h_dm : ∃ sd : State, GuardedRunsLe regions s2 sd (19 + 8 * L) (20 + 8 * L) ∧
        sd.pc = BitVec.ofNat 64 (4096 + 4 * 883) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r) ∧
        MemExcept s sd (fun a => InRange a (tb + 31 * (8 * L)) (tb + 32 * (8 * L))) ∧
        getS sd (tb + 31 * (8 * L)) L = bD G m := by
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 860) (target := 861) (by omega) hpc2 dec_860 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hr2 .x5).trans (hx5_1.trans h88), getReg_x0]; simp [hpc2])
        obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 861) (rd := .x10) (val := 31#64) (by omega) hpca1 dec_861 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
        obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 862) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca2 dec_862 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a2, (hra2 .x18 (by decide)).trans ((hra1 .x18).trans h18_2)]; exact congrArg (fun v => (a2.setReg .x10 v).setPC (a2.pc + 4)) (BitVec.ofNat_mul 31 (8 * L)).symm) (by decide)
        obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 863) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca3 dec_863 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans h22_2)), hx10_a3, bv64_add]) (by decide)
        obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 864) (rd := .x11) (val := 30#64) (by omega) hpca4 dec_864 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
        obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 865) (rd := .x11) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpca5 dec_865 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans h18_2))))]; exact congrArg (fun v => (a5.setReg .x11 v).setPC (a5.pc + 4)) (BitVec.ofNat_mul 30 (8 * L)).symm) (by decide)
        obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 866) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpca6 dec_866 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans h22_2))))), hx11_a6, bv64_add]) (by decide)
        obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 867) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_867 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9).trans h9_2)))))), sext12_zero, BitVec.add_zero]) (by decide)
        obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 868) (target := lbl_bi_copy) (by omega) hpca8 dec_868 (pc_jal_bwd (off := 2094076) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
        have hma9_eq : a9.mem = s.mem := (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))).trans hm2_eq
        obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
          run_bi_copy h_tdm h_tone (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca9 hx1_a9
            ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4)))))
            ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7))
            ((hra9 .x12 (by decide)).trans hx12_a8)
        obtain ⟨ej, rej, hpcej, hmej, hrej⟩ := step_j_ex (regions := regions) (s := cp) (idx := 869) (target := 883) (by omega) hpc_cp dec_869 (pc_jal_fwd (off := 56) (by decide) (by decide))
        refine ⟨ej, ((GuardedRunsLe.of_exact ((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9)).thenDo (rcp.thenDo (GuardedRunsLe.of_exact rej))).mono (by omega) (by simp only [instructionCycles]; omega),
          hpcej, fun r hr h1 => by
            have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
            exact (hrej r).trans ((hreg_cp r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2).trans ((hra7 r hn.2.2.1).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r).trans (hcs2 r hr h1))))))))))),
          (MemExcept.of_mem_eq hma9_eq _).trans ((MemExcept.of_memOnlyIn hmem_cp fun a h1 h2 => ⟨h1, by omega⟩).trans (MemExcept.of_mem_eq hmej _)),
          by rw [show getS ej (tb + 31 * (8 * L)) L = getS cp (tb + 31 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmej],
                 hS_cp, show getS a9 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma9_eq],
                 htone, bD_zero]⟩
      · have hne0 : BitVec.ofNat 64 m ≠ 0#64 := fun h => hm0 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
        obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 860) (target := 870) (by omega) hpc2 dec_860 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hr2 .x5).trans (hx5_1.trans h88), getReg_x0]; simp only [bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true, hpc2]
              rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
              exact congrArg s2.setPC (pc_branch_fwd (idx := 860) (target := 870) (off := 40) (by decide) (by decide)))
        obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_ld_ex (regions := regions) (s := a1) (idx := 870) (addr := sb + 88) (by omega) hpca1 dec_870 (by rw [(hra1 .x21).trans h21_2, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
        obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 871) (rd := .x5) (val := BitVec.ofNat 64 (m - 1)) (by omega) hpca2 dec_871 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a2, show rdW a1 (sb + 88) = rdW s (sb + 88) by simp [rdW, MachineState.getMem, hma1, hm2_eq], h88, bv64_sub_one (by omega) (by omega)]) (by decide)
        obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 872) (rd := .x28) (val := BitVec.ofNat 64 (m - 1) + 1#64) (by omega) hpca3 dec_872 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a3, sext12_one]) (by decide)
        obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 873) (rd := .x28) (val := BitVec.ofNat 64 (m - 1) * (BitVec.ofNat 64 (m - 1) + 1#64)) (by omega) hpca4 dec_873 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x5 (by decide)).trans hx5_a3, hx28_a4]) (by decide)
        obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 874) (rd := .x28) (val := (BitVec.ofNat 64 (m - 1) * (BitVec.ofNat 64 (m - 1) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca5 dec_874 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5]) (by decide)
        obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 875) (rd := .x28) (val := (BitVec.ofNat 64 (m - 1) * (BitVec.ofNat 64 (m - 1) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (m - 1)) (by omega) hpca6 dec_875 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x5 (by decide)).trans ((hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans hx5_a3))]) (by decide)
        obtain ⟨a8, ra8, hpca8, hma8, hx28_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 876) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (m - 1) (m - 1) * (8 * L))) (by omega) hpca7 dec_876 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a7, (hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans h18_2)))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
        obtain ⟨a9, ra9, hpca9, hma9, hx11_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 877) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (m - 1) (m - 1))) (by omega) hpca8 dec_877 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x24 (by decide)).trans ((hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24).trans h24_2))))))), hx28_a8, bv64_add]; rfl) (by decide)
        have hcs_a9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a9.getReg r = s.getReg r := fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hra9 r hn.2.1).trans ((hra8 r hn.2.2).trans ((hra7 r hn.2.2).trans ((hra6 r hn.2.2).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans ((hra1 r).trans (hcs2 r hr h1)))))))))
        obtain ⟨a10, ra10, hpca10, hma10, hx10_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 878) (rd := .x10) (val := 31#64) (by omega) hpca9 dec_878 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
        obtain ⟨a11, ra11, hpca11, hma11, hx10_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 879) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca10 dec_879 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a10, (hra10 .x18 (by decide)).trans ((hcs_a9 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; exact congrArg (fun v => (a10.setReg .x10 v).setPC (a10.pc + 4)) (BitVec.ofNat_mul 31 (8 * L)).symm) (by decide)
        obtain ⟨a12, ra12, hpca12, hma12, hx10_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 880) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca11 dec_880 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hcs_a9 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a11, bv64_add]) (by decide)
        obtain ⟨a13, ra13, hpca13, hma13, hx12_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := 881) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca12 dec_881 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra12 .x9 (by decide)).trans ((hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hcs_a9 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
        obtain ⟨a14, ra14, hpca14, hma14, hx1_a14, hra14⟩ := step_jal_ex (regions := regions) (s := a13) (idx := 882) (target := lbl_bi_copy) (by omega) hpca13 dec_882 (pc_jal_bwd (off := 2094020) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
        have hma14_eq : a14.mem = s.mem := (hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))))))))).trans hm2_eq
        have htm_d := triIdx_lt (show m - 1 < k by omega) (le_refl (m - 1))
        obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
          run_bi_copy h_tdm (triAddr_buf hm (show m - 1 < k by omega) le_rfl).toRead
            (hm_tb.elim (fun h => Or.inr (Or.inr (by have := triAddr_le_end (mBase := mBase) (L := L) (show m - 1 < k by omega) (le_refl (m - 1)); omega)))
                        (fun h => Or.inr (Or.inl (by have := triAddr_ge mBase L (m - 1) (m - 1); omega))))
            (by omega) (by omega) hpca14 hx1_a14
            ((hra14 .x10 (by decide)).trans ((hra13 .x10 (by decide)).trans hx10_a12))
            ((hra14 .x11 (by decide)).trans ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans hx11_a9)))))
            ((hra14 .x12 (by decide)).trans hx12_a13)
        refine ⟨cp, (GuardedRunsLe.of_exact (((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14)).thenDo rcp |>.mono (by omega) (by simp only [instructionCycles]; omega),
          hpc_cp, fun r hr h1 => by
            have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
            exact (hreg_cp r hn.1).trans ((hra14 r h1).trans ((hra13 r hn.2.2).trans ((hra12 r hn.2.1).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.1).trans (hcs_a9 r hr h1)))))),
          (MemExcept.of_mem_eq hma14_eq _).trans (MemExcept.of_memOnlyIn hmem_cp fun a h1 h2 => ⟨h1, by omega⟩),
          by rw [hS_cp, show getS a14 (triAddr mBase L (m - 1) (m - 1)) L = getS s (triAddr mBase L (m - 1) (m - 1)) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hma14_eq],
                 hM (m - 1) (m - 1) (by omega) le_rfl]
             simp [show m - 1 < m by omega, minorB_diag G (show m - 1 < k by omega), show m - 1 + 1 = m by omega]⟩
    obtain ⟨sd, rsd, hpcsd, hcssd, hmemsd, hdm_sd⟩ := h_dm
    have h88_sd : rdW sd (sb + 88) = BitVec.ofNat 64 m := by rw [hmemsd _ (by omega) (htb_hdr.elim (fun h => by simp [InRange]; omega) (fun h => by simp [InRange]; omega)), h88]
    have h21_sd := (hcssd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_sd := (hcssd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h24_sd := (hcssd .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
    have h18_sd := (hcssd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_sd := (hcssd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    -- 883..894: T_DM1 := M[m][m] = bD G (m+1)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := sd) (idx := 883) (addr := sb + 88) (by omega) hpcsd dec_883 (by rw [h21_sd, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx28_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 884) (rd := .x28) (val := BitVec.ofNat 64 m + 1#64) (by omega) hpcb1 dec_884 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_b1, h88_sd, sext12_one]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx28_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 885) (rd := .x28) (val := BitVec.ofNat 64 m * (BitVec.ofNat 64 m + 1#64)) (by omega) hpcb2 dec_885 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x5 (by decide)).trans (hx5_b1.trans h88_sd), hx28_b2]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx28_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 886) (rd := .x28) (val := (BitVec.ofNat 64 m * (BitVec.ofNat 64 m + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcb3 dec_886 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b3]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx28_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 887) (rd := .x28) (val := (BitVec.ofNat 64 m * (BitVec.ofNat 64 m + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 m) (by omega) hpcb4 dec_887 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b4, (hrb4 .x5 (by decide)).trans ((hrb3 .x5 (by decide)).trans ((hrb2 .x5 (by decide)).trans (hx5_b1.trans h88_sd)))]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx28_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 888) (rd := .x28) (val := BitVec.ofNat 64 (triIdx m m * (8 * L))) (by omega) hpcb5 dec_888 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b5, (hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18_sd)))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx11_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 889) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L m m)) (by omega) hpcb6 dec_889 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb6 .x24 (by decide)).trans ((hrb5 .x24 (by decide)).trans ((hrb4 .x24 (by decide)).trans ((hrb3 .x24 (by decide)).trans ((hrb2 .x24 (by decide)).trans ((hrb1 .x24 (by decide)).trans h24_sd))))), hx28_b6, bv64_add]; rfl) (by decide)
    have hcs_b7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b7.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrb7 r hn.2.1).trans ((hrb6 r hn.2.2).trans ((hrb5 r hn.2.2).trans ((hrb4 r hn.2.2).trans ((hrb3 r hn.2.2).trans ((hrb2 r hn.2.2).trans ((hrb1 r hn.1).trans (hcssd r hr h1)))))))
    obtain ⟨b8, rb8, hpcb8, hmb8, hx10_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 890) (rd := .x10) (val := 32#64) (by omega) hpcb7 dec_890 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b9, rb9, hpcb9, hmb9, hx10_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 891) (rd := .x10) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcb8 dec_891 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b8, (hrb8 .x18 (by decide)).trans ((hcs_b7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; exact congrArg (fun v => (b8.setReg .x10 v).setPC (b8.pc + 4)) (BitVec.ofNat_mul 32 (8 * L)).symm) (by decide)
    obtain ⟨b10, rb10, hpcb10, hmb10, hx10_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 892) (rd := .x10) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcb9 dec_892 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb9 .x22 (by decide)).trans ((hrb8 .x22 (by decide)).trans ((hcs_b7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_b9, bv64_add]) (by decide)
    obtain ⟨b11, rb11, hpcb11, hmb11, hx12_b11, hrb11⟩ := step_alu_ex (regions := regions) (s := b10) (idx := 893) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcb10 dec_893 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb10 .x9 (by decide)).trans ((hrb9 .x9 (by decide)).trans ((hrb8 .x9 (by decide)).trans ((hcs_b7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b12, rb12, hpcb12, hmb12, hx1_b12, hrb12⟩ := step_jal_ex (regions := regions) (s := b11) (idx := 894) (target := lbl_bi_copy) (by omega) hpcb11 dec_894 (pc_jal_bwd (off := 2093972) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmb12_eq : b12.mem = sd.mem := hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))))))
    have htm_m := triIdx_lt hm_lt_k (le_refl m)
    obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
      run_bi_copy h_dm1 (triAddr_buf hm hm_lt_k le_rfl).toRead
        (hm_tb.elim (fun h => Or.inr (Or.inr (by have := triAddr_le_end (mBase := mBase) (L := L) hm_lt_k (le_refl m); omega)))
                    (fun h => Or.inr (Or.inl (by have := triAddr_ge mBase L m m; omega))))
        (by omega) (by omega) hpcb12 hx1_b12
        ((hrb12 .x10 (by decide)).trans ((hrb11 .x10 (by decide)).trans hx10_b10))
        ((hrb12 .x11 (by decide)).trans ((hrb11 .x11 (by decide)).trans ((hrb10 .x11 (by decide)).trans ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans hx11_b7)))))
        ((hrb12 .x12 (by decide)).trans hx12_b11)
    have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_cp r hn.1).trans ((hrb12 r h1).trans ((hrb11 r hn.2.2).trans ((hrb10 r hn.2.1).trans ((hrb9 r hn.2.1).trans ((hrb8 r hn.2.1).trans (hcs_b7 r hr h1))))))
    have h88_cp : rdW cp (sb + 88) = BitVec.ofNat 64 m := by rw [hmem_cp.rdW_eq (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), show rdW b12 (sb + 88) = rdW sd (sb + 88) by simp [rdW, MachineState.getMem, hmb12_eq], h88_sd]
    have hdm1_cp : getS cp (tb + 32 * (8 * L)) L = bD G (m + 1) := by
      have hm_lt64 : triAddr mBase L m m + 8 * L ≤ 2 ^ 64 := by
        have : (triIdx m m + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ htm_m
        unfold triAddr; nlinarith
      rw [hS_cp, show getS b12 (triAddr mBase L m m) L = getS sd (triAddr mBase L m m) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hmb12_eq],
          show getS sd (triAddr mBase L m m) L = getS s (triAddr mBase L m m) L from getS_congr fun l hl => hmemsd _ (by omega) (by have hge := triAddr_ge mBase L m m; have hend := triAddr_le_end (mBase := mBase) (L := L) hm_lt_k (le_refl m); simp [InRange]; exact hm_tb.elim (fun h => by omega) (fun h => by omega)),
          hM m m hm_lt_k le_rfl]
      simp [minorB_diag G hm_lt_k]
    -- 895..897: i := m + 1; sd[sb+96] := i
    have h21_cp := (hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 895) (addr := sb + 88) (by omega) hpc_cp dec_895 (by rw [h21_cp, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 896) (rd := .x5) (val := BitVec.ofNat 64 (m + 1)) (by omega) hpcp1 dec_896 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_p1, h88_cp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨p3, rp3, hpcp3, hwr_p3, hfr_p3, hrp3⟩ := step_sd_ex (regions := regions) (s := p2) (idx := 897) (addr := sb + 96) (by omega) hpcp2 dec_897 (by rw [(hrp2 .x21 (by decide)).trans ((hrp1 .x21 (by decide)).trans h21_cp), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96w.1 h96w.2.1 h96w.2.2
    have hcs_p3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p3.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrp3 r).trans ((hrp2 r h5).trans ((hrp1 r h5).trans (hcs_cp r hr h1)))
    have hmem_p3_s : MemExcept s p3 (fun a => InRange a (tb + 31 * (8 * L)) (tb + 33 * (8 * L)) ∨ a = sb + 96) :=
      (hmemsd.mono fun a ha => Or.inl ⟨ha.1, by have := ha.2; omega⟩).trans
        ((MemExcept.of_mem_eq hmb12_eq _).trans ((MemExcept.of_memOnlyIn hmem_cp fun a h1 h2 => Or.inl ⟨by omega, by omega⟩).trans
          ((MemExcept.of_mem_eq (hmp2.trans hmp1) _).trans (fun a ha hn => hfr_p3 a ha (by omega)))))
    obtain ⟨bi, rbi, hpc_bi, hreg_bi, hmem_bi, h88_bi, _, _, hM_bi⟩ :=
      bm_i_loop hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tdm.toRead h_dm1.toRead h_mim h_mjm hhdr hL2 hL hk hm_tb hm_hdr htb_hdr hGsym hbD_pos hmbnd hm_lt_k
        (k - (m + 1)) (m + 1) p3 le_rfl (by omega) hpcp3
        ((hcs_p3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_p3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_p3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_p3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_p3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_p3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        (by rw [hfr_p3 _ (by omega) (by omega), show rdW p2 (sb + 88) = rdW cp (sb + 88) by simp [rdW, MachineState.getMem, hmp2, hmp1], h88_cp])
        (hwr_p3.trans hx5_p2)
        (by rw [show getS p3 (tb + 31 * (8 * L)) L = getS sd (tb + 31 * (8 * L)) L from getS_congr fun l hl => by rw [hfr_p3 _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmp2, hmp1]; exact hmem_cp.rdW_eq (by omega) (by omega) |>.trans (by simp [rdW, MachineState.getMem, hmb12_eq]), hdm_sd])
        (by rw [show getS p3 (tb + 32 * (8 * L)) L = getS cp (tb + 32 * (8 * L)) L from getS_congr fun l hl => by rw [hfr_p3 _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmp2, hmp1], hdm1_cp])
        (fun r c hr hc => by
          have hrc_lt : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by
            have : (triIdx r c + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ (triIdx_lt hr hc)
            unfold triAddr; nlinarith
          rw [show getS p3 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l hl => hmem_p3_s _ (by omega) (by
            have hge := triAddr_ge mBase L r c
            have hend := triAddr_le_end (mBase := mBase) (L := L) hr hc
            simp only [InRange]; push Not; exact ⟨hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), hm_hdr.elim (fun h => by omega) (fun h => by omega)⟩), hM r c hr hc]
          simp [show ¬(r ≤ m ∧ m < c) by omega])
    -- 996..999: m := m + 1; j bm_l (858)
    have h21_bi := (hreg_bi .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs_p3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := bi) (idx := 996) (addr := sb + 88) (by omega) hpc_bi dec_996 (by rw [h21_bi, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 997) (rd := .x5) (val := BitVec.ofNat 64 (m + 1)) (by omega) hpcn1 dec_997 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h88_bi, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 998) (addr := sb + 88) (by omega) hpcn2 dec_998 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_bi), show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88w.1 h88w.2.1 h88w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 999) (target := 858) (by omega) hpcn3 dec_999 (pc_jal_bwd (off := 2096588) (by decide) (by decide) (by omega) (by decide))
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h5).trans ((hrn1 r h5).trans ((hreg_bi r hr h1).trans (hcs_p3 r hr h1)))))
    have hmem_n4_bi : MemExcept bi n4 (fun a => a = sb + 88) := fun a ha hn => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfr_n3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmn2, hmn1]
    have hmem_n4_s : MemExcept s n4 (fun a =>
        InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
        InRange a tb (tb + 13 * (8 * L)) ∨
        InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
        a = sb + 88 ∨ a = sb + 96 ∨ a = sb + 104 ∨ a = sb + 32 ∨ SdivHdr sb a) :=
      (hmem_p3_s.mono fun a ha => by rcases ha with h|h; exact Or.inr (Or.inr (Or.inl ⟨h.1, by dsimp [InRange] at h; omega⟩)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))).trans
        ((hmem_bi.mono fun a ha => by rcases ha with h|h|h|h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl ⟨by dsimp [InRange] at h; omega, h.2⟩)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))).trans
          (hmem_n4_bi.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inl ha)))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hMf⟩ :=
      ih (m + 1) n4 (by omega) hpcn4
        ((hcs_n4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_n4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_n4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_n4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_n4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_n4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        (by rw [show rdW n4 (sb + 88) = rdW n3 (sb + 88) by simp [rdW, MachineState.getMem, hmn4], hwr_n3, hx5_n2])
        (by rw [show getS n4 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_n4_s _ (by omega) (by
          simp only [SdivHdr, InRange]; push Not
          exact ⟨hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), fun _ => by omega, fun _ => by omega,
                 htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega),
                 htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega),
                 htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega),
                 htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega)⟩), htone])
        (fun r c hr hc => by
          have hrc_lt : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by
            have : (triIdx r c + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ (triIdx_lt hr hc)
            unfold triAddr; nlinarith
          rw [show getS n4 (triAddr mBase L r c) L = getS bi (triAddr mBase L r c) L from getS_congr fun l hl => hmem_n4_bi _ (by omega) (by
            have hge := triAddr_ge mBase L r c
            have hend := triAddr_le_end (mBase := mBase) (L := L) hr hc
            exact hm_hdr.elim (fun h => by omega) (fun h => by omega)), hM_bi r c hr hc])
    have r_pre := GuardedRunsLe.of_exact (r1.thenDo r2)
    have r_cp := (GuardedRunsLe.of_exact (((((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10).thenDo rb11).thenDo rb12)).thenDo rcp
    have r_p := GuardedRunsLe.of_exact ((rp1.thenDo rp2).thenDo rp3)
    have r_n := GuardedRunsLe.of_exact (((rn1.thenDo rn2).thenDo rn3).thenDo rn4)
    have hstep_i : bmISum k m (rem + 1) = (k - (m + 1)) + bmISum k (m + 1) rem := rfl
    have hstep_l : bmLSum k m (rem + 1) = bmJSum m (m + 1) (k - (m + 1)) + bmLSum k (m + 1) rem := rfl
    have hmul_i : bmISum k m (rem + 1) * (32 + 8 * L) = (k - (m + 1)) * (32 + 8 * L) + bmISum k (m + 1) rem * (32 + 8 * L) := by rw [hstep_i, Nat.add_mul]
    have hmul_l : bmLSum k m (rem + 1) * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) =
        bmJSum m (m + 1) (k - (m + 1)) * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) +
        bmLSum k (m + 1) rem * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)) := by rw [hstep_l, Nat.add_mul]
    have h8L : 7 * L + L = 8 * L := by omega
    refine ⟨sf, ((((((r_pre.thenDo rsd).thenDo r_cp).thenDo r_p).thenDo rbi).thenDo r_n).thenDo rf).mono (by rw [Nat.succ_mul rem, hmul_i, hmul_l]; omega) (by rw [Nat.succ_mul rem, hmul_i, hmul_l]; simp only [instructionCycles]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1), hmem_n4_s.trans hmemf, hMf⟩

/-- Full verified `bareiss_gs` (773..1001): fills `M[i][j] = minorB (gramMat B) j i j`
for all `0 ≤ j ≤ i < k`. -/
theorem run_bareiss_gs {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb ret : Nat}
    (hb : BufOk regions bBase (k * k) false)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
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
    (hL2 : 2 ≤ L) (hL : L < 2 ^ 49) (hk : k < 2 ^ 20) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 41 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 41 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 41 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hpbnd : ∀ i j n, (hi : i < k) → (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then
        (readB s bBase k ⟨i, hi⟩ t) * (readB s bBase k ⟨j, Nat.lt_of_le_of_lt hj hi⟩ t) else 0| < 2 ^ (64 * L - 1))
    (hmbnd : ∀ t r c, t ≤ k → r < k → c < k →
      |minorB (gramMat (readB s bBase k)) t r c| < 2 ^ (64 * L - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bareiss_gs))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k)) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
          bmISum k 0 k * (32 + 8 * L) +
          bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L)))
        (20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
          bmISum k 0 k * (32 + 8 * L) +
          bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (BareissMod mBase k L sb tb) ∧
      (∀ i j, i < k → j ≤ i →
        getS sf (triAddr mBase L i j) L = minorB (gramMat (readB s bBase k)) j i j) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := hm.lt_pow64; nlinarith
  have htb_lt : tb + 41 * (8 * L) ≤ 2 ^ 64 := by have := h_bars.lt_pow64; omega
  have h16w := hhdr.word (show 2 < 32 by decide)
  have h16r := hhdr.toRead.word (show 2 < 32 by decide)
  have h88w := hhdr.word (show 11 < 32 by decide)
  have h96w := hhdr.word (show 12 < 32 by decide)
  have hGsym : (gramMat (readB s bBase k)).IsSymm := by
    ext i j; simp [gramMat, Matrix.transpose_apply, mul_comm]
  have hbD_pos : ∀ t, t ≤ k → 0 < bD (gramMat (readB s bBase k)) t :=
    fun t ht => bD_gram_pos (readB s bBase k) hdet ht
  -- 773..775: save ra, i := 0
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 773) (addr := sb + 16) (by omega) hpc dec_773 (by rw [hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (off := 16) (by decide)]) h16w.1 h16w.2.1 h16w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 774) (rd := .x5) (val := 0#64) (by omega) hpc1 dec_774 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 775) (addr := sb + 96) (by omega) hpc2 dec_775 (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)]) h96w.1 h96w.2.1 h96w.2.2
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hr3 r).trans ((hr2 r h5).trans (hr1 r))
  have hmem_s3 : MemExcept s s3 (fun a => a = sb + 16 ∨ a = sb + 96) := fun a ha hn => by
    rw [hfr3 a ha (by omega)]; simp [rdW, MachineState.getMem, hm2]; exact hfr1 a ha (by omega)
  have hrb_s3 : readB s3 bBase k = readB s bBase k := by
    funext r c
    have hlt_rc : r.val * (8 * k) + 8 * c.val + 8 ≤ 8 * (k * k) := by
      have h1 : r.val * k + c.val + 1 ≤ k * k := by nlinarith [r.isLt, c.isLt]
      have h2 : r.val * (8 * k) + 8 * c.val + 8 = 8 * (r.val * k + c.val + 1) := by ring
      have h3 := Nat.mul_le_mul_left 8 h1
      omega
    simp only [readB]
    rw [hmem_s3 (bAddr bBase k r.val c.val) (by unfold bAddr; omega) (by unfold bAddr; exact hb_hdr.elim (fun h => by omega) (fun h => by omega))]
  obtain ⟨gi, rgi, hpc_gi, hreg_gi, hmem_gi, h16_gi, _, hM_gi⟩ :=
    bg_gi_loop (s0 := s3) hb hm h_ta h_tsd h_tse h_bars h_sa h_sb hhdr hL2 (by omega) hk
      hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr (by rw [hrb_s3]; exact hpbnd) k 0 s3 (by omega) hpc3
      ((hcs3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      rfl
      (hwr3.trans hx5_2)
      (fun _ _ _ _ => rfl)
      (fun _ _ h _ => (Nat.not_lt_zero _ h).elim)
  -- 856..857: m := 0
  have h21_gi := (hreg_gi .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := gi) (idx := 856) (rd := .x5) (val := 0#64) (by omega) hpc_gi dec_856 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m2, rm2, hpcm2, hwr_m2, hfr_m2, hrm2⟩ := step_sd_ex (regions := regions) (s := m1) (idx := 857) (addr := sb + 88) (by omega) hpcm1 dec_857 (by rw [(hrm1 .x21 (by decide)).trans h21_gi, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)]) h88w.1 h88w.2.1 h88w.2.2
  have hcs_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm2 r).trans ((hrm1 r h5).trans ((hreg_gi r hr h1).trans (hcs3 r hr h1)))
  have hmem_m2_s : MemExcept s m2 (BareissMod mBase k L sb tb) :=
    (hmem_s3.mono fun a ha => by rcases ha with h|h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))).trans
      (hmem_gi.trans ((MemExcept.of_mem_eq hmm1 _).trans (fun a ha hn => hfr_m2 a ha (by
        simp only [BareissMod, BareissHdr] at hn; omega))))
  have htone_m2 : getS m2 (tb + 30 * (8 * L)) L = 1 := by
    rw [show getS m2 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl =>
      hmem_m2_s _ (by omega) (by
        simp only [BareissMod, BareissHdr, InRange]; push Not
        exact ⟨hm_tb.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), fun _ => by omega, fun _ => by omega, fun _ => by omega,
               htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega),
               htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega),
               htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => by omega) (fun h => by omega),
               htb_hdr.elim (fun h => by omega) (fun h => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega)⟩), htone]
  obtain ⟨bl, rbl, hpc_bl, hreg_bl, hmem_bl, hM_bl⟩ :=
    bm_l_loop hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tone h_tdm h_dm1 h_mim h_mjm hhdr hL2 hL hk hm_tb hm_hdr htb_hdr hGsym hbD_pos hmbnd k 0 m2 (by omega) hpcm2
      ((hcs_m2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs_m2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_m2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_m2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_m2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_m2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      (hwr_m2.trans hx5_m1) htone_m2
      (fun r c hr hc => by
        have hrc_lt : triAddr mBase L r c + 8 * L ≤ 2 ^ 64 := by
          have : (triIdx r c + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ (triIdx_lt hr hc)
          unfold triAddr; nlinarith
        rw [show getS m2 (triAddr mBase L r c) L = getS gi (triAddr mBase L r c) L from getS_congr fun l hl => by
          rw [hfr_m2 _ (by omega) (by have hge := triAddr_ge mBase L r c; have hend := triAddr_le_end (mBase := mBase) (L := L) hr hc; exact hm_hdr.elim (fun h => by omega) (fun h => by omega))]
          simp [rdW, MachineState.getMem, hmm1], hM_gi r c hr hc, hrb_s3]
        simp [minorB_zero (gramMat (readB s bBase k)) hr (by omega : c < k)])
  -- 1000..1001: restore ra, ret
  have h16_bl : rdW bl (sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_bl (sb + 16) (by omega) (by
      simp only [SdivHdr, InRange]; push Not
      exact ⟨hm_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega),
             htb_hdr.elim (fun h => fun _ => by omega) (fun h => fun _ => by omega), by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩)]
    rw [hfr_m2 _ (by omega) (by omega), show rdW m1 (sb + 16) = rdW gi (sb + 16) by simp [rdW, MachineState.getMem, hmm1], h16_gi,
        hfr3 _ (by omega) (by omega), show rdW s2 (sb + 16) = rdW s1 (sb + 16) by simp [rdW, MachineState.getMem, hm2], hwr1, hra]
  have h21_bl := (hreg_bl .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs_m2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := bl) (idx := 1000) (addr := sb + 16) (by omega) hpc_bl dec_1000 (by rw [h21_bl, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (off := 16) (by decide)]) h16r.1 h16r.2.1 h16r.2.2 (by decide)
  have hra_e1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans h16_bl
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 1001) (target := ret) (by omega) hpce1 dec_1001 hra_e1 hret
  have hme2_eq : e2.mem = bl.mem := hme2.trans hme1
  have hmem_sf : MemExcept s e2 (BareissMod mBase k L sb tb) :=
    hmem_m2_s.trans ((hmem_bl.mono fun a ha => by
      simp only [BareissMod, BareissHdr, SdivHdr, InRange] at ha ⊢
      rcases ha with h|h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · rcases h with h|h|h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))).trans
      (MemExcept.of_mem_eq hme2_eq _))
  have r_pre := GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)
  have r_mid := GuardedRunsLe.of_exact (rm1.thenDo rm2)
  have r_post := GuardedRunsLe.of_exact (re1.thenDo re2)
  refine ⟨e2, ((((r_pre.thenDo rgi).thenDo r_mid).thenDo rbl).thenDo r_post).mono (by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega) (by simp only [instructionCycles, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega),
    hpce2, fun r hr => if h1 : r = .x1 then h1 ▸ (hre2 .x1).trans (hra_e1.trans hra.symm)
      else (hre2 r).trans ((hre1 r h1).trans ((hreg_bl r hr h1).trans (hcs_m2 r hr h1))),
    hmem_sf,
    fun i j hi hj => by
      rw [show getS e2 (triAddr mBase L i j) L = getS bl (triAddr mBase L i j) L from getS_congr fun l _ => by simp [rdW, MachineState.getMem, hme2_eq]]
      exact hM_bl i j hi hj⟩

end HermiteSVP.Gen