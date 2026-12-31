import Submission.GenBiAddmul128
import Submission.GenFPRowOps

/-!
# Verified `int128` Primal Block Euclid (`GenFPEuclidPrimal128`, PC `2532..2662`)

100% parameterized for `int128` (`2`-limb) enumeration coordinates (`bestX`, `uArr128`, `q ≤ 104`):
- Proves exact conservation of `Φ(u, B) = ∑_{t < q} |u[t]| * max_c |B[a + t][c]|` across every
  `int128` swap and multi-limb `bi_div_u` + `db_row_addmul_128` step, guaranteeing zero `FP_L_B`
  overflow whenever `Φ_0 < 2^(64 * FP_L_B - 1)`.
- Proves strict descent of `euclidMeasure` (`≤ 4 * Bu + 5` iterations per index `r = q-1..1`,
  valid for any `Bu ≤ 125`).
- Certifies `SameRowBlockSpan a q B_init B_final` and
  `∃ g ≠ 0, ∀ c < k, g * B_final[a][c] = ∑_{t < q} bestX[t] * B_init[a+t][c]`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ

theorem bv64_slt_of_nat_lt63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, ← bv64_ofInt_natCast, ← bv64_ofInt_natCast,
      bv64_toInt_ofInt (by omega) (by omega), bv64_toInt_ofInt (by omega) (by omega)]
  exact Int.ofNat_lt

/-- `SameRowBlock a q R R'` strengthened with `PrefixSpanEqB R R' m` at every boundary `m ≤ a ∨ a + q ≤ m`. -/
def SameRowBlockSpan {k : Nat} (a q : Nat) (R R' : Fin k → Fin k → ℤ) : Prop :=
  SameRowBlock a q R R' ∧ ∀ m (hm : m ≤ k), (m ≤ a ∨ a + q ≤ m) → PrefixSpanEqB R R' m hm

theorem sameRowBlockSpan_refl {k a q : Nat} (R : Fin k → Fin k → ℤ) :
    SameRowBlockSpan a q R R :=
  ⟨sameRowBlock_refl R, fun m hm _ => PrefixSpanEqB.refl R m hm⟩

theorem sameRowBlockSpan_trans {k a q : Nat} {R1 R2 R3 : Fin k → Fin k → ℤ}
    (h12 : SameRowBlockSpan a q R1 R2) (h23 : SameRowBlockSpan a q R2 R3) :
    SameRowBlockSpan a q R1 R3 :=
  ⟨sameRowBlock_trans h12.1 h23.1, fun m hm hout => (h12.2 m hm hout).trans (h23.2 m hm hout)⟩

theorem sameRowBlockSpan_swap {k a q r1 r2 : Nat} {B : Nat → Nat → Int}
    (ha1 : a ≤ r1) (hr1 : r1 < a + q) (hr1k : r1 < k)
    (ha2 : a ≤ r2) (hr2 : r2 < a + q) (hr2k : r2 < k) :
    SameRowBlockSpan a q (toFinRow k B) (toFinRow k (swapRow B r1 r2)) :=
  ⟨sameRowBlock_swap ha1 hr1 hr1k ha2 hr2 hr2k,
   fun m hm hout => prefixSpanEqB_of_swapRow_outside ha1 hr1 hr1k ha2 hr2 hr2k hm hout⟩

theorem sameRowBlockSpan_addmul {k a q dst src : Nat} {qv : Int} {B : Nat → Nat → Int}
    (hd1 : a ≤ dst) (hd2 : dst < a + q) (hdk : dst < k)
    (hs1 : a ≤ src) (hs2 : src < a + q) (hsk : src < k) (hne : dst ≠ src) :
    SameRowBlockSpan a q (toFinRow k B) (toFinRow k (addmulRow B dst src qv)) :=
  ⟨sameRowBlock_addmul hd1 hd2 hdk hs1 hs2 hsk hne,
   fun m hm hout => prefixSpanEqB_of_addmulRow_outside hd1 hd2 hdk hs1 hs2 hsk hne hm hout⟩

-- =====================================================================
-- 1. Measure, Conservation & `int128` Sign/Magnitude Helpers
-- =====================================================================

/-- Strict-descent measure for `ep128_w_lp` on `(um, ur)`. -/
def euclidMeasure (um ur : Int) : Nat :=
  if ur = 0 then 0
  else if um = 0 then 1
  else 2 * (Nat.log 2 um.natAbs + Nat.log 2 ur.natAbs + 2) + (if ur.natAbs < um.natAbs then 1 else 0)

theorem euclidMeasure_le {um ur : Int} {Bu : Nat}
    (hum : um.natAbs < 2 ^ Bu) (hur : ur.natAbs < 2 ^ Bu) :
    euclidMeasure um ur ≤ 4 * Bu + 5 := by
  unfold euclidMeasure
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have hlu : Nat.log 2 um.natAbs ≤ Bu := by
      rcases eq_or_ne um.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hum)
    have hlr : Nat.log 2 ur.natAbs ≤ Bu := by
      rcases eq_or_ne ur.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hur)
    omega
  · have hlu : Nat.log 2 um.natAbs ≤ Bu := by
      rcases eq_or_ne um.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hum)
    have hlr : Nat.log 2 ur.natAbs ≤ Bu := by
      rcases eq_or_ne ur.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hur)
    omega

theorem euclidMeasure_div_lt {um ur : Int} (hum : um ≠ 0) (hur : ur ≠ 0)
    (hle : um.natAbs ≤ ur.natAbs) :
    euclidMeasure um (ur - truncQ ur um * um) < euclidMeasure um ur := by
  have hspec := truncQ_spec hum hle
  set rem := ur - truncQ ur um * um
  have hlt2 : 2 * rem.natAbs < ur.natAbs := hspec.2.2.2
  have hnotlt : ¬ ur.natAbs < um.natAbs := by omega
  by_cases hrem0 : rem = 0
  · simp only [euclidMeasure, if_pos hrem0, if_neg hur, if_neg hum, if_neg hnotlt]; omega
  · simp only [euclidMeasure, if_neg hrem0, if_neg hur, if_neg hum, if_neg hnotlt]
    have hrem_pos : 0 < rem.natAbs := Int.natAbs_pos.mpr hrem0
    have hlog_lt : Nat.log 2 rem.natAbs + 1 ≤ Nat.log 2 ur.natAbs := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      have h1 : 2 ^ Nat.log 2 rem.natAbs ≤ rem.natAbs := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; omega
    split_ifs <;> omega

/-- Per-row `L_∞` entry bound `rowMax k B r = max_{c < k} |B r c|`. -/
def rowMax (k : Nat) (B : Nat → Nat → Int) (r : Nat) : Nat :=
  (Finset.range k).sup (fun c => (B r c).natAbs)

theorem natAbs_le_rowMax {k : Nat} {B : Nat → Nat → Int} {r c : Nat} (hc : c < k) :
    (B r c).natAbs ≤ rowMax k B r :=
  Finset.le_sup (f := fun c => (B r c).natAbs) (Finset.mem_range.mpr hc)

theorem rowMax_swap_eq {k r1 r2 : Nat} {B : Nat → Nat → Int} (r : Nat) :
    rowMax k (swapRow B r1 r2) r =
      if r = r1 then rowMax k B r2 else if r = r2 then rowMax k B r1 else rowMax k B r := by
  unfold rowMax swapRow; split_ifs <;> rfl

theorem rowMax_addmul_dst_le {k dst src : Nat} {qv : Int} {B : Nat → Nat → Int} :
    rowMax k (addmulRow B dst src qv) dst ≤ rowMax k B dst + qv.natAbs * rowMax k B src := by
  refine Finset.sup_le fun c hc => ?_
  have hck := Finset.mem_range.mp hc
  simp only [addmulRow, if_true]
  have h1 : (B dst c + qv * B src c).natAbs ≤ (B dst c).natAbs + (qv * B src c).natAbs :=
    Int.natAbs_add_le _ _
  have h2 : (qv * B src c).natAbs = qv.natAbs * (B src c).natAbs := Int.natAbs_mul _ _
  have h3 := natAbs_le_rowMax (B := B) (r := dst) hck
  have h4 := natAbs_le_rowMax (B := B) (r := src) hck
  have h5 : qv.natAbs * (B src c).natAbs ≤ qv.natAbs * rowMax k B src := Nat.mul_le_mul_left _ h4
  omega

theorem rowMax_addmul_ne {k dst src r : Nat} {qv : Int} {B : Nat → Nat → Int} (hne : r ≠ dst) :
    rowMax k (addmulRow B dst src qv) r = rowMax k B r := by
  unfold rowMax addmulRow; simp [hne]

/-- Exact primal Euclid conservation energy: `Φ = ∑_{t < q} |u[t]| * rowMax k B (a + t)`. -/
def primalPhi (k a q : Nat) (u : Nat → Int) (B : Nat → Nat → Int) : Nat :=
  ∑ t ∈ Finset.range q, (u t).natAbs * rowMax k B (a + t)

/-- Memory modified inside `ep128_w_lp` (preserves `db + 0..47`, `SDPtrs`, `db + 192..415`, `sb + 96..127`, `slot 20`, `dualSb..sdEnd`). -/
def PrimalWMod128 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  InRange addr dlay.sb (dlay.sb + 96) ∨
  InRange addr (dlay.sb + 128) (dlay.slot 16) ∨
  InRange addr (dlay.bBase + a * dlay.bStride) (dlay.bBase + (a + q) * dlay.bStride) ∨
  InRange addr (dlay.db + 48) (dlay.db + 64) ∨
  InRange addr dlay.uBase (dlay.uBase + 16 * FP_MAX_Q)

/-- Memory modified by `fp_euclid_primal_128` and `fp_euclid_dual_q` (`PrimalWMod128` + `db + 0`, `db + 24..63`). -/
def PrimalEuclidMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  PrimalWMod128 dlay a q addr ∨ addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)

theorem primalEuclidMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q addr : Nat} (haq : a + q ≤ k)
    (h : PrimalEuclidMod dlay a q addr) : SDLoopMod dlay addr := by
  have h1 := dlay.enumEnd_eq
  have hord : dlay.slot 16 ≤ dlay.slot 20 ∧ dlay.bBase + k * dlay.bStride ≤ dlay.db ∧
      dlay.db + 192 ≤ dlay.uBase ∧ dlay.uBase + 16 * FP_MAX_Q = dlay.dualSb ∧
      dlay.dualSb ≤ dlay.dualSlot 20 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega
    · simp only [FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega
    · simp only [FPSlideDualLayout.uBase]; omega
    · rfl
    · simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FP_L_W]; omega
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  unfold PrimalEuclidMod PrimalWMod128 InRange at h
  unfold SDLoopMod InRange
  rcases h with (h|h|h|h|h)|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem not_primalEuclidMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q addr : Nat} (haq : a + q ≤ k)
    (hlo : dlay.db + 192 ≤ addr) (hhi : addr < dlay.db + 656) :
    ¬ PrimalEuclidMod dlay a q addr := by
  intro h
  have h1 := dlay.enumEnd_eq
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  unfold PrimalEuclidMod PrimalWMod128 InRange at h
  simp only [FPLayout.slot, FPLayout.tb, FPLayout.bBase, FPLayout.btmpBase, FPLayout.dBase,
    FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
    FPSlideDualLayout.db, h1, FPSlideDualLayout.uBase,
    fpEnumWords, FP_L_W, FP_L_B, FP_L_MU, FP_MAX_Q, DBKZ_K] at h hlo hhi
  rcases h with (h|h|h|h|h)|h|h <;> omega

private theorem not_primalWMod_db_lo {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q off : Nat} (haq : a + q ≤ k) (hoff : off < 48) :
    ¬ PrimalWMod128 dlay a q (dlay.db + off) := by
  intro h
  have h1 := dlay.enumEnd_eq
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  unfold PrimalWMod128 InRange at h
  simp only [FPLayout.slot, FPLayout.tb, FPLayout.bBase, FPLayout.btmpBase, FPLayout.dBase,
    FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
    FPSlideDualLayout.db, h1, FPSlideDualLayout.uBase,
    fpEnumWords, FP_L_W, FP_L_B, FP_L_MU, FP_MAX_Q] at h
  rcases h with h|h|h|h|h <;> omega

private theorem not_primalWMod_db_hi {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q off : Nat} (haq : a + q ≤ k)
    (h1 : 64 ≤ off) (h2 : off < 416) :
    ¬ PrimalWMod128 dlay a q (dlay.db + off) := by
  intro h
  have he := dlay.enumEnd_eq
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  unfold PrimalWMod128 InRange at h
  simp only [FPLayout.slot, FPLayout.tb, FPLayout.bBase, FPLayout.btmpBase, FPLayout.dBase,
    FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
    FPSlideDualLayout.db, he, FPSlideDualLayout.uBase,
    fpEnumWords, FP_L_W, FP_L_B, FP_L_MU, FP_MAX_Q] at h
  rcases h with h|h|h|h|h <;> omega

private theorem slt_xor_hi_iff {hi1 hi2 : BitVec 64} {x1 x2 : Int}
    (h1 : BitVec.slt hi1 0#64 = true ↔ x1 < 0)
    (h2 : BitVec.slt hi2 0#64 = true ↔ x2 < 0) :
    BitVec.slt (hi1 ^^^ hi2) 0#64 = true ↔ ((x1 < 0 ∧ 0 ≤ x2) ∨ (0 ≤ x1 ∧ x2 < 0)) := by
  have hmsb : ∀ v : BitVec 64, BitVec.slt v 0#64 = true ↔ v.msb = true := fun v => by
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_msb_cond]
    have hlt := v.isLt; cases v.msb <;> simp <;> omega
  rw [hmsb (hi1 ^^^ hi2), BitVec.msb_xor]
  have h1' := (hmsb hi1).symm.trans h1
  have h2' := (hmsb hi2).symm.trans h2
  cases hm1 : hi1.msb <;> cases hm2 : hi2.msb <;> simp [hm1, hm2] at h1' h2' ⊢ <;> omega

private theorem getU2_eq_hi_lo (s : State) (ptr : Nat) :
    getU s ptr 2 = (rdW s (ptr + 8)).toNat * 2 ^ 64 + (rdW s ptr).toNat := by
  unfold getU
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.mul_zero, Nat.add_zero, pow_zero, Nat.one_mul, Nat.mul_one]
  ring

private theorem getU2_of_getU3_lt {s : State} {ptr : Nat}
    (h : getU s ptr 3 < 2 ^ 128) : getU s ptr 2 = getU s ptr 3 := by
  have hsp := getU_split s ptr 2 1
  rw [show 2 + 1 = 3 by rfl] at hsp
  have htop : getU s (ptr + 8 * 2) 1 = 0 := by
    have : 2 ^ (64 * 2) * getU s (ptr + 8 * 2) 1 < 2 ^ 128 := by omega
    rw [show 64 * 2 = 128 by rfl] at this
    by_contra hne
    have h1 : 1 ≤ getU s (ptr + 8 * 2) 1 := Nat.pos_of_ne_zero hne
    have h2 : 2 ^ 128 * 1 ≤ 2 ^ 128 * getU s (ptr + 8 * 2) 1 := Nat.mul_le_mul_left _ h1
    omega
  rw [htop, Nat.mul_zero, Nat.add_zero] at hsp
  exact hsp.symm

private theorem getS2_of_getU2_lt {s : State} {ptr : Nat}
    (h : getU s ptr 2 < 2 ^ 127) : getS s ptr 2 = (getU s ptr 2 : Int) := by
  unfold getS; rw [if_pos (by simpa using h)]

private theorem getS2_neg_of_getU2_lt {s s' : State} {dst src : Nat}
    (hU : getU s' dst 2 = (2 ^ 128 - getU s src 2) % 2 ^ 128)
    (hlt : getU s src 2 < 2 ^ 127) :
    getS s' dst 2 = -(getU s src 2 : Int) := by
  have h1 := getS_neg_eq (s := s) (s' := s') (dst := dst) (src := src) (L := 2) (by decide)
    (by simpa using hU) (by rw [getS2_of_getU2_lt hlt]; omega)
  rwa [getS2_of_getU2_lt hlt] at h1

private theorem truncQ_val_cases {ur um : Int} (hum : um ≠ 0) (hle : um.natAbs ≤ ur.natAbs) :
    let qn := ur.natAbs / um.natAbs
    let rn := ur.natAbs % um.natAbs
    (((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) → truncQ ur um = -(qn : Int)) ∧
    (¬ ((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) → truncQ ur um = (qn : Int)) ∧
    (ur < 0 → ur - truncQ ur um * um = -(rn : Int)) ∧
    (0 ≤ ur → ur - truncQ ur um * um = (rn : Int)) := by
  have hspec := truncQ_spec hum hle
  have hdm := Nat.div_add_mod ur.natAbs um.natAbs
  have hdmI : (um.natAbs : Int) * (ur.natAbs / um.natAbs : Nat) + (ur.natAbs % um.natAbs : Nat) = ur.natAbs := by
    exact_mod_cast hdm
  refine ⟨fun h => by unfold truncQ; rw [if_pos h], fun h => by unfold truncQ; rw [if_neg h], ?_, ?_⟩
  · intro hur
    have h1 : (ur.natAbs : Int) = -ur := by omega
    unfold truncQ; dsimp only
    by_cases hm : 0 ≤ um
    · have hc : (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) := Or.inl ⟨hur, hm⟩
      rw [if_pos hc]
      have h2 : (um.natAbs : Int) = um := Int.natAbs_of_nonneg hm
      rw [h1, h2] at hdmI; linarith
    · have hc : ¬ ((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) := by omega
      rw [if_neg hc]
      have h2 : (um.natAbs : Int) = -um := by omega
      rw [h1, h2] at hdmI; linarith
  · intro hur
    have h1 : (ur.natAbs : Int) = ur := Int.natAbs_of_nonneg hur
    unfold truncQ; dsimp only
    by_cases hm : 0 ≤ um
    · have hc : ¬ ((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) := by omega
      rw [if_neg hc]
      have h2 : (um.natAbs : Int) = um := Int.natAbs_of_nonneg hm
      rw [h1, h2] at hdmI; linarith
    · have hc : (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) := Or.inr ⟨hur, by omega⟩
      rw [if_pos hc]
      have h2 : (um.natAbs : Int) = -um := by omega
      rw [h1, h2] at hdmI; linarith

private theorem primal_addmul_phi_le {k a q r : Nat} {u : Nat → Int} {B : Nat → Nat → Int}
    (hr1 : 1 ≤ r) (hrq : r < q) (hum0 : u (r - 1) ≠ 0) (hle_abs : (u (r - 1)).natAbs ≤ (u r).natAbs) :
    let qv := truncQ (u r) (u (r - 1))
    let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
    let B1 := addmulRow B (a + r - 1) (a + r) qv
    primalPhi k a q u1 B1 ≤ primalPhi k a q u B := by
  dsimp only
  have htspec := truncQ_spec hum0 hle_abs
  set qv := truncQ (u r) (u (r - 1))
  set urem := u r - qv * u (r - 1)
  let u1 : Nat → Int := fun t => if t = r then urem else u t
  let B1 : Nat → Nat → Int := addmulRow B (a + r - 1) (a + r) qv
  unfold primalPhi
  have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let g := fun t => (u t).natAbs * rowMax k B (a + t)
  let g1 := fun t => (u1 t).natAbs * rowMax k B1 (a + t)
  have hpair : g1 (r - 1) + g1 r ≤ g (r - 1) + g r := by
    have hrm_d := rowMax_addmul_dst_le (k := k) (dst := a + r - 1) (src := a + r) (qv := qv) (B := B)
    have hrm_s := rowMax_addmul_ne (k := k) (dst := a + r - 1) (src := a + r) (r := a + r) (qv := qv) (B := B) (by omega)
    simp only [g, g1, u1, B1, if_neg (by omega : r - 1 ≠ r), ↓reduceIte, hrm_s]
    rw [show a + (r - 1) = a + r - 1 by omega]
    have h1 : (u (r - 1)).natAbs * rowMax k (addmulRow B (a + r - 1) (a + r) qv) (a + r - 1) ≤
        (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) :=
      Nat.mul_le_mul_left _ hrm_d
    have h2 : (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) +
        urem.natAbs * rowMax k B (a + r) =
        (u (r - 1)).natAbs * rowMax k B (a + r - 1) +
        (qv.natAbs * (u (r - 1)).natAbs + urem.natAbs) * rowMax k B (a + r) := by ring
    rw [← htspec.2.2.1] at h2; omega
  have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t = g t := fun t ht => by
    have ht1 := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [g, g1, u1, B1, if_neg ht2, rowMax_addmul_ne (by omega : a + t ≠ a + r - 1)]
  have hs1 : ∑ t ∈ Finset.range q, g1 t =
      g1 (r - 1) + g1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  have hs0 : ∑ t ∈ Finset.range q, g t =
      g (r - 1) + g r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  change ∑ t ∈ Finset.range q, g1 t ≤ ∑ t ∈ Finset.range q, g t
  rw [hs1, hs0, Finset.sum_congr rfl hother]
  exact Nat.add_le_add_right hpair _

private theorem primal_addmul_sum_eq {a q r c : Nat} {u : Nat → Int} {B : Nat → Nat → Int} {qv : Int}
    (hr1 : 1 ≤ r) (hrq : r < q) :
    let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
    let B1 := addmulRow B (a + r - 1) (a + r) qv
    ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c := by
  dsimp only
  let u1 : Nat → Int := fun t => if t = r then u r - qv * u (r - 1) else u t
  let B1 : Nat → Nat → Int := addmulRow B (a + r - 1) (a + r) qv
  have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let f := fun t => u t * B (a + t) c
  let f1 := fun t => u1 t * B1 (a + t) c
  have hpair : f1 (r - 1) + f1 r = f (r - 1) + f r := by
    simp only [f, f1, u1, B1, addmulRow, if_neg (by omega : r - 1 ≠ r),
      show a + (r - 1) = a + r - 1 by omega, if_neg (by omega : a + r ≠ a + r - 1), ↓reduceIte]
    ring
  have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t = f t := fun t ht => by
    have ht1 := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [f, f1, u1, B1, addmulRow, if_neg ht2, if_neg (by omega : a + t ≠ a + r - 1)]
  have hs1 : ∑ t ∈ Finset.range q, f1 t =
      f1 (r - 1) + f1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  have hs0 : ∑ t ∈ Finset.range q, f t =
      f (r - 1) + f r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  change ∑ t ∈ Finset.range q, f1 t = ∑ t ∈ Finset.range q, f t
  rw [hs1, hs0, hpair, Finset.sum_congr rfl hother]

private theorem primal_swap_phi_eq {k a q r : Nat} {u : Nat → Int} {B : Nat → Nat → Int}
    (hr1 : 1 ≤ r) (hrq : r < q) :
    let u1 := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
    let B1 := swapRow B (a + r - 1) (a + r)
    primalPhi k a q u1 B1 = primalPhi k a q u B := by
  dsimp only
  let u1 : Nat → Int := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
  let B1 : Nat → Nat → Int := swapRow B (a + r - 1) (a + r)
  unfold primalPhi
  have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let g := fun t => (u t).natAbs * rowMax k B (a + t)
  let g1 := fun t => (u1 t).natAbs * rowMax k B1 (a + t)
  have hpair : g1 (r - 1) + g1 r = g (r - 1) + g r := by
    simp only [g, g1, u1, B1, rowMax_swap_eq, show a + (r - 1) = a + r - 1 by omega,
      if_neg (by omega : r ≠ r - 1), if_neg (by omega : a + r ≠ a + r - 1), ↓reduceIte]
    omega
  have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t = g t := fun t ht => by
    have ht1 := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [g, g1, u1, B1, rowMax_swap_eq, if_neg ht1, if_neg ht2,
      if_neg (by omega : a + t ≠ a + r - 1), if_neg (by omega : a + t ≠ a + r)]
  have hs1 : ∑ t ∈ Finset.range q, g1 t =
      g1 (r - 1) + g1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  have hs0 : ∑ t ∈ Finset.range q, g t =
      g (r - 1) + g r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  change ∑ t ∈ Finset.range q, g1 t = ∑ t ∈ Finset.range q, g t
  rw [hs1, hs0, hpair, Finset.sum_congr rfl hother]

private theorem primal_swap_sum_eq {a q r c : Nat} {u : Nat → Int} {B : Nat → Nat → Int}
    (hr1 : 1 ≤ r) (hrq : r < q) :
    let u1 := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
    let B1 := swapRow B (a + r - 1) (a + r)
    ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c := by
  dsimp only
  let u1 : Nat → Int := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
  let B1 : Nat → Nat → Int := swapRow B (a + r - 1) (a + r)
  have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let f := fun t => u t * B (a + t) c
  let f1 := fun t => u1 t * B1 (a + t) c
  have hpair : f1 (r - 1) + f1 r = f (r - 1) + f r := by
    simp only [f, f1, u1, B1, swapRow, show a + (r - 1) = a + r - 1 by omega,
      if_neg (by omega : r ≠ r - 1), if_neg (by omega : a + r ≠ a + r - 1), ↓reduceIte]
    ring
  have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t = f t := fun t ht => by
    have ht1 := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [f, f1, u1, B1, swapRow, if_neg ht1, if_neg ht2,
      if_neg (by omega : a + t ≠ a + r - 1), if_neg (by omega : a + t ≠ a + r)]
  have hs1 : ∑ t ∈ Finset.range q, f1 t =
      f1 (r - 1) + f1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  have hs0 : ∑ t ∈ Finset.range q, f t =
      f (r - 1) + f r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  change ∑ t ∈ Finset.range q, f1 t = ∑ t ∈ Finset.range q, f t
  rw [hs1, hs0, hpair, Finset.sum_congr rfl hother]

-- =====================================================================
-- 2. Cycle Budgets & Modular Sub-Steps (`ep128_swap`, `ep128_div`, `ep128_w_lp`, `ep128_r_lp`)
-- =====================================================================

def cyEuclidPrimal128Step (k : Nat) : Nat :=
  20500 + max (cyDbRowAddmul128 k) (cyDbRowSwap k)

def cyEuclidPrimal128 (k q Bu : Nat) : Nat :=
  90 + 16 * q + q * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k)

/-- Step 5-instr two's-complement abs on register pair `(rlo, rhi)` (`BGE rhi, x0, +20; SUB; SUB; BEQ; ADDI -1`). -/
private theorem step_i128_abs_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rlo rhi : Reg} {lo hi : BitVec 64} {x : Int}
    (hidx : idx + 5 < 2 ^ 40) (hrlo : rlo ≠ .x0) (hrhi : rhi ≠ .x0) (hne : rlo ≠ rhi)
    (hx : x = hi.toInt * (2 : Int) ^ 64 + (lo.toNat : Int))
    (hgt : -(2 ^ 127 : Int) < x)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hlo : s.getReg rlo = lo) (hhi : s.getReg rhi = hi)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rhi .x0 (20 : BitVec 13))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SUB rlo .x0 rlo)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SUB rhi .x0 rhi)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.BEQ rlo .x0 (8 : BitVec 13))))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADDI rhi rhi (4095 : BitVec 12)))) :
    ∃ (sf : State) (lo_u hi_u : BitVec 64),
      GuardedRunsLe regions s sf 5 5 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 5)) ∧
      sf.mem = s.mem ∧
      sf.getReg rlo = lo_u ∧
      sf.getReg rhi = hi_u ∧
      (∀ r, r ≠ rlo → r ≠ rhi → sf.getReg r = s.getReg r) ∧
      hi_u.toNat * 2 ^ 64 + lo_u.toNat = x.natAbs := by
  have habs := int128_abs_limbs hx hgt
  by_cases hneg : BitVec.slt hi 0#64 = true
  · obtain ⟨hx_lt, habs_eq⟩ := habs.2 hneg
    have hnat_abs : (x.natAbs : Int) = -x := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := idx) (target := idx + 1) (by omega) hpc hd0
      (Or.inr ⟨by rw [hhi, getReg_x0]; exact hneg, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hlo2, hr2⟩ := step_sub_bv_ex (idx := idx + 1) (by omega) hpc1 hd1
      (getReg_x0 s1) ((hr1 rlo).trans hlo) hrlo
    obtain ⟨s3, r3, hpc3, hm3, hhi3, hr3⟩ := step_sub_bv_ex (idx := idx + 2) (by omega) hpc2 hd2
      (getReg_x0 s2) ((hr2 rhi hne.symm).trans ((hr1 rhi).trans hhi)) hrhi
    have hlo3 : s3.getReg rlo = 0#64 - lo := (hr3 rlo hne).trans hlo2
    by_cases hlo0 : (0#64 - lo : BitVec 64) = 0#64
    · obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := idx + 3) (target := idx + 5) (by omega) hpc3 hd3
        (Or.inl ⟨by rw [hlo3, getReg_x0]; exact hlo0, pc_branch_fwd (idx := idx + 3) (off := 8) (target := idx + 5) (by decide) (by omega)⟩)
      have heqI : ((0#64 - hi).toNat : Int) * (2 : Int) ^ 64 + ((0#64 - lo).toNat : Int) = (x.natAbs : Int) := by
        rw [hnat_abs]; simpa only [if_pos hlo0] using habs_eq
      refine ⟨s4, 0#64 - lo, 0#64 - hi,
        ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
        hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), (hr4 rlo).trans hlo3, (hr4 rhi).trans hhi3,
        fun r h1 h2 => (hr4 r).trans ((hr3 r h2).trans ((hr2 r h1).trans (hr1 r))), by exact_mod_cast heqI⟩
    · obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := idx + 3) (target := idx + 4) (by omega) hpc3 hd3
        (Or.inr ⟨by rw [hlo3, getReg_x0]; exact hlo0, rfl⟩)
      obtain ⟨s5, r5, hpc5, hm5, hhi5, hr5⟩ := step_addi_neg1_bv_ex (idx := idx + 4) (by omega) hpc4 hd4
        ((hr4 rhi).trans hhi3) hrhi
      have heqI : (((0#64 - hi) + signExtend12 (4095 : BitVec 12)).toNat : Int) * (2 : Int) ^ 64 + ((0#64 - lo).toNat : Int) = (x.natAbs : Int) := by
        rw [hnat_abs]; simpa only [if_neg hlo0] using habs_eq
      refine ⟨s5, 0#64 - lo, (0#64 - hi) + signExtend12 (4095 : BitVec 12),
        (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega),
        hpc5, hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), (hr5 rlo hne).trans ((hr4 rlo).trans hlo3), hhi5,
        fun r h1 h2 => (hr5 r h2).trans ((hr4 r).trans ((hr3 r h2).trans ((hr2 r h1).trans (hr1 r)))), by exact_mod_cast heqI⟩
  · obtain ⟨habs_eq, hx_nn⟩ := habs.1 (fun h => hneg h)
    have hnat_abs : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hx_nn
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := idx) (target := idx + 5) (by omega) hpc hd0
      (Or.inl ⟨by rw [hhi, getReg_x0]; exact fun h => hneg h, pc_branch_fwd (idx := idx) (off := 20) (target := idx + 5) (by decide) (by omega)⟩)
    have heqI : (hi.toNat : Int) * (2 : Int) ^ 64 + (lo.toNat : Int) = (x.natAbs : Int) := by
      rw [hnat_abs]; exact habs_eq
    exact ⟨s1, lo, hi, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1, hm1,
      (hr1 rlo).trans hlo, (hr1 rhi).trans hhi, fun r _ _ => hr1 r, by exact_mod_cast heqI⟩

/-- Verified `lbl_ep128_swap` (`PC 2639..2656 → 2549`): swaps `u[r-1] ↔ u[r]` (`int128`) and `B[a+r-1] ↔ B[a+r]`. -/
private theorem run_ep128_swap {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q r Phi0 Bu : Nat}
    {u : Nat → Int} {B : Nat → Nat → Int} {s : State}
    (haq : a + q ≤ k) (hq : q ≤ FP_MAX_Q) (hr1 : 1 ≤ r) (hrq : r < q)
    (hu_b : ∀ t < q, (u t).natAbs < 2 ^ Bu)
    (hphi : primalPhi k a q u B ≤ Phi0)
    (hrmax : ∀ t < q, rowMax k B (a + t) ≤ Phi0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_swap))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : SDPtrs dlay s)
    (ha_w : rdW s (dlay.db + 24) = BitVec.ofNat 64 a)
    (hr_w : rdW s (dlay.db + 40) = BitVec.ofNat 64 r)
    (hu_w : ∀ t < q, getS s (dlay.uAddr128 t) 2 = u t)
    (hB : ∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) :
    let u1 := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
    let B1 := swapRow B (a + r - 1) (a + r)
    ∃ sf : State,
      GuardedRunsLe regions s sf (38 + cyDbRowSwap k) (38 + cyDbRowSwap k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_w_lp) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (PrimalWMod128 dlay a q) ∧
      SameRowBlockSpan a q (toFinRow k B) (toFinRow k B1) ∧
      (∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
      (∀ t < q, (u1 t).natAbs < 2 ^ Bu) ∧
      primalPhi k a q u1 B1 ≤ Phi0 ∧
      (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) ∧
      (∀ t < q, getS sf (dlay.uAddr128 t) 2 = u1 t) ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B1 row c) := by
  intro u1 B1
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 62 by decide)
  have hdb5 := dlay.dbHdr_ok.toRead.word (show 5 < 62 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 62 by decide)
  have hur_ok := dlay.uAddr128_ok (show r < FP_MAX_Q by omega)
  have hum_ok := dlay.uAddr128_ok (show r - 1 < FP_MAX_Q by omega)
  have hr0 := hur_ok.word (show 0 < 2 by decide)
  have hr1w := hur_ok.word (show 1 < 2 by decide)
  have hm0 := hum_ok.word (show 0 < 2 by decide)
  have hm1w := hum_ok.word (show 1 < 2 by decide)
  have hr0_rd := hur_ok.toRead.word (show 0 < 2 by decide)
  have hr1w_rd := hur_ok.toRead.word (show 1 < 2 by decide)
  have hm0_rd := hum_ok.toRead.word (show 0 < 2 by decide)
  have hm1w_rd := hum_ok.toRead.word (show 1 < 2 by decide)
  have hu_lt64 : dlay.uBase + 16 * FP_MAX_Q < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  have hprev16 : dlay.uAddr128 r - 16 = dlay.uAddr128 (r - 1) := by simp only [FPSlideDualLayout.uAddr128]; omega
  have hprev8 : dlay.uAddr128 r - 8 = dlay.uAddr128 (r - 1) + 8 := by simp only [FPSlideDualLayout.uAddr128]; omega
  have hu_lt64 : dlay.uBase + 16 * FP_MAX_Q < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  -- 2639..2643: load_db, r, uBase, addr = uAddr128 r
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1s⟩ := call_load_db dlay (idx := 2639) (by decide) hpc dec_2639
    (pc_jal_bwd (idx := 2639) (off := 2094224) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2640) (addr := dlay.db + 40) (by decide) hpc1 dec_2640
    (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2641) (addr := dlay.db + 64) (by decide) hpc2 dec_2641
    (by rw [(hr2 .x5 (by decide)).trans hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli4_nat_ex (idx := 2642) (by decide) hpc3 dec_2642
    (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by have : FP_MAX_Q < 2 ^ 60 := by decide
                                                                        omega) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 2643) (by decide) hpc4 dec_2643
    (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
  have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx30_5v : s5.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr128 r) := hx30_5
  -- 2644..2647: LD u[r] (x14,x15) and u[r-1] (x16,x17)
  obtain ⟨s6, r6, hpc6, hm6, hx14_6, hr6⟩ := step_ld_ex (idx := 2644) (addr := dlay.uAddr128 r) (by decide) hpc5 dec_2644
    (by rw [hx30_5v, sext12_zero, BitVec.add_zero]) hr0_rd.1 hr0_rd.2.1 hr0_rd.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ := step_ld_ex (idx := 2645) (addr := dlay.uAddr128 r + 8) (by decide) hpc6 dec_2645
    (by rw [(hr6 .x30 (by decide)).trans hx30_5v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hr1w_rd.1 hr1w_rd.2.1 hr1w_rd.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx16_8, hr8⟩ := step_ld_ex (idx := 2646) (addr := dlay.uAddr128 (r - 1)) (by decide) hpc7 dec_2646
    (by rw [(hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans hx30_5v),
            show (4080 : BitVec 12) = BitVec.ofNat 12 (4096 - 16) from rfl,
            bv64_add_sext12_neg_nat (by decide) (by decide) (by simp only [FPSlideDualLayout.uAddr128]; omega)
              (by simp only [FPSlideDualLayout.uAddr128]; omega), hprev16]) hm0_rd.1 hm0_rd.2.1 hm0_rd.2.2 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ := step_ld_ex (idx := 2647) (addr := dlay.uAddr128 (r - 1) + 8) (by decide) hpc8 dec_2647
    (by rw [(hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans hx30_5v)),
            show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
            bv64_add_sext12_neg_nat (by decide) (by decide) (by simp only [FPSlideDualLayout.uAddr128]; omega)
              (by simp only [FPSlideDualLayout.uAddr128]; omega), hprev8]) hm1w_rd.1 hm1w_rd.2.1 hm1w_rd.2.2 (by decide)
  have hm9s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5s)))
  have hx30_9 : s9.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr128 r) :=
    (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans hx30_5v)))
  have hx14_9 : s9.getReg .x14 = rdW s (dlay.uAddr128 r) := by
    rw [hr9 .x14 (by decide), hr8 .x14 (by decide), hr7 .x14 (by decide), hx14_6, rdW_of_mem_eq hm5s]
  have hx15_9 : s9.getReg .x15 = rdW s (dlay.uAddr128 r + 8) := by
    rw [hr9 .x15 (by decide), hr8 .x15 (by decide), hx15_7, rdW_of_mem_eq (hm6.trans hm5s)]
  have hx16_9 : s9.getReg .x16 = rdW s (dlay.uAddr128 (r - 1)) := by
    rw [hr9 .x16 (by decide), hx16_8, rdW_of_mem_eq (hm7.trans (hm6.trans hm5s))]
  have hx17_9v : s9.getReg .x17 = rdW s (dlay.uAddr128 (r - 1) + 8) := by
    rw [hx17_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5s)))]
  -- 2648..2651: SD swapped limbs
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (idx := 2648) (addr := dlay.uAddr128 (r - 1)) (by decide) hpc9 dec_2648
    (by rw [hx30_9, show (4080 : BitVec 12) = BitVec.ofNat 12 (4096 - 16) from rfl,
            bv64_add_sext12_neg_nat (by decide) (by decide) (by simp only [FPSlideDualLayout.uAddr128]; omega)
              (by simp only [FPSlideDualLayout.uAddr128]; omega), hprev16]) hm0.1 hm0.2.1 hm0.2.2
  obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (idx := 2649) (addr := dlay.uAddr128 (r - 1) + 8) (by decide) hpc10 dec_2649
    (by rw [(hr10 .x30).trans hx30_9, show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
            bv64_add_sext12_neg_nat (by decide) (by decide) (by simp only [FPSlideDualLayout.uAddr128]; omega)
              (by simp only [FPSlideDualLayout.uAddr128]; omega), hprev8]) hm1w.1 hm1w.2.1 hm1w.2.2
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (idx := 2650) (addr := dlay.uAddr128 r) (by decide) hpc11 dec_2650
    (by rw [(hr11 .x30).trans ((hr10 .x30).trans hx30_9), sext12_zero, BitVec.add_zero]) hr0.1 hr0.2.1 hr0.2.2
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (idx := 2651) (addr := dlay.uAddr128 r + 8) (by decide) hpc12 dec_2651
    (by rw [(hr12 .x30).trans ((hr11 .x30).trans ((hr10 .x30).trans hx30_9)),
            show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hr1w.1 hr1w.2.1 hr1w.2.2
  have hmem13_s : MemExcept s s13 (fun addr => InRange addr (dlay.uAddr128 (r - 1)) (dlay.uAddr128 r + 16)) := fun addr ha hnot => by
    unfold InRange at hnot; simp only [FPSlideDualLayout.uAddr128] at hnot
    rw [hfr13 addr ha (by simp only [FPSlideDualLayout.uAddr128]; omega),
        hfr12 addr ha (by simp only [FPSlideDualLayout.uAddr128]; omega),
        hfr11 addr ha (by simp only [FPSlideDualLayout.uAddr128]; omega),
        hfr10 addr ha (by simp only [FPSlideDualLayout.uAddr128]; omega), rdW_of_mem_eq hm9s]
  have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧
        reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr13 reg).trans ((hr12 reg).trans ((hr11 reg).trans ((hr10 reg).trans
      ((hr9 reg hne_r.2.2.2.2.1).trans ((hr8 reg hne_r.2.2.2.1).trans ((hr7 reg hne_r.2.2.1).trans
        ((hr6 reg hne_r.2.1).trans ((hr5 reg hne_r.2.2.2.2.2.2.2).trans ((hr4 reg hne_r.2.2.2.2.2.2.1).trans
          ((hr3 reg hne_r.1).trans (hr2 reg hne_r.2.2.2.2.2.1)))))))))))) hregs1
  have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr13 .x5).trans ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
        ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
          ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)))))))))))
  have hx28_13 : s13.getReg .x28 = BitVec.ofNat 64 r := by
    rw [hr13 .x28, hr12 .x28, hr11 .x28, hr10 .x28, hr9 .x28 (by decide), hr8 .x28 (by decide),
        hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide),
        hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]
  -- 2652..2656: LD a, call db_row_swap(a+r-1, a+r), J ep128_w_lp
  obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ := step_ld_ex (idx := 2652) (addr := dlay.db + 24) (by decide) hpc13 dec_2652
    (by rw [hx5_13, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
  have hx6_14v : s14.getReg .x6 = BitVec.ofNat 64 a := by
    rw [hx6_14, hmem13_s _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uAddr128, FPSlideDualLayout.uBase]; omega), ha_w]
  obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_add_nat_ex (idx := 2653) (by decide) hpc14 dec_2653
    hx6_14v ((hr14 .x28 (by decide)).trans hx28_13) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_addi_neg1_ex (idx := 2654) (by decide) hpc15 dec_2654
    hx11_15 (by omega) (by have : FP_N < 2 ^ 20 := by decide
                           omega) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2655) (target := lbl_db_row_swap) (rd := .x1) (by decide) hpc16 dec_2655
    (pc_jal_bwd (idx := 2655) (off := 2093820) (target := 1822) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm17_13 : s17.mem = s13.mem := hm17.trans (hm16.trans (hm15.trans hm14))
  have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x1 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr17 reg hne_r.1).trans ((hr16 reg hne_r.2.2.1).trans ((hr15 reg hne_r.2.2.2).trans (hr14 reg hne_r.2.1)))) hregs13
  have hb_lt_u : dlay.bBase + k * dlay.bStride ≤ dlay.uBase := by
    have he := dlay.enumEnd_eq
    simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd,
      FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega
  have hB17 : ∀ row < k, ∀ c < k, getS s17 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
    have hok := dlay.bAddr_ok hrow hc
    have hcol : c * (8 * FP_L_B) + 8 * FP_L_B ≤ dlay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
      have h2 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      rw [h2]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hrow_end : (row + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ hrow
    rw [Nat.add_mul, Nat.one_mul] at hrow_end
    rw [getS_of_mem_eq hm17_13]
    exact (hmem13_s.getS_eq hok.lt_pow64 fun j hj h => by
      unfold InRange at h; simp only [FPLayout.bAddr, FPSlideDualLayout.uAddr128] at h; omega).trans (hB row hrow c hc)
  obtain ⟨s18, r18, hpc18, hregs18, hmem18, hB18⟩ := run_db_row_swap dlay.toFPLayout B
    (r1 := a + r - 1) (r2 := a + r) (ret := 2656) (by omega) (by omega) (by omega) dlay.bBase_end_lt63 (by omega)
    hpc17 hregs17 hx1_17 ((hr17 .x10 (by decide)).trans hx10_16)
    ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans hx11_15)) hB17
  obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (idx := 2656) (target := lbl_ep128_w_lp) (by decide) hpc18 dec_2656
    (pc_jal_bwd (idx := 2656) (off := 2096724) (target := 2549) (by decide) (by decide) (by decide) (by decide))
  have hmem_all : MemExcept s s19 (PrimalWMod128 dlay a q) := by
    have hm13 : MemExcept s s13 (PrimalWMod128 dlay a q) :=
      hmem13_s.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPSlideDualLayout.uAddr128] at h; omega))))
    have hm18 : MemExcept s17 s18 (PrimalWMod128 dlay a q) :=
      hmem18.mono fun addr h => Or.inr (Or.inr (Or.inl (by
        have hlo1 : a * dlay.bStride ≤ (a + r - 1) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hlo2 : a * dlay.bStride ≤ (a + r) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hhi1 : (a + r - 1 + 1) * dlay.bStride ≤ (a + q) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hhi2 : (a + r + 1) * dlay.bStride ≤ (a + q) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hhi1 hhi2
        unfold InRange at h ⊢; rcases h with h | h <;> omega)))
    exact ((hm13.trans (MemExcept.of_mem_eq hm17_13 _)).trans hm18).trans (MemExcept.of_mem_eq hm19 _)
  have hu19 : ∀ t < q, getS s19 (dlay.uAddr128 t) 2 = u1 t := fun t ht => by
    have hok := dlay.uAddr128_ok (show t < FP_MAX_Q by omega)
    have hnot_sw : ∀ j < 2, ¬ (InRange (dlay.uAddr128 t + 8 * j) (dlay.bBase + (a + r - 1) * dlay.bStride)
          (dlay.bBase + (a + r - 1) * dlay.bStride + dlay.bStride) ∨
        InRange (dlay.uAddr128 t + 8 * j) (dlay.bBase + (a + r) * dlay.bStride)
          (dlay.bBase + (a + r) * dlay.bStride + dlay.bStride)) := fun j hj h => by
      have hhi2 : (a + r + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
      have hhi1 : (a + r - 1 + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hhi1 hhi2
      unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h
      rcases h with h | h <;> omega
    rw [getS_of_mem_eq hm19, hmem18.getS_eq hok.lt_pow64 hnot_sw, getS_of_mem_eq hm17_13]
    by_cases htm : t = r - 1
    · subst htm
      have h0 : rdW s13 (dlay.uAddr128 (r - 1)) = rdW s (dlay.uAddr128 r) := by
        rw [hfr13 _ (by simp only [FPSlideDualLayout.uAddr128]; omega) (by simp only [FPSlideDualLayout.uAddr128]; omega),
            hfr12 _ (by simp only [FPSlideDualLayout.uAddr128]; omega) (by simp only [FPSlideDualLayout.uAddr128]; omega),
            hfr11 _ (by simp only [FPSlideDualLayout.uAddr128]; omega) (by simp only [FPSlideDualLayout.uAddr128]; omega),
            hwr10, hx14_9]
      have h1 : rdW s13 (dlay.uAddr128 (r - 1) + 8) = rdW s (dlay.uAddr128 r + 8) := by
        rw [hfr13 _ (by simp only [FPSlideDualLayout.uAddr128]; omega) (by simp only [FPSlideDualLayout.uAddr128]; omega),
            hfr12 _ (by simp only [FPSlideDualLayout.uAddr128]; omega) (by simp only [FPSlideDualLayout.uAddr128]; omega),
            hwr11, hr10 .x15, hx15_9]
      rw [getS2_eq_hi_lo, h0, h1, ← getS2_eq_hi_lo, hu_w r hrq]; simp [u1]
    · by_cases htr : t = r
      · subst t
        have h0 : rdW s13 (dlay.uAddr128 r) = rdW s (dlay.uAddr128 (r - 1)) := by
          rw [hfr13 _ (by simp only [FPSlideDualLayout.uAddr128]; omega) (by simp only [FPSlideDualLayout.uAddr128]; omega),
              hwr12, hr11 .x16, hr10 .x16, hx16_9]
        have h1 : rdW s13 (dlay.uAddr128 r + 8) = rdW s (dlay.uAddr128 (r - 1) + 8) := by
          rw [hwr13, hr12 .x17, hr11 .x17, hr10 .x17, hx17_9v]
        rw [getS2_eq_hi_lo, h0, h1, ← getS2_eq_hi_lo, hu_w (r - 1) (by omega)]
        simp [u1, if_neg htm]
      · have hdisj : ∀ j < 2, ¬ InRange (dlay.uAddr128 t + 8 * j) (dlay.uAddr128 (r - 1)) (dlay.uAddr128 r + 16) := fun j hj h => by
          unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h; omega
        rw [hmem13_s.getS_eq hok.lt_pow64 hdisj, hu_w t ht]; simp [u1, htm, htr]
  have hr_a := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
    ((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)))
  have hr_b := (((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).thenDo
    ((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)))
  refine ⟨s19, (((hr_a.thenDo hr_b).thenDo r18).thenDo (GuardedRunsLe.of_exact r19)).mono (by omega) (by omega),
    hpc19, FPRegs.of_sregs (fun reg _ => hr19 reg) hregs18, hmem_all,
    sameRowBlockSpan_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun c _ => primal_swap_sum_eq hr1 hrq,
    fun t ht => by dsimp only [u1]; split_ifs <;> [exact hu_b r hrq; exact hu_b (r - 1) (by omega); exact hu_b t ht],
    by rw [primal_swap_phi_eq hr1 hrq]; exact hphi,
    fun t ht => by
      dsimp only [B1]; rw [rowMax_swap_eq]
      split_ifs with h1 h2
      · exact hrmax r hrq
      · rw [show a + r - 1 = a + (r - 1) by omega]; exact hrmax (r - 1) (by omega)
      · exact hrmax t ht,
    hu19, fun row hrow c hc => (getS_of_mem_eq hm19 _ _).trans (hB18 row hrow c hc)⟩

/-- Verified `ep128_div_step` (`PC 2587..2638 → 2549`): given `slot 0 = |u[r]|`, `slot 15 = |u[r-1]|`,
`0 < |u[r-1]| ≤ |u[r]|`, executes `bi_div_u`, signed `truncQ` into `slot 13`, signed `rem` into `uAddr128 r`,
`db_row_addmul_128`, and jumps back to `lbl_ep128_w_lp`. -/
private theorem run_ep128_div_step {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q r Phi0 Bu : Nat}
    {u : Nat → Int} {B : Nat → Nat → Int} {hi_r hi_m : BitVec 64} {s : State}
    (haq : a + q ≤ k) (hq : q ≤ FP_MAX_Q) (hr1 : 1 ≤ r) (hrq : r < q)
    (hBu_lt : Bu ≤ 125)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hu_b : ∀ t < q, (u t).natAbs < 2 ^ Bu)
    (hphi : primalPhi k a q u B ≤ Phi0)
    (hrmax : ∀ t < q, rowMax k B (a + t) ≤ Phi0)
    (hum_nz : u (r - 1) ≠ 0) (hle_abs : (u (r - 1)).natAbs ≤ (u r).natAbs)
    (hhi_r : BitVec.slt hi_r 0#64 = true ↔ u r < 0)
    (hhi_m : BitVec.slt hi_m 0#64 = true ↔ u (r - 1) < 0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2587))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : SDPtrs dlay s)
    (ha_w : rdW s (dlay.db + 24) = BitVec.ofNat 64 a)
    (hr_w : rdW s (dlay.db + 40) = BitVec.ofNat 64 r)
    (h48_w : rdW s (dlay.db + 48) = hi_r)
    (h56_w : rdW s (dlay.db + 56) = hi_r ^^^ hi_m)
    (hsl0 : getU s (dlay.slot 0) 2 = (u r).natAbs)
    (hsl15 : getU s (dlay.slot 15) 2 = (u (r - 1)).natAbs)
    (hu_w : ∀ t < q, getS s (dlay.uAddr128 t) 2 = u t)
    (hB : ∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) :
    let qv := truncQ (u r) (u (r - 1))
    let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
    let B1 := addmulRow B (a + r - 1) (a + r) qv
    ∃ sf : State,
      GuardedRunsLe regions s sf (20350 + cyDbRowAddmul128 k) (20350 + cyDbRowAddmul128 k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_w_lp) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (PrimalWMod128 dlay a q) ∧
      SameRowBlockSpan a q (toFinRow k B) (toFinRow k B1) ∧
      (∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
      (∀ t < q, (u1 t).natAbs < 2 ^ Bu) ∧
      primalPhi k a q u1 B1 ≤ Phi0 ∧
      (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) ∧
      (∀ t < q, getS sf (dlay.uAddr128 t) 2 = u1 t) ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B1 row c) := by
  intro qv u1 B1
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 62 by decide)
  have hdb5 := dlay.dbHdr_ok.toRead.word (show 5 < 62 by decide)
  have hdb6 := dlay.dbHdr_ok.toRead.word (show 6 < 62 by decide)
  have hdb7 := dlay.dbHdr_ok.toRead.word (show 7 < 62 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 62 by decide)
  have hs0 : BufOk regions (dlay.slot 0) 2 false :=
    ((by simpa using dlay.slot_ok (idx := 0) (w := 1) (by decide) : BufOk regions (dlay.slot 0) FP_L_W true).sub (off := 0) (n := 2) (by decide)).toRead
  have hs13 : BufOk regions (dlay.slot 13) 2 true :=
    (by simpa using dlay.slot_ok (idx := 13) (w := 1) (by decide) : BufOk regions (dlay.slot 13) FP_L_W true).sub (off := 0) (n := 2) (by decide)
  have hs14_3 : BufOk regions (dlay.slot 14) 3 true :=
    (by simpa using dlay.slot_ok (idx := 14) (w := 1) (by decide) : BufOk regions (dlay.slot 14) FP_L_W true).sub (off := 0) (n := 3) (by decide)
  have hs14_2 : BufOk regions (dlay.slot 14) 2 false := (hs14_3.sub (off := 0) (n := 2) (by decide)).toRead
  have hs15 : BufOk regions (dlay.slot 15) 2 false :=
    ((by simpa using dlay.slot_ok (idx := 15) (w := 1) (by decide) : BufOk regions (dlay.slot 15) FP_L_W true).sub (off := 0) (n := 2) (by decide)).toRead
  have hur_ok := dlay.uAddr128_ok (show r < FP_MAX_Q by omega)
  have hord_sl : dlay.sb + 256 = dlay.slot 0 ∧ dlay.slot 0 + 16 ≤ dlay.slot 13 ∧
      dlay.slot 13 + 16 ≤ dlay.slot 14 ∧ dlay.slot 14 + 24 ≤ dlay.slot 15 ∧
      dlay.slot 15 + 16 ≤ dlay.slot 16 ∧ dlay.slot 16 ≤ dlay.bBase ∧
      dlay.bBase + k * dlay.bStride ≤ dlay.db ∧ dlay.db + 656 = dlay.uBase := by
    have he := dlay.enumEnd_eq
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPLayout.slot, FPLayout.bBase, FP_L_W]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                 FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega, rfl⟩
  have hpow_bu : 2 ^ Bu ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hBu_lt
  have hur_b := hu_b r hrq
  have hum_b := hu_b (r - 1) (by omega)
  have htspec := truncQ_spec hum_nz hle_abs
  have htcases := truncQ_val_cases hum_nz hle_abs
  have hq_lt127 : (u r).natAbs / (u (r - 1)).natAbs < 2 ^ 127 := by
    have := Nat.div_le_self (u r).natAbs (u (r - 1)).natAbs; omega
  have hrem_lt127 : (u r).natAbs % (u (r - 1)).natAbs < 2 ^ 127 := by
    have := Nat.mod_lt (u r).natAbs (Int.natAbs_pos.mpr hum_nz); omega
  -- 2587..2599: bi_div_u(slot 13, slot 14, slot 0, slot 15, 2, 2)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1s⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2587) (slot := 13) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc hregs.hx18 hregs.hx22 dec_2587 dec_2588 dec_2589
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2590) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc1
    ((hr1s .x18 (by decide)).trans hregs.hx18) ((hr1s .x22 (by decide)).trans hregs.hx22) dec_2590 dec_2591 dec_2592
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hr3⟩ := step_mv_bv_ex (idx := 2593) (by decide) hpc2 dec_2593
    ((hr2 .x22 (by decide)).trans ((hr1s .x22 (by decide)).trans hregs.hx22)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx13_4, hr4⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2594) (slot := 15) (rd := .x13)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc3
    ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1s .x18 (by decide)).trans hregs.hx18)))
    ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1s .x22 (by decide)).trans hregs.hx22))) dec_2594 dec_2595 dec_2596
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_li_nat_ex (idx := 2597) (rd := .x14) (rd_nat := 2) (by decide) hpc4 dec_2597 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_li_nat_ex (idx := 2598) (rd := .x15) (rd_nat := 2) (by decide) hpc5 dec_2598 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (idx := 2599) (target := lbl_bi_div_u) (rd := .x1) (by decide) hpc6 dec_2599
    (pc_jal_bwd (idx := 2599) (off := 2088104) (target := 337) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm7s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 reg hne_r.1).trans ((hr6 reg hne_r.2.2.2.2.2.2).trans ((hr5 reg hne_r.2.2.2.2.2.1).trans
      ((hr4 reg hne_r.2.2.2.2.1).trans ((hr3 reg hne_r.2.2.2.1).trans ((hr2 reg hne_r.2.2.1).trans (hr1s reg hne_r.2.1))))))) hregs
  obtain ⟨s8, r8, hpc8, hcs8, _, hmem8, hdiv8, hrem8⟩ := run_bi_div_u (ret := 2600)
    hs13 hs14_3 hs0 hs15 dlay.hdr_ok
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (by decide) (by decide) (by decide) (by decide)
    (by rw [getU_congr fun _ _ => rdW_of_mem_eq hm7s _, hsl15]; exact Int.natAbs_pos.mpr hum_nz) (by omega)
    hpc7 hx1_7
    ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans hx10_1))))))
    ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans hx11_2)))))
    ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (by simpa [FPLayout.slot] using hx12_3)))))
    ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans hx13_4)))
    ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans hx14_5))
    ((hr7 .x15 (by decide)).trans hx15_6) hregs7.hx21
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => hcs8 reg
    (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
    (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs7
  have hdiv8_v : getU s8 (dlay.slot 13) 2 = (u r).natAbs / (u (r - 1)).natAbs := by
    rw [hdiv8, getU_congr fun _ _ => rdW_of_mem_eq hm7s _, getU_congr fun _ _ => rdW_of_mem_eq hm7s _, hsl0, hsl15]
  have hrem8_v : getU s8 (dlay.slot 14) 2 = (u r).natAbs % (u (r - 1)).natAbs := by
    have h3 : getU s8 (dlay.slot 14) 3 = (u r).natAbs % (u (r - 1)).natAbs := by
      rw [hrem8, getU_congr fun _ _ => rdW_of_mem_eq hm7s _, getU_congr fun _ _ => rdW_of_mem_eq hm7s _, hsl0, hsl15]
    rw [getU2_of_getU3_lt (by rw [h3]; omega), h3]
  have hmem8_mod : MemExcept s s8 (fun addr => InRange addr dlay.sb (dlay.sb + 96) ∨ InRange addr (dlay.sb + 128) (dlay.slot 16)) :=
    (MemExcept.of_mem_eq hm7s _).trans (hmem8.mono fun addr h => by
      unfold DivMod InRange at h; rcases h with h|h|rfl|h
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩)
  -- 2600..2608 -> 2609: sign-adjust quotient in slot 13
  obtain ⟨s9, r9, hpc9, hm9, hregs9, hx5_9, _⟩ := call_load_db dlay (idx := 2600) (by decide) hpc8 dec_2600
    (pc_jal_bwd (idx := 2600) (off := 2094380) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs8
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 2601) (addr := dlay.db + 56) (by decide) hpc9 dec_2601
    (by rw [hx5_9, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hdb7.1 hdb7.2.1 hdb7.2.2 (by decide)
  have hx12_10v : s10.getReg .x12 = hi_r ^^^ hi_m := by
    rw [hx12_10, rdW_of_mem_eq hm9, hmem8_mod _ (by omega) (by unfold InRange; omega), h56_w]
  have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun reg hreg =>
    hr10 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs9
  have hstep_q : ∃ s11 : State, GuardedRunsLe regions s10 s11 36 36 ∧
      s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_q_pos) ∧
      FPRegs dlay.toFPLayout s11 ∧
      MemExcept s10 s11 (fun addr => InRange addr (dlay.slot 13) (dlay.slot 13 + 16)) ∧
      getS s11 (dlay.slot 13) 2 = qv := by
    by_cases hneg_q : BitVec.slt (hi_r ^^^ hi_m) 0#64 = true
    · have hsign := (slt_xor_hi_iff hhi_r hhi_m).mp hneg_q
      obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2602) (target := 2603) (by decide) hpc10 dec_2602
        (Or.inr ⟨by rw [hx12_10v, getReg_x0]; exact hneg_q, rfl⟩)
      obtain ⟨sb, rb, hpcb, hmb, hx10b, hrb⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2603) (slot := 13) (rd := .x10)
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpca ((hra .x18).trans hregs10.hx18) ((hra .x22).trans hregs10.hx22)
        dec_2603 dec_2604 dec_2605
      obtain ⟨sc, rc, hpcc, hmc, hx11c, hrc⟩ := step_mv_bv_ex (idx := 2606) (by decide) hpcb dec_2606 hx10b (by decide)
      obtain ⟨sd, rd, hpcd, hmd, hx12d, hrd⟩ := step_li_nat_ex (idx := 2607) (rd := .x12) (rd_nat := 2) (by decide) hpcc dec_2607 (by decide) (by decide) (by decide)
      obtain ⟨se, re, hpce, hme, hx1e, hre⟩ := step_jal_ex (idx := 2608) (target := lbl_bi_neg) (rd := .x1) (by decide) hpcd dec_2608
        (pc_jal_bwd (idx := 2608) (off := 2087196) (target := 119) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hme10 : se.mem = s10.mem := hme.trans (hmd.trans (hmc.trans (hmb.trans hma)))
      have hregse : FPRegs dlay.toFPLayout se := FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hre reg hne_r.1).trans ((hrd reg hne_r.2.2.2).trans ((hrc reg hne_r.2.2.1).trans ((hrb reg hne_r.2.1).trans (hra reg))))) hregs10
      obtain ⟨sf, rf, hpcf, hregf, hmemf, hnegf⟩ := run_bi_neg (ret := 2609) hs13 hs13.toRead (Or.inl rfl) (by decide) (by omega) hpce hx1e
        ((hre .x10 (by decide)).trans ((hrd .x10 (by decide)).trans ((hrc .x10 (by decide)).trans hx10b)))
        ((hre .x11 (by decide)).trans ((hrd .x11 (by decide)).trans hx11c))
        ((hre .x12 (by decide)).trans hx12d)
      have hU_e : getU se (dlay.slot 13) 2 = (u r).natAbs / (u (r - 1)).natAbs := by
        rw [getU_congr fun _ _ => rdW_of_mem_eq (hme10.trans (hm10.trans hm9)) _, hdiv8_v]
      refine ⟨sf, ((((((GuardedRunsLe.of_exact ra).thenDo rb).thenDo (GuardedRunsLe.of_exact rc)).thenDo
          (GuardedRunsLe.of_exact rd)).thenDo (GuardedRunsLe.of_exact re)).thenDo rf).mono (by omega) (by omega),
        hpcf, FPRegs.of_leaf hregf hregse,
        (MemExcept.of_mem_eq hme10 _).trans (MemExcept.of_memOnlyIn_range hmemf), ?_⟩
      dsimp only [qv]; rw [getS2_neg_of_getU2_lt (by simpa using hnegf) (by rw [hU_e]; exact hq_lt127), hU_e, htcases.1 hsign]
    · have hsign : ¬ ((u r < 0 ∧ 0 ≤ u (r - 1)) ∨ (0 ≤ u r ∧ u (r - 1) < 0)) := fun h => hneg_q ((slt_xor_hi_iff hhi_r hhi_m).mpr h)
      obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2602) (target := lbl_ep128_q_pos) (by decide) hpc10 dec_2602
        (Or.inl ⟨by rw [hx12_10v, getReg_x0]; exact fun h => hneg_q h, pc_branch_fwd (idx := 2602) (off := 28) (target := 2609) (by decide) (by decide)⟩)
      have hU_a : getU sa (dlay.slot 13) 2 = (u r).natAbs / (u (r - 1)).natAbs := by
        rw [getU_congr fun _ _ => rdW_of_mem_eq (hma.trans (hm10.trans hm9)) _, hdiv8_v]
      refine ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca,
        FPRegs.of_sregs (fun reg _ => hra reg) hregs10, MemExcept.of_mem_eq hma _, ?_⟩
      dsimp only [qv]; rw [getS2_of_getU2_lt (by rw [hU_a]; exact hq_lt127), hU_a, htcases.2.1 hsign]
  obtain ⟨s11, r11, hpc11, hregs11, hmem11, hqv11⟩ := hstep_q
  have hmem11_mod : MemExcept s s11 (fun addr => InRange addr dlay.sb (dlay.sb + 96) ∨ InRange addr (dlay.sb + 128) (dlay.slot 16)) :=
    (hmem8_mod.trans (MemExcept.of_mem_eq (hm10.trans hm9) _)).trans (hmem11.mono fun addr h => Or.inr ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)
  -- 2609..2618: bi_copy(uAddr128 r, slot 14, 2)
  obtain ⟨s12, r12, hpc12, hm12, hregs12, hx5_12, _⟩ := call_load_db dlay (idx := 2609) (by decide) hpc11 dec_2609
    (pc_jal_bwd (idx := 2609) (off := 2094344) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs11
  obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_ld_ex (idx := 2610) (addr := dlay.db + 40) (by decide) hpc12 dec_2610
    (by rw [hx5_12, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 2611) (addr := dlay.db + 64) (by decide) hpc13 dec_2611
    (by rw [(hr13 .x5 (by decide)).trans hx5_12, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx29_15, hr15⟩ := step_slli4_nat_ex (idx := 2612) (by decide) hpc14 dec_2612
    (by rw [hr14 .x28 (by decide), hx28_13, rdW_of_mem_eq hm12, hmem11_mod _ (by omega) (by unfold InRange; omega), hr_w])
    (by have : FP_MAX_Q < 2 ^ 60 := by decide
        omega) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_add_nat_ex (idx := 2613) (by decide) hpc15 dec_2613
    (by rw [hr15 .x7 (by decide), hx7_14, rdW_of_mem_eq (hm13.trans hm12), hmem11_mod _ (by omega) (by unfold InRange; omega), hptrs.hpu]) hx29_15 (by decide)
  have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr16 reg hne_r.2.1).trans ((hr15 reg hne_r.2.2.2).trans ((hr14 reg hne_r.1).trans (hr13 reg hne_r.2.2.1)))) hregs12
  obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2614) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2614 dec_2615 dec_2616
  obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (idx := 2617) (rd := .x12) (rd_nat := 2) (by decide) hpc17 dec_2617 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (idx := 2618) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc18 dec_2618
    (pc_jal_bwd (idx := 2618) (off := 2087076) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm19_11 : s19.mem = s11.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12))))))
  have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr19 reg hne_r.1).trans ((hr18 reg hne_r.2.2).trans (hr17 reg hne_r.2.1))) hregs16
  obtain ⟨s20, r20, hpc20, hreg20, hmem20, hcp20, _⟩ := run_bi_copy (ret := 2619) hur_ok hs14_2
    (Or.inr (Or.inr (by simp only [FPSlideDualLayout.uAddr128]; omega))) (by decide) (by omega) hpc19 hx1_19
    ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16)))
    ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
    ((hr19 .x12 (by decide)).trans hx12_18)
  have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_leaf hreg20 hregs19
  have hrem20_u : getU s20 (dlay.uAddr128 r) 2 = (u r).natAbs % (u (r - 1)).natAbs := by
    have hs14_11 : getU s11 (dlay.slot 14) 2 = (u r).natAbs % (u (r - 1)).natAbs := by
      rw [hmem11.getU_eq hs14_2.lt_pow64 (fun j hj h => by unfold InRange at h; omega),
          getU_congr fun _ _ => rdW_of_mem_eq (hm10.trans hm9) _, hrem8_v]
    rw [hcp20, getU_congr fun _ _ => rdW_of_mem_eq hm19_11 _, hs14_11]
  have hmem20_11 : MemExcept s11 s20 (fun addr => InRange addr (dlay.uAddr128 r) (dlay.uAddr128 r + 16)) :=
    (MemExcept.of_mem_eq hm19_11 _).trans (MemExcept.of_memOnlyIn_range hmem20)
  -- 2619..2628 -> 2629: sign-adjust remainder in uAddr128 r
  obtain ⟨s21, r21, hpc21, hm21, hregs21, hx5_21, _⟩ := call_load_db dlay (idx := 2619) (by decide) hpc20 dec_2619
    (pc_jal_bwd (idx := 2619) (off := 2094304) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs20
  obtain ⟨s22, r22, hpc22, hm22, hx12_22, hr22⟩ := step_ld_ex (idx := 2620) (addr := dlay.db + 48) (by decide) hpc21 dec_2620
    (by rw [hx5_21, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hdb6.1 hdb6.2.1 hdb6.2.2 (by decide)
  have hx12_22v : s22.getReg .x12 = hi_r := by
    rw [hx12_22, rdW_of_mem_eq hm21, hmem20_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uAddr128]; omega),
        hmem11_mod _ (by omega) (by unfold InRange; omega), h48_w]
  have hx5_22 : s22.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr22 .x5 (by decide)).trans hx5_21
  have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun reg hreg =>
    hr22 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs21
  have hstep_rem : ∃ s23 : State, GuardedRunsLe regions s22 s23 36 36 ∧
      s23.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_rem_pos) ∧
      FPRegs dlay.toFPLayout s23 ∧
      MemExcept s22 s23 (fun addr => InRange addr (dlay.uAddr128 r) (dlay.uAddr128 r + 16)) ∧
      getS s23 (dlay.uAddr128 r) 2 = u r - qv * u (r - 1) := by
    by_cases hneg_r : BitVec.slt hi_r 0#64 = true
    · have hur_lt : u r < 0 := hhi_r.mp hneg_r
      obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2621) (target := 2622) (by decide) hpc22 dec_2621
        (Or.inr ⟨by rw [hx12_22v, getReg_x0]; exact hneg_r, rfl⟩)
      obtain ⟨sb, rb, hpcb, hmb, hx28b, hrb⟩ := step_ld_ex (idx := 2622) (addr := dlay.db + 40) (by decide) hpca dec_2622
        (by rw [(hra .x5).trans hx5_22, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
      obtain ⟨sc, rc, hpcc, hmc, hx7c, hrc⟩ := step_ld_ex (idx := 2623) (addr := dlay.db + 64) (by decide) hpcb dec_2623
        (by rw [(hrb .x5 (by decide)).trans ((hra .x5).trans hx5_22), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
      have hm22_20 : s22.mem = s20.mem := hm22.trans hm21
      obtain ⟨sd, rd, hpcd, hmd, hx29d, hrd⟩ := step_slli4_nat_ex (idx := 2624) (by decide) hpcc dec_2624
        (by rw [hrc .x28 (by decide), hx28b, rdW_of_mem_eq (hma.trans hm22_20),
                hmem20_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uAddr128]; omega),
                hmem11_mod _ (by omega) (by unfold InRange; omega), hr_w])
        (by have : FP_MAX_Q < 2 ^ 60 := by decide
            omega) (by decide)
      obtain ⟨se, re, hpce, hme, hx10e, hre⟩ := step_add_nat_ex (idx := 2625) (by decide) hpcd dec_2625
        (by rw [hrd .x7 (by decide), hx7c, rdW_of_mem_eq (hmb.trans (hma.trans hm22_20)),
                hmem20_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uAddr128]; omega),
                hmem11_mod _ (by omega) (by unfold InRange; omega), hptrs.hpu]) hx29d (by decide)
      obtain ⟨sf1, rf1, hpcf1, hmf1, hx11f1, hrf1⟩ := step_mv_bv_ex (idx := 2626) (by decide) hpce dec_2626 hx10e (by decide)
      obtain ⟨sf2, rf2, hpcf2, hmf2, hx12f2, hrf2⟩ := step_li_nat_ex (idx := 2627) (rd := .x12) (rd_nat := 2) (by decide) hpcf1 dec_2627 (by decide) (by decide) (by decide)
      obtain ⟨sf3, rf3, hpcf3, hmf3, hx1f3, hrf3⟩ := step_jal_ex (idx := 2628) (target := lbl_bi_neg) (rd := .x1) (by decide) hpcf2 dec_2628
        (pc_jal_bwd (idx := 2628) (off := 2087116) (target := 119) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hmf3_22 : sf3.mem = s22.mem := hmf3.trans (hmf2.trans (hmf1.trans (hme.trans (hmd.trans (hmc.trans (hmb.trans hma))))))
      have hregsf3 : FPRegs dlay.toFPLayout sf3 := FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x1 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrf3 reg hne_r.1).trans ((hrf2 reg hne_r.2.2.2.2.1).trans ((hrf1 reg hne_r.2.2.2.1).trans
          ((hre reg hne_r.2.2.1).trans ((hrd reg hne_r.2.2.2.2.2.2).trans ((hrc reg hne_r.2.1).trans
            ((hrb reg hne_r.2.2.2.2.2.1).trans (hra reg)))))))) hregs22
      obtain ⟨s23, r23, hpc23, hreg23, hmem23, hneg23⟩ := run_bi_neg (ret := 2629) hur_ok hur_ok.toRead (Or.inl rfl) (by decide) (by omega) hpcf3 hx1f3
        ((hrf3 .x10 (by decide)).trans ((hrf2 .x10 (by decide)).trans ((hrf1 .x10 (by decide)).trans hx10e)))
        ((hrf3 .x11 (by decide)).trans ((hrf2 .x11 (by decide)).trans hx11f1))
        ((hrf3 .x12 (by decide)).trans hx12f2)
      have hU_f3 : getU sf3 (dlay.uAddr128 r) 2 = (u r).natAbs % (u (r - 1)).natAbs := by
        rw [getU_congr fun _ _ => rdW_of_mem_eq (hmf3_22.trans hm22_20) _, hrem20_u]
      refine ⟨s23, (((((((((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).thenDo (GuardedRunsLe.of_exact rc)).thenDo
          (GuardedRunsLe.of_exact rd)).thenDo (GuardedRunsLe.of_exact re)).thenDo (GuardedRunsLe.of_exact rf1)).thenDo
          (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo r23).mono (by omega) (by omega),
        hpc23, FPRegs.of_leaf hreg23 hregsf3,
        (MemExcept.of_mem_eq hmf3_22 _).trans (MemExcept.of_memOnlyIn_range hmem23), ?_⟩
      rw [getS2_neg_of_getU2_lt (by simpa using hneg23) (by rw [hU_f3]; exact hrem_lt127), hU_f3, htcases.2.2.1 hur_lt]
    · have hur_nn : 0 ≤ u r := by
        by_contra hc; exact hneg_r (hhi_r.mpr (lt_of_not_ge hc))
      obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2621) (target := lbl_ep128_rem_pos) (by decide) hpc22 dec_2621
        (Or.inl ⟨by rw [hx12_22v, getReg_x0]; exact fun h => hneg_r h, pc_branch_fwd (idx := 2621) (off := 32) (target := 2629) (by decide) (by decide)⟩)
      have hU_a : getU sa (dlay.uAddr128 r) 2 = (u r).natAbs % (u (r - 1)).natAbs := by
        rw [getU_congr fun _ _ => rdW_of_mem_eq (hma.trans (hm22.trans hm21)) _, hrem20_u]
      refine ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca,
        FPRegs.of_sregs (fun reg _ => hra reg) hregs22, MemExcept.of_mem_eq hma _, ?_⟩
      rw [getS2_of_getU2_lt (by rw [hU_a]; exact hrem_lt127), hU_a, htcases.2.2.2 hur_nn]
  obtain ⟨s23, r23, hpc23, hregs23, hmem23, hrem23⟩ := hstep_rem
  have hmem23_11 : MemExcept s11 s23 (fun addr => InRange addr (dlay.uAddr128 r) (dlay.uAddr128 r + 16)) :=
    (hmem20_11.trans (MemExcept.of_mem_eq (hm22.trans hm21) _)).trans hmem23
  -- 2629..2638: call db_row_addmul_128(a+r-1, a+r, slot 13), J ep128_w_lp
  obtain ⟨s24, r24, hpc24, hm24, hregs24, hx5_24, _⟩ := call_load_db dlay (idx := 2629) (by decide) hpc23 dec_2629
    (pc_jal_bwd (idx := 2629) (off := 2094264) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs23
  obtain ⟨s25, r25, hpc25, hm25, hx6_25, hr25⟩ := step_ld_ex (idx := 2630) (addr := dlay.db + 24) (by decide) hpc24 dec_2630
    (by rw [hx5_24, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := step_ld_ex (idx := 2631) (addr := dlay.db + 40) (by decide) hpc25 dec_2631
    (by rw [(hr25 .x5 (by decide)).trans hx5_24, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx11_27, hr27⟩ := step_add_nat_ex (idx := 2632) (by decide) hpc26 dec_2632
    (by rw [hr26 .x6 (by decide), hx6_25, rdW_of_mem_eq hm24,
            hmem23_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uAddr128]; omega),
            hmem11_mod _ (by omega) (by unfold InRange; omega), ha_w])
    (by rw [hx28_26, rdW_of_mem_eq (hm25.trans hm24),
            hmem23_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uAddr128]; omega),
            hmem11_mod _ (by omega) (by unfold InRange; omega), hr_w]) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_addi_neg1_ex (idx := 2633) (by decide) hpc27 dec_2633
    hx11_27 (by omega) (by have : FP_N < 2 ^ 20 := by decide
                           omega) (by decide)
  have hregs28 : FPRegs dlay.toFPLayout s28 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr28 reg hne_r.2.1).trans ((hr27 reg hne_r.2.2.1).trans ((hr26 reg hne_r.2.2.2).trans (hr25 reg hne_r.1)))) hregs24
  obtain ⟨s29, r29, hpc29, hm29, hx12_29, hr29⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2634) (slot := 13) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc28 hregs28.hx18 hregs28.hx22 dec_2634 dec_2635 dec_2636
  obtain ⟨s30, r30, hpc30, hm30, hx1_30, hr30⟩ := step_jal_ex (idx := 2637) (target := lbl_db_row_addmul_128) (rd := .x1) (by decide) hpc29 dec_2637
    (pc_jal_bwd (idx := 2637) (off := 2094836) (target := 2058) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm30_23 : s30.mem = s23.mem := hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))))
  have hregs30 : FPRegs dlay.toFPLayout s30 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x1 ∧ reg ≠ .x12 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr30 reg hne_r.1).trans (hr29 reg hne_r.2)) hregs28
  have hphi_next : primalPhi k a q u1 B1 ≤ Phi0 := (primal_addmul_phi_le hr1 hrq hum_nz hle_abs).trans hphi
  have hfit_addmul : ∀ c < k, |B (a + r - 1) c| + |qv| * |B (a + r) c| < 2 ^ (64 * FP_L_B - 1) := fun c hc => by
    have hsum_le : rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r) ≤ Phi0 := by
      have hpair_le : (u (r - 1)).natAbs * rowMax k B (a + r - 1) + (u r).natAbs * rowMax k B (a + r) ≤ Phi0 := by
        have h1 : (u (r - 1)).natAbs * rowMax k B (a + (r - 1)) + (u r).natAbs * rowMax k B (a + r) ≤ primalPhi k a q u B := by
          unfold primalPhi
          have hm1 : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
          have hm2 : r ∈ Finset.range q := Finset.mem_range.mpr hrq
          rw [← Finset.add_sum_erase _ _ hm2, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1⟩)]
          omega
        rw [show a + (r - 1) = a + r - 1 by omega] at h1; omega
      have hum_pos : 1 ≤ (u (r - 1)).natAbs := Int.natAbs_pos.mpr hum_nz
      have h1 : rowMax k B (a + r - 1) ≤ (u (r - 1)).natAbs * rowMax k B (a + r - 1) := by
        simpa using Nat.mul_le_mul_right (rowMax k B (a + r - 1)) hum_pos
      have h2 : qv.natAbs ≤ (u r).natAbs := by rw [htspec.1]; exact Nat.div_le_self _ _
      have h3 : qv.natAbs * rowMax k B (a + r) ≤ (u r).natAbs * rowMax k B (a + r) := Nat.mul_le_mul_right _ h2
      omega
    have h1 : (B (a + r - 1) c).natAbs ≤ rowMax k B (a + r - 1) := natAbs_le_rowMax hc
    have h2 : (B (a + r) c).natAbs ≤ rowMax k B (a + r) := natAbs_le_rowMax hc
    have h3 : qv.natAbs * (B (a + r) c).natAbs ≤ qv.natAbs * rowMax k B (a + r) := Nat.mul_le_mul_left _ h2
    have hNat : (B (a + r - 1) c).natAbs + qv.natAbs * (B (a + r) c).natAbs ≤ Phi0 := by omega
    have hInt : ((B (a + r - 1) c).natAbs : Int) + (qv.natAbs : Int) * ((B (a + r) c).natAbs : Int) ≤ (Phi0 : Int) := by
      exact_mod_cast hNat
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs] at hInt
    exact lt_of_le_of_lt hInt hPhi_fit
  have hqv_gt : -(2 ^ 127 : Int) < qv := by
    have : qv.natAbs < 2 ^ 127 := by rw [htspec.1]; exact hq_lt127
    omega
  have hdisj_q : ∀ addr, InRange addr (dlay.slot 13) (dlay.slot 13 + 16) → ¬ RowAddmul128Mod dlay.toFPLayout (a + r - 1) addr := by
    intro addr h hm
    have hord_12 : dlay.sb + 256 ≤ dlay.slot 12 ∧ dlay.slot 12 + 64 ≤ dlay.slot 13 ∧ dlay.slot 13 + 16 ≤ dlay.slot 14 ∧ dlay.slot 14 ≤ dlay.bBase := by
      simp only [FPLayout.slot, FPLayout.bBase, FPLayout.tb, FP_L_W]; omega
    unfold RowAddmul128Mod at hm; unfold InRange at h hm; rcases hm with hm|hm|hm|hm|hm <;> omega
  have hq30 : getS s30 (dlay.slot 13) 2 = qv := by
    rw [getS_of_mem_eq hm30_23, hmem23_11.getS_eq hs13.lt_pow64 (fun j hj h => by unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h; omega), hqv11]
  have hB30 : ∀ row < k, ∀ c < k, getS s30 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
    have hok := dlay.bAddr_ok hrow hc
    have hcol : c * (8 * FP_L_B) + 8 * FP_L_B ≤ dlay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
      have h2 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      rw [h2]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hrow_end : (row + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ hrow
    rw [Nat.add_mul, Nat.one_mul] at hrow_end
    rw [getS_of_mem_eq hm30_23]
    refine (hmem23_11.getS_eq hok.lt_pow64 fun j hj h => by
      unfold InRange at h; simp only [FPLayout.bAddr, FPSlideDualLayout.uAddr128] at h; omega).trans ?_
    exact (hmem11_mod.getS_eq hok.lt_pow64 fun j hj h => by
      unfold InRange at h; simp only [FPLayout.bAddr] at h; rcases h with h | h <;> omega).trans (hB row hrow c hc)
  obtain ⟨s31, r31, hpc31, hregs31, hmem31, hB31⟩ := run_db_row_addmul_128 dlay.toFPLayout B
    (dstRow := a + r - 1) (srcRow := a + r) (qPtr := dlay.slot 13) (ret := 2638) (qv := qv)
    (by omega) (by omega) (by omega) hs13.toRead hdisj_q hqv_gt hfit_addmul (by omega) hpc30 hregs30 hx1_30
    ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans hx10_28))
    ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans hx11_27)))
    ((hr30 .x12 (by decide)).trans hx12_29) hq30 hB30
  obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 2638) (target := lbl_ep128_w_lp) (by decide) hpc31 dec_2638
    (pc_jal_bwd (idx := 2638) (off := 2096796) (target := 2549) (by decide) (by decide) (by decide) (by decide))
  have hmem_all : MemExcept s s32 (PrimalWMod128 dlay a q) := by
    have hm11_w : MemExcept s s11 (PrimalWMod128 dlay a q) :=
      hmem11_mod.mono fun addr h => h.elim Or.inl (fun h => Or.inr (Or.inl h))
    have hm23_w : MemExcept s11 s23 (PrimalWMod128 dlay a q) :=
      hmem23_11.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPSlideDualLayout.uAddr128] at h; omega))))
    have hm31_w : MemExcept s30 s31 (PrimalWMod128 dlay a q) :=
      hmem31.mono fun addr h => by
        unfold RowAddmul128Mod InRange at h
        have hlo1 : a * dlay.bStride ≤ (a + r - 1) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hlo2 : a * dlay.bStride ≤ (a + r) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hhi1 : (a + r - 1 + 1) * dlay.bStride ≤ (a + q) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have h12 : dlay.sb + 128 ≤ dlay.slot 12 ∧ dlay.slot 12 + 64 ≤ dlay.slot 16 ∧ dlay.slot 14 + 8 * FP_L_B ≤ dlay.slot 16 := by
          simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_B]; omega
        rcases h with rfl | h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    exact (((hm11_w.trans hm23_w).trans (MemExcept.of_mem_eq hm30_23 _)).trans hm31_w).trans (MemExcept.of_mem_eq hm32 _)
  have hu32 : ∀ t < q, getS s32 (dlay.uAddr128 t) 2 = u1 t := fun t ht => by
    have hok := dlay.uAddr128_ok (show t < FP_MAX_Q by omega)
    have hnot_ra : ∀ j < 2, ¬ RowAddmul128Mod dlay.toFPLayout (a + r - 1) (dlay.uAddr128 t + 8 * j) := fun j hj hm => by
      have hhi1 : (a + r - 1 + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
      have h12 : dlay.slot 12 + 64 ≤ dlay.slot 16 ∧ dlay.slot 14 + 8 * FP_L_B ≤ dlay.slot 16 := by
        simp only [FPLayout.slot, FP_L_W, FP_L_B]; omega
      unfold RowAddmul128Mod InRange at hm; simp only [FPSlideDualLayout.uAddr128] at hm
      rcases hm with hm|hm|hm|hm|hm <;> omega
    rw [getS_of_mem_eq hm32, hmem31.getS_eq hok.lt_pow64 hnot_ra, getS_of_mem_eq hm30_23]
    by_cases htr : t = r
    · subst t; rw [hrem23]; simp [u1]
    · rw [hmem23_11.getS_eq hok.lt_pow64 (fun j hj h => by unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h; omega),
          hmem11_mod.getS_eq hok.lt_pow64 (fun j hj h => by unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h; rcases h with h | h <;> omega),
          hu_w t ht]; simp [u1, htr]
  have hr_pre := ((((((r1.thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8
  have hr_q := ((r9.thenDo (GuardedRunsLe.of_exact r10)).thenDo r11)
  have hr_cp := (((((((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
    (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo
    ((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19))).thenDo r20)
  have hr_rm := ((r21.thenDo (GuardedRunsLe.of_exact r22)).thenDo r23)
  have hr_am := (((((((r24.thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
    (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo r29).thenDo
    (GuardedRunsLe.of_exact r30)).thenDo r31).thenDo (GuardedRunsLe.of_exact r32)
  refine ⟨s32, ((((hr_pre.thenDo hr_q).thenDo hr_cp).thenDo hr_rm).thenDo hr_am).mono (by omega) (by omega),
    hpc32, FPRegs.of_sregs (fun reg _ => hr32 reg) hregs31, hmem_all,
    sameRowBlockSpan_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun c _ => primal_addmul_sum_eq hr1 hrq,
    fun t ht => by
      dsimp only [u1]; split_ifs with htr
      · rw [htspec.2.1]; have := Nat.mod_lt (u r).natAbs (Int.natAbs_pos.mpr hum_nz); omega
      · exact hu_b t ht,
    hphi_next,
    fun t ht => by
      by_cases htm : t = r - 1
      · subst htm
        have h1 : (u (r - 1)).natAbs * rowMax k B1 (a + (r - 1)) ≤ primalPhi k a q u1 B1 := by
          unfold primalPhi
          have hmem : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
          have hterm := Finset.single_le_sum (f := fun j => (u1 j).natAbs * rowMax k B1 (a + j)) (fun _ _ => Nat.zero_le _) hmem
          simpa [u1, if_neg (by omega : r - 1 ≠ r)] using hterm
        have hpos : 1 ≤ (u (r - 1)).natAbs := Int.natAbs_pos.mpr hum_nz
        have h2 : rowMax k B1 (a + (r - 1)) ≤ (u (r - 1)).natAbs * rowMax k B1 (a + (r - 1)) := by
          simpa using Nat.mul_le_mul_right (rowMax k B1 (a + (r - 1))) hpos
        omega
      · dsimp only [B1]; rw [rowMax_addmul_ne (by omega : a + t ≠ a + r - 1)]; exact hrmax t ht,
    hu32, fun row hrow c hc => (getS_of_mem_eq hm32 _ _).trans (hB31 row hrow c hc)⟩

/-- Verified inner Euclidean while-loop `ep128_w_lp` (`PC 2549..2656 → 2657`). -/
private theorem ep128_w_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q r Phi0 Bu : Nat}
    (haq : a + q ≤ k) (hq : q ≤ FP_MAX_Q) (hr1 : 1 ≤ r) (hrq : r < q)
    (hBu_lt : Bu ≤ 125)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (fuel : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      euclidMeasure (u (r - 1)) (u r) ≤ fuel →
      (∀ t < q, (u t).natAbs < 2 ^ Bu) →
      primalPhi k a q u B ≤ Phi0 →
      (∀ t < q, rowMax k B (a + t) ≤ Phi0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_w_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < q, getS s (dlay.uAddr128 t) 2 = u t) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf (26 + fuel * cyEuclidPrimal128Step k) (26 + fuel * cyEuclidPrimal128Step k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_r_next) ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalWMod128 dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        (∀ c < k, ∑ t ∈ Finset.range q, u' t * B' (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
        u' r = 0 ∧
        (∀ t < q, t ≠ r - 1 → t ≠ r → u' t = u t) ∧
        (u' (r - 1) = 0 → u (r - 1) = 0 ∧ u r = 0) ∧
        (∀ t < q, (u' t).natAbs < 2 ^ Bu) ∧
        primalPhi k a q u' B' ≤ Phi0 ∧
        (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
        (∀ t < q, getS sf (dlay.uAddr128 t) 2 = u' t) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb5 := dlay.dbHdr_ok.toRead.word (show 5 < 62 by decide)
  have hdb6w := dlay.dbHdr_ok.word (show 6 < 62 by decide)
  have hdb7w := dlay.dbHdr_ok.word (show 7 < 62 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 62 by decide)
  have hur_ok := dlay.uAddr128_ok (show r < FP_MAX_Q by omega)
  have hum_ok := dlay.uAddr128_ok (show r - 1 < FP_MAX_Q by omega)
  have hr0 := hur_ok.toRead.word (show 0 < 2 by decide)
  have hr1w := hur_ok.toRead.word (show 1 < 2 by decide)
  have hm0 := hum_ok.toRead.word (show 0 < 2 by decide)
  have hm1w := hum_ok.toRead.word (show 1 < 2 by decide)
  have hs0 : BufOk regions (dlay.slot 0) 2 true :=
    (by simpa using dlay.slot_ok (idx := 0) (w := 1) (by decide) : BufOk regions (dlay.slot 0) FP_L_W true).sub (off := 0) (n := 2) (by decide)
  have hs15 : BufOk regions (dlay.slot 15) 2 true :=
    (by simpa using dlay.slot_ok (idx := 15) (w := 1) (by decide) : BufOk regions (dlay.slot 15) FP_L_W true).sub (off := 0) (n := 2) (by decide)
  have hs0_w0 := hs0.word (show 0 < 2 by decide); have hs0_w1 := hs0.word (show 1 < 2 by decide)
  have hs15_w0 := hs15.word (show 0 < 2 by decide); have hs15_w1 := hs15.word (show 1 < 2 by decide)
  have hprev16 : dlay.uAddr128 r - 16 = dlay.uAddr128 (r - 1) := by simp only [FPSlideDualLayout.uAddr128]; omega
  have hprev8 : dlay.uAddr128 r - 8 = dlay.uAddr128 (r - 1) + 8 := by simp only [FPSlideDualLayout.uAddr128]; omega
  have hu_lt64 : dlay.uBase + 16 * FP_MAX_Q < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  have hpow_bu : 2 ^ Bu ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hBu_lt
  have hord_base : dlay.sb + 256 = dlay.slot 0 ∧ dlay.slot 0 + 16 ≤ dlay.slot 15 ∧
      dlay.slot 15 + 16 ≤ dlay.slot 16 ∧ dlay.slot 16 ≤ dlay.bBase ∧
      dlay.bBase + k * dlay.bStride ≤ dlay.db ∧ dlay.db + 656 = dlay.uBase := by
    have he := dlay.enumEnd_eq
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPLayout.slot, FPLayout.bBase, FP_L_W]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                 FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega, rfl⟩
  intro fuel
  induction fuel with
  | zero =>
    intro u B s hmeas hu_b hphi hrmax hpc hregs hptrs ha_w hr_w hu_w hB
    have hur0 : u r = 0 := by
      by_contra hne; unfold euclidMeasure at hmeas; rw [if_neg hne] at hmeas; split_ifs at hmeas <;> omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 2549) (by decide) hpc dec_2549
      (pc_jal_bwd (idx := 2549) (off := 2094584) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2550) (addr := dlay.db + 40) (by decide) hpc1 dec_2550
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2551) (addr := dlay.db + 64) (by decide) hpc2 dec_2551
      (by rw [(hr2 .x5 (by decide)).trans hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli4_nat_ex (idx := 2552) (by decide) hpc3 dec_2552
      (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by have : FP_MAX_Q < 2 ^ 60 := by decide
                                                                          omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 2553) (by decide) hpc4 dec_2553
      (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx14_6, hr6⟩ := step_ld_ex (idx := 2554) (addr := dlay.uAddr128 r) (by decide) hpc5 dec_2554
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hr0.1 hr0.2.1 hr0.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ := step_ld_ex (idx := 2555) (addr := dlay.uAddr128 r + 8) (by decide) hpc6 dec_2555
      (by rw [(hr6 .x30 (by decide)).trans hx30_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hr1w.1 hr1w.2.1 hr1w.2.2 (by decide)
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    obtain ⟨s8, r8, hpc8, hm8, hx16_8, hr8⟩ := step_or_bv_ex (idx := 2556) (by decide) hpc7 dec_2556
      (by rw [hr7 .x14 (by decide), hx14_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))])
      (by rw [hx15_7, rdW_of_mem_eq hm6s]) (by decide)
    have hor0 : (rdW s (dlay.uAddr128 r) ||| rdW s (dlay.uAddr128 r + 8)) = 0#64 :=
      (getS2_eq_zero_iff s (dlay.uAddr128 r)).mp ((hu_w r hrq).trans hur0)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 2557) (target := lbl_ep128_r_next) (by decide) hpc8 dec_2557
      (Or.inl ⟨by rw [hx16_8, getReg_x0]; exact hor0, pc_branch_fwd (idx := 2557) (off := 400) (target := 2657) (by decide) (by decide)⟩)
    have hm9s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans hm6s))
    have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 dlay.db :=
      (hr9 .x5).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)))))))
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 reg).trans ((hr8 reg hne_r.2.2.2.1).trans ((hr7 reg hne_r.2.2.1).trans ((hr6 reg hne_r.2.1).trans
        ((hr5 reg hne_r.2.2.2.2.2.2).trans ((hr4 reg hne_r.2.2.2.2.2.1).trans ((hr3 reg hne_r.1).trans (hr2 reg hne_r.2.2.2.2.1)))))))) hregs1
    have r_all : GuardedRunsLe regions s s9 (26 + 0 * cyEuclidPrimal128Step k) (26 + 0 * cyEuclidPrimal128Step k) :=
      ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by omega) (by omega)
    exact ⟨s9, u, B, r_all, hpc9, hx5_9, hregs9, MemExcept.of_mem_eq hm9s _, sameRowBlockSpan_refl _,
      fun _ _ => rfl, hur0, fun _ _ _ _ => rfl, fun h => ⟨h, hur0⟩, hu_b, hphi, hrmax,
      fun t ht => (getS_of_mem_eq hm9s _ _).trans (hu_w t ht),
      fun row hrow c hc => (getS_of_mem_eq hm9s _ _).trans (hB row hrow c hc)⟩
  | succ fuel' ih =>
    intro u B s hmeas hu_b hphi hrmax hpc hregs hptrs ha_w hr_w hu_w hB
    -- 2549..2556: load_db, load u[r]
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 2549) (by decide) hpc dec_2549
      (pc_jal_bwd (idx := 2549) (off := 2094584) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2550) (addr := dlay.db + 40) (by decide) hpc1 dec_2550
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2551) (addr := dlay.db + 64) (by decide) hpc2 dec_2551
      (by rw [(hr2 .x5 (by decide)).trans hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli4_nat_ex (idx := 2552) (by decide) hpc3 dec_2552
      (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by have : FP_MAX_Q < 2 ^ 60 := by decide
                                                                          omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 2553) (by decide) hpc4 dec_2553
      (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx14_6, hr6⟩ := step_ld_ex (idx := 2554) (addr := dlay.uAddr128 r) (by decide) hpc5 dec_2554
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hr0.1 hr0.2.1 hr0.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ := step_ld_ex (idx := 2555) (addr := dlay.uAddr128 r + 8) (by decide) hpc6 dec_2555
      (by rw [(hr6 .x30 (by decide)).trans hx30_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hr1w.1 hr1w.2.1 hr1w.2.2 (by decide)
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    obtain ⟨s8, r8, hpc8, hm8, hx16_8, hr8⟩ := step_or_bv_ex (idx := 2556) (by decide) hpc7 dec_2556
      (by rw [hr7 .x14 (by decide), hx14_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))])
      (by rw [hx15_7, rdW_of_mem_eq hm6s]) (by decide)
    have hm8s : s8.mem = s.mem := hm8.trans (hm7.trans hm6s)
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 dlay.db :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))))
    have hx30_8 : s8.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr128 r) :=
      (hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans hx30_5))
    have hx14_8 : s8.getReg .x14 = rdW s (dlay.uAddr128 r) := by
      rw [hr8 .x14 (by decide), hr7 .x14 (by decide), hx14_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))]
    have hx15_8 : s8.getReg .x15 = rdW s (dlay.uAddr128 r + 8) := by
      rw [hr8 .x15 (by decide), hx15_7, rdW_of_mem_eq hm6s]
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x7 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg hne_r.2.2.2.1).trans ((hr7 reg hne_r.2.2.1).trans ((hr6 reg hne_r.2.1).trans
        ((hr5 reg hne_r.2.2.2.2.2.2).trans ((hr4 reg hne_r.2.2.2.2.2.1).trans ((hr3 reg hne_r.1).trans (hr2 reg hne_r.2.2.2.2.1))))))) hregs1
    have r_pre8 : GuardedRunsLe regions s s8 24 24 :=
      (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    by_cases hur0 : u r = 0
    · have hor0 : (rdW s (dlay.uAddr128 r) ||| rdW s (dlay.uAddr128 r + 8)) = 0#64 :=
        (getS2_eq_zero_iff s (dlay.uAddr128 r)).mp ((hu_w r hrq).trans hur0)
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 2557) (target := lbl_ep128_r_next) (by decide) hpc8 dec_2557
        (Or.inl ⟨by rw [hx16_8, getReg_x0]; exact hor0, pc_branch_fwd (idx := 2557) (off := 400) (target := 2657) (by decide) (by decide)⟩)
      exact ⟨s9, u, B, (r_pre8.thenDo (GuardedRunsLe.of_exact r9)).mono (by omega) (by omega), hpc9,
        (hr9 .x5).trans hx5_8, FPRegs.of_sregs (fun reg _ => hr9 reg) hregs8, MemExcept.of_mem_eq (hm9.trans hm8s) _,
        sameRowBlockSpan_refl _, fun _ _ => rfl, hur0, fun _ _ _ _ => rfl, fun h => ⟨h, hur0⟩, hu_b, hphi, hrmax,
        fun t ht => (getS_of_mem_eq (hm9.trans hm8s) _ _).trans (hu_w t ht),
        fun row hrow c hc => (getS_of_mem_eq (hm9.trans hm8s) _ _).trans (hB row hrow c hc)⟩
    · have hor_nz : (rdW s (dlay.uAddr128 r) ||| rdW s (dlay.uAddr128 r + 8)) ≠ 0#64 :=
        fun h => hur0 ((hu_w r hrq).symm.trans ((getS2_eq_zero_iff s (dlay.uAddr128 r)).mpr h))
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 2557) (target := 2558) (by decide) hpc8 dec_2557
        (Or.inr ⟨by rw [hx16_8, getReg_x0]; exact hor_nz, rfl⟩)
      -- 2558..2560: load u[r-1], OR
      obtain ⟨s10, r10, hpc10, hm10, hx16_10, hr10⟩ := step_ld_ex (idx := 2558) (addr := dlay.uAddr128 (r - 1)) (by decide) hpc9 dec_2558
        (by rw [(hr9 .x30).trans hx30_8, show (4080 : BitVec 12) = BitVec.ofNat 12 (4096 - 16) from rfl,
                bv64_add_sext12_neg_nat (by decide) (by decide) (by simp only [FPSlideDualLayout.uAddr128]; omega)
                  (by simp only [FPSlideDualLayout.uAddr128]; omega), hprev16]) hm0.1 hm0.2.1 hm0.2.2 (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx17_11, hr11⟩ := step_ld_ex (idx := 2559) (addr := dlay.uAddr128 (r - 1) + 8) (by decide) hpc10 dec_2559
        (by rw [(hr10 .x30 (by decide)).trans ((hr9 .x30).trans hx30_8), show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
                bv64_add_sext12_neg_nat (by decide) (by decide) (by simp only [FPSlideDualLayout.uAddr128]; omega)
                  (by simp only [FPSlideDualLayout.uAddr128]; omega), hprev8]) hm1w.1 hm1w.2.1 hm1w.2.2 (by decide)
      have hm11s : s11.mem = s.mem := hm11.trans (hm10.trans (hm9.trans hm8s))
      obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_or_bv_ex (idx := 2560) (by decide) hpc11 dec_2560
        (by rw [hr11 .x16 (by decide), hx16_10, rdW_of_mem_eq (hm9.trans hm8s)])
        (by rw [hx17_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8s))]) (by decide)
      have hm12s : s12.mem = s.mem := hm12.trans hm11s
      have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x12 ∧ reg ≠ .x16 ∧ reg ≠ .x17 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 reg hne_r.1).trans ((hr11 reg hne_r.2.2).trans ((hr10 reg hne_r.2.1).trans (hr9 reg)))) hregs8
      have r_pre12 : GuardedRunsLe regions s s12 28 28 :=
        ((((r_pre8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
      -- Helper to continue from `lbl_ep128_swap` and invoke `ih`!
      have hfinish_swap : ∀ (ssw : State),
          (u (r - 1) = 0 ∨ (u r).natAbs < (u (r - 1)).natAbs) →
          ssw.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_swap) →
          FPRegs dlay.toFPLayout ssw →
          MemExcept s ssw (PrimalWMod128 dlay a q) →
          (∀ t < q, getS ssw (dlay.uAddr128 t) 2 = u t) →
          (∀ row < k, ∀ c < k, getS ssw (dlay.bAddr row c) FP_L_B = B row c) →
          ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
            GuardedRunsLe regions ssw sf (38 + cyDbRowSwap k + (26 + fuel' * cyEuclidPrimal128Step k))
              (38 + cyDbRowSwap k + (26 + fuel' * cyEuclidPrimal128Step k)) ∧
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_r_next) ∧
            sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
            FPRegs dlay.toFPLayout sf ∧
            MemExcept ssw sf (PrimalWMod128 dlay a q) ∧
            SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
            (∀ c < k, ∑ t ∈ Finset.range q, u' t * B' (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
            u' r = 0 ∧
            (∀ t < q, t ≠ r - 1 → t ≠ r → u' t = u t) ∧
            (u' (r - 1) = 0 → u (r - 1) = 0 ∧ u r = 0) ∧
            (∀ t < q, (u' t).natAbs < 2 ^ Bu) ∧
            primalPhi k a q u' B' ≤ Phi0 ∧
            (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
            (∀ t < q, getS sf (dlay.uAddr128 t) 2 = u' t) ∧
            (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
        intro ssw hsw hpc_sw hreg_sw hmem_sw hu_sw hB_sw
        have hptrs_sw : SDPtrs dlay ssw := {
          hpu := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpu,
          hpdsb := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdsb,
          hpdd := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdd,
          hpdmu := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdmu,
          hpdeb := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdeb,
          hpeb0 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpeb0,
          hs0 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs0,
          hs3 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs3,
          hs4 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs4,
          hs5 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs5,
          hs6 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs6,
          hs7 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs7,
          hs8 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs8,
          hs9 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs9,
          hs10 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs10,
          hs11 := (hmem_sw _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs11
        }
        obtain ⟨sn, rn, hpcn, hregsn, hmemn, hblkn, hsumn, hubn, hphin, hrmn, hun, hBn⟩ :=
          run_ep128_swap dlay haq hq hr1 hrq hu_b hphi hrmax hpc_sw hreg_sw hptrs_sw
            ((hmem_sw _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ha_w)
            ((hmem_sw _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans hr_w) hu_sw hB_sw
        set u1 := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
        set B1 := swapRow B (a + r - 1) (a + r)
        have hmeas1 : euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel' := by
          have hu1m : u1 (r - 1) = u r := by simp [u1]
          have hu1r : u1 r = u (r - 1) := by simp [u1, if_neg (by omega : r ≠ r - 1)]
          rw [hu1m, hu1r]
          rcases hsw with hm0 | hlt
          · unfold euclidMeasure at hmeas ⊢; rw [if_pos hm0]; omega
          · have hm_nz : u (r - 1) ≠ 0 := fun h0 => by rw [h0] at hlt; simp at hlt
            unfold euclidMeasure at hmeas ⊢
            rw [if_neg hur0, if_neg hm_nz, if_pos hlt] at hmeas
            rw [if_neg hm_nz, if_neg hur0, if_neg (by omega : ¬ (u (r - 1)).natAbs < (u r).natAbs)]
            omega
        have hptrs_n : SDPtrs dlay sn := {
          hpu := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hpu,
          hpdsb := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hpdsb,
          hpdd := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hpdd,
          hpdmu := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hpdmu,
          hpdeb := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hpdeb,
          hpeb0 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hpeb0,
          hs0 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs0,
          hs3 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs3,
          hs4 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs4,
          hs5 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs5,
          hs6 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs6,
          hs7 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs7,
          hs8 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs8,
          hs9 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs9,
          hs10 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs10,
          hs11 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs_sw.hs11
        }
        obtain ⟨sf, u', B', rf, hpcf, hx5f, hregsf, hmemf, hblkf, hsumf, hu'r0, hothf, hnzf, hubf, hphif, hrmf, huf, hBf⟩ :=
          ih u1 B1 sn hmeas1 hubn hphin hrmn hpcn hregsn hptrs_n
            ((hmemn _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ((hmem_sw _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ha_w))
            ((hmemn _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ((hmem_sw _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans hr_w))
            hun hBn
        refine ⟨sf, u', B', (rn.thenDo rf).mono (by omega) (by omega), hpcf, hx5f, hregsf, hmemn.trans hmemf,
          sameRowBlockSpan_trans hblkn hblkf, fun c hc => (hsumf c hc).trans (hsumn c hc), hu'r0,
          fun t ht h1 h2 => (hothf t ht h1 h2).trans (by simp [u1, h1, h2]),
          fun h0 => let ⟨hm1, hr1'⟩ := hnzf h0; ⟨by simpa [u1, if_neg (by omega : r ≠ r - 1)] using hr1', by simpa [u1] using hm1⟩,
          hubf, hphif, hrmf, huf, hBf⟩
      by_cases hum0 : u (r - 1) = 0
      · have hor_m0 : (rdW s (dlay.uAddr128 (r - 1)) ||| rdW s (dlay.uAddr128 (r - 1) + 8)) = 0#64 :=
          (getS2_eq_zero_iff s (dlay.uAddr128 (r - 1))).mp ((hu_w (r - 1) (by omega)).trans hum0)
        obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_beq_ex (idx := 2561) (target := lbl_ep128_swap) (by decide) hpc12 dec_2561
          (Or.inl ⟨by rw [hx12_12, getReg_x0]; exact hor_m0, pc_branch_fwd (idx := 2561) (off := 312) (target := 2639) (by decide) (by decide)⟩)
        have hm13s : s13.mem = s.mem := hm13.trans hm12s
        obtain ⟨sf, u', B', rf, hpcf, hx5f, hregsf, hmemf, hblkf, hsumf, hu'r0, hothf, hnzf, hubf, hphif, hrmf, huf, hBf⟩ :=
          hfinish_swap s13 (Or.inl hum0) hpc13 (FPRegs.of_sregs (fun reg _ => hr13 reg) hregs12) (MemExcept.of_mem_eq hm13s _)
            (fun t ht => (getS_of_mem_eq hm13s _ _).trans (hu_w t ht)) (fun row hrow c hc => (getS_of_mem_eq hm13s _ _).trans (hB row hrow c hc))
        have hcy_succ : (fuel' + 1) * cyEuclidPrimal128Step k = fuel' * cyEuclidPrimal128Step k + cyEuclidPrimal128Step k := by ring
        have hcy_step : 28 + 1 + (38 + cyDbRowSwap k) ≤ cyEuclidPrimal128Step k := by unfold cyEuclidPrimal128Step; omega
        exact ⟨sf, u', B', ((r_pre12.thenDo (GuardedRunsLe.of_exact r13)).thenDo rf).mono (by omega) (by omega),
          hpcf, hx5f, hregsf, (MemExcept.of_mem_eq hm13s _).trans hmemf, hblkf, hsumf, hu'r0, hothf, hnzf, hubf, hphif, hrmf, huf, hBf⟩
      · have hor_mnz : (rdW s (dlay.uAddr128 (r - 1)) ||| rdW s (dlay.uAddr128 (r - 1) + 8)) ≠ 0#64 :=
          fun h => hum0 ((hu_w (r - 1) (by omega)).symm.trans ((getS2_eq_zero_iff s (dlay.uAddr128 (r - 1))).mpr h))
        obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_beq_ex (idx := 2561) (target := 2562) (by decide) hpc12 dec_2561
          (Or.inr ⟨by rw [hx12_12, getReg_x0]; exact hor_mnz, rfl⟩)
        have hm13s : s13.mem = s.mem := hm13.trans hm12s
        have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 dlay.db :=
          (hr13 .x5).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5).trans hx5_8))))
        have hx14_13 : s13.getReg .x14 = rdW s (dlay.uAddr128 r) :=
          (hr13 .x14).trans ((hr12 .x14 (by decide)).trans ((hr11 .x14 (by decide)).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14).trans hx14_8))))
        have hx15_13 : s13.getReg .x15 = rdW s (dlay.uAddr128 r + 8) :=
          (hr13 .x15).trans ((hr12 .x15 (by decide)).trans ((hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans ((hr9 .x15).trans hx15_8))))
        have hx16_13 : s13.getReg .x16 = rdW s (dlay.uAddr128 (r - 1)) := by
          rw [hr13 .x16, hr12 .x16 (by decide), hr11 .x16 (by decide), hx16_10, rdW_of_mem_eq (hm9.trans hm8s)]
        have hx17_13 : s13.getReg .x17 = rdW s (dlay.uAddr128 (r - 1) + 8) := by
          rw [hr13 .x17, hr12 .x17 (by decide), hx17_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8s))]
        -- 2562..2564: SD hi_r -> db+48; XOR hi_r, hi_m -> db+56
        obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (idx := 2562) (addr := dlay.db + 48) (by decide) hpc13 dec_2562
          (by rw [hx5_13, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hdb6w.1 hdb6w.2.1 hdb6w.2.2
        obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_xor_ex (idx := 2563) (by decide) hpc14 dec_2563
          ((hr14 .x15).trans hx15_13) ((hr14 .x17).trans hx17_13) (by decide)
        obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (idx := 2564) (addr := dlay.db + 56) (by decide) hpc15 dec_2564
          (by rw [(hr15 .x5 (by decide)).trans ((hr14 .x5).trans hx5_13), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hdb7w.1 hdb7w.2.1 hdb7w.2.2
        have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun reg hreg =>
          (hr16 reg).trans ((hr15 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hr14 reg).trans (hr13 reg)))) hregs12
        have hmem16_s : MemExcept s s16 (fun addr => InRange addr (dlay.db + 48) (dlay.db + 64)) := fun addr ha hnot => by
          unfold InRange at hnot; rw [hfr16 addr ha (by omega), rdW_of_mem_eq hm15, hfr14 addr ha (by omega), rdW_of_mem_eq hm13s]
        have hur_b := hu_b r hrq; have hum_b := hu_b (r - 1) (by omega)
        -- 2565..2571: |u[r]| -> slot 0
        obtain ⟨s17, lo_r, hi_ru, r17, hpc17, hm17, hx14_17, hx15_17, hr17, habs_r⟩ := step_i128_abs_ex (idx := 2565)
          (by decide) (by decide) (by decide) (by decide) ((hu_w r hrq).symm.trans (getS2_eq_hi_lo s (dlay.uAddr128 r)))
          (by omega) hpc16 ((hr16 .x14).trans ((hr15 .x14 (by decide)).trans ((hr14 .x14).trans hx14_13)))
          ((hr16 .x15).trans ((hr15 .x15 (by decide)).trans ((hr14 .x15).trans hx15_13))) dec_2565 dec_2566 dec_2567 dec_2568 dec_2569
        have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x14 ∧ reg ≠ .x15 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact hr17 reg hne_r.1 hne_r.2) hregs16
        obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (idx := 2570) (addr := dlay.slot 0) (by decide) hpc17 dec_2570
          (by rw [hregs17.hx22, sext12_zero, BitVec.add_zero]; rfl) hs0_w0.1 hs0_w0.2.1 hs0_w0.2.2
        obtain ⟨s19, r19, hpc19, hwr19, hfr19, hr19⟩ := step_sd_ex (idx := 2571) (addr := dlay.slot 0 + 8) (by decide) hpc18 dec_2571
          (by rw [(hr18 .x22).trans hregs17.hx22, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hs0_w1.1 hs0_w1.2.1 hs0_w1.2.2
        -- 2572..2581: |u[r-1]| -> slot 15
        obtain ⟨s20, lo_m, hi_mu, r20, hpc20, hm20, hx16_20, hx17_20, hr20, habs_m⟩ := step_i128_abs_ex (idx := 2572)
          (by decide) (by decide) (by decide) (by decide) ((hu_w (r - 1) (by omega)).symm.trans (getS2_eq_hi_lo s (dlay.uAddr128 (r - 1))))
          (by omega) hpc19
          ((hr19 .x16).trans ((hr18 .x16).trans ((hr17 .x16 (by decide) (by decide)).trans ((hr16 .x16).trans ((hr15 .x16 (by decide)).trans ((hr14 .x16).trans hx16_13))))))
          ((hr19 .x17).trans ((hr18 .x17).trans ((hr17 .x17 (by decide) (by decide)).trans ((hr16 .x17).trans ((hr15 .x17 (by decide)).trans ((hr14 .x17).trans hx17_13))))))
          dec_2572 dec_2573 dec_2574 dec_2575 dec_2576
        have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x16 ∧ reg ≠ .x17 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr20 reg hne_r.1 hne_r.2).trans ((hr19 reg).trans (hr18 reg))) hregs17
        obtain ⟨s21, r21, hpc21, hm21, hx13_21, hr21⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2577) (slot := 15) (rd := .x13)
          (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20 hregs20.hx18 hregs20.hx22 dec_2577 dec_2578 dec_2579
        obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (idx := 2580) (addr := dlay.slot 15) (by decide) hpc21 dec_2580
          (by rw [hx13_21, sext12_zero, BitVec.add_zero]) hs15_w0.1 hs15_w0.2.1 hs15_w0.2.2
        obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (idx := 2581) (addr := dlay.slot 15 + 8) (by decide) hpc22 dec_2581
          (by rw [(hr22 .x13).trans hx13_21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hs15_w1.1 hs15_w1.2.1 hs15_w1.2.2
        have hregs23 : FPRegs dlay.toFPLayout s23 := FPRegs.of_sregs (fun reg hreg =>
          (hr23 reg).trans ((hr22 reg).trans (hr21 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs20
        -- 2582..2585: bi_cmp_u(slot 0, slot 15, 2)
        obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_mv_bv_ex (idx := 2582) (by decide) hpc23 dec_2582 hregs23.hx22 (by decide)
        obtain ⟨s25, r25, hpc25, hm25, hx11_25, hr25⟩ := step_mv_bv_ex (idx := 2583) (by decide) hpc24 dec_2583
          ((hr24 .x13 (by decide)).trans ((hr23 .x13).trans ((hr22 .x13).trans hx13_21))) (by decide)
        obtain ⟨s26, r26, hpc26, hm26, hx12_26, hr26⟩ := step_li_nat_ex (idx := 2584) (rd := .x12) (rd_nat := 2) (by decide) hpc25 dec_2584 (by decide) (by decide) (by decide)
        obtain ⟨s27, r27, hpc27, hm27, hx1_27, hr27⟩ := step_jal_ex (idx := 2585) (target := lbl_bi_cmp_u) (rd := .x1) (by decide) hpc26 dec_2585
          (pc_jal_bwd (idx := 2585) (off := 2087640) (target := 207) (by decide) (by decide) (by decide) (by decide)) (by decide)
        have hm27_23 : s27.mem = s23.mem := hm27.trans (hm26.trans (hm25.trans hm24))
        have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr27 reg hne_r.1).trans ((hr26 reg hne_r.2.2.2).trans ((hr25 reg hne_r.2.2.1).trans (hr24 reg hne_r.2.1)))) hregs23
        obtain ⟨s28, r28, hpc28, hm28, hreg28, hx10_28⟩ := run_bi_cmp_u (ret := 2586) hs0.toRead hs15.toRead (by decide) (by omega) hpc27 hx1_27
          ((hr27 .x10 (by decide)).trans ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_24))))
          ((hr27 .x11 (by decide)).trans ((hr26 .x11 (by decide)).trans hx11_25))
          ((hr27 .x12 (by decide)).trans hx12_26)
        have hregs28 : FPRegs dlay.toFPLayout s28 := FPRegs.of_sregs (fun reg hreg =>
          hreg28 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs27
        have hmem28_16 : MemExcept s16 s28 (fun addr => InRange addr (dlay.slot 0) (dlay.slot 0 + 16) ∨ InRange addr (dlay.slot 15) (dlay.slot 15 + 16)) := fun addr ha hnot => by
          unfold InRange at hnot
          rw [rdW_of_mem_eq (hm28.trans hm27_23), hfr23 addr ha (by omega), hfr22 addr ha (by omega),
              rdW_of_mem_eq (hm21.trans hm20), hfr19 addr ha (by omega), hfr18 addr ha (by omega), rdW_of_mem_eq hm17]
        have hmem28_w : MemExcept s s28 (PrimalWMod128 dlay a q) :=
          (hmem16_s.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inl h)))).trans
            (hmem28_16.mono fun addr h => Or.inr (Or.inl (by unfold InRange at h ⊢; rcases h with h | h <;> omega)))
        have hsl0_28 : getU s28 (dlay.slot 0) 2 = (u r).natAbs := by
          have hlt0 : dlay.slot 0 + 8 < 2 ^ 64 := by have := hs0.lt_pow64; omega
          have h0 : rdW s28 (dlay.slot 0) = lo_r := by
            rw [rdW_of_mem_eq (hm28.trans hm27_23), hfr23 _ (by omega) (by omega), hfr22 _ (by omega) (by omega),
                rdW_of_mem_eq (hm21.trans hm20), hfr19 _ (by omega) (by omega), hwr18, hx14_17]
          have h1 : rdW s28 (dlay.slot 0 + 8) = hi_ru := by
            rw [rdW_of_mem_eq (hm28.trans hm27_23), hfr23 _ hlt0 (by omega), hfr22 _ hlt0 (by omega),
                rdW_of_mem_eq (hm21.trans hm20), hwr19, hr18 .x15, hx15_17]
          rw [getU2_eq_hi_lo, h0, h1, habs_r]
        have hsl15_28 : getU s28 (dlay.slot 15) 2 = (u (r - 1)).natAbs := by
          have hlt15 : dlay.slot 15 + 8 < 2 ^ 64 := by have := hs15.lt_pow64; omega
          have h0 : rdW s28 (dlay.slot 15) = lo_m := by
            rw [rdW_of_mem_eq (hm28.trans hm27_23), hfr23 _ (by omega) (by omega), hwr22,
                hr21 .x16 (by decide), hx16_20]
          have h1 : rdW s28 (dlay.slot 15 + 8) = hi_mu := by
            rw [rdW_of_mem_eq (hm28.trans hm27_23), hwr23, hr22 .x17, hr21 .x17 (by decide), hx17_20]
          rw [getU2_eq_hi_lo, h0, h1, habs_m]
        have hsl0_27 : getU s27 (dlay.slot 0) 2 = (u r).natAbs := by
          rw [getU_congr fun _ _ => (rdW_of_mem_eq hm28 _).symm, hsl0_28]
        have hsl15_27 : getU s27 (dlay.slot 15) 2 = (u (r - 1)).natAbs := by
          rw [getU_congr fun _ _ => (rdW_of_mem_eq hm28 _).symm, hsl15_28]
        have h28_u : ∀ t < q, getS s28 (dlay.uAddr128 t) 2 = u t := fun t ht => by
          have hok := dlay.uAddr128_ok (show t < FP_MAX_Q by omega)
          refine (hmem28_16.getS_eq hok.lt_pow64 fun j hj h => by unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h; rcases h with h|h <;> omega).trans ?_
          exact (hmem16_s.getS_eq hok.lt_pow64 fun j hj h => by unfold InRange at h; simp only [FPSlideDualLayout.uAddr128] at h; omega).trans (hu_w t ht)
        have h28_B : ∀ row < k, ∀ c < k, getS s28 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
          have hok := dlay.bAddr_ok hrow hc
          have hcol : c * (8 * FP_L_B) + 8 * FP_L_B ≤ dlay.bStride := by
            have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have h2 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            rw [h2]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hrow_end : (row + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ hrow
          rw [Nat.add_mul, Nat.one_mul] at hrow_end
          refine (hmem28_16.getS_eq hok.lt_pow64 fun j hj h => by unfold InRange at h; simp only [FPLayout.bAddr] at h; rcases h with h|h <;> omega).trans ?_
          exact (hmem16_s.getS_eq hok.lt_pow64 fun j hj h => by unfold InRange at h; simp only [FPLayout.bAddr] at h; omega).trans (hB row hrow c hc)
        have r_pre28 : GuardedRunsLe regions s s28 84 84 := by
          have r_a := (((((r_pre12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
            (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17)
          have r_b := ((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo r20).thenDo r21).thenDo
            ((GuardedRunsLe.of_exact r22).thenDo (GuardedRunsLe.of_exact r23))
          have r_c := ((((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
            (GuardedRunsLe.of_exact r27)).thenDo r28
          exact ((r_a.thenDo r_b).thenDo r_c).mono (by omega) (by omega)
        -- 2586: BLT x10, x0, lbl_ep128_swap
        by_cases hlt_abs : (u r).natAbs < (u (r - 1)).natAbs
        · have hx10_neg : BitVec.slt (s28.getReg .x10) (s28.getReg .x0) = true := by
            rw [hx10_28, hsl0_27, hsl15_27, if_pos hlt_abs, getReg_x0]; decide
          obtain ⟨s29, r29, hpc29, hm29, hr29⟩ := step_blt_ex (idx := 2586) (target := lbl_ep128_swap) (by decide) hpc28 dec_2586
            (Or.inl ⟨hx10_neg, pc_branch_fwd (idx := 2586) (off := 212) (target := 2639) (by decide) (by decide)⟩)
          obtain ⟨sf, u', B', rf, hpcf, hx5f, hregsf, hmemf, hblkf, hsumf, hu'r0, hothf, hnzf, hubf, hphif, hrmf, huf, hBf⟩ :=
            hfinish_swap s29 (Or.inr hlt_abs) hpc29 (FPRegs.of_sregs (fun reg _ => hr29 reg) hregs28)
              (hmem28_w.trans (MemExcept.of_mem_eq hm29 _))
              (fun t ht => (getS_of_mem_eq hm29 _ _).trans (h28_u t ht))
              (fun row hrow c hc => (getS_of_mem_eq hm29 _ _).trans (h28_B row hrow c hc))
          have hcy_succ : (fuel' + 1) * cyEuclidPrimal128Step k = fuel' * cyEuclidPrimal128Step k + cyEuclidPrimal128Step k := by ring
          have hcy_step : 84 + 1 + (38 + cyDbRowSwap k) ≤ cyEuclidPrimal128Step k := by unfold cyEuclidPrimal128Step; omega
          exact ⟨sf, u', B', ((r_pre28.thenDo (GuardedRunsLe.of_exact r29)).thenDo rf).mono (by omega) (by omega),
            hpcf, hx5f, hregsf, (hmem28_w.trans (MemExcept.of_mem_eq hm29 _)).trans hmemf,
            hblkf, hsumf, hu'r0, hothf, hnzf, hubf, hphif, hrmf, huf, hBf⟩
        · have hle_abs : (u (r - 1)).natAbs ≤ (u r).natAbs := by omega
          have hx10_nn : ¬ BitVec.slt (s28.getReg .x10) (s28.getReg .x0) := by
            rw [hx10_28, hsl0_27, hsl15_27, if_neg hlt_abs, getReg_x0]; split_ifs <;> decide
          obtain ⟨s29, r29, hpc29, hm29, hr29⟩ := step_blt_ex (idx := 2586) (target := 2587) (by decide) hpc28 dec_2586
            (Or.inr ⟨hx10_nn, rfl⟩)
          have hmem29_w : MemExcept s s29 (PrimalWMod128 dlay a q) := hmem28_w.trans (MemExcept.of_mem_eq hm29 _)
          have hptrs29 : SDPtrs dlay s29 := {
            hpu := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpu,
            hpdsb := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdsb,
            hpdd := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdd,
            hpdmu := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdmu,
            hpdeb := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpdeb,
            hpeb0 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hpeb0,
            hs0 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs0,
            hs3 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs3,
            hs4 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs4,
            hs5 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs5,
            hs6 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs6,
            hs7 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs7,
            hs8 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs8,
            hs9 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs9,
            hs10 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs10,
            hs11 := (hmem29_w _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs.hs11
          }
          have hhi_r_iff : BitVec.slt (rdW s (dlay.uAddr128 r + 8)) 0#64 = true ↔ u r < 0 := by
            have heq := (hu_w r hrq).symm.trans (getS2_eq_hi_lo s (dlay.uAddr128 r))
            have hlo_lt := (rdW s (dlay.uAddr128 r)).isLt
            rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero]; omega
          have hhi_m_iff : BitVec.slt (rdW s (dlay.uAddr128 (r - 1) + 8)) 0#64 = true ↔ u (r - 1) < 0 := by
            have heq := (hu_w (r - 1) (by omega)).symm.trans (getS2_eq_hi_lo s (dlay.uAddr128 (r - 1)))
            have hlo_lt := (rdW s (dlay.uAddr128 (r - 1))).isLt
            rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero]; omega
          have h48_29 : rdW s29 (dlay.db + 48) = rdW s (dlay.uAddr128 r + 8) := by
            rw [rdW_of_mem_eq hm29, hmem28_16 _ (by omega) (by unfold InRange; omega),
                hfr16 _ (by omega) (by omega), rdW_of_mem_eq hm15, hwr14, hx15_13]
          have h56_29 : rdW s29 (dlay.db + 56) = rdW s (dlay.uAddr128 r + 8) ^^^ rdW s (dlay.uAddr128 (r - 1) + 8) := by
            rw [rdW_of_mem_eq hm29, hmem28_16 _ (by omega) (by unfold InRange; omega), hwr16, hx12_15]
          obtain ⟨sn, rn, hpcn, hregsn, hmemn, hblkn, hsumn, hubn, hphin, hrmn, hun, hBn⟩ :=
            run_ep128_div_step dlay haq hq hr1 hrq hBu_lt hPhi_fit hu_b hphi hrmax hum0 hle_abs hhi_r_iff hhi_m_iff
              hpc29 (FPRegs.of_sregs (fun reg _ => hr29 reg) hregs28) hptrs29
              ((hmem29_w _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ha_w)
              ((hmem29_w _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans hr_w)
              h48_29 h56_29
              (by rw [getU_congr fun _ _ => rdW_of_mem_eq hm29 _, hsl0_28])
              (by rw [getU_congr fun _ _ => rdW_of_mem_eq hm29 _, hsl15_28])
              (fun t ht => (getS_of_mem_eq hm29 _ _).trans (h28_u t ht))
              (fun row hrow c hc => (getS_of_mem_eq hm29 _ _).trans (h28_B row hrow c hc))
          set qv := truncQ (u r) (u (r - 1))
          set u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
          set B1 := addmulRow B (a + r - 1) (a + r) qv
          have hmeas1 : euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel' := by
            have hu1m : u1 (r - 1) = u (r - 1) := by simp [u1, if_neg (by omega : r - 1 ≠ r)]
            have hu1r : u1 r = u r - qv * u (r - 1) := by simp [u1]
            rw [hu1m, hu1r]
            dsimp only [qv]
            exact Nat.le_of_lt_succ (lt_of_lt_of_le (euclidMeasure_div_lt hum0 hur0 hle_abs) hmeas)
          have hptrs_n : SDPtrs dlay sn := {
            hpu := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hpu,
            hpdsb := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hpdsb,
            hpdd := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hpdd,
            hpdmu := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hpdmu,
            hpdeb := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hpdeb,
            hpeb0 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hpeb0,
            hs0 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs0,
            hs3 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs3,
            hs4 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs4,
            hs5 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs5,
            hs6 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs6,
            hs7 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs7,
            hs8 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs8,
            hs9 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs9,
            hs10 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs10,
            hs11 := (hmemn _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs29.hs11
          }
          obtain ⟨sf, u', B', rf, hpcf, hx5f, hregsf, hmemf, hblkf, hsumf, hu'r0, hothf, hnzf, hubf, hphif, hrmf, huf, hBf⟩ :=
            ih u1 B1 sn hmeas1 hubn hphin hrmn hpcn hregsn hptrs_n
              ((hmemn _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ((hmem29_w _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ha_w))
              ((hmemn _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ((hmem29_w _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans hr_w))
              hun hBn
          have hcy_succ : (fuel' + 1) * cyEuclidPrimal128Step k = fuel' * cyEuclidPrimal128Step k + cyEuclidPrimal128Step k := by ring
          have hcy_step : 84 + 1 + (20350 + cyDbRowAddmul128 k) ≤ cyEuclidPrimal128Step k := by unfold cyEuclidPrimal128Step; omega
          refine ⟨sf, u', B', (((r_pre28.thenDo (GuardedRunsLe.of_exact r29)).thenDo rn).thenDo rf).mono (by omega) (by omega),
            hpcf, hx5f, hregsf, (hmem29_w.trans hmemn).trans hmemf, sameRowBlockSpan_trans hblkn hblkf,
            fun c hc => (hsumf c hc).trans (hsumn c hc), hu'r0,
            fun t ht h1 h2 => (hothf t ht h1 h2).trans (by simp [u1, h2]),
            fun h0 => let ⟨hm1, _⟩ := hnzf h0; absurd (by simpa [u1, if_neg (by omega : r - 1 ≠ r)] using hm1) hum0,
            hubf, hphif, hrmf, huf, hBf⟩

/-- Outer index sweep `ep128_r_lp` (`2546..2662`). -/
private theorem ep128_r_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q Phi0 Bu ret : Nat}
    (haq : a + q ≤ k) (hq : q ≤ FP_MAX_Q) (hBu_lt : Bu ≤ 125)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (r : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      r < q →
      (∀ t, r < t → t < q → u t = 0) →
      (∃ t ≤ r, u t ≠ 0) →
      (∀ t < q, (u t).natAbs < 2 ^ Bu) →
      primalPhi k a q u B ≤ Phi0 →
      (∀ t < q, rowMax k B (a + t) ≤ Phi0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep128_r_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < q, getS s (dlay.uAddr128 t) 2 = u t) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (22 + r * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k))
          (22 + r * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
        (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.toRead.word (show 0 < 62 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 62 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 62 by decide)
  intro r
  induction r with
  | zero =>
    intro u B s h0 hzero hnz _ _ hrmax hpc hregs _ hra_w _ hr_w _ hB
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 2546) (by decide) hpc dec_2546
      (pc_jal_bwd (idx := 2546) (off := 2094596) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2547) (addr := dlay.db + 40) (by decide) hpc1 dec_2547
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hge0 : ¬ BitVec.slt (s2.getReg .x0) (s2.getReg .x28) := by
      rw [getReg_x0, hx28_2, rdW_of_mem_eq hm1, hr_w]; decide
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (idx := 2548) (target := lbl_ep128_done) (by decide) hpc2 dec_2548
      (Or.inl ⟨hge0, pc_branch_fwd (idx := 2548) (off := 452) (target := 2661) (by decide) (by decide)⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_ld_ex (idx := 2661) (addr := dlay.db + 0) (by decide) hpc3 dec_2661
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1), sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2 (by decide)
    have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_jalr_reg_ex (idx := 2662) (target := ret) (rs1 := .x1) (by decide) hpc4 dec_2662
      (by rw [hx1_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hra_w]) hret
    have hu0_nz : u 0 ≠ 0 := by obtain ⟨t, ht, htnz⟩ := hnz; have : t = 0 := by omega
                                subst this; exact htnz
    have hsum0 : ∀ c < k, u 0 * B a c = ∑ t ∈ Finset.range q, u t * B (a + t) c := fun c _ => by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t ht hne; rw [hzero t (by omega) (Finset.mem_range.mp ht), zero_mul]
      · intro hc; exact absurd (Finset.mem_range.mpr h0) hc
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 reg).trans ((hr4 reg hne_r.1).trans ((hr3 reg).trans (hr2 reg hne_r.2)))) hregs1
    exact ⟨s5, u 0, B,
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5))).mono (by omega) (by omega),
      hpc5, hregs5, MemExcept.of_mem_eq (hm5.trans hm4s) _, sameRowBlockSpan_refl _, hu0_nz, hsum0, hrmax,
      fun row hrow c hc => (getS_of_mem_eq (hm5.trans hm4s) _ _).trans (hB row hrow c hc)⟩
  | succ r' ih =>
    intro u B s hrq hzero hnz hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 2546) (by decide) hpc dec_2546
      (pc_jal_bwd (idx := 2546) (off := 2094596) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2547) (addr := dlay.db + 40) (by decide) hpc1 dec_2547
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hlt0 : BitVec.slt (s2.getReg .x0) (s2.getReg .x28) = true := by
      rw [getReg_x0, hx28_2, rdW_of_mem_eq hm1, hr_w, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          bv64_slt_of_nat_lt63 (by decide) (by have : FP_MAX_Q < 2 ^ 63 := by decide
                                               omega)]
      omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (idx := 2548) (target := lbl_ep128_w_lp) (by decide) hpc2 dec_2548
      (Or.inr ⟨hlt0, rfl⟩)
    have hm3s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun reg hreg =>
      (hr3 reg).trans (hr2 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs1
    have hptrs3 : SDPtrs dlay s3 := {
      hpu := (rdW_of_mem_eq hm3s _).trans hptrs.hpu, hpdsb := (rdW_of_mem_eq hm3s _).trans hptrs.hpdsb,
      hpdd := (rdW_of_mem_eq hm3s _).trans hptrs.hpdd, hpdmu := (rdW_of_mem_eq hm3s _).trans hptrs.hpdmu,
      hpdeb := (rdW_of_mem_eq hm3s _).trans hptrs.hpdeb, hpeb0 := (rdW_of_mem_eq hm3s _).trans hptrs.hpeb0,
      hs0 := (rdW_of_mem_eq hm3s _).trans hptrs.hs0, hs3 := (rdW_of_mem_eq hm3s _).trans hptrs.hs3,
      hs4 := (rdW_of_mem_eq hm3s _).trans hptrs.hs4, hs5 := (rdW_of_mem_eq hm3s _).trans hptrs.hs5,
      hs6 := (rdW_of_mem_eq hm3s _).trans hptrs.hs6, hs7 := (rdW_of_mem_eq hm3s _).trans hptrs.hs7,
      hs8 := (rdW_of_mem_eq hm3s _).trans hptrs.hs8, hs9 := (rdW_of_mem_eq hm3s _).trans hptrs.hs9,
      hs10 := (rdW_of_mem_eq hm3s _).trans hptrs.hs10, hs11 := (rdW_of_mem_eq hm3s _).trans hptrs.hs11
    }
    obtain ⟨s4, u1, B1, r4, hpc4, hx5_4, hregs4, hmem4, hblk4, hsum4, hu1_r0, hoth4, hnz4, hub4, hphi4, hrm4, hu1w, hB4⟩ :=
      ep128_w_loop dlay (r := r' + 1) (Phi0 := Phi0) (Bu := Bu) haq hq (by omega) hrq hBu_lt hPhi_fit
        (4 * Bu + 5) u B s3 (euclidMeasure_le (hu_b r' (by omega)) (hu_b (r' + 1) hrq))
        hu_b hphi hrmax hpc3 hregs3 hptrs3
        ((rdW_of_mem_eq hm3s _).trans ha_w) ((rdW_of_mem_eq hm3s _).trans hr_w)
        (fun t ht => (getS_of_mem_eq hm3s _ _).trans (hu_w t ht))
        (fun row hrow c hc => (getS_of_mem_eq hm3s _ _).trans (hB row hrow c hc))
    -- 2657..2660: r := r - 1; J ep128_r_lp
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_ld_ex (idx := 2657) (addr := dlay.db + 40) (by decide) hpc4 dec_2657
      (by rw [hx5_4, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_addi_neg1_ex (idx := 2658) (by decide) hpc5 dec_2658
      (by rw [hx28_5, hmem4 _ (by omega) (not_primalWMod_db_lo dlay haq (by decide)), rdW_of_mem_eq hm3s, hr_w])
      (by omega) (by have : FP_MAX_Q < 2 ^ 64 := by decide
                     omega) (by decide)
    obtain ⟨s7, r7, hpc7, hsd7_eq, hsd7_ne, hr7⟩ := step_sd_ex (idx := 2659) (addr := dlay.db + 40) (by decide) hpc6 dec_2659
      (by rw [(hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4),
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (idx := 2660) (target := lbl_ep128_r_lp) (by decide) hpc7 dec_2660
      (pc_jal_bwd (idx := 2660) (off := 2096696) (target := 2546) (by decide) (by decide) (by decide) (by decide))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg).trans ((hr7 reg).trans ((hr6 reg hne_r).trans (hr5 reg hne_r)))) hregs4
    have hmem_4_8 : MemExcept s4 s8 (fun addr => addr = dlay.db + 40) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm8, hsd7_ne addr ha hne, rdW_of_mem_eq (hm6.trans hm5)]
    have hmem_s_8 : MemExcept s s8 (PrimalEuclidMod dlay a q) :=
      ((MemExcept.of_mem_eq hm3s _).trans hmem4 |>.mono fun _ h => Or.inl h).trans
        (hmem_4_8.mono fun addr ha => by subst ha; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hptrs8 : SDPtrs dlay s8 := {
      hpu := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hpu),
      hpdsb := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hpdsb),
      hpdd := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hpdd),
      hpdmu := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hpdmu),
      hpdeb := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hpdeb),
      hpeb0 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hpeb0),
      hs0 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs0),
      hs3 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs3),
      hs4 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs4),
      hs5 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs5),
      hs6 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs6),
      hs7 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs7),
      hs8 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs8),
      hs9 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs9),
      hs10 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs10),
      hs11 := (hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_hi dlay haq (by decide) (by decide))).trans hptrs3.hs11)
    }
    have hnz_next : ∃ t ≤ r', u1 t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < r'
      · exact ⟨t, by omega, by rw [hoth4 t (by omega) (by omega) (by omega)]; exact htnz⟩
      · refine ⟨r', le_rfl, fun h0 => ?_⟩
        have ⟨hm0, hr0⟩ := hnz4 (by simpa using h0)
        by_cases htr' : t = r'
        · subst htr'; exact htnz (by simpa using hm0)
        · have : t = r' + 1 := by omega
          subst this; exact htnz hr0
    have hzero_next : ∀ t, r' < t → t < q → u1 t = 0 := fun t h1 h2 => by
      by_cases htr : t = r' + 1
      · subst htr; exact hu1_r0
      · rw [hoth4 t h2 (by omega) htr]; exact hzero t (by omega) h2
    have hhu8 : ∀ t < q, getS s8 (dlay.uAddr128 t) 2 = u1 t := fun t ht => by
      have hok := dlay.uAddr128_ok (show t < FP_MAX_Q by omega)
      exact (hmem_4_8.getS_eq hok.lt_pow64 fun j hj => by simp only [FPSlideDualLayout.uAddr128, FPSlideDualLayout.uBase]; omega).trans (hu1w t ht)
    have hB8 : ∀ row < k, ∀ c < k, getS s8 (dlay.bAddr row c) FP_L_B = B1 row c := fun row hrow c hc => by
      have hok := dlay.bAddr_ok hrow hc
      have he := dlay.enumEnd_eq
      have hcol : c * (8 * FP_L_B) + 8 * FP_L_B ≤ dlay.bStride := by
        have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
        have h2 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
        rw [h2]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hrow_end : (row + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ hrow
      rw [Nat.add_mul, Nat.one_mul] at hrow_end
      exact (hmem_4_8.getS_eq hok.lt_pow64 fun j hj => by
        simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
          FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, FPSlideDualLayout.db] at he ⊢; omega).trans (hB4 row hrow c hc)
    obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hsumf, hrmf, hBf⟩ :=
      ih u1 B1 s8 (by omega) hzero_next hnz_next hub4 hphi4 hrm4 hpc8 hregs8 hptrs8
        ((hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ((rdW_of_mem_eq hm3s _).trans hra_w)))
        ((hmem_4_8 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (not_primalWMod_db_lo dlay haq (by decide))).trans ((rdW_of_mem_eq hm3s _).trans ha_w)))
        (by rw [rdW_of_mem_eq hm8, hsd7_eq, hx28_6]; simp) hhu8 hB8
    have r_pre : GuardedRunsLe regions s s3 19 19 :=
      ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s4 s8 4 4 :=
      ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have hcy_r : (r' + 1) * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k) =
        r' * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k) + (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k) := by ring
    exact ⟨sf, g, B', (((r_pre.thenDo r4).thenDo r_post).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hmem_s_8.trans hmemf, sameRowBlockSpan_trans hblk4 hblkf, hgnz,
      fun c hc => (hsumf c hc).trans (hsum4 c hc), hrmf, hBf⟩

/-- **Complete Verified `lbl_fp_euclid_primal_128` (`PC 2532..2662`):**
Performs unimodular block insertion on `[a, a + q)` using 128-bit `bestX[0..q-1]`, placing a nonzero
integer divisor `g * B'[a] = ∑ bestX[t] * B[a+t]` at row `a` while preserving `SameRowBlockSpan a q`
and bounding all block entries by `Phi0`. -/
theorem run_fp_euclid_primal_128 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (B : Nat → Nat → Int) (bestX : Nat → Int)
    {a q Phi0 Bu ret : Nat} {s : State}
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hqK : q ≤ FP_MAX_Q)
    (hBu_lt : Bu ≤ 125)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hnz : ∃ t < q, bestX t ≠ 0)
    (hbx_b : ∀ t < q, (bestX t).natAbs < 2 ^ Bu)
    (hphi : primalPhi k a q bestX B ≤ Phi0)
    (hrmax : ∀ t < q, rowMax k B (a + t) ≤ Phi0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_euclid_primal_128))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : SDPtrs dlay s)
    (hbx_ptr : rdW s (dlay.eb + 72) = BitVec.ofNat 64 dlay.bestXBase)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 q)
    (hbx_w : ∀ t < q, getS s (dlay.bestXAddr t) 2 = bestX t)
    (hB : ∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions s sf (cyEuclidPrimal128 k q Bu) (cyEuclidPrimal128 k q Bu) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (PrimalEuclidMod dlay a q) ∧
      SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
      g ≠ 0 ∧
      (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, bestX t * B (a + t) c) ∧
      (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.word (show 0 < 62 by decide)
  have hdb3 := dlay.dbHdr_ok.word (show 3 < 62 by decide)
  have hdb4 := dlay.dbHdr_ok.word (show 4 < 62 by decide)
  have hdb4_rd := dlay.dbHdr_ok.toRead.word (show 4 < 62 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 62 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 62 by decide)
  have hdb13 := dlay.dbHdr_ok.toRead.word (show 13 < 62 by decide)
  have heb9 := dlay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  -- 2532..2541: load_db, save ra/a/q, bi_copy(uBase, bestXBase, 2*q)
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2532) (by decide) hpc dec_2532
    (pc_jal_bwd (idx := 2532) (off := 2094652) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 2533) (addr := dlay.db + 0) (by decide) hpc1 dec_2533
    (by rw [hx5_1, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 2534) (addr := dlay.db + 24) (by decide) hpc2 dec_2534
    (by rw [(hr2 .x5).trans hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hdb3.1 hdb3.2.1 hdb3.2.2
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 2535) (addr := dlay.db + 32) (by decide) hpc3 dec_2535
    (by rw [(hr3 .x5).trans ((hr2 .x5).trans hx5_1), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hdb4.1 hdb4.2.1 hdb4.2.2
  have hmem_s_4 : MemExcept s s4 (fun addr => addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 40)) := fun addr ha hdisj => by
    have h1 : addr ≠ dlay.db := fun h => hdisj (Or.inl h)
    have h2 : ¬ InRange addr (dlay.db + 24) (dlay.db + 40) := fun h => hdisj (Or.inr h)
    unfold InRange at h2
    rw [hsd4_ne addr ha (by omega), hsd3_ne addr ha (by omega), hsd2_ne addr ha (by omega), rdW_of_mem_eq hm1]
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (idx := 2536) (addr := dlay.db + 64) (by decide) hpc4 dec_2536
    (by rw [hx5_4, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 2537) (addr := dlay.db + 104) (by decide) hpc5 dec_2537
    (by rw [(hr5 .x5 (by decide)).trans hx5_4, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) hdb13.1 hdb13.2.1 hdb13.2.2 (by decide)
  have hx6_6v : s6.getReg .x6 = BitVec.ofNat 64 dlay.eb := by
    rw [hx6_6, rdW_of_mem_eq hm5, hmem_s_4 _ (by omega) (by unfold InRange; omega), hptrs.hpeb0]
  have heb_lt64 : dlay.eb + 72 < 2 ^ 64 := by
    have := dlay.henum_lt; simp only [EnumLayout.eb, fpEnumWords, fpEnumWordsBase, FP_MAX_Q, FP_L_W] at this ⊢; omega
  have hdisj_eb : ¬ (dlay.eb + 72 = dlay.db ∨ InRange (dlay.eb + 72) (dlay.db + 24) (dlay.db + 40)) := by
    have h1 := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.db, h1, fpEnumWords, fpEnumWordsBase, FP_MAX_Q, FP_L_W]; omega
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_ld_ex (idx := 2538) (addr := dlay.eb + 72) (by decide) hpc6 dec_2538
    (by rw [hx6_6v, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) heb9.1 heb9.2.1 heb9.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_ld_ex (idx := 2539) (addr := dlay.db + 32) (by decide) hpc7 dec_2539
    (by rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4)),
            show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hdb4_rd.1 hdb4_rd.2.1 hdb4_rd.2.2 (by decide)
  have hx12_8v : s8.getReg .x12 = BitVec.ofNat 64 q := by
    rw [hx12_8, rdW_of_mem_eq (hm7.trans (hm6.trans hm5)), hsd4_eq, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11]
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_slli1_nat_ex (idx := 2540) (by decide) hpc8 dec_2540 hx12_8v
    (by have : FP_MAX_Q < 2 ^ 60 := by decide
        omega) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (idx := 2541) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc9 dec_2541
    (pc_jal_bwd (idx := 2541) (off := 2087384) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm10_4 : s10.mem = s4.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5))))
  have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x1 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr10 reg hne_r.1).trans ((hr9 reg hne_r.2.2.2.2).trans ((hr8 reg hne_r.2.2.2.2).trans
      ((hr7 reg hne_r.2.2.2.1).trans ((hr6 reg hne_r.2.1).trans ((hr5 reg hne_r.2.2.1).trans
        ((hr4 reg).trans ((hr3 reg).trans (hr2 reg))))))))) hregs1
  have hu2q_ok : BufOk regions dlay.uBase (2 * q) true := dlay.uArr_ok.sub (off := 0) (n := 2 * q) (by omega)
  have hbx2q_ok : BufOk regions dlay.bestXBase (2 * q) false := (dlay.bestXArr_ok.sub (off := 0) (n := 2 * q) (by omega)).toRead
  have hbx_lt_u : dlay.bestXBase + 8 * (2 * q) ≤ dlay.uBase := by
    have he := dlay.enumEnd_eq
    simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.enumEnd, EnumLayout.sjBase,
      EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
      EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, fpEnumWords, fpEnumWordsBase, FP_MAX_Q, FP_L_W] at he hqK ⊢; omega
  obtain ⟨s11, r11, hpc11, hreg11, hmem11, hcp11, _⟩ := run_bi_copy (ret := 2542) hu2q_ok hbx2q_ok
    (Or.inr (Or.inr hbx_lt_u)) (by have : FP_MAX_Q < 2 ^ 58 := by decide
                                   omega) (by omega) hpc10 hx1_10
    (by rw [hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide),
            hx10_5, hmem_s_4 _ (by omega) (by unfold InRange; omega), hptrs.hpu])
    (by rw [hr10 .x11 (by decide), hr9 .x11 (by decide), hr8 .x11 (by decide), hx11_7, rdW_of_mem_eq (hm6.trans hm5),
            hmem_s_4 _ heb_lt64 hdisj_eb, hbx_ptr])
    ((hr10 .x12 (by decide)).trans hx12_9)
  have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_leaf hreg11 hregs10
  have hu11 : ∀ t < q, getS s11 (dlay.uAddr128 t) 2 = bestX t := fun t ht => by
    have hwd := rdW_eq_of_getU_eq hcp11
    have h0 : rdW s11 (dlay.uAddr128 t) = rdW s (dlay.bestXAddr t) := by
      have h := hwd (2 * t) (by omega)
      have heq1 : dlay.uBase + 8 * (2 * t) = dlay.uAddr128 t := by simp only [FPSlideDualLayout.uAddr128]; ring
      have heq2 : dlay.bestXBase + 8 * (2 * t) = dlay.bestXAddr t := by simp only [EnumLayout.bestXAddr]; ring
      rw [heq1, heq2, rdW_of_mem_eq hm10_4] at h
      have hlt64 : dlay.bestXAddr t < 2 ^ 64 := by have := (dlay.bestXAddr_ok (show t < FP_MAX_Q by omega)).lt_pow64; omega
      have hdisj_bx : ¬ (dlay.bestXAddr t = dlay.db ∨ InRange (dlay.bestXAddr t) (dlay.db + 24) (dlay.db + 40)) := by
        have he := dlay.enumEnd_eq
        unfold InRange; simp only [FPSlideDualLayout.db, EnumLayout.bestXAddr, EnumLayout.enumEnd, EnumLayout.sjBase,
          EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
          EnumLayout.bestXBase, EnumLayout.xBase, fpEnumWords, fpEnumWordsBase, FP_MAX_Q, FP_L_W] at he hqK ⊢; omega
      exact h.trans (hmem_s_4 _ hlt64 hdisj_bx)
    have h1 : rdW s11 (dlay.uAddr128 t + 8) = rdW s (dlay.bestXAddr t + 8) := by
      have h := hwd (2 * t + 1) (by omega)
      have heq1 : dlay.uBase + 8 * (2 * t + 1) = dlay.uAddr128 t + 8 := by simp only [FPSlideDualLayout.uAddr128]; ring
      have heq2 : dlay.bestXBase + 8 * (2 * t + 1) = dlay.bestXAddr t + 8 := by simp only [EnumLayout.bestXAddr]; ring
      rw [heq1, heq2, rdW_of_mem_eq hm10_4] at h
      have hlt64 : dlay.bestXAddr t + 8 < 2 ^ 64 := by have := (dlay.bestXAddr_ok (show t < FP_MAX_Q by omega)).lt_pow64; omega
      have hdisj_bx : ¬ (dlay.bestXAddr t + 8 = dlay.db ∨ InRange (dlay.bestXAddr t + 8) (dlay.db + 24) (dlay.db + 40)) := by
        have he := dlay.enumEnd_eq
        unfold InRange; simp only [FPSlideDualLayout.db, EnumLayout.bestXAddr, EnumLayout.enumEnd, EnumLayout.sjBase,
          EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
          EnumLayout.bestXBase, EnumLayout.xBase, fpEnumWords, fpEnumWordsBase, FP_MAX_Q, FP_L_W] at he hqK ⊢; omega
      exact h.trans (hmem_s_4 _ hlt64 hdisj_bx)
    rw [getS2_eq_hi_lo, h0, h1, ← getS2_eq_hi_lo, hbx_w t ht]
  -- 2542..2545: load_db, r := q - 1, SD r -> db+40
  obtain ⟨s12, r12, hpc12, hm12, hregs12, hx5_12, _⟩ := call_load_db dlay (idx := 2542) (by decide) hpc11 dec_2542
    (pc_jal_bwd (idx := 2542) (off := 2094612) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs11
  obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_ld_ex (idx := 2543) (addr := dlay.db + 32) (by decide) hpc12 dec_2543
    (by rw [hx5_12, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hdb4_rd.1 hdb4_rd.2.1 hdb4_rd.2.2 (by decide)
  have hmem11_ex : MemExcept s10 s11 (fun addr => InRange addr dlay.uBase (dlay.uBase + 16 * FP_MAX_Q)) :=
    (MemExcept.of_memOnlyIn_range hmem11).mono fun addr h => by unfold InRange at h ⊢; omega
  obtain ⟨s14, r14, hpc14, hm14, hx28_14, hr14⟩ := step_addi_neg1_ex (idx := 2544) (by decide) hpc13 dec_2544
    (by rw [hx28_13, rdW_of_mem_eq hm12, hmem11_ex _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega),
            rdW_of_mem_eq hm10_4, hsd4_eq, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11])
    hq1 (by have : FP_MAX_Q < 2 ^ 64 := by decide
            omega) (by decide)
  obtain ⟨s15, r15, hpc15, hsd15_eq, hsd15_ne, hr15⟩ := step_sd_ex (idx := 2545) (addr := dlay.db + 40) (by decide) hpc14 dec_2545
    (by rw [(hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12),
            show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2
  have hregs15 : FPRegs dlay.toFPLayout s15 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr15 reg).trans ((hr14 reg hne_r).trans (hr13 reg hne_r))) hregs12
  have hmem_s_15 : MemExcept s s15 (fun addr => (addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 48)) ∨
      InRange addr dlay.uBase (dlay.uBase + 16 * FP_MAX_Q)) :=
    ((hmem_s_4.trans (MemExcept.of_mem_eq hm10_4 _)).mono fun addr h => Or.inl (h.elim Or.inl (fun h => Or.inr ⟨h.1, by have := h.2; omega⟩))).trans
      ((hmem11_ex.mono fun _ h => Or.inr h).trans
        (((MemExcept.of_mem_eq (hm14.trans (hm13.trans hm12)) _).trans (fun addr ha hne => hsd15_ne addr ha hne)).mono fun addr ha => by
          subst ha; exact Or.inl (Or.inr ⟨by omega, by omega⟩)))
  have hptrs15 : SDPtrs dlay s15 := {
    hpu := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpu,
    hpdsb := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdsb,
    hpdd := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdd,
    hpdmu := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdmu,
    hpdeb := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdeb,
    hpeb0 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpeb0,
    hs0 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs0,
    hs3 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs3,
    hs4 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs4,
    hs5 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs5,
    hs6 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs6,
    hs7 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs7,
    hs8 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs8,
    hs9 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs9,
    hs10 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs10,
    hs11 := (hmem_s_15 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs11
  }
  have hra15 : rdW s15 (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hsd15_ne _ (by omega) (by omega), rdW_of_mem_eq (hm14.trans (hm13.trans hm12)),
        hmem11_ex _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega),
        rdW_of_mem_eq hm10_4, hsd4_ne _ (by omega) (by omega), hsd3_ne _ (by omega) (by omega), hsd2_eq,
        hr1 .x1 (by decide) (by decide) (by decide), hra]
  have ha15 : rdW s15 (dlay.db + 24) = BitVec.ofNat 64 a := by
    rw [hsd15_ne _ (by omega) (by omega), rdW_of_mem_eq (hm14.trans (hm13.trans hm12)),
        hmem11_ex _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega),
        rdW_of_mem_eq hm10_4, hsd4_ne _ (by omega) (by omega), hsd3_eq, hr2 .x10,
        hr1 .x10 (by decide) (by decide) (by decide), hx10]
  have hu15 : ∀ t < q, getS s15 (dlay.uAddr128 t) 2 = bestX t := fun t ht => by
    have hok := dlay.uAddr128_ok (show t < FP_MAX_Q by omega)
    exact ((MemExcept.of_mem_eq (hm14.trans (hm13.trans hm12)) _).trans (fun addr ha hne => hsd15_ne addr ha hne)).getS_eq
      hok.lt_pow64 (fun j hj => by simp only [FPSlideDualLayout.uAddr128, FPSlideDualLayout.uBase]; omega) |>.trans (hu11 t ht)
  have hB15 : ∀ row < k, ∀ c < k, getS s15 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
    have hok := dlay.bAddr_ok hrow hc
    have he := dlay.enumEnd_eq
    have hcol : c * (8 * FP_L_B) + 8 * FP_L_B ≤ dlay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
      have h2 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      rw [h2]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hrow_end : (row + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ hrow
    rw [Nat.add_mul, Nat.one_mul] at hrow_end
    exact (hmem_s_15.getS_eq hok.lt_pow64 fun j hj h => by
      unfold InRange at h; simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
        FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, FPSlideDualLayout.db,
        FPSlideDualLayout.uBase] at he h; rcases h with (h | h) | h <;> omega).trans (hB row hrow c hc)
  obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hsumf, hrmf, hBf⟩ :=
    ep128_r_loop dlay haq hqK hBu_lt hPhi_fit hret (q - 1) bestX B s15 (by omega)
      (fun t h1 h2 => by omega) (by obtain ⟨t, ht, htnz⟩ := hnz; exact ⟨t, by omega, htnz⟩)
      hbx_b hphi hrmax hpc15 hregs15 hptrs15 hra15 ha15 (by rw [hsd15_eq, hx28_14]) hu15 hB15
  have r_pre : GuardedRunsLe regions s s15 (52 + 16 * q) (52 + 16 * q) := by
    have r_a := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6))
    have r_b := (((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo r11)
    have r_c := (((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15))
    exact ((r_a.thenDo r_b).thenDo r_c).mono (by omega) (by omega)
  have hmem_all : MemExcept s sf (PrimalEuclidMod dlay a q) :=
    (hmem_s_15.mono fun addr h => by
      rcases h with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, by have := h.2; omega⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))).trans hmemf
  have hcy_le : (52 + 16 * q) + (22 + (q - 1) * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k)) ≤
      cyEuclidPrimal128 k q Bu := by
    unfold cyEuclidPrimal128
    have : (q - 1) * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k) ≤
        q * (64 + (4 * Bu + 5) * cyEuclidPrimal128Step k) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨sf, g, B', (r_pre.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hmem_all, hblkf, hgnz, hsumf, hrmf, hBf⟩

end HermiteSVP.Gen
