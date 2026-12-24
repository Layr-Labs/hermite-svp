import Submission.EnumCommon1
import Submission.EnumCommon2

/-!
# Shared `exact_rhs` Subroutine (`2790..2872`, `83` instrs)

Thin glue composing parallel `EnumCommon1` (`erhs_setup` + `erhs_part1`) and
`EnumCommon2` (`erhs_part2`) into `run_exact_rhs_gen`.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Verified `exact_rhs` subroutine (`2790..2872`, `83` instrs):
given `T_PROD(33..34, 2L) = N ≥ 0`, `*drefPtr = dref > 0`, `*pPtr = P`, `*dmulPtr = dmul > 0`
(selected by `x10 = 0` for primal `P = P[j+1], dmul = tb[44]`, or `x10 = 1` for dual
`P = D[j], dmul = M[j][j]`), writes exact `cdiv((N - P * dref) * dmul, dref)` to
`tb[20..21]` (`2L` limbs), preserving `eBase`, `mBase`, `bBase`, `T_ZERO`, `T_ONE`, and all
control header slots. -/
theorem run_exact_rhs_gen {regions : MemoryRegions}
    {mBase eBase k L sb tb j ret isDual : Nat}
    {N dref P dmul : Int}
    (hL30 : L = 30) (hk33 : k ≤ 33) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdual_b : isDual = 0 ∨ isDual = 1)
    (hj_k : j < k) (hprimal_lt : isDual = 0 → j + 1 ≤ k)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) false)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (htb : BufOk regions tb (47 * L) true)
    (hhdr : AepsHdrOk regions sb)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 47 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 512 ≤ eBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 47 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase)
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hdref_pos : 0 < dref) (hdref_lt : dref < 2 ^ (64 * L - 1))
    (hN_nn : 0 ≤ N) (hN_lt : N < 2 ^ (64 * (2 * L) - 1))
    (_hP_nn : 0 ≤ P) (_hP_lt : P < 2 ^ (64 * L - 1))
    (hdmul_pos : 0 < dmul) (_hdmul_lt : dmul < 2 ^ (64 * L - 1))
    (hfit_q : |N / dref - P| < 2 ^ (64 * L - 1))
    (_hfit_qp : |(N / dref - P) * dmul| < 2 ^ (64 * (2 * L) - 1))
    (hfit_rm : N % dref * dmul < 2 ^ (64 * (2 * L) - 1) - 1)
    (_hfit_rm_cdiv : (N % dref * dmul + dref - 1) / dref < 2 ^ (64 * (2 * L) - 1))
    (hfit_res : |((N - P * dref) * dmul + dref - 1) / dref| < 2 ^ (64 * (2 * L) - 1))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exact_rhs))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 isDual)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hdref_ptr : let dp := (rdW s (sb + 312)).toNat
      BufOk regions dp L false ∧
      (dp + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ dp) ∧
      (dp + 8 * L ≤ sb ∨ sb + 512 ≤ dp) ∧
      getS s dp L = dref)
    (hN_val : getS s (tb + 33 * (8 * L)) (2 * L) = N)
    (hP_val : getS s (eAddr eBase k L 4 (if isDual = 0 then j + 1 else j)) L = P)
    (hdmul_val : getS s (if isDual = 0 then tb + 44 * (8 * L) else triAddr mBase L j j) L = dmul) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cExactRhs L) (cExactRhs L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a =>
        (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
        InRange a (sb + 128) (sb + 236) ∨ a = sb + 248 ∨
        a = sb + 432 ∨ a = sb + 440 ∨ a = sb + 448) ∧
      getS sf (tb + 20 * (8 * L)) (2 * L) = ((N - P * dref) * dmul + dref - 1) / dref := by
  have hh_lt := hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by
    have := htb.lt_pow64; rw [show 47 * (8 * L) = 8 * (47 * L) by ring]; exact this
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have := hm.lt_pow64; rw [show k * (k + 1) / 2 * (8 * L) = 8 * (k * (k + 1) / 2 * L) by ring]; exact this
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have := he.lt_pow64; rw [show (5 * k + 1) * (8 * L) = 8 * ((5 * k + 1) * L) by ring]; exact this
  let pPtr := eAddr eBase k L 4 (if isDual = 0 then j + 1 else j)
  let dmulPtr := if isDual = 0 then tb + 44 * (8 * L) else triAddr mBase L j j
  let drefPtr := (rdW s (sb + 312)).toNat
  have htb_slot : ∀ slot w, slot + w ≤ 47 → BufOk regions (tb + slot * (8 * L)) (w * L) true := fun slot w hw => by
    have h := htb.sub (off := slot * L) (n := w * L) (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right L (by omega))
    rwa [show tb + 8 * (slot * L) = tb + slot * (8 * L) by ring] at h
  have hidx_p : (4 < 5 ∧ (if isDual = 0 then j + 1 else j) < k) ∨ (4 = 4 ∧ (if isDual = 0 then j + 1 else j) = k) := by
    rcases hdual_b with rfl | rfl
    · rcases lt_or_eq_of_le (hprimal_lt rfl) with h | h
      · exact Or.inl ⟨by decide, by simpa only [ite_true] using h⟩
      · exact Or.inr ⟨rfl, by simpa only [ite_true] using h⟩
    · exact Or.inl ⟨by decide, hj_k⟩
  have hp_buf : BufOk regions pPtr L false := eAddr_buf he hidx_p
  have hp_le := eAddr_le_end (eBase := eBase) (L := L) hidx_p
  have hp_ge := eAddr_ge eBase k L 4 (if isDual = 0 then j + 1 else j)
  have hp_tb : pPtr + 8 * L ≤ tb ∨ tb + 47 * (8 * L) ≤ pPtr := by
    rcases he_tb with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hp_sb : pPtr + 8 * L ≤ sb ∨ sb + 512 ≤ pPtr := by
    rcases he_hdr with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hdmul_buf : BufOk regions dmulPtr L false := by
    rcases hdual_b with rfl | rfl
    · simpa [dmulPtr] using (htb_slot 44 1 (by decide)).toRead
    · simpa [dmulPtr] using triAddr_buf hm hj_k le_rfl
  have hdmul_tb : dmulPtr + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ dmulPtr := by
    rcases hdual_b with rfl | rfl
    · exact Or.inr (by simp only [dmulPtr, ite_true]; omega)
    · have h1 := triAddr_le_end (mBase := mBase) (L := L) hj_k le_rfl
      have h2 := triAddr_ge mBase L j j
      simp only [dmulPtr, show (1 : Nat) ≠ 0 by decide, ite_false]
      rcases hm_tb with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hdmul_sb : dmulPtr + 8 * L ≤ sb ∨ sb + 512 ≤ dmulPtr := by
    rcases hdual_b with rfl | rfl
    · simp only [dmulPtr, ite_true]
      rcases htb_hdr with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · have h1 := triAddr_le_end (mBase := mBase) (L := L) hj_k le_rfl
      have h2 := triAddr_ge mBase L j j
      simp only [dmulPtr, show (1 : Nat) ≠ 0 by decide, ite_false]
      rcases hm_hdr with h|h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  obtain ⟨hdref_buf, hdref_tb, hdref_sb, hdref_val⟩ := hdref_ptr
  have hdmul_lt64 : dmulPtr + 8 * L ≤ 2 ^ 64 := by have := hdmul_buf.lt_pow64; omega
  have hdref_lt64 : drefPtr + 8 * L ≤ 2 ^ 64 := by have := hdref_buf.lt_pow64; omega
  -- Stage 0: setup (2790..2819 → 2820)
  obtain ⟨g0, rg0, hpcg0, hregg0, hmemg0, h432_g0, h440_g0, h448_g0⟩ :=
    erhs_setup hL30 hk33 hret hdual_b hj_k hprimal_lt hm he htb hhdr
      hpc hra hx8 hx10 hx18 hx21 hx22 hx23 hx24 h408
  have h312_g0 : rdW g0 (sb + 312) = BitVec.ofNat 64 drefPtr := by
    rw [hmemg0 (sb + 312) (by omega) (by omega)]
    exact BitVec.eq_of_toNat_eq (by simp [drefPtr])
  have hN_g0 : getS g0 (tb + 33 * (8 * L)) (2 * L) = N :=
    (getS_congr fun l hl => hmemg0 _ (by omega) (by rcases htb_hdr with h|h <;> omega)).trans hN_val
  have hP_g0 : getS g0 pPtr L = P :=
    (getS_congr fun l hl => hmemg0 _ (by omega) (by rcases hp_sb with h|h <;> omega)).trans hP_val
  have hdmul_g0 : getS g0 dmulPtr L = dmul :=
    (getS_congr fun l hl => hmemg0 _ (by omega) (by rcases hdmul_sb with h|h <;> omega)).trans hdmul_val
  have hdref_g0 : getS g0 drefPtr L = dref :=
    (getS_congr fun l hl => hmemg0 _ (by omega) (by rcases hdref_sb with h|h <;> omega)).trans hdref_val
  -- Stage 1: sdiv + sub + mul_s (2820..2848 → 2849)
  obtain ⟨sm1, rp1, hpcsm1, hregsm1, hmem_g0_sm1, hqm_val, hr_sm1⟩ :=
    erhs_part1 hL30 htb hhdr hp_buf hdmul_buf hdref_buf htb_hdr hp_tb hp_sb hdmul_tb hdmul_sb hdref_tb hdref_sb
      hdref_pos hdref_lt hN_nn hN_lt hfit_q
      hpcg0
      ((hregg0 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hregg0 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hregg0 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hregg0 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      h312_g0 h440_g0 h448_g0 hN_g0 hP_g0 hdmul_g0 hdref_g0
  -- Stage 2: mul_s + cdiv + add + ret (2849..2872 → ret)
  have h312_sm1 : rdW sm1 (sb + 312) = BitVec.ofNat 64 drefPtr :=
    (hmem_g0_sm1 (sb + 312) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange] <;> omega)).trans h312_g0
  have h432_sm1 : rdW sm1 (sb + 432) = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hmem_g0_sm1 (sb + 432) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange] <;> omega)).trans h432_g0
  have h440_sm1 : rdW sm1 (sb + 440) = BitVec.ofNat 64 dmulPtr :=
    (hmem_g0_sm1 (sb + 440) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange] <;> omega)).trans h440_g0
  have hdmul_sm1 : getS sm1 dmulPtr L = dmul :=
    (getS_congr fun l hl => hmem_g0_sm1 (dmulPtr + 8 * l) (by omega)
      (by rcases hdmul_tb with h|h <;> rcases hdmul_sb with h2|h2 <;> simp only [InRange] <;> omega)).trans hdmul_g0
  have hdref_sm1 : getS sm1 drefPtr L = dref :=
    (getS_congr fun l hl => hmem_g0_sm1 (drefPtr + 8 * l) (by omega)
      (by rcases hdref_tb with h|h <;> rcases hdref_sb with h2|h2 <;> simp only [InRange] <;> omega)).trans hdref_g0
  obtain ⟨sf, rp2, hpcsf, hregsf, hmem_sm1_sf, hres⟩ :=
    erhs_part2 hL30 hret htb hhdr hdmul_buf hdref_buf htb_hdr hdmul_tb hdmul_sb hdref_tb hdref_sb
      hdref_pos hdmul_pos hfit_rm hfit_res
      hpcsm1
      ((hregsm1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans ((hregg0 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))
      ((hregsm1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans ((hregg0 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))
      ((hregsm1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hregg0 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
      ((hregsm1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans ((hregg0 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))
      h312_sm1 h432_sm1 h440_sm1 hqm_val hr_sm1 hdmul_sm1 hdref_sm1
  have hmem_all : MemExcept s sf (fun a =>
      (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
      a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
      InRange a (sb + 128) (sb + 236) ∨ a = sb + 248 ∨
      a = sb + 432 ∨ a = sb + 440 ∨ a = sb + 448) :=
    (hmemg0.mono fun a ha => by rcases ha with rfl|rfl|rfl <;> simp).trans
      ((hmem_g0_sm1.trans hmem_sm1_sf).mono fun a ha => by
        rcases ha with h|h|h|h|h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  refine ⟨sf, ((rg0.thenDo rp1).thenDo rp2).mono (by unfold cExactRhs; omega) (by unfold cExactRhs; omega), hpcsf,
    fun r hr h1 => (hregsf r hr h1).trans ((hregsm1 r hr h1).trans (hregg0 r hr h1)),
    hmem_all, hres⟩

end HermiteSVP.Gen
