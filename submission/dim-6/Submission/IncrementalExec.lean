import Submission.GenBareiss

namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 1024


def IncTemp (sb tb a : Nat) : Prop :=
  InRange a tb (tb + 96) ∨ MulsHdr sb a ∨ InRange a (tb + 432) (tb + 528)

private theorem low_mod_gen {s : State} {ptr L : Nat} :
  (getU s ptr L : Int) % 2^(64*L) = getS s ptr (2*L) % 2^(64*L) := by
  have hsplit : ∀ m, getU s ptr (L + m) = getU s ptr L +
      (∑ j ∈ Finset.range m, (rdW s (ptr + 8 * (L + j))).toNat * 2 ^ (64 * j)) * 2 ^ (64*L) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show L + (m+1) = (L+m)+1 by omega, getU_succ, ih, Finset.sum_range_succ,
        show 64*(L+m) = 64*m+64*L by omega, Nat.pow_add]; ring
  have h := hsplit L
  rw [← two_mul] at h
  have hm : getU s ptr (2*L) % 2^(64*L) = getU s ptr L := by
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (getU_lt s ptr L)]
  have he : (getU s ptr (2*L) : Int) % 2^(64*L) = (getU s ptr L : Int) := by exact_mod_cast hm
  have he' : (getU s ptr L : Int) % 2^(64*L) = getU s ptr L := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast getU_lt s ptr L)
  rw [he']
  unfold getS; dsimp only
  split_ifs
  · exact he.symm
  · have hdvd : (2^(64*L) : Int) ∣ (2^(64*(2*L)) : Int) := pow_dvd_pow 2 (by omega)
    rw [Int.sub_emod, Nat.cast_pow, Nat.cast_ofNat, Int.emod_eq_zero_of_dvd hdvd, sub_zero, Int.emod_emod, he]

private theorem low_mod {s : State} {ptr : Nat} :
  (getU s ptr 6 : Int) % 2^384 = getS s ptr 12 % 2^384 :=
  low_mod_gen (L := 6)

private theorem signed_mod_gen (s : State) (p L : Nat) :
    (getU s p L : Int) % 2^(64*L) = getS s p L % 2^(64*L) := by
  unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]

private theorem signed_mod (s : State) (p : Nat) :
    (getU s p 6 : Int) % 2^384 = getS s p 6 % 2^384 := signed_mod_gen s p 6

-- The subtraction proof uses only congruences, so the 12-limb product need not fit in 6 limbs.
private theorem inc_sub_value {s t : State} {da tb L : Nat}
    (hL : 0 < L)
    (hsub : ((getU t da L : Int) - ((getU s da L : Int) - (getU s tb L : Int))) % (2^(64*L) : Int) = 0)
    (hfit : |getS s da L - getS s tb (2*L)| < 2^(64*L-1)) :
    getS t da L = getS s da L - getS s tb (2*L) := by
  apply getS_eq_val_of_getU hL (abs_lt.mp hfit).1.le (abs_lt.mp hfit).2
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub, Int.sub_emod,
    signed_mod_gen s da L, low_mod_gen (s := s) (ptr := tb) (L := L), ← Int.sub_emod]

private theorem inc_dec {n : Nat} (hn : n < 8) :
    BitVec.ofNat 64 (n+1) + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 n := by
  have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
    show (BitVec.ofInt 64 (-1)).toNat = 2^64-1 by decide]
  omega

theorem inc_cell {regions : MemoryRegions} {s : State}
    {da sa sb tb rem : Nat}
    (hd : BufOk regions da 6 true) (hs : BufOk regions sa 6 false)
    (ht : BufOk regions tb 12 true) (hq : BufOk regions (tb+192) 6 false)
    (ha : BufOk regions (tb+432) 6 true) (hb : BufOk regions (tb+480) 6 true)
    (hh : HdrOk regions sb)
    (hd_tb : da+48 ≤ tb ∨ tb+528 ≤ da)
    (hs_tb : sa+48 ≤ tb ∨ tb+528 ≤ sa)
    (hd_hdr : da+48 ≤ sb ∨ sb+256 ≤ da)
    (hs_hdr : sa+48 ≤ sb ∨ sb+256 ≤ sa)
    (ht_hdr : tb+528 ≤ sb ∨ sb+256 ≤ tb)
    (hrem : rem < 8)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1913))
    (hx9 : s.getReg .x9 = 6#64)
    (hx18 : s.getReg .x18 = 48#64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 da)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 sa)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (rem+1))
    (hfit : |getS s da 6 - getS s sa 6 * getS s (tb+192) 6| < 2^383) :
    ∃ sf : State, GuardedRunsLe regions s sf 2000 2000 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1913) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → sf.getReg r = s.getReg r) ∧
      sf.getReg .x20 = BitVec.ofNat 64 (da+48) ∧
      sf.getReg .x23 = BitVec.ofNat 64 (sa+48) ∧
      sf.getReg .x25 = BitVec.ofNat 64 rem ∧
      MemExcept s sf (fun a => InRange a da (da+48) ∨ IncTemp sb tb a) ∧
      getS sf da 6 = getS s da 6 - getS s sa 6 * getS s (tb+192) 6 := by
  have hdlt := hd.lt_pow64
  have hslt := hs.lt_pow64
  have hhlt := hh.lt_pow64
  have hblt := hb.lt_pow64
  have hn : BitVec.ofNat 64 (rem+1) ≠ 0#64 := by
    intro h; have h' := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega)] at h'; simp at h'
  obtain ⟨s1913, r1913, p1913, m1913, g1913⟩ :=
    step_br_ex (regions := regions) (s := s) (idx := 1913) (target := 1914) (by omega) hpc dec_1913
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx25, getReg_x0]; simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1913))
  have h9_1913 := (g1913 .x9).trans hx9
  have h18_1913 := (g1913 .x18).trans hx18
  have h20_1913 := (g1913 .x20).trans hx20
  have h21_1913 := (g1913 .x21).trans hx21
  have h22_1913 := (g1913 .x22).trans hx22
  have h23_1913 := (g1913 .x23).trans hx23
  have h25_1913 := (g1913 .x25).trans hx25
  obtain ⟨s1914, r1914, p1914, m1914, h10_1914, g1914⟩ := step_alu_ex (regions := regions) (s := s1913) (idx := 1914) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) p1913 dec_1914 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h22_1913, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1914 := (g1914 .x9 (by decide)).trans h9_1913
  have h18_1914 := (g1914 .x18 (by decide)).trans h18_1913
  have h20_1914 := (g1914 .x20 (by decide)).trans h20_1913
  have h21_1914 := (g1914 .x21 (by decide)).trans h21_1913
  have h22_1914 := (g1914 .x22 (by decide)).trans h22_1913
  have h23_1914 := (g1914 .x23 (by decide)).trans h23_1913
  have h25_1914 := (g1914 .x25 (by decide)).trans h25_1913
  obtain ⟨s1915, r1915, p1915, m1915, h11_1915, g1915⟩ := step_alu_ex (regions := regions) (s := s1914) (idx := 1915) (rd := .x11) (val := BitVec.ofNat 64 sa) (by omega) p1914 dec_1915 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h23_1914, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1915 := (g1915 .x9 (by decide)).trans h9_1914
  have h18_1915 := (g1915 .x18 (by decide)).trans h18_1914
  have h20_1915 := (g1915 .x20 (by decide)).trans h20_1914
  have h21_1915 := (g1915 .x21 (by decide)).trans h21_1914
  have h22_1915 := (g1915 .x22 (by decide)).trans h22_1914
  have h23_1915 := (g1915 .x23 (by decide)).trans h23_1914
  have h25_1915 := (g1915 .x25 (by decide)).trans h25_1914
  have h10_1915 := (g1915 .x10 (by decide)).trans h10_1914
  obtain ⟨s1916, r1916, p1916, m1916, h12_1916, g1916⟩ := step_alu_ex (regions := regions) (s := s1915) (idx := 1916) (rd := .x12) (val := BitVec.ofNat 64 (tb+192)) (by omega) p1915 dec_1916 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h22_1915, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) (by decide)
  have h9_1916 := (g1916 .x9 (by decide)).trans h9_1915
  have h18_1916 := (g1916 .x18 (by decide)).trans h18_1915
  have h20_1916 := (g1916 .x20 (by decide)).trans h20_1915
  have h21_1916 := (g1916 .x21 (by decide)).trans h21_1915
  have h22_1916 := (g1916 .x22 (by decide)).trans h22_1915
  have h23_1916 := (g1916 .x23 (by decide)).trans h23_1915
  have h25_1916 := (g1916 .x25 (by decide)).trans h25_1915
  have h10_1916 := (g1916 .x10 (by decide)).trans h10_1915
  have h11_1916 := (g1916 .x11 (by decide)).trans h11_1915
  obtain ⟨s1917, r1917, p1917, m1917, h13_1917, g1917⟩ := step_alu_ex (regions := regions) (s := s1916) (idx := 1917) (rd := .x13) (val := 6#64) (by omega) p1916 dec_1917 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h9_1916, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1917 := (g1917 .x9 (by decide)).trans h9_1916
  have h18_1917 := (g1917 .x18 (by decide)).trans h18_1916
  have h20_1917 := (g1917 .x20 (by decide)).trans h20_1916
  have h21_1917 := (g1917 .x21 (by decide)).trans h21_1916
  have h22_1917 := (g1917 .x22 (by decide)).trans h22_1916
  have h23_1917 := (g1917 .x23 (by decide)).trans h23_1916
  have h25_1917 := (g1917 .x25 (by decide)).trans h25_1916
  have h10_1917 := (g1917 .x10 (by decide)).trans h10_1916
  have h11_1917 := (g1917 .x11 (by decide)).trans h11_1916
  have h12_1917 := (g1917 .x12 (by decide)).trans h12_1916
  obtain ⟨s1918, r1918, p1918, m1918, h1_1918, g1918⟩ := step_jal_ex (regions := regions) (s := s1917) (idx := 1918) (target := 269) (by omega) p1917 dec_1918 (pc_jal_bwd (off := 2090556) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have h9_1918 := (g1918 .x9 (by decide)).trans h9_1917
  have h18_1918 := (g1918 .x18 (by decide)).trans h18_1917
  have h20_1918 := (g1918 .x20 (by decide)).trans h20_1917
  have h21_1918 := (g1918 .x21 (by decide)).trans h21_1917
  have h22_1918 := (g1918 .x22 (by decide)).trans h22_1917
  have h23_1918 := (g1918 .x23 (by decide)).trans h23_1917
  have h25_1918 := (g1918 .x25 (by decide)).trans h25_1917
  have h10_1918 := (g1918 .x10 (by decide)).trans h10_1917
  have h11_1918 := (g1918 .x11 (by decide)).trans h11_1917
  have h12_1918 := (g1918 .x12 (by decide)).trans h12_1917
  have h13_1918 := (g1918 .x13 (by decide)).trans h13_1917
  obtain ⟨sm, rm, pm, gm, mm, hmprod⟩ :=
    run_bi_mul_s (s := s1918) (dst := tb) (pa := sa) (pb := tb+192) (L := 6) (sb := sb) (tb := tb) (ret := 1919)
    ht hs hq ha hb hh (by omega) (by omega) (by omega)
    (by omega) (by rcases hs_tb <;> omega) (by omega) (by omega)
    (by rcases ht_hdr <;> omega) (by rcases ht_hdr <;> omega) (by rcases ht_hdr <;> omega)
    hs_hdr (by rcases ht_hdr <;> omega) p1918 h1_1918 h10_1918 h11_1918 h12_1918 h13_1918 h18_1918 h21_1918 h22_1918
  have hpremem : s1918.mem = s.mem := m1918.trans (m1917.trans (m1916.trans (m1915.trans (m1914.trans (m1913)))))
  have hprod : getS sm tb 12 = getS s sa 6 * getS s (tb+192) 6 := by
    rw [hmprod]; congr 1 <;> exact getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hpremem])
  have hmd : getS sm da 6 = getS s da 6 := by
    rw [MemExcept.getS_eq mm (by omega) (fun l hl => by
      simp only [InRange,MulsHdr]; rcases hd_tb <;> rcases hd_hdr <;> omega)]
    exact getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hpremem])
  have h9_m := (gm .x9 (by simp [IsCalleeSaved])).trans h9_1918
  have h18_m := (gm .x18 (by simp [IsCalleeSaved])).trans h18_1918
  have h20_m := (gm .x20 (by simp [IsCalleeSaved])).trans h20_1918
  have h21_m := (gm .x21 (by simp [IsCalleeSaved])).trans h21_1918
  have h22_m := (gm .x22 (by simp [IsCalleeSaved])).trans h22_1918
  have h23_m := (gm .x23 (by simp [IsCalleeSaved])).trans h23_1918
  have h25_m := (gm .x25 (by simp [IsCalleeSaved])).trans h25_1918
  obtain ⟨s1919, r1919, p1919, m1919, h10_1919, g1919⟩ := step_alu_ex (regions := regions) (s := sm) (idx := 1919) (rd := .x10) (val := BitVec.ofNat 64 da) (by omega) pm dec_1919 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h20_m, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1919 := (g1919 .x9 (by decide)).trans h9_m
  have h18_1919 := (g1919 .x18 (by decide)).trans h18_m
  have h20_1919 := (g1919 .x20 (by decide)).trans h20_m
  have h21_1919 := (g1919 .x21 (by decide)).trans h21_m
  have h22_1919 := (g1919 .x22 (by decide)).trans h22_m
  have h23_1919 := (g1919 .x23 (by decide)).trans h23_m
  have h25_1919 := (g1919 .x25 (by decide)).trans h25_m
  obtain ⟨s1920, r1920, p1920, m1920, h11_1920, g1920⟩ := step_alu_ex (regions := regions) (s := s1919) (idx := 1920) (rd := .x11) (val := BitVec.ofNat 64 da) (by omega) p1919 dec_1920 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h20_1919, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1920 := (g1920 .x9 (by decide)).trans h9_1919
  have h18_1920 := (g1920 .x18 (by decide)).trans h18_1919
  have h20_1920 := (g1920 .x20 (by decide)).trans h20_1919
  have h21_1920 := (g1920 .x21 (by decide)).trans h21_1919
  have h22_1920 := (g1920 .x22 (by decide)).trans h22_1919
  have h23_1920 := (g1920 .x23 (by decide)).trans h23_1919
  have h25_1920 := (g1920 .x25 (by decide)).trans h25_1919
  have h10_1920 := (g1920 .x10 (by decide)).trans h10_1919
  obtain ⟨s1921, r1921, p1921, m1921, h12_1921, g1921⟩ := step_alu_ex (regions := regions) (s := s1920) (idx := 1921) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) p1920 dec_1921 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h22_1920, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1921 := (g1921 .x9 (by decide)).trans h9_1920
  have h18_1921 := (g1921 .x18 (by decide)).trans h18_1920
  have h20_1921 := (g1921 .x20 (by decide)).trans h20_1920
  have h21_1921 := (g1921 .x21 (by decide)).trans h21_1920
  have h22_1921 := (g1921 .x22 (by decide)).trans h22_1920
  have h23_1921 := (g1921 .x23 (by decide)).trans h23_1920
  have h25_1921 := (g1921 .x25 (by decide)).trans h25_1920
  have h10_1921 := (g1921 .x10 (by decide)).trans h10_1920
  have h11_1921 := (g1921 .x11 (by decide)).trans h11_1920
  obtain ⟨s1922, r1922, p1922, m1922, h13_1922, g1922⟩ := step_alu_ex (regions := regions) (s := s1921) (idx := 1922) (rd := .x13) (val := 6#64) (by omega) p1921 dec_1922 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h9_1921, sext12_zero, BitVec.add_zero]) (by decide)
  have h9_1922 := (g1922 .x9 (by decide)).trans h9_1921
  have h18_1922 := (g1922 .x18 (by decide)).trans h18_1921
  have h20_1922 := (g1922 .x20 (by decide)).trans h20_1921
  have h21_1922 := (g1922 .x21 (by decide)).trans h21_1921
  have h22_1922 := (g1922 .x22 (by decide)).trans h22_1921
  have h23_1922 := (g1922 .x23 (by decide)).trans h23_1921
  have h25_1922 := (g1922 .x25 (by decide)).trans h25_1921
  have h10_1922 := (g1922 .x10 (by decide)).trans h10_1921
  have h11_1922 := (g1922 .x11 (by decide)).trans h11_1921
  have h12_1922 := (g1922 .x12 (by decide)).trans h12_1921
  obtain ⟨s1923, r1923, p1923, m1923, h1_1923, g1923⟩ := step_jal_ex (regions := regions) (s := s1922) (idx := 1923) (target := 151) (by omega) p1922 dec_1923 (pc_jal_bwd (off := 2090064) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have h9_1923 := (g1923 .x9 (by decide)).trans h9_1922
  have h18_1923 := (g1923 .x18 (by decide)).trans h18_1922
  have h20_1923 := (g1923 .x20 (by decide)).trans h20_1922
  have h21_1923 := (g1923 .x21 (by decide)).trans h21_1922
  have h22_1923 := (g1923 .x22 (by decide)).trans h22_1922
  have h23_1923 := (g1923 .x23 (by decide)).trans h23_1922
  have h25_1923 := (g1923 .x25 (by decide)).trans h25_1922
  have h10_1923 := (g1923 .x10 (by decide)).trans h10_1922
  have h11_1923 := (g1923 .x11 (by decide)).trans h11_1922
  have h12_1923 := (g1923 .x12 (by decide)).trans h12_1922
  have h13_1923 := (g1923 .x13 (by decide)).trans h13_1922
  obtain ⟨sn, rn, pn, gn, mn, hsub⟩ :=
    run_bi_sub (s := s1923) (dst := da) (pa := da) (pb := tb) (L := 6) (ret := 1924)
    hd hd.toRead (ht.toRead.sub (off := 0) (n := 6) (by decide))
    (Or.inl rfl) (Or.inr (by rcases hd_tb <;> omega)) (by omega) (by omega)
    p1923 h1_1923 h10_1923 h11_1923 h12_1923 h13_1923
  have hpostmem : s1923.mem = sm.mem := m1923.trans (m1922.trans (m1921.trans (m1920.trans (m1919))))
  have he1 : getS s1923 da 6 = getS s da 6 :=
    (getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hpostmem])).trans hmd
  have he2 : getS s1923 tb 12 = getS sm tb 12 :=
    getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hpostmem])
  have hsval : getS sn da 6 = getS s da 6 - getS s sa 6 * getS s (tb+192) 6 := by
    have hhfit : |getS s1923 da 6 - getS s1923 tb 12| < 2^(64*6-1) := by rw [he1,he2,hprod]; exact hfit
    rw [inc_sub_value (by omega) hsub hhfit, he1,he2,hprod]
  have h9_n := (gn .x9 (by decide)).trans h9_1923
  have h18_n := (gn .x18 (by decide)).trans h18_1923
  have h20_n := (gn .x20 (by decide)).trans h20_1923
  have h21_n := (gn .x21 (by decide)).trans h21_1923
  have h22_n := (gn .x22 (by decide)).trans h22_1923
  have h23_n := (gn .x23 (by decide)).trans h23_1923
  have h25_n := (gn .x25 (by decide)).trans h25_1923
  obtain ⟨s1924, r1924, p1924, m1924, h20_1924, g1924⟩ := step_alu_ex (regions := regions) (s := sn) (idx := 1924) (rd := .x20) (val := BitVec.ofNat 64 (da+48)) (by omega) pn dec_1924 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h20_n, h18_n, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, bv64_add]) (by decide)
  have h9_1924 := (g1924 .x9 (by decide)).trans h9_n
  have h18_1924 := (g1924 .x18 (by decide)).trans h18_n
  have h21_1924 := (g1924 .x21 (by decide)).trans h21_n
  have h22_1924 := (g1924 .x22 (by decide)).trans h22_n
  have h23_1924 := (g1924 .x23 (by decide)).trans h23_n
  have h25_1924 := (g1924 .x25 (by decide)).trans h25_n
  obtain ⟨s1925, r1925, p1925, m1925, h23_1925, g1925⟩ := step_alu_ex (regions := regions) (s := s1924) (idx := 1925) (rd := .x23) (val := BitVec.ofNat 64 (sa+48)) (by omega) p1924 dec_1925 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h23_1924, h18_1924, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, bv64_add]) (by decide)
  have h9_1925 := (g1925 .x9 (by decide)).trans h9_1924
  have h18_1925 := (g1925 .x18 (by decide)).trans h18_1924
  have h20_1925 := (g1925 .x20 (by decide)).trans h20_1924
  have h21_1925 := (g1925 .x21 (by decide)).trans h21_1924
  have h22_1925 := (g1925 .x22 (by decide)).trans h22_1924
  have h25_1925 := (g1925 .x25 (by decide)).trans h25_1924
  obtain ⟨s1926, r1926, p1926, m1926, h25_1926, g1926⟩ := step_alu_ex (regions := regions) (s := s1925) (idx := 1926) (rd := .x25) (val := BitVec.ofNat 64 rem) (by omega) p1925 dec_1926 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h25_1925, inc_dec hrem]) (by decide)
  have h9_1926 := (g1926 .x9 (by decide)).trans h9_1925
  have h18_1926 := (g1926 .x18 (by decide)).trans h18_1925
  have h20_1926 := (g1926 .x20 (by decide)).trans h20_1925
  have h21_1926 := (g1926 .x21 (by decide)).trans h21_1925
  have h22_1926 := (g1926 .x22 (by decide)).trans h22_1925
  have h23_1926 := (g1926 .x23 (by decide)).trans h23_1925
  obtain ⟨sf, rf, pf, mf, gf⟩ :=
    step_j_ex (regions := regions) (s := s1926) (idx := 1927) (target := 1913) (by omega) p1926 dec_1927 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by decide))
  have hfinmem : sf.mem = sn.mem := mf.trans (m1926.trans (m1925.trans m1924))
  refine ⟨sf, ?_, pf, ?_, (gf .x20).trans h20_1926, (gf .x23).trans h23_1926, (gf .x25).trans h25_1926, ?_, ?_⟩
  · exact (
    (((((((((((((((((GuardedRunsLe.of_exact r1913).thenDo (GuardedRunsLe.of_exact r1914)).thenDo (GuardedRunsLe.of_exact r1915)).thenDo (GuardedRunsLe.of_exact r1916)).thenDo (GuardedRunsLe.of_exact r1917)).thenDo (GuardedRunsLe.of_exact r1918)).thenDo rm).thenDo (GuardedRunsLe.of_exact r1919)).thenDo (GuardedRunsLe.of_exact r1920)).thenDo (GuardedRunsLe.of_exact r1921)).thenDo (GuardedRunsLe.of_exact r1922)).thenDo (GuardedRunsLe.of_exact r1923)).thenDo rn).thenDo (GuardedRunsLe.of_exact r1924)).thenDo (GuardedRunsLe.of_exact r1925)).thenDo (GuardedRunsLe.of_exact r1926)).thenDo (GuardedRunsLe.of_exact rf))).mono (by decide) (by decide)
  · intro r hr h1 h20 h23 h25
    have hn : IsNotLeafTemp r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hothers : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases hothers with ⟨h10,h11,h12,h13⟩
    rw [gf r, g1926 r h25, g1925 r h23, g1924 r h20, gn r hn, g1923 r h1,
      g1922 r h13, g1921 r h12, g1920 r h11, g1919 r h10, gm r hr,
      g1918 r h1, g1917 r h13, g1916 r h12, g1915 r h11, g1914 r h10, g1913 r]
  · have hm : MemExcept s1918 sm (fun a => InRange a da (da+48) ∨ IncTemp sb tb a) :=
      mm.mono (fun a h => Or.inr (by exact h))
    exact (MemExcept.of_mem_eq hpremem _).trans (hm.trans ((MemExcept.of_mem_eq hpostmem _).trans
      ((MemExcept.of_memOnlyIn mn (fun a h1 h2 => Or.inl ⟨h1,h2⟩)).trans (MemExcept.of_mem_eq hfinmem _))))
  · rw [show getS sf da 6 = getS sn da 6 from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem,hfinmem]), hsval]

end HermiteSVP.Gen
