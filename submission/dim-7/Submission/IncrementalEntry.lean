import Submission.GenBareiss
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 1024
def IncSave (sb a : Nat) : Prop :=
  a = sb+56 ∨ a=sb+88 ∨ a=sb+96 ∨ a=sb+104

private theorem inc_shr1 {n : Nat} (hn : n < 2^64) :
    BitVec.ofNat 64 n >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (n/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow,
      bv64_toNat_eq hn, bv64_toNat_eq (by omega)]

theorem inc_entry {regions : MemoryRegions} {s : State} {i j sb mBase : Nat}
    (hh : HdrOk regions sb) (hi : i < 8) (hj : j < 8)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1896))
    (hx18 : s.getReg .x18 = 48#64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h64 : rdW s (sb+64) = BitVec.ofNat 64 i)
    (h72 : rdW s (sb+72) = BitVec.ofNat 64 j) :
    ∃ sf : State, GuardedRunsLe regions s sf 30 30 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1913) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → sf.getReg r = s.getReg r) ∧
      sf.getReg .x20 = BitVec.ofNat 64 (triAddr mBase 6 i 0) ∧
      sf.getReg .x23 = BitVec.ofNat 64 (triAddr mBase 6 j 0) ∧
      sf.getReg .x25 = BitVec.ofNat 64 (j+1) ∧
      MemExcept s sf (IncSave sb) ∧
      rdW sf (sb+56) = s.getReg .x1 ∧ rdW sf (sb+88) = s.getReg .x20 ∧
      rdW sf (sb+96) = s.getReg .x23 ∧ rdW sf (sb+104) = s.getReg .x25 := by
  have hh_lt := hh.lt_pow64
  have h56w := hh.word (show 7 < 32 by decide)
  obtain ⟨s1896, r1896, p1896, w1896, m1896, g1896⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1896) (addr := sb+56) (by omega) hpc dec_1896 (by rw [hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) h56w.1 h56w.2.1 h56w.2.2
  have h18_1896 := (g1896 .x18).trans hx18
  have h21_1896 := (g1896 .x21).trans hx21
  have h24_1896 := (g1896 .x24).trans hx24
  have h88w := hh.word (show 11 < 32 by decide)
  obtain ⟨s1897, r1897, p1897, w1897, m1897, g1897⟩ := step_sd_ex (regions := regions) (s := s1896) (idx := 1897) (addr := sb+88) (by omega) p1896 dec_1897 (by rw [h21_1896, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) h88w.1 h88w.2.1 h88w.2.2
  have h18_1897 := (g1897 .x18).trans h18_1896
  have h21_1897 := (g1897 .x21).trans h21_1896
  have h24_1897 := (g1897 .x24).trans h24_1896
  have h96w := hh.word (show 12 < 32 by decide)
  obtain ⟨s1898, r1898, p1898, w1898, m1898, g1898⟩ := step_sd_ex (regions := regions) (s := s1897) (idx := 1898) (addr := sb+96) (by omega) p1897 dec_1898 (by rw [h21_1897, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) h96w.1 h96w.2.1 h96w.2.2
  have h18_1898 := (g1898 .x18).trans h18_1897
  have h21_1898 := (g1898 .x21).trans h21_1897
  have h24_1898 := (g1898 .x24).trans h24_1897
  have h104w := hh.word (show 13 < 32 by decide)
  obtain ⟨s1899, r1899, p1899, w1899, m1899, g1899⟩ := step_sd_ex (regions := regions) (s := s1898) (idx := 1899) (addr := sb+104) (by omega) p1898 dec_1899 (by rw [h21_1898, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) h104w.1 h104w.2.1 h104w.2.2
  have h18_1899 := (g1899 .x18).trans h18_1898
  have h21_1899 := (g1899 .x21).trans h21_1898
  have h24_1899 := (g1899 .x24).trans h24_1898
  have h64r := hh.toRead.word (show 8 < 32 by decide)
  obtain ⟨s1900, r1900, p1900, m1900, h5_1900a, g1900⟩ := step_ld_ex (regions := regions) (s := s1899) (idx := 1900) (addr := sb+64) (by omega) p1899 dec_1900 (by rw [h21_1899, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  have h5_1900 : s1900.getReg .x5 = BitVec.ofNat 64 i := by rw [h5_1900a]; rw [m1899 (sb+64) (by omega) (by omega), m1898 (sb+64) (by omega) (by omega), m1897 (sb+64) (by omega) (by omega), m1896 (sb+64) (by omega) (by omega), h64]
  have h18_1900 := (g1900 .x18 (by decide)).trans h18_1899
  have h21_1900 := (g1900 .x21 (by decide)).trans h21_1899
  have h24_1900 := (g1900 .x24 (by decide)).trans h24_1899
  obtain ⟨s1901, r1901, p1901, m1901, h6_1901, g1901⟩ := step_alu_ex (regions := regions) (s := s1900) (idx := 1901) (rd := .x6) (val := BitVec.ofNat 64 (i+1)) (by omega) p1900 dec_1901 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h5_1900, show (1 : BitVec 12) = BitVec.ofNat 12 1 from rfl, bv64_add_sext12_nat (by decide)]) (by decide)
  have h18_1901 := (g1901 .x18 (by decide)).trans h18_1900
  have h21_1901 := (g1901 .x21 (by decide)).trans h21_1900
  have h24_1901 := (g1901 .x24 (by decide)).trans h24_1900
  have h5_1901 := (g1901 .x5 (by decide)).trans h5_1900
  obtain ⟨s1902, r1902, p1902, m1902, h6_1902, g1902⟩ := step_alu_ex (regions := regions) (s := s1901) (idx := 1902) (rd := .x6) (val := BitVec.ofNat 64 ((i+1)*i)) (by omega) p1901 dec_1902 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1901, h5_1901, ← BitVec.ofNat_mul]) (by decide)
  have h18_1902 := (g1902 .x18 (by decide)).trans h18_1901
  have h21_1902 := (g1902 .x21 (by decide)).trans h21_1901
  have h24_1902 := (g1902 .x24 (by decide)).trans h24_1901
  have h5_1902 := (g1902 .x5 (by decide)).trans h5_1901
  obtain ⟨s1903, r1903, p1903, m1903, h6_1903, g1903⟩ := step_alu_ex (regions := regions) (s := s1902) (idx := 1903) (rd := .x6) (val := BitVec.ofNat 64 ((i+1)*i/2)) (by omega) p1902 dec_1903 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1902, inc_shr1 (by nlinarith)]) (by decide)
  have h18_1903 := (g1903 .x18 (by decide)).trans h18_1902
  have h21_1903 := (g1903 .x21 (by decide)).trans h21_1902
  have h24_1903 := (g1903 .x24 (by decide)).trans h24_1902
  have h5_1903 := (g1903 .x5 (by decide)).trans h5_1902
  obtain ⟨s1904, r1904, p1904, m1904, h6_1904, g1904⟩ := step_alu_ex (regions := regions) (s := s1903) (idx := 1904) (rd := .x6) (val := BitVec.ofNat 64 (((i+1)*i/2)*48)) (by omega) p1903 dec_1904 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1903, h18_1903, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_mul]) (by decide)
  have h18_1904 := (g1904 .x18 (by decide)).trans h18_1903
  have h21_1904 := (g1904 .x21 (by decide)).trans h21_1903
  have h24_1904 := (g1904 .x24 (by decide)).trans h24_1903
  have h5_1904 := (g1904 .x5 (by decide)).trans h5_1903
  obtain ⟨s1905, r1905, p1905, m1905, h20_1905, g1905⟩ := step_alu_ex (regions := regions) (s := s1904) (idx := 1905) (rd := .x20) (val := BitVec.ofNat 64 (triAddr mBase 6 i 0)) (by omega) p1904 dec_1905 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h24_1904, h6_1904, bv64_add]; simp [triAddr,triIdx,Nat.mul_comm]) (by decide)
  have h18_1905 := (g1905 .x18 (by decide)).trans h18_1904
  have h21_1905 := (g1905 .x21 (by decide)).trans h21_1904
  have h24_1905 := (g1905 .x24 (by decide)).trans h24_1904
  have h5_1905 := (g1905 .x5 (by decide)).trans h5_1904
  have h6_1905 := (g1905 .x6 (by decide)).trans h6_1904
  have h72r := hh.toRead.word (show 9 < 32 by decide)
  obtain ⟨s1906, r1906, p1906, m1906, h5_1906a, g1906⟩ := step_ld_ex (regions := regions) (s := s1905) (idx := 1906) (addr := sb+72) (by omega) p1905 dec_1906 (by rw [h21_1905, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) h72r.1 h72r.2.1 h72r.2.2 (by decide)
  have h5_1906 : s1906.getReg .x5 = BitVec.ofNat 64 j := by rw [h5_1906a]; rw [show rdW s1905 (sb+72) = rdW s1899 (sb+72) by simp only [rdW,MachineState.getMem,m1905, m1904, m1903, m1902, m1901, m1900]]; rw [m1899 (sb+72) (by omega) (by omega), m1898 (sb+72) (by omega) (by omega), m1897 (sb+72) (by omega) (by omega), m1896 (sb+72) (by omega) (by omega), h72]
  have h18_1906 := (g1906 .x18 (by decide)).trans h18_1905
  have h21_1906 := (g1906 .x21 (by decide)).trans h21_1905
  have h24_1906 := (g1906 .x24 (by decide)).trans h24_1905
  have h6_1906 := (g1906 .x6 (by decide)).trans h6_1905
  have h20_1906 := (g1906 .x20 (by decide)).trans h20_1905
  obtain ⟨s1907, r1907, p1907, m1907, h6_1907, g1907⟩ := step_alu_ex (regions := regions) (s := s1906) (idx := 1907) (rd := .x6) (val := BitVec.ofNat 64 (j+1)) (by omega) p1906 dec_1907 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h5_1906, show (1 : BitVec 12) = BitVec.ofNat 12 1 from rfl, bv64_add_sext12_nat (by decide)]) (by decide)
  have h18_1907 := (g1907 .x18 (by decide)).trans h18_1906
  have h21_1907 := (g1907 .x21 (by decide)).trans h21_1906
  have h24_1907 := (g1907 .x24 (by decide)).trans h24_1906
  have h5_1907 := (g1907 .x5 (by decide)).trans h5_1906
  have h20_1907 := (g1907 .x20 (by decide)).trans h20_1906
  obtain ⟨s1908, r1908, p1908, m1908, h25_1908, g1908⟩ := step_alu_ex (regions := regions) (s := s1907) (idx := 1908) (rd := .x25) (val := BitVec.ofNat 64 (j+1)) (by omega) p1907 dec_1908 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1907, sext12_zero, BitVec.add_zero]) (by decide)
  have h18_1908 := (g1908 .x18 (by decide)).trans h18_1907
  have h21_1908 := (g1908 .x21 (by decide)).trans h21_1907
  have h24_1908 := (g1908 .x24 (by decide)).trans h24_1907
  have h5_1908 := (g1908 .x5 (by decide)).trans h5_1907
  have h6_1908 := (g1908 .x6 (by decide)).trans h6_1907
  have h20_1908 := (g1908 .x20 (by decide)).trans h20_1907
  obtain ⟨s1909, r1909, p1909, m1909, h6_1909, g1909⟩ := step_alu_ex (regions := regions) (s := s1908) (idx := 1909) (rd := .x6) (val := BitVec.ofNat 64 ((j+1)*j)) (by omega) p1908 dec_1909 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1908, h5_1908, ← BitVec.ofNat_mul]) (by decide)
  have h18_1909 := (g1909 .x18 (by decide)).trans h18_1908
  have h21_1909 := (g1909 .x21 (by decide)).trans h21_1908
  have h24_1909 := (g1909 .x24 (by decide)).trans h24_1908
  have h5_1909 := (g1909 .x5 (by decide)).trans h5_1908
  have h20_1909 := (g1909 .x20 (by decide)).trans h20_1908
  have h25_1909 := (g1909 .x25 (by decide)).trans h25_1908
  obtain ⟨s1910, r1910, p1910, m1910, h6_1910, g1910⟩ := step_alu_ex (regions := regions) (s := s1909) (idx := 1910) (rd := .x6) (val := BitVec.ofNat 64 ((j+1)*j/2)) (by omega) p1909 dec_1910 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1909, inc_shr1 (by nlinarith)]) (by decide)
  have h18_1910 := (g1910 .x18 (by decide)).trans h18_1909
  have h21_1910 := (g1910 .x21 (by decide)).trans h21_1909
  have h24_1910 := (g1910 .x24 (by decide)).trans h24_1909
  have h5_1910 := (g1910 .x5 (by decide)).trans h5_1909
  have h20_1910 := (g1910 .x20 (by decide)).trans h20_1909
  have h25_1910 := (g1910 .x25 (by decide)).trans h25_1909
  obtain ⟨s1911, r1911, p1911, m1911, h6_1911, g1911⟩ := step_alu_ex (regions := regions) (s := s1910) (idx := 1911) (rd := .x6) (val := BitVec.ofNat 64 (((j+1)*j/2)*48)) (by omega) p1910 dec_1911 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h6_1910, h18_1910, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_mul]) (by decide)
  have h18_1911 := (g1911 .x18 (by decide)).trans h18_1910
  have h21_1911 := (g1911 .x21 (by decide)).trans h21_1910
  have h24_1911 := (g1911 .x24 (by decide)).trans h24_1910
  have h5_1911 := (g1911 .x5 (by decide)).trans h5_1910
  have h20_1911 := (g1911 .x20 (by decide)).trans h20_1910
  have h25_1911 := (g1911 .x25 (by decide)).trans h25_1910
  obtain ⟨s1912, r1912, p1912, m1912, h23_1912, g1912⟩ := step_alu_ex (regions := regions) (s := s1911) (idx := 1912) (rd := .x23) (val := BitVec.ofNat 64 (triAddr mBase 6 j 0)) (by omega) p1911 dec_1912 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h24_1911, h6_1911, bv64_add]; simp [triAddr,triIdx,Nat.mul_comm]) (by decide)
  have h18_1912 := (g1912 .x18 (by decide)).trans h18_1911
  have h21_1912 := (g1912 .x21 (by decide)).trans h21_1911
  have h24_1912 := (g1912 .x24 (by decide)).trans h24_1911
  have h5_1912 := (g1912 .x5 (by decide)).trans h5_1911
  have h6_1912 := (g1912 .x6 (by decide)).trans h6_1911
  have h20_1912 := (g1912 .x20 (by decide)).trans h20_1911
  have h25_1912 := (g1912 .x25 (by decide)).trans h25_1911
  refine ⟨s1912, ((((((((((((((((((GuardedRunsLe.of_exact r1896).thenDo (GuardedRunsLe.of_exact r1897)).thenDo (GuardedRunsLe.of_exact r1898)).thenDo (GuardedRunsLe.of_exact r1899)).thenDo (GuardedRunsLe.of_exact r1900)).thenDo (GuardedRunsLe.of_exact r1901)).thenDo (GuardedRunsLe.of_exact r1902)).thenDo (GuardedRunsLe.of_exact r1903)).thenDo (GuardedRunsLe.of_exact r1904)).thenDo (GuardedRunsLe.of_exact r1905)).thenDo (GuardedRunsLe.of_exact r1906)).thenDo (GuardedRunsLe.of_exact r1907)).thenDo (GuardedRunsLe.of_exact r1908)).thenDo (GuardedRunsLe.of_exact r1909)).thenDo (GuardedRunsLe.of_exact r1910)).thenDo (GuardedRunsLe.of_exact r1911)).thenDo (GuardedRunsLe.of_exact r1912))).mono (by decide) (by decide), p1912, ?_, h20_1912, h23_1912, h25_1912, ?_, ?_⟩
  · intro r hr hn20 hn23 hn25
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [g1912 r hn23, g1911 r h6, g1910 r h6, g1909 r h6, g1908 r hn25, g1907 r h6, g1906 r h5, g1905 r hn20, g1904 r h6, g1903 r h6, g1902 r h6, g1901 r h6, g1900 r h5, g1899 r, g1898 r, g1897 r, g1896 r]
  · intro a ha hn
    simp only [IncSave,not_or] at hn
    rw [show rdW s1912 a = rdW s1899 a by simp only [rdW,MachineState.getMem,m1912, m1911, m1910, m1909, m1908, m1907, m1906, m1905, m1904, m1903, m1902, m1901, m1900] , m1899 a ha hn.2.2.2, m1898 a ha hn.2.2.1, m1897 a ha hn.2.1, m1896 a ha hn.1]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show rdW s1912 (sb+56) = rdW s1899 (sb+56) by simp only [rdW,MachineState.getMem,m1912, m1911, m1910, m1909, m1908, m1907, m1906, m1905, m1904, m1903, m1902, m1901, m1900], m1899 (sb+56) (by omega) (by omega), m1898 (sb+56) (by omega) (by omega), m1897 (sb+56) (by omega) (by omega), w1896]
    · rw [show rdW s1912 (sb+88) = rdW s1899 (sb+88) by simp only [rdW,MachineState.getMem,m1912, m1911, m1910, m1909, m1908, m1907, m1906, m1905, m1904, m1903, m1902, m1901, m1900], m1899 (sb+88) (by omega) (by omega), m1898 (sb+88) (by omega) (by omega), w1897, g1896 .x20]
    · rw [show rdW s1912 (sb+96) = rdW s1899 (sb+96) by simp only [rdW,MachineState.getMem,m1912, m1911, m1910, m1909, m1908, m1907, m1906, m1905, m1904, m1903, m1902, m1901, m1900], m1899 (sb+96) (by omega) (by omega), w1898, g1897 .x23, g1896 .x23]
    · rw [show rdW s1912 (sb+104) = rdW s1899 (sb+104) by simp only [rdW,MachineState.getMem,m1912, m1911, m1910, m1909, m1908, m1907, m1906, m1905, m1904, m1903, m1902, m1901, m1900], w1899, g1898 .x25, g1897 .x25, g1896 .x25]
theorem inc_exit {regions : MemoryRegions} {s : State} {sb : Nat}
    (hh : HdrOk regions sb)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1928))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h56 : rdW s (sb+56) = BitVec.ofNat 64 (4096+4*1061)) :
    ∃ sf : State, GuardedRunsLe regions s sf 5 5 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1061) ∧ sf.mem = s.mem ∧
      (∀ r, r ≠ .x1 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → sf.getReg r = s.getReg r) ∧
      sf.getReg .x20 = rdW s (sb+88) ∧
      sf.getReg .x23 = rdW s (sb+96) ∧
      sf.getReg .x25 = rdW s (sb+104) := by
  have h88r := hh.toRead.word (show 11<32 by decide)
  obtain ⟨s1928, r1928, p1928, m1928, h20_1928a, g1928⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1928) (addr := sb+88) (by omega) hpc dec_1928 (by rw [hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) h88r.1 h88r.2.1 h88r.2.2 (by decide)
  have h20_1928 : s1928.getReg .x20 = rdW s (sb+88) := by rw [h20_1928a]
  have h21_1928 := (g1928 .x21 (by decide)).trans hx21
  have h96r := hh.toRead.word (show 12<32 by decide)
  obtain ⟨s1929, r1929, p1929, m1929, h23_1929a, g1929⟩ := step_ld_ex (regions := regions) (s := s1928) (idx := 1929) (addr := sb+96) (by omega) p1928 dec_1929 (by rw [h21_1928, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) h96r.1 h96r.2.1 h96r.2.2 (by decide)
  have h23_1929 : s1929.getReg .x23 = rdW s (sb+96) := by rw [h23_1929a] ; simp only [rdW,MachineState.getMem,m1928]
  have h21_1929 := (g1929 .x21 (by decide)).trans h21_1928
  have h20_1929 := (g1929 .x20 (by decide)).trans h20_1928
  have h104r := hh.toRead.word (show 13<32 by decide)
  obtain ⟨s1930, r1930, p1930, m1930, h25_1930a, g1930⟩ := step_ld_ex (regions := regions) (s := s1929) (idx := 1930) (addr := sb+104) (by omega) p1929 dec_1930 (by rw [h21_1929, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) h104r.1 h104r.2.1 h104r.2.2 (by decide)
  have h25_1930 : s1930.getReg .x25 = rdW s (sb+104) := by rw [h25_1930a] ; simp only [rdW,MachineState.getMem,m1929, m1928]
  have h21_1930 := (g1930 .x21 (by decide)).trans h21_1929
  have h20_1930 := (g1930 .x20 (by decide)).trans h20_1929
  have h23_1930 := (g1930 .x23 (by decide)).trans h23_1929
  have h56r := hh.toRead.word (show 7<32 by decide)
  obtain ⟨s1931, r1931, p1931, m1931, h1_1931a, g1931⟩ := step_ld_ex (regions := regions) (s := s1930) (idx := 1931) (addr := sb+56) (by omega) p1930 dec_1931 (by rw [h21_1930, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) h56r.1 h56r.2.1 h56r.2.2 (by decide)
  have h1_1931 : s1931.getReg .x1 = rdW s (sb+56) := by rw [h1_1931a] ; simp only [rdW,MachineState.getMem,m1930, m1929, m1928]
  have h21_1931 := (g1931 .x21 (by decide)).trans h21_1930
  have h20_1931 := (g1931 .x20 (by decide)).trans h20_1930
  have h23_1931 := (g1931 .x23 (by decide)).trans h23_1930
  have h25_1931 := (g1931 .x25 (by decide)).trans h25_1930
  obtain ⟨sf,rf,pf,mf,gf⟩ := step_ret_ex (regions := regions) (s := s1931) (idx := 1932) (target := 1061) (by omega) p1931 dec_1932 (h1_1931.trans h56) (by omega)
  refine ⟨sf, (((((GuardedRunsLe.of_exact r1928).thenDo (GuardedRunsLe.of_exact r1929)).thenDo (GuardedRunsLe.of_exact r1930)).thenDo (GuardedRunsLe.of_exact r1931)).thenDo (GuardedRunsLe.of_exact rf)), pf, mf.trans (m1931.trans (m1930.trans (m1929.trans m1928))), ?_, (gf .x20).trans h20_1931, (gf .x23).trans h23_1931, (gf .x25).trans h25_1931⟩
  · intro r h1 h20 h23 h25; rw [gf r, g1931 r h1, g1930 r h25, g1929 r h23, g1928 r h20]

end HermiteSVP.Gen
