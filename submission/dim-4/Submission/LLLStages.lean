import Submission.Int256Proof
import Submission.LLLSpec

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-!
# LLL Stages 0–2: Prologue/Load, Gram Matrix, and Exact 256-Bit Bareiss Factorization

Opaque-state verification of instructions `0..138` of `Submission.Program`:
- `spec_prologue_load` (`0..20`): loads `k × k` basis into scratch `B[0..3][0..3]`
- `spec_gram` (`22..56`): computes exact signed 256-bit Gram matrix `M[i][j] = gram B i j`
- `spec_bareiss` (`57..138`): computes exact Bareiss denominators `d[0..k]` and `nu[i][j]`
-/

/-! ## Layout Predicates and Address Helpers -/

/-- Basis columns `B 0..3` stored as 64-bit two's-complement words at `s0 + 32*j + 8*r`. -/
def BasisInMem (s : State) (s0 : Nat) (B : Mat4) : Prop :=
  ∀ j r : Fin 4,
    s.getMem (BitVec.ofNat 64 (s0 + 32 * j.val + 8 * r.val)) = BitVec.ofInt 64 (B j r)

def bAddr (s0 j r : Nat) : Nat := s0 + 32 * j + 8 * r
def mAddr (s0 i j : Nat) : Nat := s0 + 128 + 128 * i + 32 * j
def dAddr (s0 p : Nat) : Nat := s0 + 640 + 32 * p
def nuAddr (s0 i j : Nat) : Nat := s0 + 800 + 128 * i + 32 * j

theorem mSlot {regions : MemoryRegions} {s0 i j : Nat}
    (hlay : ValidScratch regions s0) (hi : i < 4) (hj : j < 4) :
    ScratchSlot regions (mAddr s0 i j) :=
  ⟨s0, 128 + 128 * i + 32 * j, hlay, by unfold mAddr; omega, by omega, by unfold Prog.SCRATCH_BYTES; omega⟩

theorem dSlot {regions : MemoryRegions} {s0 p : Nat}
    (hlay : ValidScratch regions s0) (hp : p < 5) :
    ScratchSlot regions (dAddr s0 p) :=
  ⟨s0, 640 + 32 * p, hlay, by unfold dAddr; omega, by omega, by unfold Prog.SCRATCH_BYTES; omega⟩

theorem nuSlot {regions : MemoryRegions} {s0 i j : Nat}
    (hlay : ValidScratch regions s0) (hi : i < 4) (hj : j < 4) :
    ScratchSlot regions (nuAddr s0 i j) :=
  ⟨s0, 800 + 128 * i + 32 * j, hlay, by unfold nuAddr; omega, by omega, by unfold Prog.SCRATCH_BYTES; omega⟩

theorem tmpSlot {regions : MemoryRegions} {s0 off : Nat}
    (hlay : ValidScratch regions s0) (hal : off % 8 = 0) (hb : off + 32 ≤ Prog.SCRATCH_BYTES) :
    ScratchSlot regions (s0 + off) :=
  ⟨s0, off, hlay, rfl, hal, hb⟩

theorem bSlot {regions : MemoryRegions} {s0 j : Nat}
    (hlay : ValidScratch regions s0) (hj : j < 4) :
    ScratchSlot regions (s0 + 32 * j) :=
  ⟨s0, 32 * j, hlay, rfl, by omega, by unfold Prog.SCRATCH_BYTES; omega⟩

theorem basisInMem_of_memEqOutside {regions : MemoryRegions} {s1 s2 : State} {s0 lo hi : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hB : BasisInMem s1 s0 B)
    (hmo : MemEqOutside s1 s2 lo hi) (hlo : s0 + 128 ≤ lo) :
    BasisInMem s2 s0 B := by
  intro j r
  have hlt : s0 + 32 * j.val + 8 * r.val < 2 ^ 64 := by
    have := hlay.2.2.2; unfold Prog.SCRATCH_BYTES at this; omega
  have hto : (BitVec.ofNat 64 (s0 + 32 * j.val + 8 * r.val)).toNat = s0 + 32 * j.val + 8 * r.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  rw [hmo _ (Or.inl (by rw [hto]; omega)), hB j r]

theorem bv64_add_one (n : Nat) :
    BitVec.ofNat 64 n + signExtend12 1#12 = BitVec.ofNat 64 (n + 1) :=
  bv64_add_off n 1 1#12 rfl

theorem bv64_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_shl_nat (n sh : Nat) (h : n * 2 ^ sh < 2 ^ 64) :
    BitVec.ofNat 64 n <<< sh = BitVec.ofNat 64 (n * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right n this) h
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]

theorem bv64_slt_ofNat_iff (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
  cases h : BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
  · have hge : ¬((BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt) := by
      intro hlt; have := BitVec.slt_iff_toInt_lt.mpr hlt; rw [h] at this; exact Bool.false_ne_true this
    rw [ha', hb'] at hge
    have : ¬(a < b) := by omega
    simp [this]
  · have hlt := BitVec.slt_iff_toInt_lt.mp h
    rw [ha', hb'] at hlt
    have : a < b := by omega
    simp [this]

theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) a b).symm

theorem bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) a b).symm

theorem read256Int_of_mem_eq {s1 s2 : State} {addr : Nat} (h : s1.mem = s2.mem) :
    read256Int s1 addr = read256Int s2 addr := by
  unfold read256Int read256Bv; rw [read256Nat_of_mem_eq h]

theorem read256Int_of_memEqOutside {s1 s2 : State} {lo hi addr : Nat}
    (h : MemEqOutside s1 s2 lo hi) (hlt : addr + 32 < 2 ^ 64) (hdisj : addr + 24 < lo ∨ hi ≤ addr) :
    read256Int s2 addr = read256Int s1 addr := by
  unfold read256Int read256Bv; rw [read256Nat_of_memEqOutside h hlt hdisj]

theorem read256Int_add {s1 s2 : State} {dst src1 src2 : Nat} {x y : Int}
    (hx : read256Int s1 src1 = x) (hy : read256Int s1 src2 = y)
    (hadd : read256Bv s2 dst = read256Bv s1 src1 + read256Bv s1 src2)
    (hlo : -(2 ^ 255) ≤ x + y) (hhi : x + y < 2 ^ 255) :
    read256Int s2 dst = x + y := by
  have h1 : read256Bv s1 src1 = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src1)).symm
  have h2 : read256Bv s1 src2 = BitVec.ofInt 256 y := by
    rw [← hy]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src2)).symm
  rw [h1, h2, ← BitVec.ofInt_add] at hadd
  exact read256Int_eq_of_ofInt hadd hlo hhi

theorem read256Int_sub {s1 s2 : State} {dst src1 src2 : Nat} {x y : Int}
    (hx : read256Int s1 src1 = x) (hy : read256Int s1 src2 = y)
    (hsub : read256Bv s2 dst = read256Bv s1 src1 - read256Bv s1 src2)
    (hlo : -(2 ^ 255) ≤ x - y) (hhi : x - y < 2 ^ 255) :
    read256Int s2 dst = x - y := by
  have h1 : read256Bv s1 src1 = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src1)).symm
  have h2 : read256Bv s1 src2 = BitVec.ofInt 256 y := by
    rw [← hy]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src2)).symm
  rw [h1, h2, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg] at hsub
  exact read256Int_eq_of_ofInt hsub hlo hhi

theorem read256Int_mul {s1 s2 : State} {dst src1 src2 : Nat} {x y : Int}
    (hx : read256Int s1 src1 = x) (hy : read256Int s1 src2 = y)
    (hmul : read256Bv s2 dst = read256Bv s1 src1 * read256Bv s1 src2)
    (hlo : -(2 ^ 255) ≤ x * y) (hhi : x * y < 2 ^ 255) :
    read256Int s2 dst = x * y := by
  have h1 : read256Bv s1 src1 = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src1)).symm
  have h2 : read256Bv s1 src2 = BitVec.ofInt 256 y := by
    rw [← hy]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src2)).symm
  rw [h1, h2, ← BitVec.ofInt_mul] at hmul
  exact read256Int_eq_of_ofInt hmul hlo hhi

/-- Reusable 8-instruction 256-bit copy: `ld tmp, {0,8,16,24}(rSrc); sd tmp, {0,8,16,24}(rDst)`. -/
theorem step_copy4 {regions : MemoryRegions} {s : State} {idx src dst : Nat}
    {rSrc rDst rTmp : Reg}
    (hnt : rTmp ≠ .x0) (hns : rTmp ≠ rSrc) (hnd : rTmp ≠ rDst)
    (hf0 : ∀ st, st.pc = pcOf idx → fetch Prog.image st = some (.base (.LD rTmp rSrc 0#12)))
    (hf1 : ∀ st, st.pc = pcOf (idx + 1) → fetch Prog.image st = some (.base (.SD rDst rTmp 0#12)))
    (hf2 : ∀ st, st.pc = pcOf (idx + 2) → fetch Prog.image st = some (.base (.LD rTmp rSrc 8#12)))
    (hf3 : ∀ st, st.pc = pcOf (idx + 3) → fetch Prog.image st = some (.base (.SD rDst rTmp 8#12)))
    (hf4 : ∀ st, st.pc = pcOf (idx + 4) → fetch Prog.image st = some (.base (.LD rTmp rSrc 16#12)))
    (hf5 : ∀ st, st.pc = pcOf (idx + 5) → fetch Prog.image st = some (.base (.SD rDst rTmp 16#12)))
    (hf6 : ∀ st, st.pc = pcOf (idx + 6) → fetch Prog.image st = some (.base (.LD rTmp rSrc 24#12)))
    (hf7 : ∀ st, st.pc = pcOf (idx + 7) → fetch Prog.image st = some (.base (.SD rDst rTmp 24#12)))
    (hpc : s.pc = pcOf idx)
    (hsrc_r : s.getReg rSrc = BitVec.ofNat 64 src)
    (hdst_r : s.getReg rDst = BitVec.ofNat 64 dst)
    (hsrc : ScratchSlot regions src) (hdst : ScratchSlot regions dst)
    (hdisj : src + 32 ≤ dst ∨ dst + 32 ≤ src) :
    ∃ s', RunsWithin regions Prog.image s s' 8 ∧
      s'.pc = pcOf (idx + 8) ∧
      read256Int s' dst = read256Int s src ∧
      MemEqOutside s s' dst (dst + 32) ∧
      RegsEqExcept s s' [rTmp] := by
  have hlts := hsrc.hlt; have hltd := hdst.hlt
  have hne_sd : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → BitVec.ofNat 64 (src + a) ≠ BitVec.ofNat 64 (dst + b) := by
    intro a b ha hb h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have hne_dd : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b → BitVec.ofNat 64 (dst + a) ≠ BitVec.ofNat 64 (dst + b) := by
    intro a b ha hb hab h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  rcases step_ld (hf0 s hpc) hpc (by rw [hsrc_r, bv64_add_zero]; exact (hsrc.acc0).1)
    (by rw [hsrc_r, bv64_add_zero]; exact (hsrc.acc0).2 false)
    with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hdst1 : s1.getReg rDst = BitVec.ofNat 64 dst := by rw [hfr1 rDst (by simpa using hnd.symm), hdst_r]
  rcases step_sd (hf1 s1 hpc1) hpc1 (by rw [hdst1, bv64_add_zero]; exact (hdst.acc0).1)
    (by rw [hdst1, bv64_add_zero]; exact (hdst.acc0).2 true)
    with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
  rw [hdst1, bv64_add_zero, hrd1 hnt, hsrc_r, bv64_add_zero] at hm2_eq
  rw [hdst1, bv64_add_zero] at hm2_ne
  have hsrc2 : s2.getReg rSrc = BitVec.ofNat 64 src := by rw [hreg2, hfr1 rSrc (by simpa using hns.symm), hsrc_r]
  rcases step_ld (hf2 s2 hpc2) hpc2 (by rw [hsrc2, bv64_add_off src 8 _ rfl]; exact (hsrc.acc8).1)
    (by rw [hsrc2, bv64_add_off src 8 _ rfl]; exact (hsrc.acc8).2 false)
    with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hdst3 : s3.getReg rDst = BitVec.ofNat 64 dst := by rw [hfr3 rDst (by simpa using hnd.symm), hreg2, hdst1]
  rcases step_sd (hf3 s3 hpc3) hpc3 (by rw [hdst3, bv64_add_off dst 8 _ rfl]; exact (hdst.acc8).1)
    (by rw [hdst3, bv64_add_off dst 8 _ rfl]; exact (hdst.acc8).2 true)
    with ⟨s4, hr4, hpc4, hm4_eq, hm4_ne, hreg4⟩
  rw [hdst3, bv64_add_off dst 8 _ rfl, hrd3 hnt, hsrc2, bv64_add_off src 8 _ rfl] at hm4_eq
  rw [hdst3, bv64_add_off dst 8 _ rfl] at hm4_ne
  have hsrc4 : s4.getReg rSrc = BitVec.ofNat 64 src := by rw [hreg4, hfr3 rSrc (by simpa using hns.symm), hsrc2]
  rcases step_ld (hf4 s4 hpc4) hpc4 (by rw [hsrc4, bv64_add_off src 16 _ rfl]; exact (hsrc.acc16).1)
    (by rw [hsrc4, bv64_add_off src 16 _ rfl]; exact (hsrc.acc16).2 false)
    with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hdst5 : s5.getReg rDst = BitVec.ofNat 64 dst := by rw [hfr5 rDst (by simpa using hnd.symm), hreg4, hdst3]
  rcases step_sd (hf5 s5 hpc5) hpc5 (by rw [hdst5, bv64_add_off dst 16 _ rfl]; exact (hdst.acc16).1)
    (by rw [hdst5, bv64_add_off dst 16 _ rfl]; exact (hdst.acc16).2 true)
    with ⟨s6, hr6, hpc6, hm6_eq, hm6_ne, hreg6⟩
  rw [hdst5, bv64_add_off dst 16 _ rfl, hrd5 hnt, hsrc4, bv64_add_off src 16 _ rfl] at hm6_eq
  rw [hdst5, bv64_add_off dst 16 _ rfl] at hm6_ne
  have hsrc6 : s6.getReg rSrc = BitVec.ofNat 64 src := by rw [hreg6, hfr5 rSrc (by simpa using hns.symm), hsrc4]
  rcases step_ld (hf6 s6 hpc6) hpc6 (by rw [hsrc6, bv64_add_off src 24 _ rfl]; exact (hsrc.acc24).1)
    (by rw [hsrc6, bv64_add_off src 24 _ rfl]; exact (hsrc.acc24).2 false)
    with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have hdst7 : s7.getReg rDst = BitVec.ofNat 64 dst := by rw [hfr7 rDst (by simpa using hnd.symm), hreg6, hdst5]
  rcases step_sd (hf7 s7 hpc7) hpc7 (by rw [hdst7, bv64_add_off dst 24 _ rfl]; exact (hdst.acc24).1)
    (by rw [hdst7, bv64_add_off dst 24 _ rfl]; exact (hdst.acc24).2 true)
    with ⟨s8, hr8, hpc8, hm8_eq, hm8_ne, hreg8⟩
  rw [hdst7, bv64_add_off dst 24 _ rfl, hrd7 hnt, hsrc6, bv64_add_off src 24 _ rfl] at hm8_eq
  rw [hdst7, bv64_add_off dst 24 _ rfl] at hm8_ne
  refine ⟨s8, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7 |>.thenDo hr8).mono (by decide),
    by simpa only [Nat.add_assoc] using hpc8, ?_, ?_, ?_⟩
  · unfold read256Int read256Bv read256Nat
    have hg0 : s8.getMem (BitVec.ofNat 64 dst) = s.getMem (BitVec.ofNat 64 src) := by
      rw [hm8_ne _ (by simpa using hne_dd 0 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm7]; change s6.getMem _ = _
      rw [hm6_ne _ (by simpa using hne_dd 0 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_ne _ (by simpa using hne_dd 0 8 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm3]; change s2.getMem _ = _
      exact hm2_eq
    have hg1 : s8.getMem (BitVec.ofNat 64 (dst + 8)) = s.getMem (BitVec.ofNat 64 (src + 8)) := by
      rw [hm8_ne _ (hne_dd 8 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm7]; change s6.getMem _ = _
      rw [hm6_ne _ (hne_dd 8 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_eq, hm2_ne _ (by simpa using hne_sd 8 0 (by omega) (by omega))]
      simp only [MachineState.getMem, hm1]
    have hg2 : s8.getMem (BitVec.ofNat 64 (dst + 16)) = s.getMem (BitVec.ofNat 64 (src + 16)) := by
      rw [hm8_ne _ (hne_dd 16 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm7]; change s6.getMem _ = _
      rw [hm6_eq, hm4_ne _ (hne_sd 16 8 (by omega) (by omega))]
      simp only [MachineState.getMem, hm3]; change s2.getMem _ = _
      rw [hm2_ne _ (by simpa using hne_sd 16 0 (by omega) (by omega))]
      simp only [MachineState.getMem, hm1]
    have hg3 : s8.getMem (BitVec.ofNat 64 (dst + 24)) = s.getMem (BitVec.ofNat 64 (src + 24)) := by
      rw [hm8_eq, hm6_ne _ (hne_sd 24 16 (by omega) (by omega))]
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_ne _ (hne_sd 24 8 (by omega) (by omega))]
      simp only [MachineState.getMem, hm3]; change s2.getMem _ = _
      rw [hm2_ne _ (by simpa using hne_sd 24 0 (by omega) (by omega))]
      simp only [MachineState.getMem, hm1]
    rw [hg0, hg1, hg2, hg3]
  · intro a ha
    have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (dst + d) := by
      intro d hd h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hna0 : a ≠ BitVec.ofNat 64 dst := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    rw [hm8_ne a (hna 24 (by omega))]; simp only [MachineState.getMem, hm7]; change s6.getMem a = _
    rw [hm6_ne a (hna 16 (by omega))]; simp only [MachineState.getMem, hm5]; change s4.getMem a = _
    rw [hm4_ne a (hna 8 (by omega))]; simp only [MachineState.getMem, hm3]; change s2.getMem a = _
    rw [hm2_ne a hna0]; simp only [MachineState.getMem, hm1]
  · intro r hr
    rw [hreg8, hfr7 r hr, hreg6, hfr5 r hr, hreg4, hfr3 r hr, hreg2, hfr1 r hr]

/-! ## Stage 0: Prologue and Input Matrix Load (indices `0..20`) -/

private theorem load_c_loop {regions : MemoryRegions} {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {basis : Matrix (Fin k) (Fin k) Int} {inBase outBase s0 r : Nat}
    (hlay : ValidScratch regions s0)
    (hin_base : regions.input.1 = inBase)
    (hin_sz : 8 * (1 + k * k) ≤ regions.input.2)
    (hin_al : inBase % 8 = 0)
    (hin_lt : inBase + 8 * (1 + k * k) ≤ s0)
    (hr_lt : r < k)
    (rem : Nat) :
    ∀ {s : State} (c : Nat),
      c + rem = k → 1 ≤ rem →
      s.pc = pcOf 6 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c)) →
      (∀ r' : Fin k, ∀ c' : Fin k,
        s.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c')) →
      ∃ s', RunsWithin regions Prog.image s s' (9 * rem) ∧
        s'.pc = pcOf 15 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x5 = BitVec.ofNat 64 r ∧
        s'.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + k)) ∧
        (∀ c' : Fin k, c ≤ c'.val →
          s'.getMem (BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r)) = BitVec.ofInt 64 (basis ⟨r, hr_lt⟩ c')) ∧
        (∀ a : Word, (∀ c' : Fin k, c ≤ c'.val → a ≠ BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r)) →
          s'.getMem a = s.getMem a) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro s c hcr _ hpc hs0 hs1 hs2 ht0 ht2 ht1 hin_mem
    have hc_lt : c < k := by omega
    have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
    have hidx_lt : 1 + k * r + c < 1 + k * k := by
      have : k * r + k ≤ k * k := by
        have := Nat.mul_le_mul_left k (show r + 1 ≤ k by omega)
        rwa [Nat.mul_succ] at this
      omega
    have hin_acc : accessValid (BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c))) 8 = true ∧
        regions.permits Prog.image (BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c))).toNat 8 false = true := by
      have hsum : inBase + 8 * (1 + k * r + c) < 2 ^ 64 := by unfold Prog.SCRATCH_BYTES at hs0_lt; omega
      have hto : (BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c))).toNat = inBase + 8 * (1 + k * r + c) := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsum
      refine ⟨?_, ?_⟩
      · simp only [accessValid, rangeValid, MEMORY_BYTES, hto, Bool.and_eq_true, decide_eq_true_eq]
        unfold Prog.SCRATCH_BYTES at hs0_lt; omega
      · simp only [MemoryRegions.permits, regionContains, hin_base, hto, Bool.or_eq_true, decide_eq_true_eq]
        left; left; left; omega
    -- 6: ld t3, 0(t1)
    rcases step_ld (Prog.f_6 s hpc) hpc (by rw [ht1, bv64_add_zero]; exact hin_acc.1)
      (by rw [ht1, bv64_add_zero]; exact hin_acc.2)
      with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht3_1 : s1.getReg .x28 = BitVec.ofInt 64 (basis ⟨r, hr_lt⟩ ⟨c, hc_lt⟩) := by
      rw [hrd1 (by decide), ht1, bv64_add_zero]; exact hin_mem ⟨r, hr_lt⟩ ⟨c, hc_lt⟩
    -- 7: addi t1, t1, 8
    rcases step_addi (regions := regions) (Prog.f_7 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have ht1_2 : s2.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + (c + 1))) := by
      rw [hrd2 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_off _ 8 _ rfl]
      congr 1
    -- 8: slli t4, t2, 5
    rcases step_slli (regions := regions) (Prog.f_8 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht4_3 : s3.getReg .x29 = BitVec.ofNat 64 (32 * c) := by
      rw [hrd3 (by decide), hfr2 .x7 (by decide), hfr1 .x7 (by decide), ht2]
      have hsh := bv64_shl_nat c 5 (by omega)
      simpa [Nat.mul_comm] using hsh
    -- 9: slli t5, t0, 3
    rcases step_slli (regions := regions) (Prog.f_9 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ht5_4 : s4.getReg .x30 = BitVec.ofNat 64 (8 * r) := by
      rw [hrd4 (by decide), hfr3 .x5 (by decide), hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0]
      have hsh := bv64_shl_nat r 3 (by omega)
      simpa [Nat.mul_comm] using hsh
    -- 10: add t4, t4, t5
    rcases step_add (regions := regions) (Prog.f_10 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht4_5 : s5.getReg .x29 = BitVec.ofNat 64 (32 * c + 8 * r) := by
      rw [hrd5 (by decide), hfr4 .x29 (by decide), ht4_3, ht5_4, bv64_add_nat]
    -- 11: add t4, t4, s0
    rcases step_add (regions := regions) (Prog.f_11 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have hs0_5 : s5.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hfr5 .x8 (by decide), hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0]
    have ht4_6 : s6.getReg .x29 = BitVec.ofNat 64 (s0 + 32 * c + 8 * r) := by
      rw [hrd6 (by decide), ht4_5, hs0_5, bv64_add_nat]; congr 1; omega
    -- 12: sd t3, 0(t4)
    have hscr_acc := scratch_access_ok (image := Prog.image) hlay (off := 32 * c + 8 * r) (by omega)
      (by unfold Prog.SCRATCH_BYTES; omega)
    rw [show s0 + (32 * c + 8 * r) = s0 + 32 * c + 8 * r by omega] at hscr_acc
    rcases step_sd (Prog.f_12 s6 hpc6) hpc6
      (by rw [ht4_6, bv64_add_zero]; exact hscr_acc.1)
      (by rw [ht4_6, bv64_add_zero]; exact hscr_acc.2 true)
      with ⟨s7, hr7, hpc7, hm7_eq, hm7_ne, hreg7⟩
    have ht3_6 : s6.getReg .x28 = BitVec.ofInt 64 (basis ⟨r, hr_lt⟩ ⟨c, hc_lt⟩) := by
      rw [hfr6 .x28 (by decide), hfr5 .x28 (by decide), hfr4 .x28 (by decide), hfr3 .x28 (by decide), hfr2 .x28 (by decide), ht3_1]
    rw [ht4_6, bv64_add_zero, ht3_6] at hm7_eq
    rw [ht4_6, bv64_add_zero] at hm7_ne
    have hmem6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    -- 13: addi t2, t2, 1
    rcases step_addi (regions := regions) (Prog.f_13 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    have ht2_8 : s8.getReg .x7 = BitVec.ofNat 64 (c + 1) := by
      rw [hrd8 (by decide), hreg7, hfr6 .x7 (by decide), hfr5 .x7 (by decide), hfr4 .x7 (by decide),
          hfr3 .x7 (by decide), hfr2 .x7 (by decide), hfr1 .x7 (by decide), ht2, bv64_add_one]
    have hs1_8 : s8.getReg .x9 = BitVec.ofNat 64 k := by
      rw [hfr8 .x9 (by decide), hreg7, hfr6 .x9 (by decide), hfr5 .x9 (by decide), hfr4 .x9 (by decide),
          hfr3 .x9 (by decide), hfr2 .x9 (by decide), hfr1 .x9 (by decide), hs1]
    have hs0_8 : s8.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hfr8 .x8 (by decide), hreg7, hfr6 .x8 (by decide), hs0_5]
    have hs2_8 : s8.getReg .x18 = BitVec.ofNat 64 outBase := by
      rw [hfr8 .x18 (by decide), hreg7, hfr6 .x18 (by decide), hfr5 .x18 (by decide), hfr4 .x18 (by decide),
          hfr3 .x18 (by decide), hfr2 .x18 (by decide), hfr1 .x18 (by decide), hs2]
    have ht0_8 : s8.getReg .x5 = BitVec.ofNat 64 r := by
      rw [hfr8 .x5 (by decide), hreg7, hfr6 .x5 (by decide), hfr5 .x5 (by decide), hfr4 .x5 (by decide),
          hfr3 .x5 (by decide), hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0]
    have ht1_8 : s8.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + (c + 1))) := by
      rw [hfr8 .x6 (by decide), hreg7, hfr6 .x6 (by decide), hfr5 .x6 (by decide), hfr4 .x6 (by decide),
          hfr3 .x6 (by decide), ht1_2]
    have hrun8 : RunsWithin regions Prog.image s s8 8 :=
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7 |>.thenDo hr8).mono (by decide)
    -- 14: blt t2, s1, load_c
    cases m with
    | zero =>
      have hck : c + 1 = k := by omega
      have hge : BitVec.slt (s8.getReg .x7) (s8.getReg .x9) = false := by
        rw [ht2_8, hs1_8, bv64_slt_ofNat_iff (c + 1) k (by omega) (by omega)]; simp [hck]
      rcases step_blt_false (regions := regions) (Prog.f_14 s8 hpc8) hpc8 hge with ⟨s9, hr9, hpc9, hm9, hreg9⟩
      refine ⟨s9, (hrun8.thenDo hr9).mono (by decide), hpc9,
        by rw [hreg9, hs0_8], by rw [hreg9, hs1_8], by rw [hreg9, hs2_8], by rw [hreg9, ht0_8],
        by rw [hreg9, ht1_8, hck], ?_, ?_⟩
      · intro c' hc'
        have hc'lt := c'.isLt
        have hc'eq : c' = ⟨c, hc_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hc'eq]
        simp only [MachineState.getMem, hm9, hm8]; exact hm7_eq
      · intro a ha
        have hne : a ≠ BitVec.ofNat 64 (s0 + 32 * c + 8 * r) := ha ⟨c, hc_lt⟩ le_rfl
        simp only [MachineState.getMem, hm9, hm8]; change s7.getMem a = _
        rw [hm7_ne a hne]; simp only [MachineState.getMem, hmem6]
    | succ m' =>
      have hlt_c : c + 1 < k := by omega
      have hlt_bv : BitVec.slt (s8.getReg .x7) (s8.getReg .x9) = true := by
        rw [ht2_8, hs1_8, bv64_slt_ofNat_iff (c + 1) k (by omega) (by omega)]; simp [hlt_c]
      rcases step_blt_true (regions := regions) (target := 6) (Prog.f_14 s8 hpc8) hpc8 hlt_bv (by decide)
        with ⟨s9, hr9, hpc9, hm9, hreg9⟩
      have hin9 : ∀ r' : Fin k, ∀ c' : Fin k,
          s9.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c') := by
        intro r' c'
        have hne : BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val)) ≠ BitVec.ofNat 64 (s0 + 32 * c + 8 * r) := by
          intro h; have := congrArg BitVec.toNat h
          have hi' : 1 + k * r'.val + c'.val < 1 + k * k := by
            have := Nat.mul_le_mul_left k (show r'.val + 1 ≤ k by omega)
            rw [Nat.mul_succ] at this; omega
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
              Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this
          omega
        simp only [MachineState.getMem, hm9, hm8]; change s7.getMem _ = _
        rw [hm7_ne _ hne]; simp only [MachineState.getMem, hmem6]; exact hin_mem r' c'
      rcases ih (c + 1) (by omega) (by omega) hpc9
        (by rw [hreg9, hs0_8]) (by rw [hreg9, hs1_8]) (by rw [hreg9, hs2_8])
        (by rw [hreg9, ht0_8]) (by rw [hreg9, ht2_8]) (by rw [hreg9, ht1_8]) hin9
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, ht0f, ht1f, hwf, hpresf⟩
      refine ⟨sf, ((hrun8.thenDo hr9).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, ht0f, ht1f, ?_, ?_⟩
      · intro c' hc'
        by_cases hceq : c'.val = c
        · have hc'eq : c' = ⟨c, hc_lt⟩ := Fin.ext hceq
          subst hc'eq
          have hne_later : ∀ c'' : Fin k, c + 1 ≤ c''.val →
              BitVec.ofNat 64 (s0 + 32 * c + 8 * r) ≠ BitVec.ofNat 64 (s0 + 32 * c''.val + 8 * r) := by
            intro c'' hc'' h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
                Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
          rw [hpresf _ hne_later]; simp only [MachineState.getMem, hm9, hm8]; exact hm7_eq
        · exact hwf c' (by omega)
      · intro a ha
        rw [hpresf a (fun c' hc' => ha c' (by omega))]
        simp only [MachineState.getMem, hm9, hm8]; change s7.getMem a = _
        rw [hm7_ne a (ha ⟨c, hc_lt⟩ le_rfl)]; simp only [MachineState.getMem, hmem6]

private theorem load_r_loop {regions : MemoryRegions} {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {basis : Matrix (Fin k) (Fin k) Int} {inBase outBase s0 : Nat}
    (hlay : ValidScratch regions s0)
    (hin_base : regions.input.1 = inBase)
    (hin_sz : 8 * (1 + k * k) ≤ regions.input.2)
    (hin_al : inBase % 8 = 0)
    (hin_lt : inBase + 8 * (1 + k * k) ≤ s0)
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      r + rem = k → 1 ≤ rem →
      s.pc = pcOf 5 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r)) →
      (∀ r' : Fin k, ∀ c' : Fin k,
        s.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c')) →
      ∃ s', RunsWithin regions Prog.image s s' ((9 * k + 3) * rem) ∧
        s'.pc = pcOf 17 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        (∀ r' : Fin k, ∀ c' : Fin k, r ≤ r'.val →
          s'.getMem (BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r'.val)) = BitVec.ofInt 64 (basis r' c')) ∧
        (∀ a : Word, (∀ r' : Fin k, ∀ c' : Fin k, r ≤ r'.val → a ≠ BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r'.val)) →
          s'.getMem a = s.getMem a) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro s r hrr _ hpc hs0 hs1 hs2 ht0 ht1 hin_mem
    have hr_lt : r < k := by omega
    have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
    -- 5: addi t2, zero, 0
    rcases step_addi (regions := regions) (Prog.f_5 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht2_1 : s1.getReg .x7 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
    rcases load_c_loop hk1 hk4 hlay hin_base hin_sz hin_al hin_lt hr_lt k 0 (by omega) hk1 hpc1
      (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
      (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x5 (by decide), ht0])
      ht2_1 (by rw [hfr1 .x6 (by decide), ht1]; congr 1)
      (fun r' c' => by simp only [MachineState.getMem, hm1]; exact hin_mem r' c')
      with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, ht0_2, ht1_2, hw2, hpres2⟩
    -- 15: addi t0, t0, 1
    rcases step_addi (regions := regions) (Prog.f_15 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (r + 1) := by rw [hrd3 (by decide), ht0_2, bv64_add_one]
    have hs1_3 : s3.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr3 .x9 (by decide), hs1_2]
    have hs0_3 : s3.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr3 .x8 (by decide), hs0_2]
    have hs2_3 : s3.getReg .x18 = BitVec.ofNat 64 outBase := by rw [hfr3 .x18 (by decide), hs2_2]
    have ht1_3 : s3.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * (r + 1))) := by
      rw [hfr3 .x6 (by decide), ht1_2]; congr 1; rw [Nat.mul_succ]; omega
    cases m with
    | zero =>
      have hrk : r + 1 = k := by omega
      have hge : BitVec.slt (s3.getReg .x5) (s3.getReg .x9) = false := by
        rw [ht0_3, hs1_3, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [hrk]
      rcases step_blt_false (regions := regions) (Prog.f_16 s3 hpc3) hpc3 hge with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      refine ⟨s4, (((hr1.thenDo hr2).thenDo hr3).thenDo hr4).mono (Nat.le_of_eq (by ring)), hpc4,
        by rw [hreg4, hs0_3], by rw [hreg4, hs1_3], by rw [hreg4, hs2_3], ?_, ?_⟩
      · intro r' c' hr'
        have hr'lt := r'.isLt
        have hr'eq : r' = ⟨r, hr_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hr'eq]
        simp only [MachineState.getMem, hm4, hm3]; exact hw2 c' (Nat.zero_le _)
      · intro a ha
        simp only [MachineState.getMem, hm4, hm3]; change s2.getMem a = _
        rw [hpres2 a (fun c' _ => ha ⟨r, hr_lt⟩ c' le_rfl)]
        simp only [MachineState.getMem, hm1]
    | succ m' =>
      have hlt_r : r + 1 < k := by omega
      have hlt_bv : BitVec.slt (s3.getReg .x5) (s3.getReg .x9) = true := by
        rw [ht0_3, hs1_3, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [hlt_r]
      rcases step_blt_true (regions := regions) (target := 5) (Prog.f_16 s3 hpc3) hpc3 hlt_bv (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hin4 : ∀ r' : Fin k, ∀ c' : Fin k,
          s4.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c') := by
        intro r' c'
        simp only [MachineState.getMem, hm4, hm3]; change s2.getMem _ = _
        rw [hpres2 _ (fun c'' _ h => by
          have := congrArg BitVec.toNat h
          have hi' : 1 + k * r'.val + c'.val < 1 + k * k := by
            have := Nat.mul_le_mul_left k (show r'.val + 1 ≤ k by omega)
            rw [Nat.mul_succ] at this; omega
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
              Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega)]
        simp only [MachineState.getMem, hm1]; exact hin_mem r' c'
      rcases ih (r + 1) (by omega) (by omega) hpc4
        (by rw [hreg4, hs0_3]) (by rw [hreg4, hs1_3]) (by rw [hreg4, hs2_3])
        (by rw [hreg4, ht0_3]) (by rw [hreg4, ht1_3]) hin4
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hwf, hpresf⟩
      refine ⟨sf, ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, ?_, ?_⟩
      · intro r' c' hr'
        by_cases hreq : r'.val = r
        · have hr'eq : r' = ⟨r, hr_lt⟩ := Fin.ext hreq
          subst hr'eq
          rw [hpresf _ (fun r'' c'' hr'' h => by
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
                Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega)]
          simp only [MachineState.getMem, hm4, hm3]; exact hw2 c' (Nat.zero_le _)
        · exact hwf r' c' (by omega)
      · intro a ha
        rw [hpresf a (fun r' c' hr' => ha r' c' (by omega))]
        simp only [MachineState.getMem, hm4, hm3]; change s2.getMem a = _
        rw [hpres2 a (fun c' _ => ha ⟨r, hr_lt⟩ c' le_rfl)]
        simp only [MachineState.getMem, hm1]

/-- Stage 0: Prologue + input load (`0..20`), branching to `416` if `k = 1` or `21` if `2 ≤ k`. -/
theorem spec_prologue_load {regions : MemoryRegions} {s : State} {k : Nat}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {basis : Matrix (Fin k) (Fin k) Int}
    {inBase outBase s0 : Nat}
    (hlay : ValidScratch regions s0)
    (hin_base : regions.input.1 = inBase)
    (hin_sz : 8 * (1 + k * k) ≤ regions.input.2)
    (hin_al : inBase % 8 = 0)
    (hin_lt : inBase + 8 * (1 + k * k) ≤ s0)
    (hpc : s.pc = pcOf 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 inBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 k)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 s0)
    (hin_mem : ∀ r' : Fin k, ∀ c' : Fin k,
      s.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c'))
    (hscr_zero : ∀ off : Nat, off < Prog.SCRATCH_BYTES → s.getMem (BitVec.ofNat 64 (s0 + off)) = 0#64) :
    (k = 1 → ∃ s', RunsWithin regions Prog.image s s' 200 ∧ s'.pc = pcOf Prog.L_write_b0_out ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BasisInMem s' s0 (embedBasis hk4 basis) ∧
      MemEqOutside s s' s0 (s0 + Prog.SCRATCH_BYTES)) ∧
    (2 ≤ k → ∃ s', RunsWithin regions Prog.image s s' 200 ∧ s'.pc = pcOf Prog.L_lll_loop ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 1 ∧
      BasisInMem s' s0 (embedBasis hk4 basis) ∧
      read256Int s' (dAddr s0 0) = 1 ∧
      MemEqOutside s s' s0 (s0 + Prog.SCRATCH_BYTES)) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  -- 0..4: s0 = a5, s1 = a2, s2 = a1, t1 = a0 + 8, t0 = 0
  rcases step_addi (regions := regions) (Prog.f_0 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hs0_1 : s1.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hrd1 (by decide), ha5, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_1 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hs1_2 : s2.getReg .x9 = BitVec.ofNat 64 k := by rw [hrd2 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_2 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hs2_3 : s3.getReg .x18 = BitVec.ofNat 64 outBase := by
    rw [hrd3 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_3 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht1_4 : s4.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * 0)) := by
    rw [hrd4 (by decide), hfr3 .x10 (by decide), hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0, bv64_add_off inBase 8 _ rfl]
    congr 1
  rcases step_addi (regions := regions) (Prog.f_4 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have ht0_5 : s5.getReg .x5 = BitVec.ofNat 64 0 := by rw [hrd5 (by decide), getReg_x0]; rfl
  have hm50 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hs0_5 : s5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr5 .x8 (by decide), hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hs0_1]
  have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr5 .x9 (by decide), hfr4 .x9 (by decide), hfr3 .x9 (by decide), hs1_2]
  have hs2_5 : s5.getReg .x18 = BitVec.ofNat 64 outBase := by
    rw [hfr5 .x18 (by decide), hfr4 .x18 (by decide), hs2_3]
  have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 (inBase + 8 * (1 + k * 0)) := by
    rw [hfr5 .x6 (by decide), ht1_4]
  rcases load_r_loop hk1 hk4 hlay hin_base hin_sz hin_al hin_lt k 0 (by omega) hk1 hpc5
    hs0_5 hs1_5 hs2_5 ht0_5 ht1_5 (fun r' c' => by simp only [MachineState.getMem, hm50]; exact hin_mem r' c')
    with ⟨s6, hr6, hpc6, hs0_6, hs1_6, hs2_6, hw6, hpres6⟩
  have hB6 : BasisInMem s6 s0 (embedBasis hk4 basis) := by
    intro j r
    by_cases hj : j.val < k
    · by_cases hr : r.val < k
      · simp only [embedBasis, hj, hr, ↓reduceDIte]
        exact hw6 ⟨r.val, hr⟩ ⟨j.val, hj⟩ (Nat.zero_le _)
      · simp only [embedBasis, hj, hr, ↓reduceDIte]
        rw [hpres6 _ (fun r' c' _ h => by
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
              Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega)]
        simp only [MachineState.getMem, hm50]
        rw [show s0 + 32 * j.val + 8 * r.val = s0 + (32 * j.val + 8 * r.val) by omega]
        exact hscr_zero _ (by unfold Prog.SCRATCH_BYTES; omega)
    · simp only [embedBasis, hj, ↓reduceDIte]
      rw [hpres6 _ (fun r' c' _ h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
            Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega)]
      simp only [MachineState.getMem, hm50]
      rw [show s0 + 32 * j.val + 8 * r.val = s0 + (32 * j.val + 8 * r.val) by omega]
      exact hscr_zero _ (by unfold Prog.SCRATCH_BYTES; omega)
  have hmo6 : MemEqOutside s s6 s0 (s0 + 128) := by
    intro a ha
    rw [hpres6 a (fun r' c' _ h => by
      subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega)]
    simp only [MachineState.getMem, hm50]
  -- 17: addi t0, zero, 1
  rcases step_addi (regions := regions) (Prog.f_17 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have ht0_7 : s7.getReg .x5 = 1#64 := by rw [hrd7 (by decide), getReg_x0]; rfl
  have hs0_7 : s7.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr7 .x8 (by decide), hs0_6]
  have hs1_7 : s7.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr7 .x9 (by decide), hs1_6]
  have hs2_7 : s7.getReg .x18 = BitVec.ofNat 64 outBase := by rw [hfr7 .x18 (by decide), hs2_6]
  have hkk_le : (9 * k + 3) * k ≤ 156 := by interval_cases k <;> decide
  have hrun7 : RunsWithin regions Prog.image s s7 (5 + (9 * k + 3) * k + 1) :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7).mono (by omega)
  constructor
  · intro hk_eq
    rcases step_beq_true (regions := regions) (target := Prog.L_write_b0_out) (Prog.f_18 s7 hpc7) hpc7
      (by rw [hs1_7, ht0_7, hk_eq]) (by decide)
      with ⟨s8, hr8, hpc8, hm8, hreg8⟩
    refine ⟨s8, (hrun7.thenDo hr8).mono (by omega), hpc8,
      by rw [hreg8, hs0_7], by rw [hreg8, hs1_7], by rw [hreg8, hs2_7], ?_, ?_⟩
    · intro j r; simp only [MachineState.getMem, hm8, hm7]; exact hB6 j r
    · exact (hmo6.widen le_rfl (by unfold Prog.SCRATCH_BYTES; omega)).trans (MemEqOutside.of_eq (hm8.trans hm7) _ _)
  · intro hk2
    have hne1 : BitVec.ofNat 64 k ≠ 1#64 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    rcases step_beq_false (regions := regions) (Prog.f_18 s7 hpc7) hpc7 (by rw [hs1_7, ht0_7]; exact hne1)
      with ⟨s8, hr8, hpc8, hm8, hreg8⟩
    have hd0_slot := dSlot hlay (p := 0) (by decide)
    rcases step_sd (Prog.f_19 s8 hpc8) hpc8
      (by rw [hreg8, hs0_7, bv64_add_off s0 640 _ rfl]; exact (hd0_slot.acc0).1)
      (by rw [hreg8, hs0_7, bv64_add_off s0 640 _ rfl]; exact (hd0_slot.acc0).2 true)
      with ⟨s9, hr9, hpc9, hm9_eq, hm9_ne, hreg9⟩
    rw [hreg8, hs0_7, bv64_add_off s0 640 _ rfl, hreg8, ht0_7] at hm9_eq
    rw [hreg8, hs0_7, bv64_add_off s0 640 _ rfl] at hm9_ne
    rcases step_addi (regions := regions) (Prog.f_20 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    have hs3_10 : s10.getReg .x19 = BitVec.ofNat 64 1 := by rw [hrd10 (by decide), getReg_x0]; rfl
    have hmo10 : MemEqOutside s s10 s0 (s0 + Prog.SCRATCH_BYTES) := by
      intro a ha
      have hne640 : a ≠ BitVec.ofNat 64 (s0 + 640) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha
        unfold Prog.SCRATCH_BYTES at ha; omega
      simp only [MachineState.getMem, hm10]; change s9.getMem a = _
      rw [hm9_ne a hne640]; simp only [MachineState.getMem, hm8, hm7]
      exact hmo6 a (by unfold Prog.SCRATCH_BYTES at ha; omega)
    refine ⟨s10, (hrun7.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10).mono (by omega), hpc10,
      by rw [hfr10 .x8 (by decide), hreg9, hreg8, hs0_7],
      by rw [hfr10 .x9 (by decide), hreg9, hreg8, hs1_7],
      by rw [hfr10 .x18 (by decide), hreg9, hreg8, hs2_7],
      hs3_10, ?_, ?_, hmo10⟩
    · intro j r
      have hne640 : BitVec.ofNat 64 (s0 + 32 * j.val + 8 * r.val) ≠ BitVec.ofNat 64 (s0 + 640) := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
            Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
      simp only [MachineState.getMem, hm10]; change s9.getMem _ = _
      rw [hm9_ne _ hne640]; simp only [MachineState.getMem, hm8, hm7]; exact hB6 j r
    · have hg0 : s10.getMem (BitVec.ofNat 64 (dAddr s0 0)) = 1#64 := by
        unfold dAddr; simp only [Nat.mul_zero, Nat.add_zero, MachineState.getMem, hm10]; exact hm9_eq
      have hg_hi : ∀ d, d ∈ [8, 16, 24] → s10.getMem (BitVec.ofNat 64 (dAddr s0 0 + d)) = 0#64 := by
        intro d hd; have hd_rng : 8 ≤ d ∧ d ≤ 24 := by simp at hd; omega
        unfold dAddr; simp only [Nat.mul_zero, Nat.add_zero, MachineState.getMem, hm10]; change s9.getMem _ = _
        have hne : BitVec.ofNat 64 (s0 + 640 + d) ≠ BitVec.ofNat 64 (s0 + 640) := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
              Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
        rw [hm9_ne _ hne]; simp only [MachineState.getMem, hm8, hm7]; change s6.getMem _ = _
        rw [hmo6 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]; omega))]
        rw [show s0 + 640 + d = s0 + (640 + d) by omega]
        exact hscr_zero _ (by unfold Prog.SCRATCH_BYTES; omega)
      have hbv : read256Bv s10 (dAddr s0 0) = BitVec.ofInt 256 1 := by
        apply BitVec.eq_of_toNat_eq; rw [read256Bv_toNat]; unfold read256Nat
        rw [hg0, hg_hi 8 (by decide), hg_hi 16 (by decide), hg_hi 24 (by decide)]; rfl
      exact read256Int_eq_of_ofInt hbv (by decide) (by decide)

/-! ## Stage 1: Exact Gram Matrix Computation (indices `22..56`) -/

private theorem step_gram_body {regions : MemoryRegions} {s : State}
    {s0 k outBase m i j : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0)
    (hi : i < 4) (hj : j < 4)
    (hBi : normSq4 (B ⟨i, hi⟩) ≤ 2 ^ 37) (hBj : normSq4 (B ⟨j, hj⟩) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 24)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 34 ∧
      s'.pc = pcOf 54 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 i ∧ s'.getReg .x21 = BitVec.ofNat 64 (j + 1) ∧
      read256Int s' (mAddr s0 i j) = gram B ⟨i, hi⟩ ⟨j, hj⟩ ∧
      MemEqOutside s s' (mAddr s0 i j) (mAddr s0 i j + 32) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hbi_slot := bSlot hlay hi
  have hbj_slot := bSlot hlay hj
  have hm_slot := mSlot hlay hi hj
  -- 24..27: t0 = s0 + 32*i, t1 = s0 + 32*j
  rcases step_slli (regions := regions) (Prog.f_24 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (32 * i) := by
    rw [hrd1 (by decide), hs4]; simpa [Nat.mul_comm] using bv64_shl_nat i 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_25 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * i) := by
    rw [hrd2 (by decide), ht0_1, hfr1 .x8 (by decide), hs0, bv64_add_nat]; congr 1; omega
  rcases step_slli (regions := regions) (Prog.f_26 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht1_3 : s3.getReg .x6 = BitVec.ofNat 64 (32 * j) := by
    rw [hrd3 (by decide), hfr2 .x21 (by decide), hfr1 .x21 (by decide), hs5]
    simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_27 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht1_4 : s4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hrd4 (by decide), ht1_3, hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0, bv64_add_nat]
    congr 1; omega
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * i) := by
    rw [hfr4 .x5 (by decide), hfr3 .x5 (by decide), ht0_2]
  have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hcs4 : PreservesSRegs s s4 :=
    ((((PreservesSRegs.refl s).step hfr1 (by decide)).step hfr2 (by decide)).step hfr3 (by decide)).step hfr4 (by decide)
  -- Helper to load B[i][r] and B[j][r]
  have hBi_mem : ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 32 * i + 8 * r.val)) = BitVec.ofInt 64 (B ⟨i, hi⟩ r) :=
    fun r => hB ⟨i, hi⟩ r
  have hBj_mem : ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * r.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ r) :=
    fun r => hB ⟨j, hj⟩ r
  -- 28..30: r = 0
  rcases step_ld (Prog.f_28 s4 hpc4) hpc4 (by rw [ht0_4, bv64_add_zero]; exact (hbi_slot.acc0).1)
    (by rw [ht0_4, bv64_add_zero]; exact (hbi_slot.acc0).2 false)
    with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have ht2_5 : s5.getReg .x7 = BitVec.ofInt 64 (B ⟨i, hi⟩ 0) := by
    rw [hrd5 (by decide), ht0_4, bv64_add_zero]; simp only [MachineState.getMem, hm40]
    exact hBi_mem 0
  rcases step_ld (Prog.f_29 s5 hpc5) hpc5 (by rw [hfr5 .x6 (by decide), ht1_4, bv64_add_zero]; exact (hbj_slot.acc0).1)
    (by rw [hfr5 .x6 (by decide), ht1_4, bv64_add_zero]; exact (hbj_slot.acc0).2 false)
    with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have ht3_6 : s6.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ 0) := by
    rw [hrd6 (by decide), hfr5 .x6 (by decide), ht1_4, bv64_add_zero]; simp only [MachineState.getMem, hm5, hm40]
    exact hBj_mem 0
  rcases step_mul (regions := regions) (Prog.f_30 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have ht4_7 : s7.getReg .x29 = BitVec.ofInt 64 (B ⟨i, hi⟩ 0 * B ⟨j, hj⟩ 0) := by
    rw [hrd7 (by decide), hfr6 .x7 (by decide), ht2_5, ht3_6, bv64_ofInt_mul]
  have ht0_7 : s7.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * i) := by
    rw [hfr7 .x5 (by decide), hfr6 .x5 (by decide), hfr5 .x5 (by decide), ht0_4]
  have ht1_7 : s7.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hfr7 .x6 (by decide), hfr6 .x6 (by decide), hfr5 .x6 (by decide), ht1_4]
  have hm70 : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans hm40))
  -- 31..34: r = 1
  rcases step_ld (Prog.f_31 s7 hpc7) hpc7 (by rw [ht0_7, bv64_add_off _ 8 _ rfl]; exact (hbi_slot.acc8).1)
    (by rw [ht0_7, bv64_add_off _ 8 _ rfl]; exact (hbi_slot.acc8).2 false)
    with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have ht2_8 : s8.getReg .x7 = BitVec.ofInt 64 (B ⟨i, hi⟩ 1) := by
    rw [hrd8 (by decide), ht0_7, bv64_add_off _ 8 _ rfl]; simp only [MachineState.getMem, hm70]; exact hBi_mem 1
  rcases step_ld (Prog.f_32 s8 hpc8) hpc8 (by rw [hfr8 .x6 (by decide), ht1_7, bv64_add_off _ 8 _ rfl]; exact (hbj_slot.acc8).1)
    (by rw [hfr8 .x6 (by decide), ht1_7, bv64_add_off _ 8 _ rfl]; exact (hbj_slot.acc8).2 false)
    with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
  have ht3_9 : s9.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ 1) := by
    rw [hrd9 (by decide), hfr8 .x6 (by decide), ht1_7, bv64_add_off _ 8 _ rfl]; simp only [MachineState.getMem, hm8, hm70]; exact hBj_mem 1
  rcases step_mul (regions := regions) (Prog.f_33 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  have ht5_10 : s10.getReg .x30 = BitVec.ofInt 64 (B ⟨i, hi⟩ 1 * B ⟨j, hj⟩ 1) := by
    rw [hrd10 (by decide), hfr9 .x7 (by decide), ht2_8, ht3_9, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_34 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  have ht4_11 : s11.getReg .x29 = BitVec.ofInt 64 (B ⟨i, hi⟩ 0 * B ⟨j, hj⟩ 0 + B ⟨i, hi⟩ 1 * B ⟨j, hj⟩ 1) := by
    rw [hrd11 (by decide), hfr10 .x29 (by decide), hfr9 .x29 (by decide), hfr8 .x29 (by decide), ht4_7, ht5_10, bv64_ofInt_add]
  have ht0_11 : s11.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * i) := by
    rw [hfr11 .x5 (by decide), hfr10 .x5 (by decide), hfr9 .x5 (by decide), hfr8 .x5 (by decide), ht0_7]
  have ht1_11 : s11.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hfr11 .x6 (by decide), hfr10 .x6 (by decide), hfr9 .x6 (by decide), hfr8 .x6 (by decide), ht1_7]
  have hm11_0 : s11.mem = s.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm70)))
  -- 35..38: r = 2
  rcases step_ld (Prog.f_35 s11 hpc11) hpc11 (by rw [ht0_11, bv64_add_off _ 16 _ rfl]; exact (hbi_slot.acc16).1)
    (by rw [ht0_11, bv64_add_off _ 16 _ rfl]; exact (hbi_slot.acc16).2 false)
    with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  have ht2_12 : s12.getReg .x7 = BitVec.ofInt 64 (B ⟨i, hi⟩ 2) := by
    rw [hrd12 (by decide), ht0_11, bv64_add_off _ 16 _ rfl]; simp only [MachineState.getMem, hm11_0]; exact hBi_mem 2
  rcases step_ld (Prog.f_36 s12 hpc12) hpc12 (by rw [hfr12 .x6 (by decide), ht1_11, bv64_add_off _ 16 _ rfl]; exact (hbj_slot.acc16).1)
    (by rw [hfr12 .x6 (by decide), ht1_11, bv64_add_off _ 16 _ rfl]; exact (hbj_slot.acc16).2 false)
    with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  have ht3_13 : s13.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ 2) := by
    rw [hrd13 (by decide), hfr12 .x6 (by decide), ht1_11, bv64_add_off _ 16 _ rfl]; simp only [MachineState.getMem, hm12, hm11_0]; exact hBj_mem 2
  rcases step_mul (regions := regions) (Prog.f_37 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
  have ht5_14 : s14.getReg .x30 = BitVec.ofInt 64 (B ⟨i, hi⟩ 2 * B ⟨j, hj⟩ 2) := by
    rw [hrd14 (by decide), hfr13 .x7 (by decide), ht2_12, ht3_13, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_38 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
  have ht4_15 : s15.getReg .x29 = BitVec.ofInt 64 (B ⟨i, hi⟩ 0 * B ⟨j, hj⟩ 0 + B ⟨i, hi⟩ 1 * B ⟨j, hj⟩ 1 + B ⟨i, hi⟩ 2 * B ⟨j, hj⟩ 2) := by
    rw [hrd15 (by decide), hfr14 .x29 (by decide), hfr13 .x29 (by decide), hfr12 .x29 (by decide), ht4_11, ht5_14, bv64_ofInt_add]
  have ht0_15 : s15.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * i) := by
    rw [hfr15 .x5 (by decide), hfr14 .x5 (by decide), hfr13 .x5 (by decide), hfr12 .x5 (by decide), ht0_11]
  have ht1_15 : s15.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hfr15 .x6 (by decide), hfr14 .x6 (by decide), hfr13 .x6 (by decide), hfr12 .x6 (by decide), ht1_11]
  have hm15_0 : s15.mem = s.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_0)))
  -- 39..42: r = 3
  rcases step_ld (Prog.f_39 s15 hpc15) hpc15 (by rw [ht0_15, bv64_add_off _ 24 _ rfl]; exact (hbi_slot.acc24).1)
    (by rw [ht0_15, bv64_add_off _ 24 _ rfl]; exact (hbi_slot.acc24).2 false)
    with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
  have ht2_16 : s16.getReg .x7 = BitVec.ofInt 64 (B ⟨i, hi⟩ 3) := by
    rw [hrd16 (by decide), ht0_15, bv64_add_off _ 24 _ rfl]; simp only [MachineState.getMem, hm15_0]; exact hBi_mem 3
  rcases step_ld (Prog.f_40 s16 hpc16) hpc16 (by rw [hfr16 .x6 (by decide), ht1_15, bv64_add_off _ 24 _ rfl]; exact (hbj_slot.acc24).1)
    (by rw [hfr16 .x6 (by decide), ht1_15, bv64_add_off _ 24 _ rfl]; exact (hbj_slot.acc24).2 false)
    with ⟨s17, hr17, hpc17, hm17, hrd17, hfr17⟩
  have ht3_17 : s17.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ 3) := by
    rw [hrd17 (by decide), hfr16 .x6 (by decide), ht1_15, bv64_add_off _ 24 _ rfl]; simp only [MachineState.getMem, hm16, hm15_0]; exact hBj_mem 3
  rcases step_mul (regions := regions) (Prog.f_41 s17 hpc17) hpc17 with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
  have ht5_18 : s18.getReg .x30 = BitVec.ofInt 64 (B ⟨i, hi⟩ 3 * B ⟨j, hj⟩ 3) := by
    rw [hrd18 (by decide), hfr17 .x7 (by decide), ht2_16, ht3_17, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_42 s18 hpc18) hpc18 with ⟨s19, hr19, hpc19, hm19, hrd19, hfr19⟩
  have ht4_19 : s19.getReg .x29 = BitVec.ofInt 64 (gram B ⟨i, hi⟩ ⟨j, hj⟩) := by
    rw [hrd19 (by decide), hfr18 .x29 (by decide), hfr17 .x29 (by decide), hfr16 .x29 (by decide), ht4_15, ht5_18, bv64_ofInt_add]
    rfl
  have hm19_0 : s19.mem = s.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15_0)))
  have hcs19 : PreservesSRegs s s19 :=
    hcs4 |>.step hfr5 (by decide) |>.step hfr6 (by decide) |>.step hfr7 (by decide)
         |>.step hfr8 (by decide) |>.step hfr9 (by decide) |>.step hfr10 (by decide) |>.step hfr11 (by decide)
         |>.step hfr12 (by decide) |>.step hfr13 (by decide) |>.step hfr14 (by decide) |>.step hfr15 (by decide)
         |>.step hfr16 (by decide) |>.step hfr17 (by decide) |>.step hfr18 (by decide) |>.step hfr19 (by decide)
  -- 43..48: t0 = mAddr s0 i j; t5 = t4 >>>s 63
  rcases step_slli (regions := regions) (Prog.f_43 s19 hpc19) hpc19 with ⟨s20, hr20, hpc20, hm20, hrd20, hfr20⟩
  have ht0_20 : s20.getReg .x5 = BitVec.ofNat 64 (128 * i) := by
    rw [hrd20 (by decide), hcs19 .x20 (by decide), hs4]; simpa [Nat.mul_comm] using bv64_shl_nat i 7 (by omega)
  rcases step_slli (regions := regions) (Prog.f_44 s20 hpc20) hpc20 with ⟨s21, hr21, hpc21, hm21, hrd21, hfr21⟩
  have ht1_21 : s21.getReg .x6 = BitVec.ofNat 64 (32 * j) := by
    rw [hrd21 (by decide), hfr20 .x21 (by decide), hcs19 .x21 (by decide), hs5]
    simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_45 s21 hpc21) hpc21 with ⟨s22, hr22, hpc22, hm22, hrd22, hfr22⟩
  have ht0_22 : s22.getReg .x5 = BitVec.ofNat 64 (128 * i + 32 * j) := by
    rw [hrd22 (by decide), hfr21 .x5 (by decide), ht0_20, ht1_21, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_46 s22 hpc22) hpc22 with ⟨s23, hr23, hpc23, hm23, hrd23, hfr23⟩
  have ht0_23 : s23.getReg .x5 = BitVec.ofNat 64 (s0 + 128 * i + 32 * j) := by
    rw [hrd23 (by decide), ht0_22, hfr22 .x8 (by decide), hfr21 .x8 (by decide), hfr20 .x8 (by decide),
        hcs19 .x8 (by decide), hs0, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_47 s23 hpc23) hpc23 with ⟨s24, hr24, hpc24, hm24, hrd24, hfr24⟩
  have ht0_24 : s24.getReg .x5 = BitVec.ofNat 64 (mAddr s0 i j) := by
    rw [hrd24 (by decide), ht0_23, bv64_add_off _ 128 _ rfl]; unfold mAddr; congr 1; omega
  rcases step_srai (regions := regions) (Prog.f_48 s24 hpc24) hpc24 with ⟨s25, hr25, hpc25, hm25, hrd25, hfr25⟩
  set w : Word := BitVec.ofInt 64 (gram B ⟨i, hi⟩ ⟨j, hj⟩)
  have ht4_24 : s24.getReg .x29 = w := by
    rw [hfr24 .x29 (by decide), hfr23 .x29 (by decide), hfr22 .x29 (by decide), hfr21 .x29 (by decide),
        hfr20 .x29 (by decide), ht4_19]
  have ht5_25 : s25.getReg .x30 = BitVec.sshiftRight w 63 := by
    rw [hrd25 (by decide), ht4_24]; rfl
  have ht4_25 : s25.getReg .x29 = w := by rw [hfr25 .x29 (by decide), ht4_24]
  have ht0_25 : s25.getReg .x5 = BitVec.ofNat 64 (mAddr s0 i j) := by rw [hfr25 .x5 (by decide), ht0_24]
  have hm25_0 : s25.mem = s.mem := hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans hm19_0)))))
  have hcs25 : PreservesSRegs s s25 :=
    hcs19 |>.step hfr20 (by decide) |>.step hfr21 (by decide) |>.step hfr22 (by decide)
          |>.step hfr23 (by decide) |>.step hfr24 (by decide) |>.step hfr25 (by decide)
  -- 49..52: store 4 limbs to mAddr s0 i j
  rcases step_sd (Prog.f_49 s25 hpc25) hpc25 (by rw [ht0_25, bv64_add_zero]; exact (hm_slot.acc0).1)
    (by rw [ht0_25, bv64_add_zero]; exact (hm_slot.acc0).2 true)
    with ⟨s26, hr26, hpc26, hm26_eq, hm26_ne, hreg26⟩
  rw [ht0_25, bv64_add_zero, ht4_25] at hm26_eq; rw [ht0_25, bv64_add_zero] at hm26_ne
  rcases step_sd (Prog.f_50 s26 hpc26) hpc26 (by rw [hreg26, ht0_25, bv64_add_off _ 8 _ rfl]; exact (hm_slot.acc8).1)
    (by rw [hreg26, ht0_25, bv64_add_off _ 8 _ rfl]; exact (hm_slot.acc8).2 true)
    with ⟨s27, hr27, hpc27, hm27_eq, hm27_ne, hreg27⟩
  rw [hreg26, ht0_25, bv64_add_off _ 8 _ rfl, hreg26, ht5_25] at hm27_eq
  rw [hreg26, ht0_25, bv64_add_off _ 8 _ rfl] at hm27_ne
  rcases step_sd (Prog.f_51 s27 hpc27) hpc27 (by rw [hreg27, hreg26, ht0_25, bv64_add_off _ 16 _ rfl]; exact (hm_slot.acc16).1)
    (by rw [hreg27, hreg26, ht0_25, bv64_add_off _ 16 _ rfl]; exact (hm_slot.acc16).2 true)
    with ⟨s28, hr28, hpc28, hm28_eq, hm28_ne, hreg28⟩
  rw [hreg27, hreg26, ht0_25, bv64_add_off _ 16 _ rfl, hreg27, hreg26, ht5_25] at hm28_eq
  rw [hreg27, hreg26, ht0_25, bv64_add_off _ 16 _ rfl] at hm28_ne
  rcases step_sd (Prog.f_52 s28 hpc28) hpc28 (by rw [hreg28, hreg27, hreg26, ht0_25, bv64_add_off _ 24 _ rfl]; exact (hm_slot.acc24).1)
    (by rw [hreg28, hreg27, hreg26, ht0_25, bv64_add_off _ 24 _ rfl]; exact (hm_slot.acc24).2 true)
    with ⟨s29, hr29, hpc29, hm29_eq, hm29_ne, hreg29⟩
  rw [hreg28, hreg27, hreg26, ht0_25, bv64_add_off _ 24 _ rfl, hreg28, hreg27, hreg26, ht5_25] at hm29_eq
  rw [hreg28, hreg27, hreg26, ht0_25, bv64_add_off _ 24 _ rfl] at hm29_ne
  -- 53: addi s5, s5, 1
  rcases step_addi (regions := regions) (Prog.f_53 s29 hpc29) hpc29 with ⟨s30, hr30, hpc30, hm30, hrd30, hfr30⟩
  have hcs29 : PreservesSRegs s s29 := (((hcs25.of_all hreg26).of_all hreg27).of_all hreg28).of_all hreg29
  have hs5_30 : s30.getReg .x21 = BitVec.ofNat 64 (j + 1) := by
    rw [hrd30 (by decide), hcs29 .x21 (by decide), hs5, bv64_add_one]
  have hrun_all : RunsWithin regions Prog.image s s30 34 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
      |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11 |>.thenDo hr12 |>.thenDo hr13
      |>.thenDo hr14 |>.thenDo hr15 |>.thenDo hr16 |>.thenDo hr17 |>.thenDo hr18 |>.thenDo hr19
      |>.thenDo hr20 |>.thenDo hr21 |>.thenDo hr22 |>.thenDo hr23 |>.thenDo hr24 |>.thenDo hr25
      |>.thenDo hr26 |>.thenDo hr27 |>.thenDo hr28 |>.thenDo hr29 |>.thenDo hr30).mono (by decide)
  have hne_d : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
      BitVec.ofNat 64 (mAddr s0 i j + a) ≠ BitVec.ofNat 64 (mAddr s0 i j + b) := by
    intro a b ha hb hab h; have := congrArg BitVec.toNat h
    have hlt := hm_slot.hlt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  refine ⟨s30, hrun_all, hpc30,
    by rw [hfr30 .x8 (by decide), hcs29 .x8 (by decide), hs0],
    by rw [hfr30 .x9 (by decide), hcs29 .x9 (by decide), hs1],
    by rw [hfr30 .x18 (by decide), hcs29 .x18 (by decide), hs2],
    by rw [hfr30 .x19 (by decide), hcs29 .x19 (by decide), hs3],
    by rw [hfr30 .x20 (by decide), hcs29 .x20 (by decide), hs4],
    hs5_30, ?_, ?_⟩
  · have hbv : read256Bv s30 (mAddr s0 i j) = BitVec.ofInt 256 w.toInt := by
      apply read256Bv_signExtend64
      · simp only [MachineState.getMem, hm30]; change s29.getMem _ = _
        rw [hm29_ne _ (by simpa using hne_d 0 24 (by omega) (by omega) (by omega)),
            hm28_ne _ (by simpa using hne_d 0 16 (by omega) (by omega) (by omega)),
            hm27_ne _ (by simpa using hne_d 0 8 (by omega) (by omega) (by omega)), hm26_eq]
      · simp only [MachineState.getMem, hm30]; change s29.getMem _ = _
        rw [hm29_ne _ (hne_d 8 24 (by omega) (by omega) (by omega)),
            hm28_ne _ (hne_d 8 16 (by omega) (by omega) (by omega)), hm27_eq]
      · simp only [MachineState.getMem, hm30]; change s29.getMem _ = _
        rw [hm29_ne _ (hne_d 16 24 (by omega) (by omega) (by omega)), hm28_eq]
      · simp only [MachineState.getMem, hm30]; exact hm29_eq
    have habs : |gram B ⟨i, hi⟩ ⟨j, hj⟩| ≤ 2 ^ 37 :=
      dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) hBi hBj
    have hw_int : w.toInt = gram B ⟨i, hi⟩ ⟨j, hj⟩ :=
      bitvec64_ofInt_toInt_eq (by rw [abs_le] at habs; omega) (by rw [abs_le] at habs; omega)
    rw [hw_int] at hbv
    exact read256Int_eq_of_ofInt hbv (by rw [abs_le] at habs; omega) (by rw [abs_le] at habs; omega)
  · intro a ha
    have hlt := hm_slot.hlt
    have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (mAddr s0 i j + d) := by
      intro d hd h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hna0 : a ≠ BitVec.ofNat 64 (mAddr s0 i j) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    simp only [MachineState.getMem, hm30]; change s29.getMem a = _
    rw [hm29_ne a (hna 24 (by omega)), hm28_ne a (hna 16 (by omega)), hm27_ne a (hna 8 (by omega)), hm26_ne a hna0]
    simp only [MachineState.getMem, hm25_0]

private theorem gram_j_loop {regions : MemoryRegions} {s0 k outBase m i : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hi : i < k) (hk4 : k ≤ 4)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37) (rem : Nat) :
    ∀ {s : State} (j : Nat),
      j + rem = i + 1 → 1 ≤ rem →
      s.pc = pcOf 24 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase → s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 i → s.getReg .x21 = BitVec.ofNat 64 j →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (35 * rem) ∧
        s'.pc = pcOf 55 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 i ∧
        (∀ j' : Fin 4, j ≤ j'.val → j'.val ≤ i →
          read256Int s' (mAddr s0 i j'.val) = gram B ⟨i, by omega⟩ j') ∧
        MemEqOutside s s' (mAddr s0 i j) (mAddr s0 i (i + 1)) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ r ih =>
    intro s j hjr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 hB
    have hj_lt : j < 4 := by omega
    have hi_lt : i < 4 := by omega
    rcases step_gram_body hlay hi_lt hj_lt (hBnorm ⟨i, hi_lt⟩ hi) (hBnorm ⟨j, hj_lt⟩ (by dsimp; omega))
      hpc hs0 hs1 hs2 hs3 hs4 hs5 hB
      with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, hgram1, hmo1⟩
    have hB1 : BasisInMem s1 s0 B :=
      basisInMem_of_memEqOutside hlay hB hmo1 (by unfold mAddr; omega)
    cases r with
    | zero =>
      have hji : j = i := by omega
      have hlt_bv : BitVec.slt (s1.getReg .x20) (s1.getReg .x21) = true := by
        rw [hs4_1, hs5_1, bv64_slt_ofNat_iff i (j + 1) (by omega) (by omega)]; simp [hji]
      rcases step_bge_false (regions := regions) (Prog.f_54 s1 hpc1) hpc1 hlt_bv with ⟨s2, hr2, hpc2, hm2, hreg2⟩
      refine ⟨s2, (hr1.thenDo hr2).mono (by decide), hpc2,
        by rw [hreg2, hs0_1], by rw [hreg2, hs1_1], by rw [hreg2, hs2_1], by rw [hreg2, hs3_1], by rw [hreg2, hs4_1],
        ?_, ?_⟩
      · intro j' hj1 hj2
        have hj'eq : j' = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hj'eq, read256Int_of_mem_eq hm2, hgram1]
      · exact (hmo1.widen le_rfl (by unfold mAddr; omega)).trans (MemEqOutside.of_eq hm2 _ _)
    | succ r' =>
      have hle_j : j + 1 ≤ i := by omega
      have hge_bv : BitVec.slt (s1.getReg .x20) (s1.getReg .x21) = false := by
        rw [hs4_1, hs5_1, bv64_slt_ofNat_iff i (j + 1) (by omega) (by omega)]; simp [show ¬(i < j + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 24) (Prog.f_54 s1 hpc1) hpc1 hge_bv (by decide)
        with ⟨s2, hr2, hpc2, hm2, hreg2⟩
      have hB2 : BasisInMem s2 s0 B := fun c row => by simp only [MachineState.getMem, hm2]; exact hB1 c row
      rcases ih (j + 1) (by omega) (by omega) hpc2
        (by rw [hreg2, hs0_1]) (by rw [hreg2, hs1_1]) (by rw [hreg2, hs2_1])
        (by rw [hreg2, hs3_1]) (by rw [hreg2, hs4_1]) (by rw [hreg2, hs5_1]) hB2
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hgf, hmof⟩
      refine ⟨sf, ((hr1.thenDo hr2).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, hs3f, hs4f, ?_, ?_⟩
      · intro j' hj1 hj2
        by_cases hjeq : j'.val = j
        · have hj'eq : j' = ⟨j, hj_lt⟩ := Fin.ext hjeq
          rw [hj'eq]
          have hslot := mSlot hlay hi_lt hj_lt
          rw [read256Int_of_memEqOutside hmof hslot.hlt (Or.inl (by unfold mAddr; omega)),
              read256Int_of_mem_eq hm2, hgram1]
        · exact hgf j' (by omega) hj2
      · exact (hmo1.widen le_rfl (by unfold mAddr; omega)).trans
          ((MemEqOutside.of_eq hm2 _ _).trans (hmof.widen (by unfold mAddr; omega) le_rfl))

private theorem gram_i_loop {regions : MemoryRegions} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37) (rem : Nat) :
    ∀ {s : State} (i : Nat),
      i + rem = k → 1 ≤ rem →
      s.pc = pcOf 23 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase → s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 i →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (145 * rem) ∧
        s'.pc = pcOf 57 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
        (∀ i' j' : Fin 4, i ≤ i'.val → i'.val < k → j'.val ≤ i'.val →
          read256Int s' (mAddr s0 i'.val j'.val) = gram B i' j') ∧
        MemEqOutside s s' (s0 + 128 + 128 * i) (s0 + 640) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ r ih =>
    intro s i hir _ hpc hs0 hs1 hs2 hs3 hs4 hB
    have hi_lt : i < k := by omega
    rcases step_addi (regions := regions) (Prog.f_23 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have hs5_1 : s1.getReg .x21 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
    have hB1 : BasisInMem s1 s0 B := fun c row => by simp only [MachineState.getMem, hm1]; exact hB c row
    rcases gram_j_loop hlay hi_lt hk4 hBnorm (i + 1) 0 (by omega) (by omega) hpc1
      (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
      (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3])
      (by rw [hfr1 .x20 (by decide), hs4]) hs5_1 hB1
      with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hg2, hmo2⟩
    have hB2 : BasisInMem s2 s0 B :=
      basisInMem_of_memEqOutside hlay hB1 hmo2 (by unfold mAddr; omega)
    rcases step_addi (regions := regions) (Prog.f_55 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hs4_3 : s3.getReg .x20 = BitVec.ofNat 64 (i + 1) := by rw [hrd3 (by decide), hs4_2, bv64_add_one]
    have hs0_3 : s3.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr3 .x8 (by decide), hs0_2]
    have hs1_3 : s3.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr3 .x9 (by decide), hs1_2]
    have hs2_3 : s3.getReg .x18 = BitVec.ofNat 64 outBase := by rw [hfr3 .x18 (by decide), hs2_2]
    have hs3_3 : s3.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr3 .x19 (by decide), hs3_2]
    cases r with
    | zero =>
      have hik : i + 1 = k := by omega
      have hge : BitVec.slt (s3.getReg .x20) (s3.getReg .x9) = false := by
        rw [hs4_3, hs1_3, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [hik]
      rcases step_blt_false (regions := regions) (Prog.f_56 s3 hpc3) hpc3 hge with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      refine ⟨s4, (((hr1.thenDo hr2).thenDo hr3).thenDo hr4).mono (by omega), hpc4,
        by rw [hreg4, hs0_3], by rw [hreg4, hs1_3], by rw [hreg4, hs2_3], by rw [hreg4, hs3_3], ?_, ?_⟩
      · intro i' j' hi1 hi2 hj'
        have hi'eq : i' = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi'eq, read256Int_of_mem_eq (hm4.trans hm3)]; exact hg2 j' (Nat.zero_le _) (by omega)
      · exact (MemEqOutside.of_eq hm1 _ _).trans
          ((hmo2.widen (by unfold mAddr; omega) (by unfold mAddr; omega)).trans
            (MemEqOutside.of_eq (hm4.trans hm3) _ _))
    | succ r' =>
      have hlt_i : i + 1 < k := by omega
      have hlt_bv : BitVec.slt (s3.getReg .x20) (s3.getReg .x9) = true := by
        rw [hs4_3, hs1_3, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [hlt_i]
      rcases step_blt_true (regions := regions) (target := 23) (Prog.f_56 s3 hpc3) hpc3 hlt_bv (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hB4 : BasisInMem s4 s0 B := fun c row => by simp only [MachineState.getMem, hm4, hm3]; exact hB2 c row
      rcases ih (i + 1) (by omega) (by omega) hpc4
        (by rw [hreg4, hs0_3]) (by rw [hreg4, hs1_3]) (by rw [hreg4, hs2_3]) (by rw [hreg4, hs3_3])
        (by rw [hreg4, hs4_3]) hB4
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hgf, hmof⟩
      refine ⟨sf, ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf).mono (by omega), hpcf,
        hs0f, hs1f, hs2f, hs3f, ?_, ?_⟩
      · intro i' j' hi1 hi2 hj'
        by_cases hieq : i'.val = i
        · have hi'eq : i' = ⟨i, by omega⟩ := Fin.ext hieq
          rw [hi'eq]
          have hslot := mSlot hlay (i := i) (j := j'.val) (by omega) j'.isLt
          rw [read256Int_of_memEqOutside hmof hslot.hlt (Or.inl (by unfold mAddr; omega)),
              read256Int_of_mem_eq (hm4.trans hm3)]
          exact hg2 j' (Nat.zero_le _) (by omega)
        · exact hgf i' j' (by omega) hi2 hj'
      · exact (MemEqOutside.of_eq hm1 _ _).trans
          ((hmo2.widen (by unfold mAddr; omega) (by unfold mAddr; omega)).trans
            ((MemEqOutside.of_eq (hm4.trans hm3) _ _).trans (hmof.widen (by omega) le_rfl)))

/-- Stage 1: Exact Gram matrix loop (`22..57`, ≤ 600 cycles). -/
theorem spec_gram {regions : MemoryRegions} {s : State} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 22)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 600 ∧
      s'.pc = pcOf 57 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      (∀ i j : Fin 4, i.val < k → j.val ≤ i.val → read256Int s' (mAddr s0 i.val j.val) = gram B i j) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 640) := by
  rcases step_addi (regions := regions) (Prog.f_22 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hs4_1 : s1.getReg .x20 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
  have hB1 : BasisInMem s1 s0 B := fun c row => by simp only [MachineState.getMem, hm1]; exact hB c row
  rcases gram_i_loop hlay hk1 hk4 hBnorm k 0 (by omega) hk1 hpc1
    (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3]) hs4_1 hB1
    with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hgf, hmof⟩
  refine ⟨sf, (hr1.thenDo hrf).mono (by omega), hpcf, hs0f, hs1f, hs2f, hs3f,
    fun i j hi hj => hgf i j (Nat.zero_le _) hi hj, ?_⟩
  exact (MemEqOutside.of_eq hm1 _ _).trans (hmof.widen (by omega) le_rfl)

/-! ## Stage 2: Exact 256-Bit Bareiss Factorization (indices `57..139`) -/

/-- `bar_p` header (`58..78`): copies `M[p][p]` to `d[p+1]`, sets `s7 = &M[p][p]`, `s8 = &d[p]`, `s5 = p + 1`. -/
private theorem step_bar_p_head {regions : MemoryRegions} {s : State}
    {s0 k outBase m p : Nat}
    (hlay : ValidScratch regions s0) (hp : p < 4)
    (hpc : s.pc = pcOf 58)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p) :
    ∃ s', RunsWithin regions Prog.image s s' 21 ∧
      s'.pc = pcOf 79 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧ s'.getReg .x21 = BitVec.ofNat 64 (p + 1) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p) ∧
      read256Int s' (dAddr s0 (p + 1)) = read256Int s (mAddr s0 p p) ∧
      MemEqOutside s s' (dAddr s0 (p + 1)) (dAddr s0 (p + 1) + 32) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  -- 58..62: s7 = mAddr s0 p p
  rcases step_slli (regions := regions) (Prog.f_58 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (128 * p) := by
    rw [hrd1 (by decide), hs4]; simpa [Nat.mul_comm] using bv64_shl_nat p 7 (by omega)
  rcases step_slli (regions := regions) (Prog.f_59 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht1_2 : s2.getReg .x6 = BitVec.ofNat 64 (32 * p) := by
    rw [hrd2 (by decide), hfr1 .x20 (by decide), hs4]; simpa [Nat.mul_comm] using bv64_shl_nat p 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_60 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hs7_3 : s3.getReg .x23 = BitVec.ofNat 64 (128 * p + 32 * p) := by
    rw [hrd3 (by decide), hfr2 .x5 (by decide), ht0_1, ht1_2, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_61 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hs0_3 : s3.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0]
  have hs7_4 : s4.getReg .x23 = BitVec.ofNat 64 (s0 + 128 * p + 32 * p) := by
    rw [hrd4 (by decide), hs7_3, hs0_3, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_62 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hs7_5 : s5.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p) := by
    rw [hrd5 (by decide), hs7_4, bv64_add_off _ 128 _ rfl]; unfold mAddr; congr 1; omega
  -- 63..66: t2 = dAddr s0 (p + 1)
  rcases step_addi (regions := regions) (Prog.f_63 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have hs4_5 : s5.getReg .x20 = BitVec.ofNat 64 p := by
    rw [hfr5 .x20 (by decide), hfr4 .x20 (by decide), hfr3 .x20 (by decide), hfr2 .x20 (by decide), hfr1 .x20 (by decide), hs4]
  have ht2_6 : s6.getReg .x7 = BitVec.ofNat 64 (p + 1) := by rw [hrd6 (by decide), hs4_5, bv64_add_one]
  rcases step_slli (regions := regions) (Prog.f_64 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have ht2_7 : s7.getReg .x7 = BitVec.ofNat 64 (32 * (p + 1)) := by
    rw [hrd7 (by decide), ht2_6]; simpa [Nat.mul_comm] using bv64_shl_nat (p + 1) 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_65 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have hs0_7 : s7.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr7 .x8 (by decide), hfr6 .x8 (by decide), hfr5 .x8 (by decide), hfr4 .x8 (by decide), hs0_3]
  have ht2_8 : s8.getReg .x7 = BitVec.ofNat 64 (s0 + 32 * (p + 1)) := by
    rw [hrd8 (by decide), ht2_7, hs0_7, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_66 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
  have ht2_9 : s9.getReg .x7 = BitVec.ofNat 64 (dAddr s0 (p + 1)) := by
    rw [hrd9 (by decide), ht2_8, bv64_add_off _ 640 _ rfl]; unfold dAddr; congr 1; omega
  have hs7_9 : s9.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p) := by
    rw [hfr9 .x23 (by decide), hfr8 .x23 (by decide), hfr7 .x23 (by decide), hfr6 .x23 (by decide), hs7_5]
  have hm90 : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  -- 67..74: copy4 from s7 to t2 using t3
  rcases step_copy4 (idx := 67) (rSrc := .x23) (rDst := .x7) (rTmp := .x28)
    (by decide) (by decide) (by decide)
    (fun st h => Prog.f_67 st h) (fun st h => Prog.f_68 st h) (fun st h => Prog.f_69 st h)
    (fun st h => Prog.f_70 st h) (fun st h => Prog.f_71 st h) (fun st h => Prog.f_72 st h)
    (fun st h => Prog.f_73 st h) (fun st h => Prog.f_74 st h)
    hpc9 hs7_9 ht2_9 (mSlot hlay hp hp) (dSlot hlay (by omega))
    (Or.inl (by unfold mAddr dAddr; omega))
    with ⟨s10, hr10, hpc10, hcp10, hmo10, hfr10⟩
  -- 75..78: s8 = dAddr s0 p; s5 = p + 1
  have hs4_10 : s10.getReg .x20 = BitVec.ofNat 64 p := by
    rw [hfr10 .x20 (by decide), hfr9 .x20 (by decide), hfr8 .x20 (by decide), hfr7 .x20 (by decide), hfr6 .x20 (by decide), hs4_5]
  have hs0_10 : s10.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr10 .x8 (by decide), hfr9 .x8 (by decide), hfr8 .x8 (by decide), hs0_7]
  rcases step_slli (regions := regions) (Prog.f_75 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  have hs8_11 : s11.getReg .x24 = BitVec.ofNat 64 (32 * p) := by
    rw [hrd11 (by decide), hs4_10]; simpa [Nat.mul_comm] using bv64_shl_nat p 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_76 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  have hs8_12 : s12.getReg .x24 = BitVec.ofNat 64 (s0 + 32 * p) := by
    rw [hrd12 (by decide), hs8_11, hfr11 .x8 (by decide), hs0_10, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_77 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  have hs8_13 : s13.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p) := by
    rw [hrd13 (by decide), hs8_12, bv64_add_off _ 640 _ rfl]; unfold dAddr; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_78 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
  have hs4_13 : s13.getReg .x20 = BitVec.ofNat 64 p := by
    rw [hfr13 .x20 (by decide), hfr12 .x20 (by decide), hfr11 .x20 (by decide), hs4_10]
  have hs5_14 : s14.getReg .x21 = BitVec.ofNat 64 (p + 1) := by rw [hrd14 (by decide), hs4_13, bv64_add_one]
  have hrun_all : RunsWithin regions Prog.image s s14 21 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
      |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11 |>.thenDo hr12 |>.thenDo hr13 |>.thenDo hr14).mono (by decide)
  have hkeep : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s14.getReg r = s.getReg r := by
    intro r hr
    have h14 : r ∉ [.x21] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ∉ [.x24] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h10 : r ∉ [.x28] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h9 : r ∉ [.x7] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : r ∉ [.x23] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h2 : r ∉ [.x6] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h1 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfr14 r h14, hfr13 r h13, hfr12 r h13, hfr11 r h13, hfr10 r h10, hfr9 r h9, hfr8 r h9,
        hfr7 r h9, hfr6 r h9, hfr5 r h5, hfr4 r h5, hfr3 r h5, hfr2 r h2, hfr1 r h1]
  refine ⟨s14, hrun_all, hpc14,
    by rw [hkeep .x8 (by decide), hs0], by rw [hkeep .x9 (by decide), hs1],
    by rw [hkeep .x18 (by decide), hs2], by rw [hkeep .x19 (by decide), hs3],
    by rw [hkeep .x20 (by decide), hs4], hs5_14,
    by rw [hfr14 .x23 (by decide), hfr13 .x23 (by decide), hfr12 .x23 (by decide), hfr11 .x23 (by decide), hfr10 .x23 (by decide), hs7_9],
    by rw [hfr14 .x24 (by decide), hs8_13], ?_, ?_⟩
  · rw [read256Int_of_mem_eq (hm14.trans (hm13.trans (hm12.trans hm11))), hcp10, read256Int_of_mem_eq hm90]
  · exact (MemEqOutside.of_eq hm90 _ _).trans (hmo10.trans (MemEqOutside.of_eq (hm14.trans (hm13.trans (hm12.trans hm11))) _ _))

/-- `bar_i` header (`80..96`): copies `M[i][p]` to `nu[i][p]`, sets `s9 = &M[i][p]`, `s6 = p + 1`. -/
private theorem step_bar_i_head {regions : MemoryRegions} {s : State}
    {s0 k outBase m p i : Nat}
    (hlay : ValidScratch regions s0) (hp : p < 4) (hi : i < 4)
    (hpc : s.pc = pcOf 80)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p) (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p)) :
    ∃ s', RunsWithin regions Prog.image s s' 17 ∧
      s'.pc = pcOf 97 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧ s'.getReg .x21 = BitVec.ofNat 64 i ∧
      s'.getReg .x22 = BitVec.ofNat 64 (p + 1) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (mAddr s0 i p) ∧
      read256Int s' (nuAddr s0 i p) = read256Int s (mAddr s0 i p) ∧
      MemEqOutside s s' (nuAddr s0 i p) (nuAddr s0 i p + 32) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  rcases step_slli (regions := regions) (Prog.f_80 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (128 * i) := by
    rw [hrd1 (by decide), hs5]; simpa [Nat.mul_comm] using bv64_shl_nat i 7 (by omega)
  rcases step_slli (regions := regions) (Prog.f_81 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht1_2 : s2.getReg .x6 = BitVec.ofNat 64 (32 * p) := by
    rw [hrd2 (by decide), hfr1 .x20 (by decide), hs4]; simpa [Nat.mul_comm] using bv64_shl_nat p 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_82 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hs9_3 : s3.getReg .x25 = BitVec.ofNat 64 (128 * i + 32 * p) := by
    rw [hrd3 (by decide), hfr2 .x5 (by decide), ht0_1, ht1_2, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_83 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hs0_3 : s3.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0]
  have hs9_4 : s4.getReg .x25 = BitVec.ofNat 64 (s0 + 128 * i + 32 * p) := by
    rw [hrd4 (by decide), hs9_3, hs0_3, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_84 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hs9_5 : s5.getReg .x25 = BitVec.ofNat 64 (mAddr s0 i p) := by
    rw [hrd5 (by decide), hs9_4, bv64_add_off _ 128 _ rfl]; unfold mAddr; congr 1; omega
  rcases step_add (regions := regions) (Prog.f_85 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have ht2_6 : s6.getReg .x7 = BitVec.ofNat 64 (128 * i + 32 * p) := by
    rw [hrd6 (by decide), hfr5 .x5 (by decide), hfr4 .x5 (by decide), hfr3 .x5 (by decide), hfr2 .x5 (by decide), ht0_1,
        hfr5 .x6 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), ht1_2, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_86 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have hs0_6 : s6.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr6 .x8 (by decide), hfr5 .x8 (by decide), hfr4 .x8 (by decide), hs0_3]
  have ht2_7 : s7.getReg .x7 = BitVec.ofNat 64 (s0 + 128 * i + 32 * p) := by
    rw [hrd7 (by decide), ht2_6, hs0_6, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_87 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have ht2_8 : s8.getReg .x7 = BitVec.ofNat 64 (nuAddr s0 i p) := by
    rw [hrd8 (by decide), ht2_7, bv64_add_off _ 800 _ rfl]; unfold nuAddr; congr 1; omega
  have hs9_8 : s8.getReg .x25 = BitVec.ofNat 64 (mAddr s0 i p) := by
    rw [hfr8 .x25 (by decide), hfr7 .x25 (by decide), hfr6 .x25 (by decide), hs9_5]
  have hm80 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  rcases step_copy4 (idx := 88) (rSrc := .x25) (rDst := .x7) (rTmp := .x28)
    (by decide) (by decide) (by decide)
    (fun st h => Prog.f_88 st h) (fun st h => Prog.f_89 st h) (fun st h => Prog.f_90 st h)
    (fun st h => Prog.f_91 st h) (fun st h => Prog.f_92 st h) (fun st h => Prog.f_93 st h)
    (fun st h => Prog.f_94 st h) (fun st h => Prog.f_95 st h)
    hpc8 hs9_8 ht2_8 (mSlot hlay hi hp) (nuSlot hlay hi hp)
    (Or.inl (by unfold mAddr nuAddr; omega))
    with ⟨s9, hr9, hpc9, hcp9, hmo9, hfr9⟩
  rcases step_addi (regions := regions) (Prog.f_96 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  have hkeep : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20, .x21, .x23, .x24] → s9.getReg r = s.getReg r := by
    intro r hr
    have h9 : r ∉ [.x28] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h8 : r ∉ [.x7] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : r ∉ [.x25] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h2 : r ∉ [.x6] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h1 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfr9 r h9, hfr8 r h8, hfr7 r h8, hfr6 r h8, hfr5 r h5, hfr4 r h5, hfr3 r h5, hfr2 r h2, hfr1 r h1]
  have hs6_10 : s10.getReg .x22 = BitVec.ofNat 64 (p + 1) := by
    rw [hrd10 (by decide), hkeep .x20 (by decide), hs4, bv64_add_one]
  have hrun_all : RunsWithin regions Prog.image s s10 17 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
      |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10).mono (by decide)
  refine ⟨s10, hrun_all, hpc10,
    by rw [hfr10 .x8 (by decide), hkeep .x8 (by decide), hs0],
    by rw [hfr10 .x9 (by decide), hkeep .x9 (by decide), hs1],
    by rw [hfr10 .x18 (by decide), hkeep .x18 (by decide), hs2],
    by rw [hfr10 .x19 (by decide), hkeep .x19 (by decide), hs3],
    by rw [hfr10 .x20 (by decide), hkeep .x20 (by decide), hs4],
    by rw [hfr10 .x21 (by decide), hkeep .x21 (by decide), hs5],
    hs6_10,
    by rw [hfr10 .x23 (by decide), hkeep .x23 (by decide), hs7],
    by rw [hfr10 .x24 (by decide), hkeep .x24 (by decide), hs8],
    by rw [hfr10 .x25 (by decide), hfr9 .x25 (by decide), hs9_8],
    by rw [read256Int_of_mem_eq hm10, hcp9, read256Int_of_mem_eq hm80],
    (MemEqOutside.of_eq hm80 _ _).trans (hmo9.trans (MemEqOutside.of_eq hm10 _ _))⟩

/-- One `bar_j` iteration (`97..133`), updating `M[i][j] := (M[p][p] * M[i][j] - M[i][p] * M[j][p]) / (if p = 0 then 1 else d[p])`. -/
private theorem step_bar_j_body {regions : MemoryRegions} {s : State}
    {s0 k outBase m p i j : Nat} {vp vij vip vjp vdp : Int}
    (hlay : ValidScratch regions s0)
    (hp : p < j) (hji : j ≤ i) (hi : i < 4)
    (hpc : s.pc = pcOf 97)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p) (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 j)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (mAddr s0 i p))
    (hvp : read256Int s (mAddr s0 p p) = vp)
    (hvij : read256Int s (mAddr s0 i j) = vij)
    (hvip : read256Int s (mAddr s0 i p) = vip)
    (hvjp : read256Int s (mAddr s0 j p) = vjp)
    (hvdp : read256Int s (dAddr s0 p) = vdp)
    (hbd1 : -(2 ^ 254) < vp * vij ∧ vp * vij < 2 ^ 254)
    (hbd2 : -(2 ^ 254) < vip * vjp ∧ vip * vjp < 2 ^ 254)
    (hdpos : 0 < vdp) (hdhi : vdp < 2 ^ 255)
    (hdvd : p ≠ 0 → vdp ∣ (vp * vij - vip * vjp)) :
    ∃ s', RunsWithin regions Prog.image s s' (if p = 0 then 236 else 12105) ∧
      s'.pc = pcOf 134 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧ s'.getReg .x21 = BitVec.ofNat 64 i ∧
      s'.getReg .x22 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (mAddr s0 i p) ∧
      read256Int s' (mAddr s0 i j) = (if p = 0 then vp * vij - vip * vjp else (vp * vij - vip * vjp) / vdp) ∧
      (∀ a : Word, (a.toNat < mAddr s0 i j ∨ mAddr s0 i j + 32 ≤ a.toNat) →
        (a.toNat < s0 + 1312 ∨ s0 + 1464 ≤ a.toNat) → s'.getMem a = s.getMem a) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_pp := mSlot hlay (i := p) (j := p) (by omega) (by omega)
  have hslot_ij := mSlot hlay (i := i) (j := j) hi (by omega)
  have hslot_ip := mSlot hlay (i := i) (j := p) hi (by omega)
  have hslot_jp := mSlot hlay (i := j) (j := p) (by omega) (by omega)
  have hslot_dp := dSlot hlay (p := p) (by omega)
  have hslot_t0 := tmpSlot hlay (off := 1312) (by decide) (by decide)
  have hslot_t1 := tmpSlot hlay (off := 1344) (by decide) (by decide)
  -- 97..101: s10 = mAddr s0 i j
  rcases step_slli (regions := regions) (Prog.f_97 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (128 * i) := by
    rw [hrd1 (by decide), hs5]; simpa [Nat.mul_comm] using bv64_shl_nat i 7 (by omega)
  rcases step_slli (regions := regions) (Prog.f_98 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht1_2 : s2.getReg .x6 = BitVec.ofNat 64 (32 * j) := by
    rw [hrd2 (by decide), hfr1 .x22 (by decide), hs6]; simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_99 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hs10_3 : s3.getReg .x26 = BitVec.ofNat 64 (128 * i + 32 * j) := by
    rw [hrd3 (by decide), hfr2 .x5 (by decide), ht0_1, ht1_2, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_100 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hs0_3 : s3.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0]
  have hs10_4 : s4.getReg .x26 = BitVec.ofNat 64 (s0 + 128 * i + 32 * j) := by
    rw [hrd4 (by decide), hs10_3, hs0_3, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_101 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hs10_5 : s5.getReg .x26 = BitVec.ofNat 64 (mAddr s0 i j) := by
    rw [hrd5 (by decide), hs10_4, bv64_add_off _ 128 _ rfl]; unfold mAddr; congr 1; omega
  have hkeep5 : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] → s5.getReg r = s.getReg r := by
    intro r hr
    have h5 : r ∉ [.x26] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h2 : r ∉ [.x6] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h1 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfr5 r h5, hfr4 r h5, hfr3 r h5, hfr2 r h2, hfr1 r h1]
  have hm50 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  -- 102..105: TMP0 = M[p][p] * M[i][j]
  rcases step_addi (regions := regions) (Prog.f_102 s5 hpc5) hpc5 with ⟨s6a, hr6a, hpc6a, hm6a, hrd6a, hfr6a⟩
  have ha0_6a : s6a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd6a (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_103 s6a hpc6a) hpc6a with ⟨s6b, hr6b, hpc6b, hm6b, hrd6b, hfr6b⟩
  have ha1_6b : s6b.getReg .x11 = BitVec.ofNat 64 (mAddr s0 p p) := by
    rw [hrd6b (by decide), hfr6a .x23 (by decide), hkeep5 .x23 (by decide), hs7, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_104 s6b hpc6b) hpc6b with ⟨s6c, hr6c, hpc6c, hm6c, hrd6c, hfr6c⟩
  have ha2_6c : s6c.getReg .x12 = BitVec.ofNat 64 (mAddr s0 i j) := by
    rw [hrd6c (by decide), hfr6b .x26 (by decide), hfr6a .x26 (by decide), hs10_5, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_105 s6c hpc6c) hpc6c
    (by decide : pcOf 105 + signExtend21 _ = pcOf Prog.L_i256_mul)
    with ⟨s6d, hr6d, hpc6d, hm6d, hrd6d, hfr6d⟩
  have hm6d_0 : s6d.mem = s.mem := hm6d.trans (hm6c.trans (hm6b.trans (hm6a.trans hm50)))
  rcases spec_i256_mul hpc6d (hrd6d (by decide)) (by decide)
    (by rw [hfr6d .x10 (by decide), hfr6c .x10 (by decide), hfr6b .x10 (by decide), ha0_6a])
    (by rw [hfr6d .x11 (by decide), hfr6c .x11 (by decide), ha1_6b])
    (by rw [hfr6d .x12 (by decide), ha2_6c])
    hslot_t0 hslot_pp hslot_ij
    with ⟨s6, hr6, hpc6, hmul6, hmo6, hcs6⟩
  have htmp0_6 : read256Int s6 (s0 + 1312) = vp * vij :=
    read256Int_mul (by rw [read256Int_of_mem_eq hm6d_0, hvp]) (by rw [read256Int_of_mem_eq hm6d_0, hvij])
      hmul6 (by omega) (by omega)
  have hmo6_0 : MemEqOutside s s6 (s0 + 1312) (s0 + 1344) :=
    (MemEqOutside.of_eq hm6d_0 _ _).trans hmo6
  have hsregs6 : PreservesSRegs s5 s6 :=
    ((((PreservesSRegs.refl s5).step hfr6a (by decide)).step hfr6b (by decide)).step hfr6c (by decide)
      |>.step hfr6d (by decide)).trans hcs6.sregs
  -- 106..113: TMP1 = M[i][p] * M[j][p]
  rcases step_addi (regions := regions) (Prog.f_106 s6 hpc6) hpc6 with ⟨s7a, hr7a, hpc7a, hm7a, hrd7a, hfr7a⟩
  have ha0_7a : s7a.getReg .x10 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd7a (by decide), hsregs6 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1344 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_107 s7a hpc7a) hpc7a with ⟨s7b, hr7b, hpc7b, hm7b, hrd7b, hfr7b⟩
  have ha1_7b : s7b.getReg .x11 = BitVec.ofNat 64 (mAddr s0 i p) := by
    rw [hrd7b (by decide), hfr7a .x25 (by decide), hsregs6 .x25 (by decide), hkeep5 .x25 (by decide), hs9, bv64_add_zero]
  rcases step_slli (regions := regions) (Prog.f_108 s7b hpc7b) hpc7b with ⟨s7c, hr7c, hpc7c, hm7c, hrd7c, hfr7c⟩
  have ht0_7c : s7c.getReg .x5 = BitVec.ofNat 64 (128 * j) := by
    rw [hrd7c (by decide), hfr7b .x22 (by decide), hfr7a .x22 (by decide), hsregs6 .x22 (by decide), hkeep5 .x22 (by decide), hs6]
    simpa [Nat.mul_comm] using bv64_shl_nat j 7 (by omega)
  rcases step_slli (regions := regions) (Prog.f_109 s7c hpc7c) hpc7c with ⟨s7d, hr7d, hpc7d, hm7d, hrd7d, hfr7d⟩
  have ht1_7d : s7d.getReg .x6 = BitVec.ofNat 64 (32 * p) := by
    rw [hrd7d (by decide), hfr7c .x20 (by decide), hfr7b .x20 (by decide), hfr7a .x20 (by decide), hsregs6 .x20 (by decide), hkeep5 .x20 (by decide), hs4]
    simpa [Nat.mul_comm] using bv64_shl_nat p 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_110 s7d hpc7d) hpc7d with ⟨s7e, hr7e, hpc7e, hm7e, hrd7e, hfr7e⟩
  have ha2_7e : s7e.getReg .x12 = BitVec.ofNat 64 (128 * j + 32 * p) := by
    rw [hrd7e (by decide), hfr7d .x5 (by decide), ht0_7c, ht1_7d, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_111 s7e hpc7e) hpc7e with ⟨s7f, hr7f, hpc7f, hm7f, hrd7f, hfr7f⟩
  have ha2_7f : s7f.getReg .x12 = BitVec.ofNat 64 (s0 + 128 * j + 32 * p) := by
    rw [hrd7f (by decide), ha2_7e, hfr7e .x8 (by decide), hfr7d .x8 (by decide), hfr7c .x8 (by decide),
        hfr7b .x8 (by decide), hfr7a .x8 (by decide), hsregs6 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_nat]
    congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_112 s7f hpc7f) hpc7f with ⟨s7g, hr7g, hpc7g, hm7g, hrd7g, hfr7g⟩
  have ha2_7g : s7g.getReg .x12 = BitVec.ofNat 64 (mAddr s0 j p) := by
    rw [hrd7g (by decide), ha2_7f, bv64_add_off _ 128 _ rfl]; unfold mAddr; congr 1; omega
  rcases step_jal (regions := regions) (Prog.f_113 s7g hpc7g) hpc7g
    (by decide : pcOf 113 + signExtend21 _ = pcOf Prog.L_i256_mul)
    with ⟨s7h, hr7h, hpc7h, hm7h, hrd7h, hfr7h⟩
  have hm7h_6 : s7h.mem = s6.mem :=
    hm7h.trans (hm7g.trans (hm7f.trans (hm7e.trans (hm7d.trans (hm7c.trans (hm7b.trans hm7a))))))
  rcases spec_i256_mul hpc7h (hrd7h (by decide)) (by decide)
    (by rw [hfr7h .x10 (by decide), hfr7g .x10 (by decide), hfr7f .x10 (by decide), hfr7e .x10 (by decide),
            hfr7d .x10 (by decide), hfr7c .x10 (by decide), hfr7b .x10 (by decide), ha0_7a])
    (by rw [hfr7h .x11 (by decide), hfr7g .x11 (by decide), hfr7f .x11 (by decide), hfr7e .x11 (by decide),
            hfr7d .x11 (by decide), hfr7c .x11 (by decide), ha1_7b])
    (by rw [hfr7h .x12 (by decide), ha2_7g])
    hslot_t1 hslot_ip hslot_jp
    with ⟨s7, hr7, hpc7, hmul7, hmo7, hcs7⟩
  have hmo7_0 : MemEqOutside s s7 (s0 + 1312) (s0 + 1376) :=
    (hmo6_0.widen le_rfl (by omega)).trans ((MemEqOutside.of_eq hm7h_6 _ _).trans (hmo7.widen (by omega) le_rfl))
  have htmp1_7 : read256Int s7 (s0 + 1344) = vip * vjp :=
    read256Int_mul
      (by rw [read256Int_of_mem_eq hm7h_6, read256Int_of_memEqOutside hmo6_0 hslot_ip.hlt (Or.inl (by unfold mAddr; omega)), hvip])
      (by rw [read256Int_of_mem_eq hm7h_6, read256Int_of_memEqOutside hmo6_0 hslot_jp.hlt (Or.inl (by unfold mAddr; omega)), hvjp])
      hmul7 (by omega) (by omega)
  have htmp0_7 : read256Int s7 (s0 + 1312) = vp * vij := by
    rw [read256Int_of_memEqOutside hmo7 hslot_t0.hlt (Or.inl (by omega)), read256Int_of_mem_eq hm7h_6, htmp0_6]
  have hsregs7 : PreservesSRegs s5 s7 :=
    hsregs6.trans (((PreservesSRegs.refl s6).step hfr7a (by decide)
      |>.step hfr7b (by decide) |>.step hfr7c (by decide)
      |>.step hfr7d (by decide) |>.step hfr7e (by decide) |>.step hfr7f (by decide)
      |>.step hfr7g (by decide) |>.step hfr7h (by decide)).trans hcs7.sregs)
  -- 114..117: TMP0 = TMP0 - TMP1
  rcases step_addi (regions := regions) (Prog.f_114 s7 hpc7) hpc7 with ⟨s8a, hr8a, hpc8a, hm8a, hrd8a, hfr8a⟩
  have ha0_8a : s8a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd8a (by decide), hsregs7 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_115 s8a hpc8a) hpc8a with ⟨s8b, hr8b, hpc8b, hm8b, hrd8b, hfr8b⟩
  have ha1_8b : s8b.getReg .x11 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd8b (by decide), hfr8a .x8 (by decide), hsregs7 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_116 s8b hpc8b) hpc8b with ⟨s8c, hr8c, hpc8c, hm8c, hrd8c, hfr8c⟩
  have ha2_8c : s8c.getReg .x12 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd8c (by decide), hfr8b .x8 (by decide), hfr8a .x8 (by decide), hsregs7 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1344 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_117 s8c hpc8c) hpc8c
    (by decide : pcOf 117 + signExtend21 _ = pcOf Prog.L_i256_sub)
    with ⟨s8d, hr8d, hpc8d, hm8d, hrd8d, hfr8d⟩
  have hm8d_7 : s8d.mem = s7.mem := hm8d.trans (hm8c.trans (hm8b.trans hm8a))
  rcases spec_i256_sub hpc8d (hrd8d (by decide)) (by decide)
    (by rw [hfr8d .x10 (by decide), hfr8c .x10 (by decide), hfr8b .x10 (by decide), ha0_8a])
    (by rw [hfr8d .x11 (by decide), hfr8c .x11 (by decide), ha1_8b])
    (by rw [hfr8d .x12 (by decide), ha2_8c])
    hslot_t0 hslot_t0 hslot_t1
    with ⟨s8, hr8, hpc8, hsub8, hmo8, hcs8⟩
  have htmp0_8 : read256Int s8 (s0 + 1312) = vp * vij - vip * vjp :=
    read256Int_sub (by rw [read256Int_of_mem_eq hm8d_7, htmp0_7]) (by rw [read256Int_of_mem_eq hm8d_7, htmp1_7])
      hsub8 (by omega) (by omega)
  have hmo8_0 : MemEqOutside s s8 (s0 + 1312) (s0 + 1376) :=
    hmo7_0.trans ((MemEqOutside.of_eq hm8d_7 _ _).trans (hmo8.widen le_rfl (by omega)))
  have hsregs8 : PreservesSRegs s5 s8 :=
    hsregs7.trans (((((PreservesSRegs.refl s7).step hfr8a (by decide)).step hfr8b (by decide)).step hfr8c (by decide)
      |>.step hfr8d (by decide)).trans hcs8.sregs)
  have hrun_pre : RunsWithin regions Prog.image s s8 224 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5
      |>.thenDo hr6a |>.thenDo hr6b |>.thenDo hr6c |>.thenDo hr6d |>.thenDo hr6
      |>.thenDo hr7a |>.thenDo hr7b |>.thenDo hr7c |>.thenDo hr7d |>.thenDo hr7e |>.thenDo hr7f |>.thenDo hr7g |>.thenDo hr7h |>.thenDo hr7
      |>.thenDo hr8a |>.thenDo hr8b |>.thenDo hr8c |>.thenDo hr8d |>.thenDo hr8).mono (by decide)
  -- 118..132: branch on p = 0 vs p ≠ 0
  have hdiv_stage : ∃ s9, RunsWithin regions Prog.image s8 s9 (if p = 0 then 11 else 11876) ∧
      s9.pc = pcOf 133 ∧
      PreservesSRegs s8 s9 ∧
      read256Int s9 (mAddr s0 i j) = (if p = 0 then vp * vij - vip * vjp else (vp * vij - vip * vjp) / vdp) ∧
      (∀ a : Word, (a.toNat < mAddr s0 i j ∨ mAddr s0 i j + 32 ≤ a.toNat) →
        (a.toNat < s0 + 1312 ∨ s0 + 1464 ≤ a.toNat) → s9.getMem a = s8.getMem a) := by
    by_cases hp0 : p = 0
    · rcases step_bne_false (regions := regions) (Prog.f_118 s8 hpc8) hpc8
        (by rw [hsregs8 .x20 (by decide), hkeep5 .x20 (by decide), hs4, hp0, getReg_x0])
        with ⟨s9a, hr9a, hpc9a, hm9a, hreg9a⟩
      rcases step_addi (regions := regions) (Prog.f_119 s9a hpc9a) hpc9a with ⟨s9b, hr9b, hpc9b, hm9b, hrd9b, hfr9b⟩
      have ht0_9b : s9b.getReg .x5 = BitVec.ofNat 64 (s0 + 1312) := by
        rw [hrd9b (by decide), hreg9a, hsregs8 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
      have hs10_9b : s9b.getReg .x26 = BitVec.ofNat 64 (mAddr s0 i j) := by
        rw [hfr9b .x26 (by decide), hreg9a, hsregs8 .x26 (by decide), hs10_5]
      rcases step_copy4 (idx := 120) (rSrc := .x5) (rDst := .x26) (rTmp := .x6)
        (by decide) (by decide) (by decide)
        (fun st h => Prog.f_120 st h) (fun st h => Prog.f_121 st h) (fun st h => Prog.f_122 st h)
        (fun st h => Prog.f_123 st h) (fun st h => Prog.f_124 st h) (fun st h => Prog.f_125 st h)
        (fun st h => Prog.f_126 st h) (fun st h => Prog.f_127 st h)
        hpc9b ht0_9b hs10_9b hslot_t0 hslot_ij (Or.inr (by unfold mAddr; omega))
        with ⟨s9c, hr9c, hpc9c, hcp9c, hmo9c, hfr9c⟩
      rcases step_jal (regions := regions) (Prog.f_128 s9c hpc9c) hpc9c
        (by decide : pcOf 128 + signExtend21 _ = pcOf 133)
        with ⟨s9, hr9d, hpc9, hm9d, _, hfr9d⟩
      refine ⟨s9, (hr9a.thenDo hr9b |>.thenDo hr9c |>.thenDo hr9d).mono (by simp [hp0]), hpc9,
        ((((PreservesSRegs.refl s8).of_all hreg9a).step hfr9b (by decide)).step hfr9c (by decide)).step hfr9d (by decide),
        ?_, ?_⟩
      · simp only [hp0, ↓reduceIte]
        rw [read256Int_of_mem_eq hm9d, hcp9c, read256Int_of_mem_eq (hm9b.trans hm9a), htmp0_8]
      · intro a ha _; simp only [MachineState.getMem, hm9d]; change s9c.getMem a = _
        rw [hmo9c a ha]; simp only [MachineState.getMem, hm9b, hm9a]
    · have hne0 : BitVec.ofNat 64 p ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      rcases step_bne_true (regions := regions) (target := 129) (Prog.f_118 s8 hpc8) hpc8
        (by rw [hsregs8 .x20 (by decide), hkeep5 .x20 (by decide), hs4, getReg_x0]; exact hne0) (by decide)
        with ⟨s9a, hr9a, hpc9a, hm9a, hreg9a⟩
      rcases step_addi (regions := regions) (Prog.f_129 s9a hpc9a) hpc9a with ⟨s9b, hr9b, hpc9b, hm9b, hrd9b, hfr9b⟩
      have ha0_9b : s9b.getReg .x10 = BitVec.ofNat 64 (mAddr s0 i j) := by
        rw [hrd9b (by decide), hreg9a, hsregs8 .x26 (by decide), hs10_5, bv64_add_zero]
      rcases step_addi (regions := regions) (Prog.f_130 s9b hpc9b) hpc9b with ⟨s9c, hr9c, hpc9c, hm9c, hrd9c, hfr9c⟩
      have ha1_9c : s9c.getReg .x11 = BitVec.ofNat 64 (s0 + 1312) := by
        rw [hrd9c (by decide), hfr9b .x8 (by decide), hreg9a, hsregs8 .x8 (by decide), hkeep5 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
      rcases step_addi (regions := regions) (Prog.f_131 s9c hpc9c) hpc9c with ⟨s9d, hr9d, hpc9d, hm9d, hrd9d, hfr9d⟩
      have ha2_9d : s9d.getReg .x12 = BitVec.ofNat 64 (dAddr s0 p) := by
        rw [hrd9d (by decide), hfr9c .x24 (by decide), hfr9b .x24 (by decide), hreg9a, hsregs8 .x24 (by decide), hkeep5 .x24 (by decide), hs8, bv64_add_zero]
      rcases step_jal (regions := regions) (Prog.f_132 s9d hpc9d) hpc9d
        (by decide : pcOf 132 + signExtend21 _ = pcOf Prog.L_i256_sdiv)
        with ⟨s9e, hr9e, hpc9e, hm9e, hrd9e, hfr9e⟩
      have hm9e_8 : s9e.mem = s8.mem := hm9e.trans (hm9d.trans (hm9c.trans (hm9b.trans hm9a)))
      have hs0_9e : s9e.getReg .x8 = BitVec.ofNat 64 s0 := by
        rw [hfr9e .x8 (by decide), hfr9d .x8 (by decide), hfr9c .x8 (by decide), hfr9b .x8 (by decide),
            hreg9a, hsregs8 .x8 (by decide), hkeep5 .x8 (by decide), hs0]
      rcases spec_i256_sdiv hlay hpc9e (hrd9e (by decide)) (by decide) hs0_9e
        (by rw [hfr9e .x10 (by decide), hfr9d .x10 (by decide), hfr9c .x10 (by decide), ha0_9b])
        (by rw [hfr9e .x11 (by decide), hfr9d .x11 (by decide), ha1_9c])
        (by rw [hfr9e .x12 (by decide), ha2_9d])
        hslot_ij hslot_t0 hslot_dp
        (by unfold mAddr Prog.OFF_TMP3; omega) (by unfold Prog.OFF_TMP3; omega) (by unfold dAddr Prog.OFF_TMP3; omega)
        (by rw [read256Int_of_mem_eq hm9e_8, htmp0_8])
        (by rw [read256Int_of_mem_eq hm9e_8, read256Int_of_memEqOutside hmo8_0 hslot_dp.hlt (Or.inl (by unfold dAddr; omega)), hvdp])
        (by omega) (by omega) hdpos hdhi (hdvd hp0)
        with ⟨s9, hr9f, hpc9, hq9, hmem9, hcs9⟩
      refine ⟨s9, (hr9a.thenDo hr9b |>.thenDo hr9c |>.thenDo hr9d |>.thenDo hr9e |>.thenDo hr9f).mono (by simp [hp0]), hpc9,
        ((((((PreservesSRegs.refl s8).of_all hreg9a).step hfr9b (by decide)).step hfr9c (by decide)
          |>.step hfr9d (by decide) |>.step hfr9e (by decide))).trans hcs9.sregs),
        by simp only [hp0, ↓reduceIte]; exact hq9, ?_⟩
      intro a ha htmp
      rw [hmem9 a ha (by unfold Prog.OFF_TMP3 Prog.OFF_TMP4; omega)]
      simp only [MachineState.getMem, hm9e_8]
  rcases hdiv_stage with ⟨s9, hr9, hpc9, hsregs9, hval9, hmem9⟩
  -- 133: addi s6, s6, 1
  rcases step_addi (regions := regions) (Prog.f_133 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  have hsregs9_5 : PreservesSRegs s5 s9 := hsregs8.trans hsregs9
  have hs6_10 : s10.getReg .x22 = BitVec.ofNat 64 (j + 1) := by
    rw [hrd10 (by decide), hsregs9_5 .x22 (by decide), hkeep5 .x22 (by decide), hs6, bv64_add_one]
  refine ⟨s10, ((hrun_pre.thenDo hr9).thenDo hr10).mono (by split_ifs <;> decide), hpc10,
    by rw [hfr10 .x8 (by decide), hsregs9_5 .x8 (by decide), hkeep5 .x8 (by decide), hs0],
    by rw [hfr10 .x9 (by decide), hsregs9_5 .x9 (by decide), hkeep5 .x9 (by decide), hs1],
    by rw [hfr10 .x18 (by decide), hsregs9_5 .x18 (by decide), hkeep5 .x18 (by decide), hs2],
    by rw [hfr10 .x19 (by decide), hsregs9_5 .x19 (by decide), hkeep5 .x19 (by decide), hs3],
    by rw [hfr10 .x20 (by decide), hsregs9_5 .x20 (by decide), hkeep5 .x20 (by decide), hs4],
    by rw [hfr10 .x21 (by decide), hsregs9_5 .x21 (by decide), hkeep5 .x21 (by decide), hs5],
    hs6_10,
    by rw [hfr10 .x23 (by decide), hsregs9_5 .x23 (by decide), hkeep5 .x23 (by decide), hs7],
    by rw [hfr10 .x24 (by decide), hsregs9_5 .x24 (by decide), hkeep5 .x24 (by decide), hs8],
    by rw [hfr10 .x25 (by decide), hsregs9_5 .x25 (by decide), hkeep5 .x25 (by decide), hs9],
    by rw [read256Int_of_mem_eq hm10, hval9], ?_⟩
  intro a ha htmp
  simp only [MachineState.getMem, hm10]; change s9.getMem a = _
  rw [hmem9 a ha htmp, hmo8_0 a (by omega)]; rfl

/-- Helper: `bar_i` exit when `s5 = k` (`79 -> 137 -> 138 -> 58 or 139`). -/
private theorem step_bar_p_end {regions : MemoryRegions} {s : State}
    {s0 k outBase m p : Nat}
    (hp : p < k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 79)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p) (hs5 : s.getReg .x21 = BitVec.ofNat 64 k) :
    (p + 1 < k → ∃ s', RunsWithin regions Prog.image s s' 3 ∧ s'.pc = pcOf 58 ∧ s'.mem = s.mem ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 (p + 1)) ∧
    (p + 1 = k → ∃ s', RunsWithin regions Prog.image s s' 3 ∧ s'.pc = pcOf 139 ∧ s'.mem = s.mem ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m) := by
  have hge : BitVec.slt (s.getReg .x21) (s.getReg .x9) = false := by
    rw [hs5, hs1, bv64_slt_ofNat_iff k k (by omega) (by omega)]; simp
  rcases step_bge_true (regions := regions) (target := 137) (Prog.f_79 s hpc) hpc hge (by decide)
    with ⟨s1, hr1, hpc1, hm1, hreg1⟩
  rcases step_addi (regions := regions) (Prog.f_137 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hs4_2 : s2.getReg .x20 = BitVec.ofNat 64 (p + 1) := by rw [hrd2 (by decide), hreg1, hs4, bv64_add_one]
  have hs1_2 : s2.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr2 .x9 (by decide), hreg1, hs1]
  have hs0_2 : s2.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr2 .x8 (by decide), hreg1, hs0]
  have hs2_2 : s2.getReg .x18 = BitVec.ofNat 64 outBase := by rw [hfr2 .x18 (by decide), hreg1, hs2]
  have hs3_2 : s2.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr2 .x19 (by decide), hreg1, hs3]
  constructor
  · intro hlt
    have hlt_bv : BitVec.slt (s2.getReg .x20) (s2.getReg .x9) = true := by
      rw [hs4_2, hs1_2, bv64_slt_ofNat_iff (p + 1) k (by omega) (by omega)]; simp [hlt]
    rcases step_blt_true (regions := regions) (target := 58) (Prog.f_138 s2 hpc2) hpc2 hlt_bv (by decide)
      with ⟨s3, hr3, hpc3, hm3, hreg3⟩
    exact ⟨s3, ((hr1.thenDo hr2).thenDo hr3).mono (by decide), hpc3, hm3.trans (hm2.trans hm1),
      by rw [hreg3, hs0_2], by rw [hreg3, hs1_2], by rw [hreg3, hs2_2], by rw [hreg3, hs3_2], by rw [hreg3, hs4_2]⟩
  · intro heq
    have hge_bv : BitVec.slt (s2.getReg .x20) (s2.getReg .x9) = false := by
      rw [hs4_2, hs1_2, bv64_slt_ofNat_iff (p + 1) k (by omega) (by omega)]; simp [heq]
    rcases step_blt_false (regions := regions) (Prog.f_138 s2 hpc2) hpc2 hge_bv with ⟨s3, hr3, hpc3, hm3, hreg3⟩
    exact ⟨s3, ((hr1.thenDo hr2).thenDo hr3).mono (by decide), hpc3, hm3.trans (hm2.trans hm1),
      by rw [hreg3, hs0_2], by rw [hreg3, hs1_2], by rw [hreg3, hs2_2], by rw [hreg3, hs3_2]⟩

/-- Helper: step from `bar_j` exit (`134`, `j+1 > i`) back to `bar_i` (`79`) with `s5 = i + 1`. -/
private theorem step_bar_i_next {regions : MemoryRegions} {s : State}
    {s0 k outBase m p i : Nat} (hi : i < 4)
    (hpc : s.pc = pcOf 134)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p) (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (i + 1))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p)) :
    ∃ s', RunsWithin regions Prog.image s s' 3 ∧ s'.pc = pcOf 79 ∧ s'.mem = s.mem ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧ s'.getReg .x21 = BitVec.ofNat 64 (i + 1) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (mAddr s0 p p) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (dAddr s0 p) := by
  have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x22) = true := by
    rw [hs5, hs6, bv64_slt_ofNat_iff i (i + 1) (by omega) (by omega)]; simp
  rcases step_bge_false (regions := regions) (Prog.f_134 s hpc) hpc hlt with ⟨s1, hr1, hpc1, hm1, hreg1⟩
  rcases step_addi (regions := regions) (Prog.f_135 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hs5_2 : s2.getReg .x21 = BitVec.ofNat 64 (i + 1) := by rw [hrd2 (by decide), hreg1, hs5, bv64_add_one]
  rcases step_jal (regions := regions) (Prog.f_136 s2 hpc2) hpc2 (by decide : pcOf 136 + signExtend21 _ = pcOf 79)
    with ⟨s3, hr3, hpc3, hm3, _, hfr3⟩
  refine ⟨s3, ((hr1.thenDo hr2).thenDo hr3).mono (by decide), hpc3, hm3.trans (hm2.trans hm1),
    by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hreg1, hs0],
    by rw [hfr3 .x9 (by decide), hfr2 .x9 (by decide), hreg1, hs1],
    by rw [hfr3 .x18 (by decide), hfr2 .x18 (by decide), hreg1, hs2],
    by rw [hfr3 .x19 (by decide), hfr2 .x19 (by decide), hreg1, hs3],
    by rw [hfr3 .x20 (by decide), hfr2 .x20 (by decide), hreg1, hs4],
    by rw [hfr3 .x21 (by decide), hs5_2],
    by rw [hfr3 .x23 (by decide), hfr2 .x23 (by decide), hreg1, hs7],
    by rw [hfr3 .x24 (by decide), hfr2 .x24 (by decide), hreg1, hs8]⟩

/-- Helper: `bar_i` entry check (`79 -> 80` when `i < k`). -/
private theorem step_bar_i_enter {regions : MemoryRegions} {s : State}
    {k i : Nat} (hik : i < k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 79) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k) (hs5 : s.getReg .x21 = BitVec.ofNat 64 i) :
    ∃ s', RunsWithin regions Prog.image s s' 1 ∧ s'.pc = pcOf 80 ∧ s'.mem = s.mem ∧ ∀ r, s'.getReg r = s.getReg r := by
  have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x9) = true := by
    rw [hs5, hs1, bv64_slt_ofNat_iff i k (by omega) (by omega)]; simp [hik]
  exact step_bge_false (regions := regions) (Prog.f_79 s hpc) hpc hlt

/-- Helper: `bar_j` loop back (`134 -> 97` when `j ≤ i`). -/
private theorem step_bar_j_cont {regions : MemoryRegions} {s : State}
    {i j : Nat} (hji : j ≤ i) (hi : i < 4)
    (hpc : s.pc = pcOf 134) (hs5 : s.getReg .x21 = BitVec.ofNat 64 i) (hs6 : s.getReg .x22 = BitVec.ofNat 64 j) :
    ∃ s', RunsWithin regions Prog.image s s' 1 ∧ s'.pc = pcOf 97 ∧ s'.mem = s.mem ∧ ∀ r, s'.getReg r = s.getReg r := by
  have hge : BitVec.slt (s.getReg .x21) (s.getReg .x22) = false := by
    rw [hs5, hs6, bv64_slt_ofNat_iff i j (by omega) (by omega)]; simp [show ¬(i < j) by omega]
  exact step_bge_true (regions := regions) (target := 97) (Prog.f_134 s hpc) hpc hge (by decide)

/-- Helper: frame preservation for any address outside `[s0+128, s0+640)`, `[s0+672, s0+800)`, `[s0+800, s0+1464)`. -/
private theorem bar_mem_outside {s1 s2 : State} {s0 lo hi : Nat}
    (hmo : MemEqOutside s1 s2 lo hi) (hlo : s0 + 128 ≤ lo) (hhi : hi ≤ s0 + 1464)
    (hlo_d0 : hi ≤ s0 + 640 ∨ s0 + 672 ≤ lo) :
    (∀ a : Word, (a.toNat < s0 + 128 ∨ s0 + 1464 ≤ a.toNat) → s2.getMem a = s1.getMem a) ∧
    (∀ d, d < 32 → s0 + 640 + 32 < 2 ^ 64 →
      s2.getMem (BitVec.ofNat 64 (s0 + 640 + d)) = s1.getMem (BitVec.ofNat 64 (s0 + 640 + d))) := by
  refine ⟨fun a ha => hmo a (by omega), fun d hd hlt => ?_⟩
  apply hmo; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- Bareiss pass `p = 0` (`58 -> 58` for `k ≥ 2`): writes `d[1] = barD B 1`, `nu[i][0] = barNu B i 0` (`1 ≤ i < k`),
and `M[i][j] = barU1 B i j` (`1 ≤ j ≤ i < k`). -/
private theorem spec_bareiss_p0 {regions : MemoryRegions} {s : State}
    {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 58)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 0)
    (hM : ∀ i j : Fin 4, i.val < k → j.val ≤ i.val → read256Int s (mAddr s0 i.val j.val) = gram B i j)
    (hd0 : read256Int s (dAddr s0 0) = 1) :
    ∃ s', RunsWithin regions Prog.image s s' 2400 ∧
      s'.pc = pcOf 58 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 1 ∧
      read256Int s' (dAddr s0 0) = 1 ∧
      read256Int s' (dAddr s0 1) = barD B 1 ∧
      (∀ i : Fin 4, 1 ≤ i.val → i.val < k → read256Int s' (nuAddr s0 i.val 0) = barNu B i 0) ∧
      (∀ i j : Fin 4, 1 ≤ j.val → j.val ≤ i.val → i.val < k → read256Int s' (mAddr s0 i.val j.val) = barU1 B i j) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 1464) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hgram_abs : ∀ a b : Fin 4, a.val < k → b.val < k → |gram B a b| ≤ 2 ^ 37 :=
    fun a b ha hb => dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm a ha) (hBnorm b hb)
  have hprod_bd : ∀ a b c d : Fin 4, a.val < k → b.val < k → c.val < k → d.val < k →
      -(2 ^ 254) < gram B a b * gram B c d ∧ gram B a b * gram B c d < 2 ^ 254 := by
    intro a b c d ha hb hc hd
    have h1 := hgram_abs a b ha hb; have h2 := hgram_abs c d hc hd
    have h3 : |gram B a b * gram B c d| ≤ 2 ^ 37 * 2 ^ 37 := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [abs_le] at h3; constructor <;> omega
  -- Helper: run bar_i for a single i ∈ {1, 2, 3} with p = 0!
  have hstep_i : ∀ {st : State} (i : Nat) (hi1 : 1 ≤ i) (hik : i < k),
      st.pc = pcOf 79 →
      st.getReg .x8 = BitVec.ofNat 64 s0 → st.getReg .x9 = BitVec.ofNat 64 k →
      st.getReg .x18 = BitVec.ofNat 64 outBase → st.getReg .x19 = BitVec.ofNat 64 m →
      st.getReg .x20 = BitVec.ofNat 64 0 → st.getReg .x21 = BitVec.ofNat 64 i →
      st.getReg .x23 = BitVec.ofNat 64 (mAddr s0 0 0) → st.getReg .x24 = BitVec.ofNat 64 (dAddr s0 0) →
      read256Int st (dAddr s0 0) = 1 →
      (∀ r : Fin 4, r.val < k → read256Int st (mAddr s0 r.val 0) = gram B r 0) →
      (∀ j : Fin 4, 1 ≤ j.val → j.val ≤ i → read256Int st (mAddr s0 i j.val) = gram B ⟨i, by omega⟩ j) →
      ∃ st', RunsWithin regions Prog.image st st' (245 * i + 25) ∧
        st'.pc = pcOf 79 ∧
        st'.getReg .x8 = BitVec.ofNat 64 s0 ∧ st'.getReg .x9 = BitVec.ofNat 64 k ∧
        st'.getReg .x18 = BitVec.ofNat 64 outBase ∧ st'.getReg .x19 = BitVec.ofNat 64 m ∧
        st'.getReg .x20 = BitVec.ofNat 64 0 ∧ st'.getReg .x21 = BitVec.ofNat 64 (i + 1) ∧
        st'.getReg .x23 = BitVec.ofNat 64 (mAddr s0 0 0) ∧ st'.getReg .x24 = BitVec.ofNat 64 (dAddr s0 0) ∧
        read256Int st' (nuAddr s0 i 0) = barNu B ⟨i, by omega⟩ 0 ∧
        (∀ j : Fin 4, 1 ≤ j.val → j.val ≤ i → read256Int st' (mAddr s0 i j.val) = barU1 B ⟨i, by omega⟩ j) ∧
        (∀ a : Word, (a.toNat < mAddr s0 i 1 ∨ mAddr s0 i (i + 1) ≤ a.toNat) →
          (a.toNat < nuAddr s0 i 0 ∨ nuAddr s0 i 0 + 32 ≤ a.toNat) →
          (a.toNat < s0 + 1312 ∨ s0 + 1464 ≤ a.toNat) → st'.getMem a = st.getMem a) := by
    intro st i hi1 hik hpc_i hs0_i hs1_i hs2_i hs3_i hs4_i hs5_i hs7_i hs8_i hd0_i hcol0 hrowi
    rcases step_bar_i_enter hik hk4 hpc_i hs1_i hs5_i with ⟨st0, hr0, hpc0, hm0, hreg0⟩
    rcases step_bar_i_head hlay (p := 0) (i := i) (by decide) (by omega) hpc0
      (by rw [hreg0, hs0_i]) (by rw [hreg0, hs1_i]) (by rw [hreg0, hs2_i]) (by rw [hreg0, hs3_i])
      (by rw [hreg0, hs4_i]) (by rw [hreg0, hs5_i]) (by rw [hreg0, hs7_i]) (by rw [hreg0, hs8_i])
      with ⟨st1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, hs6_1, hs7_1, hs8_1, hs9_1, hnu1, hmo1⟩
    -- Inner j-loop for j = 1..i (1 ≤ i ≤ 3)
    have hjl : ∀ (rem : Nat), ∀ {su : State} (j : Nat),
        j + rem = i + 1 → 1 ≤ j → 1 ≤ rem →
        su.pc = pcOf 97 →
        su.getReg .x8 = BitVec.ofNat 64 s0 → su.getReg .x9 = BitVec.ofNat 64 k →
        su.getReg .x18 = BitVec.ofNat 64 outBase → su.getReg .x19 = BitVec.ofNat 64 m →
        su.getReg .x20 = BitVec.ofNat 64 0 → su.getReg .x21 = BitVec.ofNat 64 i →
        su.getReg .x22 = BitVec.ofNat 64 j →
        su.getReg .x23 = BitVec.ofNat 64 (mAddr s0 0 0) → su.getReg .x24 = BitVec.ofNat 64 (dAddr s0 0) →
        su.getReg .x25 = BitVec.ofNat 64 (mAddr s0 i 0) →
        read256Int su (dAddr s0 0) = 1 →
        (∀ r : Fin 4, r.val < k → read256Int su (mAddr s0 r.val 0) = gram B r 0) →
        (∀ j' : Fin 4, j ≤ j'.val → j'.val ≤ i → read256Int su (mAddr s0 i j'.val) = gram B ⟨i, by omega⟩ j') →
        ∃ su', RunsWithin regions Prog.image su su' (237 * rem) ∧ su'.pc = pcOf 134 ∧
          su'.getReg .x8 = BitVec.ofNat 64 s0 ∧ su'.getReg .x9 = BitVec.ofNat 64 k ∧
          su'.getReg .x18 = BitVec.ofNat 64 outBase ∧ su'.getReg .x19 = BitVec.ofNat 64 m ∧
          su'.getReg .x20 = BitVec.ofNat 64 0 ∧ su'.getReg .x21 = BitVec.ofNat 64 i ∧
          su'.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
          su'.getReg .x23 = BitVec.ofNat 64 (mAddr s0 0 0) ∧ su'.getReg .x24 = BitVec.ofNat 64 (dAddr s0 0) ∧
          (∀ j' : Fin 4, j ≤ j'.val → j'.val ≤ i → read256Int su' (mAddr s0 i j'.val) = barU1 B ⟨i, by omega⟩ j') ∧
          (∀ a : Word, (a.toNat < mAddr s0 i j ∨ mAddr s0 i (i + 1) ≤ a.toNat) →
            (a.toNat < s0 + 1312 ∨ s0 + 1464 ≤ a.toNat) → su'.getMem a = su.getMem a) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ h1; omega
      | succ rr ihj =>
        intro su j hjr hj1 _ hpcu hs0u hs1u hs2u hs3u hs4u hs5u hs6u hs7u hs8u hs9u hd0u hc0u hru
        rcases step_bar_j_body hlay (p := 0) (i := i) (j := j) (by omega) (by omega) (by omega)
          hpcu hs0u hs1u hs2u hs3u hs4u hs5u hs6u hs7u hs8u hs9u
          (hc0u 0 (by dsimp; omega)) (hru ⟨j, by omega⟩ le_rfl (by dsimp; omega)) (hc0u ⟨i, by omega⟩ (by dsimp; exact hik))
          (hc0u ⟨j, by omega⟩ (by dsimp; omega)) hd0u
          (hprod_bd 0 0 ⟨i, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; exact hik) (by dsimp; omega))
          (hprod_bd ⟨i, by omega⟩ 0 ⟨j, by omega⟩ 0 (by dsimp; exact hik) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by decide) (by decide) (fun h => absurd rfl h)
          with ⟨su1, hru1, hpcu1, hs0u1, hs1u1, hs2u1, hs3u1, hs4u1, hs5u1, hs6u1, hs7u1, hs8u1, hs9u1, hval1, hmem1⟩
        simp only [↓reduceIte] at hru1 hval1
        have hbar1 : read256Int su1 (mAddr s0 i j) = barU1 B ⟨i, by omega⟩ ⟨j, by omega⟩ := by
          rw [hval1]; unfold barU1; rfl
        cases rr with
        | zero =>
          have hji : j = i := by omega
          refine ⟨su1, hru1.mono (by omega), hpcu1, hs0u1, hs1u1, hs2u1, hs3u1, hs4u1, hs5u1,
            by rw [hs6u1, hji], hs7u1, hs8u1, ?_, ?_⟩
          · intro j' hj'1 hj'2
            have hj'eq : j' = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega); rw [hj'eq]; exact hbar1
          · intro a ha htmp; exact hmem1 a (by unfold mAddr at ha ⊢; omega) htmp
        | succ rr' =>
          rcases step_bar_j_cont (by omega) (by omega) hpcu1 hs5u1 hs6u1 with ⟨su2, hru2, hpcu2, hmu2, hregu2⟩
          have hpres2 : ∀ a : Word, (a.toNat < mAddr s0 i j ∨ mAddr s0 i j + 32 ≤ a.toNat) →
              (a.toNat < s0 + 1312 ∨ s0 + 1464 ≤ a.toNat) → su2.getMem a = su.getMem a := fun a ha htmp => by
            simp only [MachineState.getMem, hmu2]; exact hmem1 a ha htmp
          have hread_pres : ∀ addr : Nat, addr + 32 < 2 ^ 64 →
              (addr + 24 < mAddr s0 i j ∨ mAddr s0 i j + 32 ≤ addr) →
              (addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) → read256Int su2 addr = read256Int su addr := by
            intro addr hlt h1 h2; unfold read256Int read256Bv read256Nat
            have hpt : ∀ d, d ≤ 24 → su2.getMem (BitVec.ofNat 64 (addr + d)) = su.getMem (BitVec.ofNat 64 (addr + d)) := by
              intro d hd; apply hpres2
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            rw [show BitVec.ofNat 64 addr = BitVec.ofNat 64 (addr + 0) by rfl, hpt 0 (by omega),
                hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
          rcases ihj (j + 1) (by omega) (by omega) (by omega) hpcu2
            (by rw [hregu2, hs0u1]) (by rw [hregu2, hs1u1]) (by rw [hregu2, hs2u1]) (by rw [hregu2, hs3u1])
            (by rw [hregu2, hs4u1]) (by rw [hregu2, hs5u1]) (by rw [hregu2, hs6u1])
            (by rw [hregu2, hs7u1]) (by rw [hregu2, hs8u1]) (by rw [hregu2, hs9u1])
            (by rw [hread_pres _ (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)), hd0u])
            (fun r hr => by
              rw [hread_pres _ (mSlot hlay r.isLt (by decide)).hlt
                (by unfold mAddr; by_cases hri : r.val ≤ i <;> omega)
                (Or.inl (by unfold mAddr; omega)), hc0u r hr])
            (fun j' hj'1 hj'2 => by
              rw [hread_pres _ (mSlot hlay (by omega) j'.isLt).hlt (Or.inr (by unfold mAddr; omega))
                (Or.inl (by unfold mAddr; omega)), hru j' (by omega) hj'2])
            with ⟨suf, hruf, hpcuf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, hs6f, hs7f, hs8f, hvf, hmf⟩
          refine ⟨suf, ((hru1.thenDo hru2).thenDo hruf).mono (Nat.le_of_eq (by ring)), hpcuf,
            hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, hs6f, hs7f, hs8f, ?_, ?_⟩
          · intro j' hj'1 hj'2
            by_cases hjeq : j'.val = j
            · have hj'eq : j' = ⟨j, by omega⟩ := Fin.ext hjeq; rw [hj'eq]
              have hslot := mSlot hlay (i := i) (j := j) (by omega) (by omega)
              unfold read256Int read256Bv read256Nat
              have hpt : ∀ d, d ≤ 24 → suf.getMem (BitVec.ofNat 64 (mAddr s0 i j + d)) = su1.getMem (BitVec.ofNat 64 (mAddr s0 i j + d)) := by
                intro d hd; rw [hmf _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold mAddr; omega))
                  (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold mAddr; omega))]
                simp only [MachineState.getMem, hmu2]
              rw [show BitVec.ofNat 64 (mAddr s0 i j) = BitVec.ofNat 64 (mAddr s0 i j + 0) by rfl,
                  hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
              exact hbar1
            · exact hvf j' (by omega) hj'2
          · intro a ha htmp
            rw [hmf a (by unfold mAddr at ha ⊢; omega) htmp, hpres2 a (by unfold mAddr at ha ⊢; omega) htmp]
    rcases hjl i 1 (by omega) le_rfl hi1 hpc1 hs0_1 hs1_1 hs2_1 hs3_1 hs4_1 hs5_1 hs6_1 hs7_1 hs8_1 hs9_1
      (by rw [read256Int_of_memEqOutside hmo1 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega)),
              read256Int_of_mem_eq hm0, hd0_i])
      (fun r hr => by rw [read256Int_of_memEqOutside hmo1 (mSlot hlay r.isLt (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega)),
                          read256Int_of_mem_eq hm0, hcol0 r hr])
      (fun j' hj'1 hj'2 => by rw [read256Int_of_memEqOutside hmo1 (mSlot hlay (by omega) j'.isLt).hlt (Or.inl (by unfold mAddr nuAddr; omega)),
                                  read256Int_of_mem_eq hm0, hrowi j' hj'1 hj'2])
      with ⟨st2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs6_2, hs7_2, hs8_2, hv2, hm2⟩
    rcases step_bar_i_next (by omega) hpc2 hs0_2 hs1_2 hs2_2 hs3_2 hs4_2 hs5_2 hs6_2 hs7_2 hs8_2
      with ⟨st3, hr3, hpc3, hm3, hs0_3, hs1_3, hs2_3, hs3_3, hs4_3, hs5_3, hs7_3, hs8_3⟩
    refine ⟨st3, (((hr0.thenDo hr1).thenDo hr2).thenDo hr3).mono (by omega), hpc3,
      hs0_3, hs1_3, hs2_3, hs3_3, hs4_3, hs5_3, hs7_3, hs8_3, ?_, ?_, ?_⟩
    · have hslot := nuSlot hlay (i := i) (j := 0) (by omega) (by decide)
      have hread_nu : read256Int st2 (nuAddr s0 i 0) = read256Int st1 (nuAddr s0 i 0) := by
        unfold read256Int read256Bv read256Nat
        have hpt : ∀ d, d ≤ 24 → st2.getMem (BitVec.ofNat 64 (nuAddr s0 i 0 + d)) = st1.getMem (BitVec.ofNat 64 (nuAddr s0 i 0 + d)) := by
          intro d hd; apply hm2
          · right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold mAddr nuAddr; omega
          · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold nuAddr; omega
        rw [show BitVec.ofNat 64 (nuAddr s0 i 0) = BitVec.ofNat 64 (nuAddr s0 i 0 + 0) by rfl,
            hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
      rw [read256Int_of_mem_eq hm3, hread_nu, hnu1,
          read256Int_of_mem_eq hm0, hcol0 ⟨i, by omega⟩ (by dsimp; exact hik)]; rfl
    · intro j hj1 hj2; rw [read256Int_of_mem_eq hm3]; exact hv2 j hj1 hj2
    · intro a ha1 ha2 ha3
      simp only [MachineState.getMem, hm3]; change st2.getMem a = _
      rw [hm2 a ha1 ha3, hmo1 a ha2]; simp only [MachineState.getMem, hm0]
  -- Now run p = 0 header and iterate i = 1..k-1!
  rcases step_bar_p_head hlay (p := 0) (by decide) hpc hs0 hs1 hs2 hs3 hs4
    with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, hs7_1, hs8_1, hd1_1, hmo1⟩
  have hd1_val : read256Int s1 (dAddr s0 1) = barD B 1 := by
    have h00 : read256Int s (mAddr s0 0 0) = gram B 0 0 := hM 0 0 (by omega) le_rfl
    rw [hd1_1, h00]; rfl
  have hd0_1 : read256Int s1 (dAddr s0 0) = 1 := by
    rw [read256Int_of_memEqOutside hmo1 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr; omega)), hd0]
  have hM_1 : ∀ i j : Fin 4, i.val < k → j.val ≤ i.val → read256Int s1 (mAddr s0 i.val j.val) = gram B i j := by
    intro i j hi hj
    rw [read256Int_of_memEqOutside hmo1 (mSlot hlay i.isLt j.isLt).hlt (Or.inl (by unfold mAddr dAddr; omega)), hM i j hi hj]
  -- Loop over i = 1..k-1 via induction on rem = k - i
  have hloop_i : ∀ (rem : Nat), ∀ {st : State} (i : Nat),
      i + rem = k → 1 ≤ i → 1 ≤ rem →
      st.pc = pcOf 79 →
      st.getReg .x8 = BitVec.ofNat 64 s0 → st.getReg .x9 = BitVec.ofNat 64 k →
      st.getReg .x18 = BitVec.ofNat 64 outBase → st.getReg .x19 = BitVec.ofNat 64 m →
      st.getReg .x20 = BitVec.ofNat 64 0 → st.getReg .x21 = BitVec.ofNat 64 i →
      st.getReg .x23 = BitVec.ofNat 64 (mAddr s0 0 0) → st.getReg .x24 = BitVec.ofNat 64 (dAddr s0 0) →
      read256Int st (dAddr s0 0) = 1 →
      (∀ r : Fin 4, r.val < k → read256Int st (mAddr s0 r.val 0) = gram B r 0) →
      (∀ i' j' : Fin 4, i ≤ i'.val → i'.val < k → 1 ≤ j'.val → j'.val ≤ i'.val →
        read256Int st (mAddr s0 i'.val j'.val) = gram B i' j') →
      ∃ sf, RunsWithin regions Prog.image st sf (765 * rem) ∧
        sf.pc = pcOf 79 ∧
        sf.getReg .x8 = BitVec.ofNat 64 s0 ∧ sf.getReg .x9 = BitVec.ofNat 64 k ∧
        sf.getReg .x18 = BitVec.ofNat 64 outBase ∧ sf.getReg .x19 = BitVec.ofNat 64 m ∧
        sf.getReg .x20 = BitVec.ofNat 64 0 ∧ sf.getReg .x21 = BitVec.ofNat 64 k ∧
        (∀ i' : Fin 4, i ≤ i'.val → i'.val < k → read256Int sf (nuAddr s0 i'.val 0) = barNu B i' 0) ∧
        (∀ i' j' : Fin 4, i ≤ i'.val → i'.val < k → 1 ≤ j'.val → j'.val ≤ i'.val →
          read256Int sf (mAddr s0 i'.val j'.val) = barU1 B i' j') ∧
        (∀ a : Word, (a.toNat < s0 + 128 + 128 * i ∨ s0 + 640 ≤ a.toNat) →
          (a.toNat < s0 + 800 + 128 * i ∨ s0 + 1464 ≤ a.toNat) → sf.getMem a = st.getMem a) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ h1; omega
    | succ rr ihi =>
      intro st i hir hi1 _ hpc_i hs0_i hs1_i hs2_i hs3_i hs4_i hs5_i hs7_i hs8_i hd0_i hc0 hremM
      rcases hstep_i i hi1 (by omega) hpc_i hs0_i hs1_i hs2_i hs3_i hs4_i hs5_i hs7_i hs8_i hd0_i hc0
        (fun j hj1 hj2 => hremM ⟨i, by omega⟩ j (by dsimp; exact le_rfl) (by dsimp; omega) hj1 hj2)
        with ⟨st1, hr_i, hpc_i1, hs0_i1, hs1_i1, hs2_i1, hs3_i1, hs4_i1, hs5_i1, hs7_i1, hs8_i1, hnu_i, hM_i, hmem_i⟩
      cases rr with
      | zero =>
        have hik : i + 1 = k := by omega
        refine ⟨st1, hr_i.mono (by omega), hpc_i1, hs0_i1, hs1_i1, hs2_i1, hs3_i1, hs4_i1, by rw [hs5_i1, hik],
          ?_, ?_, ?_⟩
        · intro i' hi'1 hi'2; have hi'eq : i' = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega); rw [hi'eq]; exact hnu_i
        · intro i' j' hi'1 hi'2 hj1 hj2; have hi'eq : i' = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega); rw [hi'eq]; exact hM_i j' hj1 (by omega)
        · intro a ha1 ha2; exact hmem_i a (by unfold mAddr; omega) (by unfold nuAddr; omega) (by omega)
      | succ rr' =>
        have hread_i : ∀ addr : Nat, addr + 32 < 2 ^ 64 →
            (addr + 24 < mAddr s0 i 1 ∨ mAddr s0 i (i + 1) ≤ addr) →
            (addr + 24 < nuAddr s0 i 0 ∨ nuAddr s0 i 0 + 32 ≤ addr) →
            (addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) → read256Int st1 addr = read256Int st addr := by
          intro addr hlt h1 h2 h3; unfold read256Int read256Bv read256Nat
          have hpt : ∀ d, d ≤ 24 → st1.getMem (BitVec.ofNat 64 (addr + d)) = st.getMem (BitVec.ofNat 64 (addr + d)) := by
            intro d hd; apply hmem_i
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          rw [show BitVec.ofNat 64 addr = BitVec.ofNat 64 (addr + 0) by rfl,
              hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
        rcases ihi (i + 1) (by omega) (by omega) (by omega) hpc_i1
          hs0_i1 hs1_i1 hs2_i1 hs3_i1 hs4_i1 hs5_i1 hs7_i1 hs8_i1
          (by rw [hread_i _ (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
                  (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega)), hd0_i])
          (fun r hr => by
            rw [hread_i _ (mSlot hlay r.isLt (by decide)).hlt
              (by unfold mAddr; by_cases hri : r.val ≤ i <;> omega)
              (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega)), hc0 r hr])
          (fun i' j' hi'1 hi'2 hj1 hj2 => by
            rw [hread_i _ (mSlot hlay i'.isLt j'.isLt).hlt (Or.inr (by unfold mAddr; omega))
              (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega)),
              hremM i' j' (by omega) hi'2 hj1 hj2])
          with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, hnuf, hMf, hmemf⟩
        refine ⟨sf, (hr_i.thenDo hrf).mono (by omega), hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, ?_, ?_, ?_⟩
        · intro i' hi'1 hi'2
          by_cases hieq : i'.val = i
          · have hi'eq : i' = ⟨i, by omega⟩ := Fin.ext hieq; rw [hi'eq]
            have hslot := nuSlot hlay (i := i) (j := 0) (by omega) (by decide)
            unfold read256Int read256Bv read256Nat
            have hpt : ∀ d, d ≤ 24 → sf.getMem (BitVec.ofNat 64 (nuAddr s0 i 0 + d)) = st1.getMem (BitVec.ofNat 64 (nuAddr s0 i 0 + d)) := by
              intro d hd; apply hmemf
              · right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold nuAddr; omega
              · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold nuAddr; omega
            rw [show BitVec.ofNat 64 (nuAddr s0 i 0) = BitVec.ofNat 64 (nuAddr s0 i 0 + 0) by rfl,
                hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
            exact hnu_i
          · exact hnuf i' (by omega) hi'2
        · intro i' j' hi'1 hi'2 hj1 hj2
          by_cases hieq : i'.val = i
          · have hi'eq : i' = ⟨i, by omega⟩ := Fin.ext hieq; rw [hi'eq]
            have hslot := mSlot hlay (i := i) (j := j'.val) (by omega) j'.isLt
            unfold read256Int read256Bv read256Nat
            have hpt : ∀ d, d ≤ 24 → sf.getMem (BitVec.ofNat 64 (mAddr s0 i j'.val + d)) = st1.getMem (BitVec.ofNat 64 (mAddr s0 i j'.val + d)) := by
              intro d hd; apply hmemf
              · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold mAddr; omega
              · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold mAddr; omega
            rw [show BitVec.ofNat 64 (mAddr s0 i j'.val) = BitVec.ofNat 64 (mAddr s0 i j'.val + 0) by rfl,
                hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
            exact hM_i j' hj1 (by omega)
          · exact hMf i' j' (by omega) hi'2 hj1 hj2
        · intro a ha1 ha2
          rw [hmemf a (by omega) (by omega), hmem_i a (by unfold mAddr; omega) (by unfold nuAddr; omega) (by omega)]
  rcases hloop_i (k - 1) 1 (by omega) le_rfl (by omega) hpc1
    hs0_1 hs1_1 hs2_1 hs3_1 hs4_1 hs5_1 hs7_1 hs8_1 hd0_1
    (fun r hr => hM_1 r 0 hr (Nat.zero_le _))
    (fun i' j' _ hi'2 _ hj2 => hM_1 i' j' hi'2 hj2)
    with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hnu2, hM2, hmem2⟩
  rcases (step_bar_p_end (p := 0) (by omega) hk4 hpc2 hs0_2 hs1_2 hs2_2 hs3_2 hs4_2 hs5_2).1 (by omega)
    with ⟨s3, hr3, hpc3, hm3, hs0_3, hs1_3, hs2_3, hs3_3, hs4_3⟩
  have hread2_d : ∀ p : Nat, p ≤ 1 → read256Int s3 (dAddr s0 p) = read256Int s1 (dAddr s0 p) := by
    intro p hp; rw [read256Int_of_mem_eq hm3]
    have hslot := dSlot hlay (p := p) (by omega)
    unfold read256Int read256Bv read256Nat
    have hpt : ∀ d, d ≤ 24 → s2.getMem (BitVec.ofNat 64 (dAddr s0 p + d)) = s1.getMem (BitVec.ofNat 64 (dAddr s0 p + d)) := by
      intro d hd; apply hmem2
      · right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold dAddr; omega
      · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot.hlt; omega)]; unfold dAddr; omega
    rw [show BitVec.ofNat 64 (dAddr s0 p) = BitVec.ofNat 64 (dAddr s0 p + 0) by rfl,
        hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
  refine ⟨s3, ((hr1.thenDo hr2).thenDo hr3).mono (by omega), hpc3, hs0_3, hs1_3, hs2_3, hs3_3, hs4_3,
    by rw [hread2_d 0 (by omega), hd0_1],
    by rw [hread2_d 1 le_rfl, hd1_val],
    fun i hi1 hi2 => by rw [read256Int_of_mem_eq hm3]; exact hnu2 i hi1 hi2,
    fun i j hj1 hj2 hi2 => by rw [read256Int_of_mem_eq hm3]; exact hM2 i j (by omega) hi2 hj1 hj2, ?_⟩
  intro a ha
  simp only [MachineState.getMem, hm3]; change s2.getMem a = s.getMem a
  rw [hmem2 a (by omega) (by omega), hmo1 a (by unfold dAddr; omega)]

private theorem read256Int_of_bar_j_pres {s0 : Nat} {s1 s2 : State} {addr mi mj : Nat}
    (hpres : ∀ a : Word, (a.toNat < mAddr s0 mi mj ∨ mAddr s0 mi mj + 32 ≤ a.toNat) →
      (a.toNat < s0 + 1312 ∨ s0 + 1464 ≤ a.toNat) → s2.getMem a = s1.getMem a)
    (hlt : addr + 32 < 2 ^ 64)
    (h1 : addr + 24 < mAddr s0 mi mj ∨ mAddr s0 mi mj + 32 ≤ addr)
    (h2 : addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) :
    read256Int s2 addr = read256Int s1 addr := by
  unfold read256Int read256Bv read256Nat
  have hpt : ∀ d, d ≤ 24 → s2.getMem (BitVec.ofNat 64 (addr + d)) = s1.getMem (BitVec.ofNat 64 (addr + d)) := by
    intro d hd; apply hpres
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [show BitVec.ofNat 64 addr = BitVec.ofNat 64 (addr + 0) by rfl,
      hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]

/-- Bareiss `k = 4` tail from `pcOf 79` (after `p = 1` header) to `pcOf 139` (`≤ 48000` cycles). -/
private theorem spec_bareiss_k4 {regions : MemoryRegions} {s2 : State} {s0 outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0)
    (hd1_pos : 0 < barD B 1) (hd1_hi : barD B 1 < 2 ^ 255)
    (hd2_pos : 0 < barD B 2) (hd2_hi : barD B 2 < 2 ^ 255)
    (hu1_prod : ∀ a b c d : Fin 4, -(2 ^ 254) < barU1 B a b * barU1 B c d ∧ barU1 B a b * barU1 B c d < 2 ^ 254)
    (hu2_prod : ∀ a b c d : Fin 4, -(2 ^ 254) < barU2 B a b * barU2 B c d ∧ barU2 B a b * barU2 B c d < 2 ^ 254)
    (hpc2 : s2.pc = pcOf 79)
    (hs0_2 : s2.getReg .x8 = BitVec.ofNat 64 s0) (hs1_2 : s2.getReg .x9 = BitVec.ofNat 64 4)
    (hs2_2 : s2.getReg .x18 = BitVec.ofNat 64 outBase) (hs3_2 : s2.getReg .x19 = BitVec.ofNat 64 m)
    (hs4_2 : s2.getReg .x20 = BitVec.ofNat 64 1) (hs5_2 : s2.getReg .x21 = BitVec.ofNat 64 2)
    (hs7_2 : s2.getReg .x23 = BitVec.ofNat 64 (mAddr s0 1 1))
    (hs8_2 : s2.getReg .x24 = BitVec.ofNat 64 (dAddr s0 1))
    (hd0_2 : read256Int s2 (dAddr s0 0) = barD B 0)
    (hd1_2 : read256Int s2 (dAddr s0 1) = barD B 1)
    (hd2_val : read256Int s2 (dAddr s0 2) = barD B 2)
    (hnu0_2 : ∀ i : Fin 4, 1 ≤ i.val → read256Int s2 (nuAddr s0 i.val 0) = barNu B i 0)
    (hU1_2 : ∀ i j : Fin 4, 1 ≤ j.val → j.val ≤ i.val → read256Int s2 (mAddr s0 i.val j.val) = barU1 B i j) :
    ∃ sf, RunsWithin regions Prog.image s2 sf 49000 ∧
      sf.pc = pcOf 139 ∧
      sf.getReg .x8 = BitVec.ofNat 64 s0 ∧ sf.getReg .x9 = BitVec.ofNat 64 4 ∧
      sf.getReg .x18 = BitVec.ofNat 64 outBase ∧ sf.getReg .x19 = BitVec.ofNat 64 m ∧
      (∀ p : Fin 5, read256Int sf (dAddr s0 p.val) = barD B p) ∧
      (∀ i j : Fin 4, j.val < i.val → read256Int sf (nuAddr s0 i.val j.val) = barNu B i j) ∧
      MemEqOutside s2 sf (s0 + 128) (s0 + 1464) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  -- p = 1, i = 2, j = 2
  rcases step_bar_i_enter (i := 2) (k := 4) (by decide) (by decide) hpc2 hs1_2 hs5_2 with ⟨s3a, hr3a, hpc3a, hm3a, hreg3a⟩
  rcases step_bar_i_head hlay (p := 1) (i := 2) (by decide) (by decide) hpc3a
    (by rw [hreg3a, hs0_2]) (by rw [hreg3a, hs1_2]) (by rw [hreg3a, hs2_2]) (by rw [hreg3a, hs3_2])
    (by rw [hreg3a, hs4_2]) (by rw [hreg3a, hs5_2]) (by rw [hreg3a, hs7_2]) (by rw [hreg3a, hs8_2])
    with ⟨s3b, hr3b, hpc3b, hs0_3b, hs1_3b, hs2_3b, hs3_3b, hs4_3b, hs5_3b, hs6_3b, hs7_3b, hs8_3b, hs9_3b, hnu21_3b, hmo3b⟩
  have hmo3b_2 : MemEqOutside s2 s3b (nuAddr s0 2 1) (nuAddr s0 2 1 + 32) := (MemEqOutside.of_eq hm3a _ _).trans hmo3b
  have hnu21_val : read256Int s3b (nuAddr s0 2 1) = barNu B 2 1 := by
    rw [hnu21_3b, read256Int_of_mem_eq hm3a]; exact hU1_2 2 1 le_rfl (by decide)
  rcases step_bar_j_body hlay (p := 1) (i := 2) (j := 2) (by decide) (by decide) (by decide)
    hpc3b hs0_3b hs1_3b hs2_3b hs3_3b hs4_3b hs5_3b hs6_3b hs7_3b hs8_3b hs9_3b
    (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 1) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 1 1 le_rfl le_rfl)
    (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 2) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 2 2 (by decide) le_rfl)
    (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 2 1 le_rfl (by decide))
    (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 2 1 le_rfl (by decide))
    (by rw [read256Int_of_memEqOutside hmo3b_2 (dSlot hlay (p := 1) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega))]; exact hd1_2)
    (hu1_prod 1 1 2 2) (hu1_prod 2 1 2 1)
    hd1_pos hd1_hi (fun _ => ⟨barU2 B 2 2, (bareiss_p1_id B 2 2).symm⟩)
    with ⟨s3c, hr3c, hpc3c, hs0_3c, hs1_3c, hs2_3c, hs3_3c, hs4_3c, hs5_3c, hs6_3c, hs7_3c, hs8_3c, _, hm22_3c, hmem3c⟩
  have hm22_val : read256Int s3c (mAddr s0 2 2) = barU2 B 2 2 := by
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hm22_3c
    rw [hm22_3c]; change (barD2 B * barU1 B 2 2 - barU1 B 2 1 * barU1 B 2 1) / barD1 B = _
    rw [← bareiss_p1_id B 2 2]; exact Int.mul_ediv_cancel_left _ hd1_pos.ne'
  rcases step_bar_i_next (i := 2) (by decide) hpc3c hs0_3c hs1_3c hs2_3c hs3_3c hs4_3c hs5_3c hs6_3c hs7_3c hs8_3c
    with ⟨s3d, hr3d, hpc3d, hm3d, hs0_3d, hs1_3d, hs2_3d, hs3_3d, hs4_3d, hs5_3d, hs7_3d, hs8_3d⟩
  -- p = 1, i = 3, j = 2 then j = 3
  rcases step_bar_i_enter (i := 3) (k := 4) (by decide) (by decide) hpc3d hs1_3d hs5_3d with ⟨s4a, hr4a, hpc4a, hm4a, hreg4a⟩
  rcases step_bar_i_head hlay (p := 1) (i := 3) (by decide) (by decide) hpc4a
    (by rw [hreg4a, hs0_3d]) (by rw [hreg4a, hs1_3d]) (by rw [hreg4a, hs2_3d]) (by rw [hreg4a, hs3_3d])
    (by rw [hreg4a, hs4_3d]) (by rw [hreg4a, hs5_3d]) (by rw [hreg4a, hs7_3d]) (by rw [hreg4a, hs8_3d])
    with ⟨s4b, hr4b, hpc4b, hs0_4b, hs1_4b, hs2_4b, hs3_4b, hs4_4b, hs5_4b, hs6_4b, hs7_4b, hs8_4b, hs9_4b, hnu31_4b, hmo4b⟩
  have hmo4b_3c : MemEqOutside s3c s4b (nuAddr s0 3 1) (nuAddr s0 3 1 + 32) :=
    (MemEqOutside.of_eq (hm4a.trans hm3d) _ _).trans hmo4b
  have hread_s4b_from_s2 : ∀ addr, addr + 32 < 2 ^ 64 →
      (addr + 24 < mAddr s0 2 2 ∨ mAddr s0 2 2 + 32 ≤ addr) →
      (addr + 24 < nuAddr s0 2 1 ∨ nuAddr s0 2 1 + 32 ≤ addr) →
      (addr + 24 < nuAddr s0 3 1 ∨ nuAddr s0 3 1 + 32 ≤ addr) →
      (addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) →
      read256Int s4b addr = read256Int s2 addr := by
    intro addr hlt h1 h2 h3 h4
    rw [read256Int_of_memEqOutside hmo4b_3c hlt h3, read256Int_of_bar_j_pres hmem3c hlt h1 h4,
        read256Int_of_memEqOutside hmo3b_2 hlt h2]
  have hnu31_val : read256Int s4b (nuAddr s0 3 1) = barNu B 3 1 := by
    rw [hnu31_4b, read256Int_of_mem_eq (hm4a.trans hm3d),
        read256Int_of_bar_j_pres hmem3c (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
        read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]
    exact hU1_2 3 1 le_rfl (by decide)
  rcases step_bar_j_body hlay (p := 1) (i := 3) (j := 2) (by decide) (by decide) (by decide)
    hpc4b hs0_4b hs1_4b hs2_4b hs3_4b hs4_4b hs5_4b hs6_4b hs7_4b hs8_4b hs9_4b
    (by rw [hread_s4b_from_s2 _ (mSlot hlay (i := 1) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 1 1 le_rfl le_rfl)
    (by rw [hread_s4b_from_s2 _ (mSlot hlay (i := 3) (j := 2) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 3 2 (by decide) (by decide))
    (by rw [hread_s4b_from_s2 _ (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 3 1 le_rfl (by decide))
    (by rw [hread_s4b_from_s2 _ (mSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 2 1 le_rfl (by decide))
    (by rw [hread_s4b_from_s2 _ (dSlot hlay (p := 1) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega))]; exact hd1_2)
    (hu1_prod 1 1 3 2) (hu1_prod 3 1 2 1)
    hd1_pos hd1_hi (fun _ => ⟨barU2 B 3 2, (bareiss_p1_id B 3 2).symm⟩)
    with ⟨s4c, hr4c, hpc4c, hs0_4c, hs1_4c, hs2_4c, hs3_4c, hs4_4c, hs5_4c, hs6_4c, hs7_4c, hs8_4c, hs9_4c, hm32_4c, hmem4c⟩
  have hm32_val : read256Int s4c (mAddr s0 3 2) = barU2 B 3 2 := by
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hm32_4c
    rw [hm32_4c]; change (barD2 B * barU1 B 3 2 - barU1 B 3 1 * barU1 B 2 1) / barD1 B = _
    rw [← bareiss_p1_id B 3 2]; exact Int.mul_ediv_cancel_left _ hd1_pos.ne'
  rcases step_bar_j_cont (i := 3) (j := 3) le_rfl (by decide) hpc4c hs5_4c hs6_4c with ⟨s4d, hr4d, hpc4d, hm4d, hreg4d⟩
  have hread_s4d_from_s4b : ∀ addr, addr + 32 < 2 ^ 64 →
      (addr + 24 < mAddr s0 3 2 ∨ mAddr s0 3 2 + 32 ≤ addr) →
      (addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) → read256Int s4d addr = read256Int s4b addr := by
    intro addr hlt h1 h2; rw [read256Int_of_mem_eq hm4d]; exact read256Int_of_bar_j_pres hmem4c hlt h1 h2
  rcases step_bar_j_body hlay (p := 1) (i := 3) (j := 3) (by decide) le_rfl (by decide) hpc4d
    (by rw [hreg4d, hs0_4c]) (by rw [hreg4d, hs1_4c]) (by rw [hreg4d, hs2_4c]) (by rw [hreg4d, hs3_4c])
    (by rw [hreg4d, hs4_4c]) (by rw [hreg4d, hs5_4c]) (by rw [hreg4d, hs6_4c])
    (by rw [hreg4d, hs7_4c]) (by rw [hreg4d, hs8_4c]) (by rw [hreg4d, hs9_4c])
    (by rw [hread_s4d_from_s4b _ (mSlot hlay (i := 1) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
            hread_s4b_from_s2 _ (mSlot hlay (i := 1) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 1 1 le_rfl le_rfl)
    (by rw [hread_s4d_from_s4b _ (mSlot hlay (i := 3) (j := 3) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
            hread_s4b_from_s2 _ (mSlot hlay (i := 3) (j := 3) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 3 3 (by decide) le_rfl)
    (by rw [hread_s4d_from_s4b _ (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
            hread_s4b_from_s2 _ (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 3 1 le_rfl (by decide))
    (by rw [hread_s4d_from_s4b _ (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
            hread_s4b_from_s2 _ (mSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold mAddr; omega))]; exact hU1_2 3 1 le_rfl (by decide))
    (by rw [hread_s4d_from_s4b _ (dSlot hlay (p := 1) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
            hread_s4b_from_s2 _ (dSlot hlay (p := 1) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega))]; exact hd1_2)
    (hu1_prod 1 1 3 3) (hu1_prod 3 1 3 1)
    hd1_pos hd1_hi (fun _ => ⟨barU2 B 3 3, (bareiss_p1_id B 3 3).symm⟩)
    with ⟨s4e, hr4e, hpc4e, hs0_4e, hs1_4e, hs2_4e, hs3_4e, hs4_4e, hs5_4e, hs6_4e, hs7_4e, hs8_4e, _, hm33_4e, hmem4e⟩
  have hm33_val : read256Int s4e (mAddr s0 3 3) = barU2 B 3 3 := by
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hm33_4e
    rw [hm33_4e]; change (barD2 B * barU1 B 3 3 - barU1 B 3 1 * barU1 B 3 1) / barD1 B = _
    rw [← bareiss_p1_id B 3 3]; exact Int.mul_ediv_cancel_left _ hd1_pos.ne'
  rcases step_bar_i_next (i := 3) (by decide) hpc4e hs0_4e hs1_4e hs2_4e hs3_4e hs4_4e hs5_4e hs6_4e hs7_4e hs8_4e
    with ⟨s4f, hr4f, hpc4f, hm4f, hs0_4f, hs1_4f, hs2_4f, hs3_4f, hs4_4f, hs5_4f, _, _⟩
  rcases (step_bar_p_end (p := 1) (k := 4) (by decide) (by decide) hpc4f hs0_4f hs1_4f hs2_4f hs3_4f hs4_4f hs5_4f).1 (by decide)
    with ⟨s5, hr5, hpc5, hm5, hs0_5, hs1_5, hs2_5, hs3_5, hs4_5⟩
  -- Pass p = 2: header copies M[2][2] -> d[3], then i = 3, j = 3 computes M[3][3] = barD B 4!
  rcases step_bar_p_head hlay (p := 2) (by decide) hpc5 hs0_5 hs1_5 hs2_5 hs3_5 hs4_5
    with ⟨s6a, hr6a, hpc6a, hs0_6a, hs1_6a, hs2_6a, hs3_6a, hs4_6a, hs5_6a, hs7_6a, hs8_6a, hd3_6a, hmo6a⟩
  have hm22_5 : read256Int s5 (mAddr s0 2 2) = barU2 B 2 2 := by
    rw [read256Int_of_mem_eq (hm5.trans hm4f),
        read256Int_of_bar_j_pres hmem4e (mSlot hlay (i := 2) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
        hread_s4d_from_s4b _ (mSlot hlay (i := 2) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
        read256Int_of_memEqOutside hmo4b_3c (mSlot hlay (i := 2) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega)), hm22_val]
  have hm32_5 : read256Int s5 (mAddr s0 3 2) = barU2 B 3 2 := by
    rw [read256Int_of_mem_eq (hm5.trans hm4f),
        read256Int_of_bar_j_pres hmem4e (mSlot hlay (i := 3) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr; omega)) (Or.inl (by unfold mAddr; omega)),
        read256Int_of_mem_eq hm4d, hm32_val]
  have hm33_5 : read256Int s5 (mAddr s0 3 3) = barU2 B 3 3 := by
    rw [read256Int_of_mem_eq (hm5.trans hm4f), hm33_val]
  have hd3_val : read256Int s6a (dAddr s0 3) = barD B 3 := by rw [hd3_6a, hm22_5]; rfl
  rcases step_bar_i_enter (i := 3) (k := 4) (by decide) (by decide) hpc6a hs1_6a hs5_6a with ⟨s6b, hr6b, hpc6b, hm6b, hreg6b⟩
  rcases step_bar_i_head hlay (p := 2) (i := 3) (by decide) (by decide) hpc6b
    (by rw [hreg6b, hs0_6a]) (by rw [hreg6b, hs1_6a]) (by rw [hreg6b, hs2_6a]) (by rw [hreg6b, hs3_6a])
    (by rw [hreg6b, hs4_6a]) (by rw [hreg6b, hs5_6a]) (by rw [hreg6b, hs7_6a]) (by rw [hreg6b, hs8_6a])
    with ⟨s6c, hr6c, hpc6c, hs0_6c, hs1_6c, hs2_6c, hs3_6c, hs4_6c, hs5_6c, hs6_6c, hs7_6c, hs8_6c, hs9_6c, hnu32_6c, hmo6c⟩
  have hmo6c_5 : MemEqOutside s5 s6c (dAddr s0 3) (nuAddr s0 3 2 + 32) :=
    (hmo6a.widen le_rfl (by unfold dAddr nuAddr; omega)).trans
      ((MemEqOutside.of_eq hm6b _ _).trans (hmo6c.widen (by unfold dAddr nuAddr; omega) le_rfl))
  have hnu32_val : read256Int s6c (nuAddr s0 3 2) = barNu B 3 2 := by
    rw [hnu32_6c, read256Int_of_mem_eq hm6b,
        read256Int_of_memEqOutside hmo6a (mSlot hlay (i := 3) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr dAddr; omega)), hm32_5]; rfl
  have hd2_5 : read256Int s5 (dAddr s0 2) = barD B 2 := by
    rw [read256Int_of_mem_eq (hm5.trans hm4f),
        read256Int_of_bar_j_pres hmem4e (dSlot hlay (p := 2) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
        hread_s4d_from_s4b _ (dSlot hlay (p := 2) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
        hread_s4b_from_s2 _ (dSlot hlay (p := 2) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
          (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega)), hd2_val]
  rcases step_bar_j_body hlay (p := 2) (i := 3) (j := 3) (by decide) le_rfl (by decide)
    hpc6c hs0_6c hs1_6c hs2_6c hs3_6c hs4_6c hs5_6c hs6_6c hs7_6c hs8_6c hs9_6c
    (by rw [read256Int_of_memEqOutside hmo6c_5 (mSlot hlay (i := 2) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr dAddr; omega)), hm22_5])
    (by rw [read256Int_of_memEqOutside hmo6c_5 (mSlot hlay (i := 3) (j := 3) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr dAddr; omega)), hm33_5])
    (by rw [read256Int_of_memEqOutside hmo6c_5 (mSlot hlay (i := 3) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr dAddr; omega)), hm32_5])
    (by rw [read256Int_of_memEqOutside hmo6c_5 (mSlot hlay (i := 3) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr dAddr; omega)), hm32_5])
    (by rw [read256Int_of_memEqOutside hmo6c_5 (dSlot hlay (p := 2) (by decide)).hlt (Or.inl (by unfold dAddr; omega)), hd2_5])
    (hu2_prod 2 2 3 3) (hu2_prod 3 2 3 2)
    hd2_pos hd2_hi (fun _ => ⟨gramDet4 B, (bareiss_p2_id B).symm⟩)
    with ⟨s6d, hr6d, hpc6d, hs0_6d, hs1_6d, hs2_6d, hs3_6d, hs4_6d, hs5_6d, hs6_6d, hs7_6d, hs8_6d, _, hm33_6d, hmem6d⟩
  have hm33_d4 : read256Int s6d (mAddr s0 3 3) = barD B 4 := by
    simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at hm33_6d
    rw [hm33_6d]; change (barD3 B * barU2 B 3 3 - barU2 B 3 2 * barU2 B 3 2) / barD2 B = gramDet4 B
    rw [← bareiss_p2_id B]; exact Int.mul_ediv_cancel_left _ hd2_pos.ne'
  rcases step_bar_i_next (i := 3) (by decide) hpc6d hs0_6d hs1_6d hs2_6d hs3_6d hs4_6d hs5_6d hs6_6d hs7_6d hs8_6d
    with ⟨s6e, hr6e, hpc6e, hm6e, hs0_6e, hs1_6e, hs2_6e, hs3_6e, hs4_6e, hs5_6e, _, _⟩
  rcases (step_bar_p_end (p := 2) (k := 4) (by decide) (by decide) hpc6e hs0_6e hs1_6e hs2_6e hs3_6e hs4_6e hs5_6e).1 (by decide)
    with ⟨s7, hr7, hpc7, hm7, hs0_7, hs1_7, hs2_7, hs3_7, hs4_7⟩
  -- Pass p = 3: header copies M[3][3] -> d[4], then exits!
  rcases step_bar_p_head hlay (p := 3) (by decide) hpc7 hs0_7 hs1_7 hs2_7 hs3_7 hs4_7
    with ⟨s8, hr8, hpc8, hs0_8, hs1_8, hs2_8, hs3_8, hs4_8, hs5_8, _, _, hd4_8, hmo8⟩
  rcases (step_bar_p_end (p := 3) (k := 4) (by decide) (by decide) hpc8 hs0_8 hs1_8 hs2_8 hs3_8 hs4_8 hs5_8).2 rfl
    with ⟨sf, hrf, hpcf, hmf, hs0f, hs1f, hs2f, hs3f⟩
  have hrun_tot : RunsWithin regions Prog.image s2 sf 49000 :=
    (hr3a.thenDo hr3b |>.thenDo hr3c |>.thenDo hr3d
      |>.thenDo hr4a |>.thenDo hr4b |>.thenDo hr4c |>.thenDo hr4d |>.thenDo hr4e |>.thenDo hr4f |>.thenDo hr5
      |>.thenDo hr6a |>.thenDo hr6b |>.thenDo hr6c |>.thenDo hr6d |>.thenDo hr6e |>.thenDo hr7
      |>.thenDo hr8 |>.thenDo hrf).mono (by decide)
  have hread_sf_s6c : ∀ addr, addr + 32 < 2 ^ 64 →
      (addr + 24 < mAddr s0 3 3 ∨ mAddr s0 3 3 + 32 ≤ addr) →
      (addr + 24 < dAddr s0 4 ∨ dAddr s0 4 + 32 ≤ addr) →
      (addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) →
      read256Int sf addr = read256Int s6c addr := by
    intro addr hlt h1 h2 h3
    rw [read256Int_of_mem_eq hmf, read256Int_of_memEqOutside hmo8 hlt h2,
        read256Int_of_mem_eq (hm7.trans hm6e), read256Int_of_bar_j_pres hmem6d hlt h1 h3]
  have hread_s5_s2 : ∀ addr, addr + 32 < 2 ^ 64 →
      (addr + 24 < mAddr s0 2 2 ∨ mAddr s0 3 3 + 32 ≤ addr) →
      (addr + 24 < nuAddr s0 2 1 ∨ nuAddr s0 2 1 + 32 ≤ addr) →
      (addr + 24 < nuAddr s0 3 1 ∨ nuAddr s0 3 1 + 32 ≤ addr) →
      (addr + 24 < s0 + 1312 ∨ s0 + 1464 ≤ addr) →
      read256Int s5 addr = read256Int s2 addr := by
    intro addr hlt h1 h2 h3 h4
    rw [read256Int_of_mem_eq (hm5.trans hm4f),
        read256Int_of_bar_j_pres hmem4e hlt (by unfold mAddr at h1 ⊢; omega) h4,
        hread_s4d_from_s4b _ hlt (by unfold mAddr at h1 ⊢; omega) h4,
        hread_s4b_from_s2 _ hlt (by unfold mAddr at h1 ⊢; omega) h2 h3 h4]
  refine ⟨sf, hrun_tot, hpcf, hs0f, hs1f, hs2f, hs3f, ?_, ?_, ?_⟩
  · intro p
    fin_cases p <;> dsimp
    · rw [hread_sf_s6c _ (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
            (Or.inl (by unfold dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
          read256Int_of_memEqOutside hmo6c_5 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr; omega)),
          hread_s5_s2 _ (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
            (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega)), hd0_2]
    · rw [hread_sf_s6c _ (dSlot hlay (p := 1) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
            (Or.inl (by unfold dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
          read256Int_of_memEqOutside hmo6c_5 (dSlot hlay (p := 1) (by decide)).hlt (Or.inl (by unfold dAddr; omega)),
          hread_s5_s2 _ (dSlot hlay (p := 1) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
            (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega)), hd1_2]
    · rw [hread_sf_s6c _ (dSlot hlay (p := 2) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
            (Or.inl (by unfold dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
          read256Int_of_memEqOutside hmo6c_5 (dSlot hlay (p := 2) (by decide)).hlt (Or.inl (by unfold dAddr; omega)), hd2_5]
    · rw [hread_sf_s6c _ (dSlot hlay (p := 3) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega))
            (Or.inl (by unfold dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
          read256Int_of_memEqOutside hmo6c (dSlot hlay (p := 3) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega)),
          read256Int_of_mem_eq hm6b, hd3_val]
    · rw [read256Int_of_mem_eq hmf, hd4_8, read256Int_of_mem_eq (hm7.trans hm6e), hm33_d4]
  · intro i j hji
    rw [hread_sf_s6c _ (nuSlot hlay i.isLt j.isLt).hlt (Or.inr (by unfold mAddr nuAddr; omega))
          (Or.inr (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
    fin_cases i <;> fin_cases j <;> dsimp at hji ⊢ <;> try (exfalso; omega)
    · rw [read256Int_of_memEqOutside hmo6c (nuSlot hlay (i := 1) (j := 0) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_mem_eq hm6b,
          read256Int_of_memEqOutside hmo6a (nuSlot hlay (i := 1) (j := 0) (by decide) (by decide)).hlt (Or.inr (by unfold dAddr nuAddr; omega)),
          hread_s5_s2 _ (nuSlot hlay (i := 1) (j := 0) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega))
            (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
      exact hnu0_2 1 le_rfl
    · rw [read256Int_of_memEqOutside hmo6c (nuSlot hlay (i := 2) (j := 0) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_mem_eq hm6b,
          read256Int_of_memEqOutside hmo6a (nuSlot hlay (i := 2) (j := 0) (by decide) (by decide)).hlt (Or.inr (by unfold dAddr nuAddr; omega)),
          hread_s5_s2 _ (nuSlot hlay (i := 2) (j := 0) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega))
            (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
      exact hnu0_2 2 (by decide)
    · rw [read256Int_of_memEqOutside hmo6c (nuSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_mem_eq hm6b,
          read256Int_of_memEqOutside hmo6a (nuSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold dAddr nuAddr; omega)),
          read256Int_of_mem_eq (hm5.trans hm4f),
          read256Int_of_bar_j_pres hmem4e (nuSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
          hread_s4d_from_s4b _ (nuSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_memEqOutside hmo4b_3c (nuSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_bar_j_pres hmem3c (nuSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
          hnu21_val]
    · rw [read256Int_of_memEqOutside hmo6c (nuSlot hlay (i := 3) (j := 0) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_mem_eq hm6b,
          read256Int_of_memEqOutside hmo6a (nuSlot hlay (i := 3) (j := 0) (by decide) (by decide)).hlt (Or.inr (by unfold dAddr nuAddr; omega)),
          hread_s5_s2 _ (nuSlot hlay (i := 3) (j := 0) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega))
            (Or.inr (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
      exact hnu0_2 3 (by decide)
    · rw [read256Int_of_memEqOutside hmo6c (nuSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega)),
          read256Int_of_mem_eq hm6b,
          read256Int_of_memEqOutside hmo6a (nuSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold dAddr nuAddr; omega)),
          read256Int_of_mem_eq (hm5.trans hm4f),
          read256Int_of_bar_j_pres hmem4e (nuSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
          hread_s4d_from_s4b _ (nuSlot hlay (i := 3) (j := 1) (by decide) (by decide)).hlt (Or.inr (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
          hnu31_val]
    · exact hnu32_val
  · intro a ha
    simp only [MachineState.getMem, hmf]; change s8.getMem a = _
    rw [hmo8 a (by unfold dAddr; omega)]; simp only [MachineState.getMem, hm7, hm6e]; change s6d.getMem a = _
    rw [hmem6d a (by unfold mAddr; omega) (by omega), hmo6c_5 a (by unfold dAddr nuAddr; omega)]
    simp only [MachineState.getMem, hm5, hm4f]; change s4e.getMem a = _
    rw [hmem4e a (by unfold mAddr; omega) (by omega)]; simp only [MachineState.getMem, hm4d]; change s4c.getMem a = _
    rw [hmem4c a (by unfold mAddr; omega) (by omega), hmo4b_3c a (by unfold nuAddr; omega),
        hmem3c a (by unfold mAddr; omega) (by omega), hmo3b_2 a (by unfold nuAddr; omega)]; rfl

/-- Bareiss stage (`57..139`, ≤ 51000 cycles) for `2 ≤ k ≤ 4`. -/
theorem spec_bareiss {regions : MemoryRegions} {s : State} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 57)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hM : ∀ i j : Fin 4, i.val < k → j.val ≤ i.val → read256Int s (mAddr s0 i.val j.val) = gram B i j)
    (hd0 : read256Int s (dAddr s0 0) = 1) :
    ∃ s', RunsWithin regions Prog.image s s' 52000 ∧
      s'.pc = pcOf 139 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      (∀ p : Fin 5, p.val ≤ k → read256Int s' (dAddr s0 p.val) = barD B p) ∧
      (∀ i j : Fin 4, j.val < i.val → i.val < k → read256Int s' (nuAddr s0 i.val j.val) = barNu B i j) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 1464) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hd_pos : ∀ p : Fin 5, p.val ≤ k → 0 < barD B p :=
    fun p hp => barD_pos (by omega) hk4 B hpad hdet p hp
  have hd_le : ∀ p : Fin 5, p.val ≤ k → barD B p ≤ (2 ^ 36) ^ p.val :=
    fun p hp => barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet hgso p hp
  have hu1_abs : ∀ i j : Fin 4, i.val < k → j.val < k → |barU1 B i j| ≤ (2 ^ 37) ^ 2 :=
    fun i j hi hj => barU1_abs_le (by decide) (hBnorm 0 (by omega)) (hBnorm i hi) (hBnorm j hj)
  have hu2_abs : ∀ i j : Fin 4, i.val < k → j.val < k → |barU2 B i j| ≤ (2 ^ 37) ^ 3 :=
    fun i j hi hj => barU2_abs_le (by decide) (hd_pos 1 (by omega)) (hd_pos 2 (by omega))
      (hBnorm 0 (by omega)) (hBnorm 1 (by omega)) (hBnorm i hi) (hBnorm j hj)
  have hu1_prod : ∀ a b c d : Fin 4, a.val < k → b.val < k → c.val < k → d.val < k →
      -(2 ^ 254) < barU1 B a b * barU1 B c d ∧ barU1 B a b * barU1 B c d < 2 ^ 254 := by
    intro a b c d ha hb hc hd
    have h1 := hu1_abs a b ha hb; have h2 := hu1_abs c d hc hd
    have h3 : |barU1 B a b * barU1 B c d| ≤ ((2 ^ 37) ^ 2) * ((2 ^ 37) ^ 2) := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [abs_le] at h3; constructor <;> omega
  have hu2_prod : ∀ a b c d : Fin 4, a.val < k → b.val < k → c.val < k → d.val < k →
      -(2 ^ 254) < barU2 B a b * barU2 B c d ∧ barU2 B a b * barU2 B c d < 2 ^ 254 := by
    intro a b c d ha hb hc hd
    have h1 := hu2_abs a b ha hb; have h2 := hu2_abs c d hc hd
    have h3 : |barU2 B a b * barU2 B c d| ≤ ((2 ^ 37) ^ 3) * ((2 ^ 37) ^ 3) := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [abs_le] at h3; constructor <;> omega
  -- 57: addi s4, zero, 0
  rcases step_addi (regions := regions) (Prog.f_57 s hpc) hpc with ⟨s0', hr0', hpc0', hm0', hrd0', hfr0'⟩
  have hs4_0 : s0'.getReg .x20 = BitVec.ofNat 64 0 := by rw [hrd0' (by decide), getReg_x0]; rfl
  rcases spec_bareiss_p0 hlay hk2 hk4 hBnorm hpc0'
    (by rw [hfr0' .x8 (by decide), hs0]) (by rw [hfr0' .x9 (by decide), hs1])
    (by rw [hfr0' .x18 (by decide), hs2]) (by rw [hfr0' .x19 (by decide), hs3]) hs4_0
    (fun i j hi hj => by rw [read256Int_of_mem_eq hm0']; exact hM i j hi hj)
    (by rw [read256Int_of_mem_eq hm0', hd0])
    with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hd0_1, hd1_1, hnu0_1, hU1_1, hmo1⟩
  have hmo1_s : MemEqOutside s s1 (s0 + 128) (s0 + 1464) := (MemEqOutside.of_eq hm0' _ _).trans hmo1
  -- Pass p = 1: header (58..78) copies M[1][1] = barU1 B 1 1 = barD B 2 into d[2]
  rcases step_bar_p_head hlay (p := 1) (by decide) hpc1 hs0_1 hs1_1 hs2_1 hs3_1 hs4_1
    with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs7_2, hs8_2, hd2_2, hmo2⟩
  have hd2_val : read256Int s2 (dAddr s0 2) = barD B 2 := by
    rw [hd2_2]; exact hU1_1 1 1 le_rfl le_rfl (by omega)
  have hd0_2 : read256Int s2 (dAddr s0 0) = barD B 0 := by
    rw [read256Int_of_memEqOutside hmo2 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr; omega)), hd0_1]; rfl
  have hd1_2 : read256Int s2 (dAddr s0 1) = barD B 1 := by
    rw [read256Int_of_memEqOutside hmo2 (dSlot hlay (p := 1) (by decide)).hlt (Or.inl (by unfold dAddr; omega)), hd1_1]
  have hnu0_2 : ∀ i : Fin 4, 1 ≤ i.val → i.val < k → read256Int s2 (nuAddr s0 i.val 0) = barNu B i 0 := by
    intro i hi1 hi2
    rw [read256Int_of_memEqOutside hmo2 (nuSlot hlay i.isLt (by decide)).hlt (Or.inr (by unfold dAddr nuAddr; omega))]
    exact hnu0_1 i hi1 hi2
  have hU1_2 : ∀ i j : Fin 4, 1 ≤ j.val → j.val ≤ i.val → i.val < k → read256Int s2 (mAddr s0 i.val j.val) = barU1 B i j := by
    intro i j hj1 hj2 hi2
    rw [read256Int_of_memEqOutside hmo2 (mSlot hlay i.isLt j.isLt).hlt (Or.inl (by unfold mAddr dAddr; omega))]
    exact hU1_1 i j hj1 hj2 hi2
  have hmo2_s : MemEqOutside s s2 (s0 + 128) (s0 + 1464) :=
    hmo1_s.trans (hmo2.widen (by unfold dAddr; omega) (by unfold dAddr; omega))
  -- Case split k = 2 vs k = 3 vs k = 4 (only 3 finite values!)
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 2: s5 = 2 = k, exit immediately!
    rcases (step_bar_p_end (p := 1) (k := 2) (by decide) (by decide) hpc2 hs0_2 hs1_2 hs2_2 hs3_2 hs4_2 hs5_2).2 rfl
      with ⟨sf, hrf, hpcf, hmf, hs0f, hs1f, hs2f, hs3f⟩
    refine ⟨sf, ((hr0'.thenDo hr1 |>.thenDo hr2).thenDo hrf).mono (by decide), hpcf, hs0f, hs1f, hs2f, hs3f, ?_, ?_, ?_⟩
    · intro p hp; rw [read256Int_of_mem_eq hmf]
      fin_cases p <;> dsimp at hp ⊢
      · exact hd0_2
      · exact hd1_2
      · exact hd2_val
      · omega
      · omega
    · intro i j hji hi; rw [read256Int_of_mem_eq hmf]
      have hi1 : i = 1 := Fin.ext (by omega); have hj0 : j = 0 := Fin.ext (by omega)
      subst hi1; subst hj0; exact hnu0_2 1 le_rfl (by decide)
    · exact hmo2_s.trans (MemEqOutside.of_eq hmf _ _)
  · -- k = 3: p = 1 has i = 2 (j = 2), then p = 2 has header only (copies M[2][2] -> d[3]) and exits!
    have hd1_pos := hd_pos 1 (by decide); have hd1_hi : barD B 1 < 2 ^ 255 := lt_of_le_of_lt (hd_le 1 (by decide)) (by decide)
    rcases step_bar_i_enter (i := 2) (k := 3) (by decide) (by decide) hpc2 hs1_2 hs5_2 with ⟨s3a, hr3a, hpc3a, hm3a, hreg3a⟩
    rcases step_bar_i_head hlay (p := 1) (i := 2) (by decide) (by decide) hpc3a
      (by rw [hreg3a, hs0_2]) (by rw [hreg3a, hs1_2]) (by rw [hreg3a, hs2_2]) (by rw [hreg3a, hs3_2])
      (by rw [hreg3a, hs4_2]) (by rw [hreg3a, hs5_2]) (by rw [hreg3a, hs7_2]) (by rw [hreg3a, hs8_2])
      with ⟨s3b, hr3b, hpc3b, hs0_3b, hs1_3b, hs2_3b, hs3_3b, hs4_3b, hs5_3b, hs6_3b, hs7_3b, hs8_3b, hs9_3b, hnu21_3b, hmo3b⟩
    have hnu21_val : read256Int s3b (nuAddr s0 2 1) = barNu B 2 1 := by
      rw [hnu21_3b, read256Int_of_mem_eq hm3a]; exact hU1_2 2 1 le_rfl (by decide) (by decide)
    have hmo3b_2 : MemEqOutside s2 s3b (nuAddr s0 2 1) (nuAddr s0 2 1 + 32) := (MemEqOutside.of_eq hm3a _ _).trans hmo3b
    rcases step_bar_j_body hlay (p := 1) (i := 2) (j := 2) (by decide) (by decide) (by decide)
      hpc3b hs0_3b hs1_3b hs2_3b hs3_3b hs4_3b hs5_3b hs6_3b hs7_3b hs8_3b hs9_3b
      (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 1) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 1 1 le_rfl le_rfl (by decide))
      (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 2) (j := 2) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 2 2 (by decide) le_rfl (by decide))
      (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 2 1 le_rfl (by decide) (by decide))
      (by rw [read256Int_of_memEqOutside hmo3b_2 (mSlot hlay (i := 2) (j := 1) (by decide) (by decide)).hlt (Or.inl (by unfold mAddr nuAddr; omega))]; exact hU1_2 2 1 le_rfl (by decide) (by decide))
      (by rw [read256Int_of_memEqOutside hmo3b_2 (dSlot hlay (p := 1) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega))]; exact hd1_2)
      (hu1_prod 1 1 2 2 (by decide) (by decide) (by decide) (by decide))
      (hu1_prod 2 1 2 1 (by decide) (by decide) (by decide) (by decide))
      hd1_pos hd1_hi (fun _ => ⟨barU2 B 2 2, (bareiss_p1_id B 2 2).symm⟩)
      with ⟨s3c, hr3c, hpc3c, hs0_3c, hs1_3c, hs2_3c, hs3_3c, hs4_3c, hs5_3c, hs6_3c, hs7_3c, hs8_3c, _, hm22_3c, hmem3c⟩
    have hm22_val : read256Int s3c (mAddr s0 2 2) = barD B 3 := by
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hm22_3c
      rw [hm22_3c]; change (barD2 B * barU1 B 2 2 - barU1 B 2 1 * barU1 B 2 1) / barD1 B = barU2 B 2 2
      rw [← bareiss_p1_id B 2 2]; exact Int.mul_ediv_cancel_left _ hd1_pos.ne'
    rcases step_bar_i_next (i := 2) (by decide) hpc3c hs0_3c hs1_3c hs2_3c hs3_3c hs4_3c hs5_3c hs6_3c hs7_3c hs8_3c
      with ⟨s3d, hr3d, hpc3d, hm3d, hs0_3d, hs1_3d, hs2_3d, hs3_3d, hs4_3d, hs5_3d, _, _⟩
    rcases (step_bar_p_end (p := 1) (k := 3) (by decide) (by decide) hpc3d hs0_3d hs1_3d hs2_3d hs3_3d hs4_3d hs5_3d).1 (by decide)
      with ⟨s4, hr4, hpc4, hm4, hs0_4, hs1_4, hs2_4, hs3_4, hs4_4⟩
    rcases step_bar_p_head hlay (p := 2) (by decide) hpc4 hs0_4 hs1_4 hs2_4 hs3_4 hs4_4
      with ⟨s5, hr5, hpc5, hs0_5, hs1_5, hs2_5, hs3_5, hs4_5, hs5_5, _, _, hd3_5, hmo5⟩
    rcases (step_bar_p_end (p := 2) (k := 3) (by decide) (by decide) hpc5 hs0_5 hs1_5 hs2_5 hs3_5 hs4_5 hs5_5).2 rfl
      with ⟨sf, hrf, hpcf, hmf, hs0f, hs1f, hs2f, hs3f⟩
    have hrun_tot : RunsWithin regions Prog.image s sf 52000 :=
      (hr0'.thenDo hr1 |>.thenDo hr2 |>.thenDo hr3a |>.thenDo hr3b |>.thenDo hr3c
        |>.thenDo hr3d |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hrf).mono (by decide)
    refine ⟨sf, hrun_tot, hpcf, hs0f, hs1f, hs2f, hs3f, ?_, ?_, ?_⟩
    · intro p hp; rw [read256Int_of_mem_eq hmf]
      fin_cases p <;> dsimp at hp ⊢
      · rw [read256Int_of_memEqOutside hmo5 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr; omega)),
            read256Int_of_mem_eq (hm4.trans hm3d),
            read256Int_of_bar_j_pres hmem3c (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
            read256Int_of_memEqOutside hmo3b_2 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega)), hd0_2]
      · rw [read256Int_of_memEqOutside hmo5 (dSlot hlay (p := 1) (by decide)).hlt (Or.inl (by unfold dAddr; omega)),
            read256Int_of_mem_eq (hm4.trans hm3d),
            read256Int_of_bar_j_pres hmem3c (dSlot hlay (p := 1) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
            read256Int_of_memEqOutside hmo3b_2 (dSlot hlay (p := 1) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega)), hd1_2]
      · rw [read256Int_of_memEqOutside hmo5 (dSlot hlay (p := 2) (by decide)).hlt (Or.inl (by unfold dAddr; omega)),
            read256Int_of_mem_eq (hm4.trans hm3d),
            read256Int_of_bar_j_pres hmem3c (dSlot hlay (p := 2) (by decide)).hlt (Or.inr (by unfold mAddr dAddr; omega)) (Or.inl (by unfold dAddr; omega)),
            read256Int_of_memEqOutside hmo3b_2 (dSlot hlay (p := 2) (by decide)).hlt (Or.inl (by unfold dAddr nuAddr; omega)), hd2_val]
      · rw [hd3_5, read256Int_of_mem_eq (hm4.trans hm3d), hm22_val]
      · omega
    · intro i j hji hi; rw [read256Int_of_mem_eq hmf]
      rw [read256Int_of_memEqOutside hmo5 (nuSlot hlay i.isLt j.isLt).hlt (Or.inr (by unfold dAddr nuAddr; omega)),
          read256Int_of_mem_eq (hm4.trans hm3d),
          read256Int_of_bar_j_pres hmem3c (nuSlot hlay i.isLt j.isLt).hlt (Or.inr (by unfold mAddr nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
      fin_cases i <;> fin_cases j <;> dsimp at hji hi ⊢ <;> try (exfalso; omega)
      · rw [read256Int_of_memEqOutside hmo3b_2 (nuSlot hlay (i := 1) (j := 0) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega))]
        exact hnu0_2 1 le_rfl (by decide)
      · rw [read256Int_of_memEqOutside hmo3b_2 (nuSlot hlay (i := 2) (j := 0) (by decide) (by decide)).hlt (Or.inl (by unfold nuAddr; omega))]
        exact hnu0_2 2 (by decide) (by decide)
      · exact hnu21_val
    · intro a ha
      simp only [MachineState.getMem, hmf]; change s5.getMem a = _
      rw [hmo5 a (by unfold dAddr; omega)]; simp only [MachineState.getMem, hm4, hm3d]; change s3c.getMem a = _
      rw [hmem3c a (by unfold mAddr; omega) (by omega), hmo3b_2 a (by unfold nuAddr; omega), hmo2_s a ha]; rfl
  · -- k = 4: delegate to spec_bareiss_k4
    rcases spec_bareiss_k4 hlay
      (hd_pos 1 (by decide)) (lt_of_le_of_lt (hd_le 1 (by decide)) (by decide))
      (hd_pos 2 (by decide)) (lt_of_le_of_lt (hd_le 2 (by decide)) (by decide))
      (fun a b c d => hu1_prod a b c d a.isLt b.isLt c.isLt d.isLt)
      (fun a b c d => hu2_prod a b c d a.isLt b.isLt c.isLt d.isLt)
      hpc2 hs0_2 hs1_2 hs2_2 hs3_2 hs4_2 hs5_2 hs7_2 hs8_2 hd0_2 hd1_2 hd2_val
      (fun i hi => hnu0_2 i hi i.isLt) (fun i j hj1 hj2 => hU1_2 i j hj1 hj2 i.isLt)
      with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hdf, hnuf, hmof⟩
    exact ⟨sf, ((hr0'.thenDo hr1 |>.thenDo hr2).thenDo hrf).mono (by decide),
      hpcf, hs0f, hs1f, hs2f, hs3f, fun p _ => hdf p, fun i j hji _ => hnuf i j hji, hmo2_s.trans hmof⟩

end HermiteSVP.Dim4
