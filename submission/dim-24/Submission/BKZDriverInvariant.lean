import Submission.BKZDriverExit
import Submission.BKZAcceptedBranch
import Submission.BKZMachineOracle
import Submission.BKZThreshold
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Fixed physical layout shared by all tours. Rectangular insertion
temporarily reuses the enumeration work area but never the controller. -/
structure BKZLayout (regions : MemoryRegions) (k inL outL : Nat) where
  elay : EnumLayout regions k inL outL
  hk : k ≤ 24
  hctrl : elay.ctrl2 = BitVec.ofNat 64 (bkzCtrlAddr elay.toFPLayout)
  hbuf : BufOk regions (bkzCtrlAddr elay.toFPLayout) 6 true
  hrect : BufOk regions elay.sb (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 +
    3 * (k+1) * FP_L_W + (k+1) * k / 2 * FP_L_MU) true
  hsmall : bkzCtrlAddr elay.toFPLayout + 48 < 2^63

namespace BKZLayout
variable {regions : MemoryRegions} {k inL outL : Nat} (L : BKZLayout regions k inL outL)
def ctrl : Nat := bkzCtrlAddr L.elay.toFPLayout
theorem rect_buffer_end_le :
    L.elay.sb + 8*(32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 +
    3 * (k+1) * FP_L_W + (k+1) * k / 2 * FP_L_MU) ≤ L.ctrl := by
  unfold ctrl bkzCtrlAddr
  rw [L.elay.toFPLayout.sbEnd_eq]
  norm_num [FPLayout.bStride,FP_L_W,FP_L_B,FP_L_BTMP,FP_L_MU]
  have hk := L.hk
  interval_cases k <;> omega

def rect (s : State) : RectLayout regions k inL outL :=
  { sb := L.elay.sb
    ctrl2 := L.elay.ctrl2
    ctrl3 := s.getReg .x3
    ctrl4 := s.getReg .x4
    hk1 := L.elay.hk1
    hkN := L.elay.hkN
    hkRows := by have := L.hk; unfold FP_N; omega
    hsb_ok := L.hrect
    hsb_lt := by have h := L.rect_buffer_end_le; have hh := L.hsmall; dsimp only [ctrl] at h; omega }

theorem ctrl_ok {i : Nat} (hi : i<6) : BufOk regions (L.ctrl+8*i) 1 true := by
  exact L.hbuf.sub (off := i) (n := 1) (by omega)

theorem enumEnd_lt_ctrl : L.elay.enumEnd ≤ L.ctrl := by
  rw [L.elay.enumEnd_eq]
  unfold EnumLayout.eb ctrl bkzCtrlAddr fpEnumWords FP_MAX_Q FP_L_W
  omega

theorem rectEnd_lt_ctrl (s : State) : (L.rect s).sbEnd ≤ L.ctrl := by
  rw [(L.rect s).sbEnd_eq]
  exact L.rect_buffer_end_le

theorem ctrl_lt : L.ctrl+48 < 2^64 := by have := L.hsmall; dsimp [ctrl]; omega

theorem slot_end_lt_ctrl : L.elay.slot 20 + 56 ≤ L.ctrl := by
  have he := L.enumEnd_lt_ctrl
  rw [L.elay.enumEnd_eq] at he
  change L.elay.toFPLayout.sbEnd+8*fpEnumWords≤L.ctrl at he
  rw [L.elay.toFPLayout.sbEnd_eq] at he
  norm_num [FPLayout.slot,FPLayout.tb,FP_L_W,FP_L_B,FP_L_BTMP,FP_L_MU] at he ⊢
  omega

end BKZLayout

/-- The basis and fixed-point Cholesky part of the controller invariant.
The active rank may descend while the ambient dimension stays fixed. -/
structure BKZData {regions : MemoryRegions} {k inL outL : Nat}
    (lay : EnumLayout regions k inL outL) (s : State)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (l : Nat) : Prop where
  chol : FPCholeskyInv B MU D l FP_P fpParams32.alpha
  gs : ∀ r (hr : r<k), gsSqQ B r hr ≤ fpParams32.M_sq_0
  rows : ∀ r (hr : r<k), rowSqQ B r hr ≤ fpParams32.S1^2
  regs : FPRegs lay.toFPLayout s
  tone : getS s (lay.slot 20) FP_L_W = 1
  bmem : ∀ r c (hr : r<k) (hc : c<k), getS s (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩
  dmem : ∀ j<l, getS s (lay.dAddr j) FP_L_W = D j
  mumem : ∀ i j, i < l → j < i → getS s (lay.muAddr i j) FP_L_MU = MU i j
  outL_mem : rdW s (lay.sb+104) = BitVec.ofNat 64 outL
  outBase_mem : rdW s (lay.sb+120) = BitVec.ofNat 64 lay.outBase

/-- The whole numerical invariant is retained if the registers and the
persistent header/basis/Cholesky interval are preserved. -/
theorem BKZData.of_frame {regions : MemoryRegions} {k inL outL l : Nat}
    {lay : EnumLayout regions k inL outL} {s sf : State}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (h : BKZData lay s B MU D l)
    (hr : FPRegs lay.toFPLayout sf)
    (hm : ∀ u, u<2^64 → (u=lay.sb+104 ∨ u=lay.sb+120 ∨ lay.slot 20≤u ∧ u<lay.toFPLayout.sbEnd) →
      rdW sf u = rdW s u) : BKZData lay sf B MU D l := by
  have hl := h.chol.hi
  have hend := lay.toFPLayout.sbEnd_lt_pow64
  have hbase : lay.slot 20 + 8*FP_L_W = lay.bBase := by simp [FPLayout.slot,FPLayout.bBase]; ring
  have hmid : lay.btmpBase ≤ lay.dBase ∧ lay.dBase ≤ lay.rBase ∧ lay.rBase ≤ lay.muRowBase ∧
      lay.muRowBase ≤ lay.muBase ∧ lay.muBase ≤ lay.toFPLayout.sbEnd := by
    simp [FPLayout.btmpBase,FPLayout.dBase,FPLayout.rBase,FPLayout.muRowBase,FPLayout.muBase,FPLayout.sbEnd]
  refine ⟨h.chol,h.gs,h.rows,hr,?_,?_,?_,?_,?_,?_⟩
  · rw [← h.tone]; apply getS_congr; intro t ht
    apply hm _ (by simp [FPLayout.sbEnd,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FPLayout.dBase,
      FPLayout.btmpBase] at hend; omega)
    right; right
    have := lay.toFPLayout.hsb_lt
    simp [FPLayout.sbEnd,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FPLayout.dBase,FPLayout.btmpBase]
    omega
  · intro r c hr hc
    rw [← h.bmem r c hr hc]; apply getS_congr; intro t ht
    have hrc : (r+1)*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.add_mul,one_mul] at hrc
    have hab : lay.slot 20≤lay.bAddr r c+8*t ∧ lay.bAddr r c+8*t<lay.btmpBase := by
      norm_num [FPLayout.bAddr,FPLayout.bStride,FPLayout.btmpBase,FP_L_B]
      rw [show r*(8*k)=8*(r*k) by ring,show k*(8*k)=8*(k*k) by ring]
      have ht0 : t=0 := by norm_num [FP_L_B] at ht; omega
      omega
    exact hm _ (by omega) (Or.inr (Or.inr (by omega)))
  · intro j hj
    rw [← h.dmem j hj]; apply getS_congr; intro t ht
    have hD : lay.dBase≤lay.dAddr j+8*t ∧ lay.dAddr j+8*t<lay.rBase := by
      norm_num [FPLayout.dAddr,FPLayout.rBase,FP_L_W] at *; omega
    have hb : lay.bBase≤lay.btmpBase := by simp [FPLayout.btmpBase]
    exact hm _ (by omega) (Or.inr (Or.inr (by omega)))
  · intro i j hi hj
    rw [← h.mumem i j hi hj]; apply getS_congr; intro t ht
    have hidx := lay.toFPLayout.muTriIdx_lt (by omega : i<k) hj
    have hM : lay.muBase≤lay.muAddr i j+8*t ∧ lay.muAddr i j+8*t<lay.toFPLayout.sbEnd := by
      norm_num [FPLayout.muAddr,FPLayout.sbEnd,FP_L_MU] at *; omega
    have hb : lay.bBase≤lay.btmpBase := by simp [FPLayout.btmpBase]
    exact hm _ (by omega) (Or.inr (Or.inr (by omega)))
  · rw [hm _ (by have := lay.toFPLayout.sb_lt_pow64; omega) (Or.inl rfl),h.outL_mem]
  · rw [hm _ (by have := lay.toFPLayout.sb_lt_pow64; omega) (Or.inr (Or.inl rfl)),h.outBase_mem]

theorem BKZData.of_enum_frame {regions : MemoryRegions} {k inL outL l : Nat}
    {lay : EnumLayout regions k inL outL} {s sf : State}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (h : BKZData lay s B MU D l)
    (hr : FPRegs lay.toFPLayout sf) (hm : MemExcept s sf (EnumAllMod lay)) :
    BKZData lay sf B MU D l := by
  apply h.of_frame hr
  intro u hu hU
  apply hm u hu
  simp only [EnumAllMod,EnumScratchMod,InRange,EnumLayout.eb,FPLayout.slot,FPLayout.tb] at *
  have he := lay.toFPLayout.sbEnd_eq
  omega

theorem BKZData.of_threshold_frame {regions : MemoryRegions} {k inL outL l : Nat}
    {lay : EnumLayout regions k inL outL} {s sf : State}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (h : BKZData lay s B MU D l)
    (hr : FPRegs lay.toFPLayout sf) (hm : MemOnlyIn s sf (lay.tb+784) (lay.tb+896)) :
    BKZData lay sf B MU D l := by
  apply h.of_frame hr
  intro u hu hU
  apply hm u hu
  simp [FPLayout.slot,FPLayout.tb,FP_L_W] at hU ⊢
  omega

theorem bkz_getU_eq_of_nonneg {s : State} {ptr : Nat} {z : Int}
    (h : getS s ptr 7 = z) (hz : 0≤z) : getU s ptr 7 = z.toNat := by
  have hh := getU_lt_pow64 s ptr 7
  unfold getS at h
  dsimp only at h
  split_ifs at h <;> omega

#print axioms BKZData.of_enum_frame
#print axioms BKZData.of_threshold_frame
end HermiteSVP.Gen
