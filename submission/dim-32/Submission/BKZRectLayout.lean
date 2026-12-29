import Submission.FPHelpers

/-! Address layout used by the actual dependent-insertion phase.
The ambient column count stays k, but B, D, R, MUrow and MU reserve
k+1 rows. Btmp retains k coordinates. -/
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0

structure RectLayout (regions : MemoryRegions) (k inL outL : Nat) where
  sb : Nat
  ctrl2 : Word := 0
  ctrl3 : Word := 0
  ctrl4 : Word := 0
  hk1 : 1 ≤ k
  hkN : k ≤ FP_N
  hkRows : k+1 ≤ FP_N
  hsb_ok : BufOk regions sb (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 +
    3 * (k+1) * FP_L_W + (k+1) * k / 2 * FP_L_MU) true
  hsb_lt : sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 +
    3 * (k+1) * FP_L_W + (k+1) * k / 2 * FP_L_MU) < 2 ^ 64

namespace RectLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (lay : RectLayout regions k inL outL)

def tb : Nat := lay.sb + 256
def slot (idx : Nat) : Nat := lay.tb + idx * (8 * FP_L_W)
def bBase : Nat := lay.tb + 21 * (8 * FP_L_W)
def bStride (_ : RectLayout regions k inL outL) : Nat := 8 * FP_L_B * k
def btmpBase : Nat := lay.bBase + (k+1) * lay.bStride
def dBase : Nat := lay.btmpBase + k * (8 * FP_L_BTMP) + 16
def rBase : Nat := lay.dBase + (k+1) * (8 * FP_L_W)
def muRowBase : Nat := lay.rBase + (k+1) * (8 * FP_L_W)
def muBase : Nat := lay.muRowBase + (k+1) * (8 * FP_L_W)
def sbEnd : Nat := lay.muBase + ((k+1) * k / 2) * (8 * FP_L_MU)

def bAddr (r c : Nat) : Nat := lay.bBase + r * lay.bStride + c * (8 * FP_L_B)
def btmpAddr (c : Nat) : Nat := lay.btmpBase + c * (8 * FP_L_BTMP)
def dAddr (j : Nat) : Nat := lay.dBase + j * (8 * FP_L_W)
def rAddr (j : Nat) : Nat := lay.rBase + j * (8 * FP_L_W)
def muRowAddr (j : Nat) : Nat := lay.muRowBase + j * (8 * FP_L_W)
def muTriIdx (_ : RectLayout regions k inL outL) (a b : Nat) : Nat := a * (a - 1) / 2 + b
def muAddr (a b : Nat) : Nat := lay.muBase + lay.muTriIdx a b * (8 * FP_L_MU)

theorem sbEnd_eq : lay.sbEnd = lay.sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 +
    3 * (k+1) * FP_L_W + (k+1) * k / 2 * FP_L_MU) := by
  simp only [sbEnd, muBase, muRowBase, rBase, dBase, btmpBase, bBase, bStride, tb]
  ring

theorem sbEnd_lt_pow64 : lay.sbEnd < 2 ^ 64 := by
  rw [lay.sbEnd_eq]; exact lay.hsb_lt

theorem sb_lt_pow64 : lay.sb + 256 < 2 ^ 64 := by
  have h := lay.hsb_lt; omega

theorem hdr_ok : HdrOk regions lay.sb :=
  lay.hsb_ok.sub (off := 0) (n := 32) (by omega)

theorem slot_ok {idx w : Nat} (hw : idx + w ≤ 21) :
    BufOk regions (lay.slot idx) (w * FP_L_W) true := by
  have h := lay.hsb_ok.sub (off := 32 + idx * FP_L_W) (n := w * FP_L_W) (by
    have h1 : (idx + w) * FP_L_W ≤ 21 * FP_L_W := Nat.mul_le_mul_right _ hw
    rw [Nat.add_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + idx * FP_L_W) = lay.slot idx := by
    simp only [slot, tb]; ring
  rwa [haddr] at h

theorem bAddr_ok {r c : Nat} (hr : r < k+1) (hc : c < k) :
    BufOk regions (lay.bAddr r c) FP_L_B true := by
  have hrc : r * k + c + 1 ≤ (k+1) * k := by
    have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (r * k + c) * FP_L_B) (n := FP_L_B) (by
    have h1 : (r * k + c + 1) * FP_L_B ≤ ((k+1) * k) * FP_L_B := Nat.mul_le_mul_right _ hrc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (r * k + c) * FP_L_B) = lay.bAddr r c := by
    simp only [bAddr, bBase, bStride, tb]; ring
  rwa [haddr] at h


theorem btmpAddr_ok {c : Nat} (hc : c < k) :
    BufOk regions (lay.btmpAddr c) FP_L_BTMP true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (k+1) * k * FP_L_B + c * FP_L_BTMP) (n := FP_L_BTMP) (by
    have h1 : (c + 1) * FP_L_BTMP ≤ k * FP_L_BTMP := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + c * FP_L_BTMP) = lay.btmpAddr c := by
    simp only [btmpAddr, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem dAddr_ok {j : Nat} (hj : j < k+1) :
    BufOk regions (lay.dAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ (k+1) * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * (k+1) * FP_L_W = (k+1) * FP_L_W + (k+1) * FP_L_W + (k+1) * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + j * FP_L_W) = lay.dAddr j := by
    simp only [dAddr, dBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem rAddr_ok {j : Nat} (hj : j < k+1) :
    BufOk regions (lay.rAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + (k+1) * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ (k+1) * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * (k+1) * FP_L_W = (k+1) * FP_L_W + (k+1) * FP_L_W + (k+1) * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + (k+1) * FP_L_W + j * FP_L_W) = lay.rAddr j := by
    simp only [rAddr, rBase, dBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem muRowAddr_ok {j : Nat} (hj : j < k+1) :
    BufOk regions (lay.muRowAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + 2 * (k+1) * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ (k+1) * FP_L_W := Nat.mul_le_mul_right _ hj
    have h2 : 2 * (k+1) * FP_L_W = (k+1) * FP_L_W + (k+1) * FP_L_W := by ring
    have h3 : 3 * (k+1) * FP_L_W = (k+1) * FP_L_W + (k+1) * FP_L_W + (k+1) * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + 2 * (k+1) * FP_L_W + j * FP_L_W) = lay.muRowAddr j := by
    simp only [muRowAddr, muRowBase, rBase, dBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem muTriIdx_lt {a b : Nat} (ha : a < k+1) (hb : b < a) :
    lay.muTriIdx a b < (k+1) * k / 2 := by
  unfold muTriIdx
  have h1 : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
    have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
      cases a with
      | zero => omega
      | succ n => simp; ring
    rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
  have h2 : (a + 1) * a / 2 ≤ (k+1) * k / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem muAddr_ok {a b : Nat} (ha : a < k+1) (hb : b < a) :
    BufOk regions (lay.muAddr a b) FP_L_MU true := by
  have hidx := lay.muTriIdx_lt ha hb
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + 3 * (k+1) * FP_L_W +
    lay.muTriIdx a b * FP_L_MU) (n := FP_L_MU) (by
    have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ ((k+1) * k / 2) * FP_L_MU := Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (k+1) * k * FP_L_B + k * FP_L_BTMP + 2 + 3 * (k+1) * FP_L_W +
      lay.muTriIdx a b * FP_L_MU) = lay.muAddr a b := by
    simp only [muAddr, muBase, muRowBase, rBase, dBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem muTriIdx_injective {a1 b1 a2 b2 : Nat} (hb1 : b1 < a1) (hb2 : b2 < a2)
    (heq : lay.muTriIdx a1 b1 = lay.muTriIdx a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold muTriIdx at heq
  have hstep : ∀ x y : Nat, x < y → x * (x - 1) / 2 + x ≤ y * (y - 1) / 2 := by
    intro x y hxy
    have h1 : x * (x - 1) / 2 + x = (x + 1) * x / 2 := by
      have : (x + 1) * x = x * (x - 1) + 2 * x := by
        cases x with | zero => simp | succ n => simp; ring
      omega
    rw [h1]
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  by_cases ha : a1 < a2
  · have := hstep a1 a2 ha; omega
  · by_cases ha' : a2 < a1
    · have := hstep a2 a1 ha'; omega
    · have haeq : a1 = a2 := by omega
      subst haeq; exact ⟨rfl, by omega⟩


end RectLayout

structure RectRegs {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (s : State) : Prop where
  hx2 : s.getReg .x2 = lay.ctrl2
  hx3 : s.getReg .x3 = lay.ctrl3
  hx4 : s.getReg .x4 = lay.ctrl4
  hx8  : s.getReg .x8  = BitVec.ofNat 64 k
  hx9  : s.getReg .x9  = BitVec.ofNat 64 FP_L_W
  hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W)
  hx19 : s.getReg .x19 = BitVec.ofNat 64 lay.bBase
  hx20 : s.getReg .x20 = BitVec.ofNat 64 lay.btmpBase
  hx21 : s.getReg .x21 = BitVec.ofNat 64 lay.sb
  hx22 : s.getReg .x22 = BitVec.ofNat 64 lay.tb
  hx23 : s.getReg .x23 = BitVec.ofNat 64 lay.dBase
  hx24 : s.getReg .x24 = BitVec.ofNat 64 lay.rBase
  hx25 : s.getReg .x25 = BitVec.ofNat 64 lay.muRowBase
  hx26 : s.getReg .x26 = BitVec.ofNat 64 lay.muBase
  hx27 : s.getReg .x27 = BitVec.ofNat 64 lay.bStride

theorem RectRegs.of_sregs {regions : MemoryRegions} {k inL outL : Nat}
    {lay : RectLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsSReg r → s'.getReg r = s.getReg r) (hr : RectRegs lay s) :
    RectRegs lay s' :=
  { hx2 := (hreg .x2  (by simp [IsSReg])).trans hr.hx2
    hx3 := (hreg .x3  (by simp [IsSReg])).trans hr.hx3
    hx4 := (hreg .x4  (by simp [IsSReg])).trans hr.hx4
    hx8 := (hreg .x8  (by simp [IsSReg])).trans hr.hx8
    hx9  := (hreg .x9  (by simp [IsSReg])).trans hr.hx9
    hx18 := (hreg .x18 (by simp [IsSReg])).trans hr.hx18
    hx19 := (hreg .x19 (by simp [IsSReg])).trans hr.hx19
    hx20 := (hreg .x20 (by simp [IsSReg])).trans hr.hx20
    hx21 := (hreg .x21 (by simp [IsSReg])).trans hr.hx21
    hx22 := (hreg .x22 (by simp [IsSReg])).trans hr.hx22
    hx23 := (hreg .x23 (by simp [IsSReg])).trans hr.hx23
    hx24 := (hreg .x24 (by simp [IsSReg])).trans hr.hx24
    hx25 := (hreg .x25 (by simp [IsSReg])).trans hr.hx25
    hx26 := (hreg .x26 (by simp [IsSReg])).trans hr.hx26
    hx27 := (hreg .x27 (by simp [IsSReg])).trans hr.hx27 }

theorem RectRegs.of_calleeSaved {regions : MemoryRegions} {k inL outL : Nat}
    {lay : RectLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) (hr : RectRegs lay s) :
    RectRegs lay s' :=
  { hx2 := (hreg .x2  (by simp [IsCalleeSaved])).trans hr.hx2
    hx3 := (hreg .x3  (by simp [IsCalleeSaved])).trans hr.hx3
    hx4 := (hreg .x4  (by simp [IsCalleeSaved])).trans hr.hx4
    hx8 := (hreg .x8  (by simp [IsCalleeSaved])).trans hr.hx8
    hx9  := (hreg .x9  (by simp [IsCalleeSaved])).trans hr.hx9
    hx18 := (hreg .x18 (by simp [IsCalleeSaved])).trans hr.hx18
    hx19 := (hreg .x19 (by simp [IsCalleeSaved])).trans hr.hx19
    hx20 := (hreg .x20 (by simp [IsCalleeSaved])).trans hr.hx20
    hx21 := (hreg .x21 (by simp [IsCalleeSaved])).trans hr.hx21
    hx22 := (hreg .x22 (by simp [IsCalleeSaved])).trans hr.hx22
    hx23 := (hreg .x23 (by simp [IsCalleeSaved])).trans hr.hx23
    hx24 := (hreg .x24 (by simp [IsCalleeSaved])).trans hr.hx24
    hx25 := (hreg .x25 (by simp [IsCalleeSaved])).trans hr.hx25
    hx26 := (hreg .x26 (by simp [IsCalleeSaved])).trans hr.hx26
    hx27 := (hreg .x27 (by simp [IsCalleeSaved])).trans hr.hx27 }

theorem RectRegs.of_leaf {regions : MemoryRegions} {k inL outL : Nat}
    {lay : RectLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : RectRegs lay s) :
    RectRegs lay s' :=
  { hx2 := (hreg .x2  (by decide)).trans hr.hx2
    hx3 := (hreg .x3  (by decide)).trans hr.hx3
    hx4 := (hreg .x4  (by decide)).trans hr.hx4
    hx8 := (hreg .x8  (by decide)).trans hr.hx8
    hx9  := (hreg .x9  (by decide)).trans hr.hx9
    hx18 := (hreg .x18 (by decide)).trans hr.hx18
    hx19 := (hreg .x19 (by decide)).trans hr.hx19
    hx20 := (hreg .x20 (by decide)).trans hr.hx20
    hx21 := (hreg .x21 (by decide)).trans hr.hx21
    hx22 := (hreg .x22 (by decide)).trans hr.hx22
    hx23 := (hreg .x23 (by decide)).trans hr.hx23
    hx24 := (hreg .x24 (by decide)).trans hr.hx24
    hx25 := (hreg .x25 (by decide)).trans hr.hx25
    hx26 := (hreg .x26 (by decide)).trans hr.hx26
    hx27 := (hreg .x27 (by decide)).trans hr.hx27 }


/-- Rectangular Gram inner products, independent of the number of columns. -/
def rectGramMat {k : Nat} (B : Fin (k+1) → Fin k → Int) : Matrix (Fin (k+1)) (Fin (k+1)) Int :=
  Matrix.of fun i j => ∑ r : Fin k, B i r * B j r

#print axioms RectLayout.bAddr_ok
end HermiteSVP.Gen
