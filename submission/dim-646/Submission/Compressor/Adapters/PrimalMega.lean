import Submission.Compressor.Adapters.PrimalMegaCompress
import Submission.Compressor.Primal.Contract
import Submission.Compressor.Babai.Contract

/-!
# Primal 2-Call `JALR` Mega-Wrapper & Uniform Babai `JALR` Entry Points (`Compressor.Adapters.PrimalMega`)

Phase A Deliverable `#3` (Primal Complete + Babai Uniform `JALR` Wrappers):
1. **Complete Contiguous Relocatable Primal Mega-Bundle (`primalMegaBundleCode`, 1,908 instrs):**
   - `primalCompressJalrCode` (offset `0`, 159-instr driver inside `primalCompressBundleCode` of 1,245 instrs):
     single `JALR x0, ra, 0` call for zero-copy strided `[a, a+k)` compression + Yukon `Challenge.lean` formatting.
   - `primalLiftFromVJalrCode` (offset `1245`, 56-instr driver inside `primalLiftBundleCode` of 663 instrs):
     single `JALR x0, ra, 0` call taking Yukon `output_bytes` `v = Z z` → `triBacksubCode` → `primalLiftVecCode`!
   - `primalBacksubJalrCode` (`= triBacksubCode`, offset `1301`, 376 instrs): direct `Z z = v` `JALR` entry point.
   - `primalLiftFromZJalrCode` (`= primalLiftVecCode`, offset `1677`, 231 instrs): direct `w = B_prefix * z` `JALR` entry point.
2. **Uniform Babai `JALR` Wrappers (`babaiInitJalr`, `babaiEncodeJalr`, `babaiDecodeJalr`):**
   - Zero-overhead `IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`) + arbitrary valid `retPC : BitVec 64`
     contracts sharing the exact same calling convention as Primal and Dual mega-wrappers.
3. **End-to-End Yukon `Challenge.lean` + Primal HSVP Transfer Bridge:**
   - `primalLiftFromVJalr_yukon_hsvp_transfer`: chains zero-copy `yukonOutputRead_bridge` directly into
     `primalLiftFromVJalr_spec` and `primal_hsvp_transfer_approx_prefix_upperTriangular_of_qr`!
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Babai
open scoped Matrix

-- =====================================================================
-- Section 1: Universal `retPC` Bridge & `codePreservesSp` Proofs
-- =====================================================================

/-- Convert any valid executable 4-byte-aligned 64-bit return address (`0x1000 ≤ retPC`)
into a `Nat` instruction index `ret` with `pcAt ret = retPC` and `0x1000 + 4 * ret < 2^64`. -/
theorem pcAt_of_validRetPC {retPC : BitVec 64}
    (hlo : 0x1000 ≤ retPC.toNat) (halign : retPC.toNat % 4 = 0) :
    ∃ ret : Nat, 0x1000 + 4 * ret < 2 ^ 64 ∧ pcAt ret = retPC := by
  refine ⟨(retPC.toNat - 0x1000) / 4, by have := retPC.isLt; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold pcAt
  rw [bv64_toNat_eq (by have := retPC.isLt; omega)]
  omega

theorem triBacksubCode_preservesSp : codePreservesSp triBacksubCode = true := by
  unfold triBacksubCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
        (codePreservesSp_append (by decide) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

theorem primalLiftVecCode_preservesSp : codePreservesSp primalLiftVecCode = true := by
  unfold primalLiftVecCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

private theorem isBabaiSaved_of_isFullCalleeSaved {r : Reg} (h : IsFullCalleeSaved r) :
    IsBabaiSaved r := by
  rcases h with rfl | hcs
  · unfold IsBabaiSaved; decide
  · exact isBabaiSaved_of_isCalleeSaved hcs

-- =====================================================================
-- Section 2: Uniform Babai `JALR` Entry Points (0 extra instrs, `IsFullCalleeSaved`)
-- =====================================================================

abbrev babaiInitJalrCode   : List Instruction := babaiInitCode
abbrev babaiEncodeJalrCode : List Instruction := babaiEncodeCode
abbrev babaiDecodeJalrCode : List Instruction := babaiDecodeCode

def babaiJalrBundleCode : List Instruction :=
  babaiInitJalrCode ++ babaiEncodeJalrCode ++ babaiDecodeJalrCode

theorem babaiJalrBundleCode_length : babaiJalrBundleCode.length = 357 := by
  unfold babaiJalrBundleCode
  simp only [List.length_append, babaiInitCode_length, babaiEncodeCode_length, babaiDecodeCode_length]

theorem babaiJalrBundleCode_encodable : babaiJalrBundleCode.all isEncodable = true := by
  unfold babaiJalrBundleCode
  simp only [List.all_append, babaiInitCode_encodable, babaiEncodeCode_encodable,
    babaiDecodeCode_encodable, Bool.and_self]

theorem babaiInitJalr_spec {regions : MemoryRegions} {image : Image}
    {base statePtr muPtr dPtr d csSq : Nat} {s : State} {retPC : BitVec 64}
    {M : Fin d → Fin d → Int} {D : Fin d → Nat}
    (hslice : SliceAt image base babaiInitJalrCode)
    (hlo : 0x1000 ≤ retPC.toNat) (halign : retPC.toNat % 4 = 0)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hMuBuf : BufOk regions image muPtr (d * d) false)
    (hDBuf : BufOk regions image dPtr d false)
    (hd_pos : 0 < d) (hd_lt : d < 2 ^ 20)
    (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hDisjMu : muPtr + 8 * (d * d) ≤ statePtr ∨ statePtr + stateBytes d ≤ muPtr)
    (hDisjD : dPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ dPtr)
    (hD_bounds : ∀ k : Fin d, 0 < D k ∧ D k < 2 ^ 42)
    (hD_mem : ∀ k : Fin d, rdW s (dPtr + 8 * k.val) = BitVec.ofNat 64 (D k))
    (hM_bounds : ∀ j k : Fin d, k < j → -(2 ^ 63 : Int) ≤ M j k ∧ M j k < (2 ^ 63 : Int))
    (hM_mem : ∀ k j : Fin d, k < j → (rdW s (muPtr + 8 * (j.val * d + k.val))).toInt = M j k)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 csSq) :
    let st := initParams M D csSq
    ∃ sf : State,
      GuardedRunsLe regions image s sf (initCycles d) (initCycles d) ∧
      sf.pc = retPC ∧ sf.getReg .x10 = BitVec.ofNat 64 st.B ∧
      MemOnlyIn s sf statePtr (statePtr + stateBytes d) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      StateValid sf statePtr st := by
  obtain ⟨ret, hret, hpc_ret⟩ := pcAt_of_validRetPC hlo halign
  obtain ⟨sf, r, hpf, ha0, hmo, hbab, hsv⟩ :=
    babaiInit_spec hslice hret hStBuf hMuBuf hDBuf hDisjMu hDisjD hd_pos hd_lt hcs0 hcs_lt
      hD_mem hD_bounds hM_bounds hM_mem hpc (hra.trans hpc_ret.symm) hx10 hx11 hx12 hx13 hx14
  exact ⟨sf, r, hpf.trans hpc_ret, ha0, hmo, fun r hr => hbab r (isBabaiSaved_of_isFullCalleeSaved hr), hsv⟩

theorem babaiEncodeJalr_spec {regions : MemoryRegions} {image : Image}
    {base statePtr wPtr outPtr d : Nat} {st : Babai2MParams d} {w : Fin d → Int}
    {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base babaiEncodeJalrCode)
    (hlo : 0x1000 ≤ retPC.toNat) (halign : retPC.toNat % 4 = 0)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hWBuf : BufOk regions image wPtr d false)
    (hOutBuf : BufOk regions image outPtr (wordsPerVec st.B) true)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64)
    (hDisjSt : outPtr + 8 * wordsPerVec st.B ≤ statePtr ∨ statePtr + stateBytes d ≤ outPtr)
    (hDisjW : outPtr + 8 * wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * d ≤ outPtr)
    (hsv : StateValid s statePtr st) (hw_mem : readIntVec s wPtr d = w)
    (hsafe : Tier1Safe st w)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 wPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (encodeCycles d st.B) (encodeCycles d st.B) ∧
      sf.pc = retPC ∧
      MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec st.B) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      (match st.encode w with
       | none => sf.getReg .x10 = 0#64
       | some p => sf.getReg .x10 = 1#64 ∧ PackedMemEq sf outPtr st.B p ∧
           GuardedRunsLe regions image s sf
             (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
             (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))) := by
  obtain ⟨ret, hret, hpc_ret⟩ := pcAt_of_validRetPC hlo halign
  obtain ⟨sf, r, hpf, hmo, hbab, hres⟩ :=
    babaiEncode_spec hslice hret hStBuf hWBuf hOutBuf hwEnd_lt hDisjSt hDisjW hsv hw_mem hsafe
      hpc (hra.trans hpc_ret.symm) hx10 hx11 hx12
  exact ⟨sf, r, hpf.trans hpc_ret, hmo, fun r hr => hbab r (isBabaiSaved_of_isFullCalleeSaved hr), hres⟩

theorem babaiDecodeJalr_spec {regions : MemoryRegions} {image : Image}
    {base statePtr packedPtr wOutPtr d : Nat} {st : Babai2MParams d} {p : st.PackedVec}
    {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base babaiDecodeJalrCode)
    (hlo : 0x1000 ≤ retPC.toNat) (halign : retPC.toNat % 4 = 0)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hPackBuf : BufOk regions image packedPtr (wordsPerVec st.B) false)
    (hWOutBuf : BufOk regions image wOutPtr d true)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hDisjSt : wOutPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ wOutPtr)
    (hDisjPack : wOutPtr + 8 * d ≤ packedPtr ∨ packedPtr + 8 * wordsPerVec st.B ≤ wOutPtr)
    (hsv : StateValid s statePtr st) (hpack : PackedMemEq s packedPtr st.B p)
    (hsafe : ∀ w, st.decodeFast p = some w → Tier1Safe st w)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 packedPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 wOutPtr) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (decodeCycles d st.B) (decodeCycles d st.B) ∧
      sf.pc = retPC ∧
      MemOnlyIn s sf wOutPtr (wOutPtr + 8 * d) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      (match st.decodeFast p with
       | none => sf.getReg .x10 = 0#64
       | some w => sf.getReg .x10 = 1#64 ∧ readIntVec sf wOutPtr d = w ∧
           GuardedRunsLe regions image s sf
             (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
             (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))) := by
  obtain ⟨ret, hret, hpc_ret⟩ := pcAt_of_validRetPC hlo halign
  obtain ⟨sf, r, hpf, hmo, hbab, hres⟩ :=
    babaiDecode_spec hslice hret hStBuf hPackBuf hWOutBuf hwEnd_lt hDisjSt hDisjPack hsv hpack hsafe
      hpc (hra.trans hpc_ret.symm) hx10 hx11 hx12
  exact ⟨sf, r, hpf.trans hpc_ret, hmo, fun r hr => hbab r (isBabaiSaved_of_isFullCalleeSaved hr), hres⟩

-- =====================================================================
-- Section 3: Direct Single-Stage Primal `JALR` Wrappers (`Backsub` & `LiftFromZ`)
-- =====================================================================

abbrev primalBacksubJalrCode : List Instruction := triBacksubCode
abbrev primalLiftFromZJalrCode : List Instruction := primalLiftVecCode

/-- Direct `JALR x0, ra, 0` triangular back-substitution `Z z = v` preserving `IsFullCalleeSaved`. -/
theorem primalBacksubJalr_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : TriBacksubCfg} {m : TriBacksubMem} {s0 : State}
    {retPC : BitVec 64} {z_ex : Nat → Int}
    (hslice : SliceAt image base primalBacksubJalrCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + primalBacksubJalrCode.length) < 2 ^ 64)
    (hlo : 0x1000 ≤ retPC.toNat) (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hZii_pos : ∀ i < c.k, 0 < getS s0 (m.zMatEntry c i i) c.L_Z)
    (hsol : ∀ i < c.k, getS s0 (m.vEntry c i) c.L_v =
      ∑ j ∈ Finset.Ico i c.k, getS s0 (m.zMatEntry c i j) c.L_Z * z_ex j)
    (hfit_rhs : ∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.vEntry c i) c.L_v -
        ∑ t ∈ Finset.range m', getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : ∀ i < c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (triBacksubTotalCyc c) (triBacksubTotalCyc c) ∧
      sf.pc = retPC ∧ (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getS sf (m.zVecEntry c i) c.L_z = z_ex i) := by
  obtain ⟨ret, hret, hpc_ret⟩ := pcAt_of_validRetPC hlo halign
  have hm_m : m.Ok regions (maskImage image base triBacksubCode.length) c :=
    ⟨hm.hdesc, hm.hzmat, hm.hv, hm.hzvec, hm.hscr, hm.hdisj_zzm, hm.hdisj_zv, hm.hdisj_zdes, hm.hdisj_zscr,
      hm.hdisj_szm, hm.hdisj_sv, hm.hdisj_sdes⟩
  obtain ⟨sf, rm, hpf, hcs, hmod, hz⟩ :=
    triBacksub_spec (sliceAt_maskImage hslice) hc hm_m hdesc hbase hret hpc
      (hra.trans hpc_ret.symm) hx10 hZii_pos hsol hfit_rhs hz_fit
  obtain ⟨r, hfull⟩ := guardedRunsLe_maskImage_fullCalleeSaved hslice triBacksubCode_preservesSp rm hcs
  exact ⟨sf, r, hpf.trans hpc_ret, hfull, hmod, hz⟩

/-- Direct `JALR x0, ra, 0` coefficient lift `w = B_prefix * z` (`primalLiftFromZJalr`)
preserving `IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`), zero stack! -/
theorem primalLiftFromZJalr_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : LiftVecCfg} {m : LiftVecMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base primalLiftFromZJalrCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + primalLiftFromZJalrCode.length) < 2 ^ 64)
    (hlo : 0x1000 ≤ retPC.toNat) (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hfit : ∀ r < c.t, ∀ m' ≤ c.k,
      -(2 ^ (64 * c.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) ∧
      (∑ j ∈ Finset.range m', getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) < (2 ^ (64 * c.L_v - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (liftVecTotalCyc c) (liftVecTotalCyc c) ∧
      sf.pc = retPC ∧ (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ r < c.t, getS sf (m.vEntry c r) c.L_v =
        ∑ j ∈ Finset.range c.k, getS s0 (m.bEntry c r j) c.L_B * getS s0 (m.zEntry c j) c.L_z) := by
  obtain ⟨ret, hret, hpc_ret⟩ := pcAt_of_validRetPC hlo halign
  have hm_m : m.Ok regions (maskImage image base primalLiftVecCode.length) c :=
    ⟨hm.hdesc, hm.hb, hm.hz, hm.hv, hm.hscr, hm.hdisj_vb, hm.hdisj_vz, hm.hdisj_vdes, hm.hdisj_vscr,
      hm.hdisj_sb, hm.hdisj_sz, hm.hdisj_sdes⟩
  obtain ⟨sf, rm, hpf, hcs, hmod, hv⟩ :=
    primalLiftVec_spec (sliceAt_maskImage hslice) hc hm_m hdesc hbase hret hpc
      (hra.trans hpc_ret.symm) hx10 hfit
  obtain ⟨r, hfull⟩ := guardedRunsLe_maskImage_fullCalleeSaved hslice primalLiftVecCode_preservesSp rm hcs
  exact ⟨sf, r, hpf.trans hpc_ret, hfull, hmod, hv⟩

-- =====================================================================
-- Section 4: Single-Call `primalLiftFromVJalrCode` (`triBacksub → primalLiftVec`, 663 instrs)
-- =====================================================================

/-- Configuration for single-call `primalLiftFromVJalrCode` (`v = Z z → z → w = B_prefix * z`). -/
structure PrimalLiftVCfg where
  t      : Nat
  k      : Nat
  L_Z    : Nat
  L_v_in : Nat
  L_z    : Nat
  L_acc  : Nat
  L_B    : Nat
  L_w    : Nat
  deriving DecidableEq, Repr

namespace PrimalLiftVCfg

def tbCfg (c : PrimalLiftVCfg) : TriBacksubCfg :=
  { k := c.k, L_Z := c.L_Z, L_v := c.L_v_in, L_z := c.L_z, L_acc := c.L_acc }

def lvCfg (c : PrimalLiftVCfg) : LiftVecCfg :=
  { t := c.t, k := c.k, L_B := c.L_B, L_z := c.L_z, L_v := c.L_w }

def subScratchWords (c : PrimalLiftVCfg) : Nat :=
  max c.tbCfg.scratchWords c.lvCfg.scratchWords

/-- Total words required at `work_ptr`: `13` driver/sub-desc words + peak sub-kernel scratch. -/
def workWords (c : PrimalLiftVCfg) : Nat :=
  13 + c.subScratchWords

structure Valid (c : PrimalLiftVCfg) : Prop where
  htb : c.tbCfg.Valid
  hlv : c.lvCfg.Valid

end PrimalLiftVCfg

/-- Memory descriptor (`14` dwords at `desc_ptr`) for `primalLiftFromVJalrCode`. -/
structure PrimalLiftVMem where
  desc_ptr  : Nat
  z_mat_ptr : Nat
  v_in_ptr  : Nat
  z_vec_ptr : Nat
  b_ptr     : Nat
  w_out_ptr : Nat
  work_ptr  : Nat
  deriving DecidableEq, Repr

namespace PrimalLiftVMem

abbrev subDescPtr (m : PrimalLiftVMem) : Nat := m.work_ptr + 24
abbrev subScrPtr (m : PrimalLiftVMem) : Nat := m.work_ptr + 104

def ModRange (c : PrimalLiftVCfg) (m : PrimalLiftVMem) (a : Nat) : Prop :=
  InRange a m.z_vec_ptr (m.z_vec_ptr + 8 * (c.k * c.L_z)) ∨
  InRange a m.w_out_ptr (m.w_out_ptr + 8 * (c.t * c.L_w)) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)

structure DescMatches (c : PrimalLiftVCfg) (m : PrimalLiftVMem) (s : State) : Prop where
  ht     : rdW s (m.desc_ptr + 0)   = BitVec.ofNat 64 c.t
  hk     : rdW s (m.desc_ptr + 8)   = BitVec.ofNat 64 c.k
  hLZ    : rdW s (m.desc_ptr + 16)  = BitVec.ofNat 64 c.L_Z
  hLv    : rdW s (m.desc_ptr + 24)  = BitVec.ofNat 64 c.L_v_in
  hLz    : rdW s (m.desc_ptr + 32)  = BitVec.ofNat 64 c.L_z
  hLacc  : rdW s (m.desc_ptr + 40)  = BitVec.ofNat 64 c.L_acc
  hLB    : rdW s (m.desc_ptr + 48)  = BitVec.ofNat 64 c.L_B
  hLw    : rdW s (m.desc_ptr + 56)  = BitVec.ofNat 64 c.L_w
  hzmat  : rdW s (m.desc_ptr + 64)  = BitVec.ofNat 64 m.z_mat_ptr
  hvin   : rdW s (m.desc_ptr + 72)  = BitVec.ofNat 64 m.v_in_ptr
  hzvec  : rdW s (m.desc_ptr + 80)  = BitVec.ofNat 64 m.z_vec_ptr
  hbptr  : rdW s (m.desc_ptr + 88)  = BitVec.ofNat 64 m.b_ptr
  hwout  : rdW s (m.desc_ptr + 96)  = BitVec.ofNat 64 m.w_out_ptr
  hwork  : rdW s (m.desc_ptr + 104) = BitVec.ofNat 64 m.work_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : PrimalLiftVCfg) (m : PrimalLiftVMem) : Prop where
  hdesc     : BufOk regions image m.desc_ptr 14 false
  hzmat     : BufOk regions image m.z_mat_ptr (c.k * c.k * c.L_Z) false
  hvin      : BufOk regions image m.v_in_ptr (c.k * c.L_v_in) false
  hzvec     : BufOk regions image m.z_vec_ptr (c.k * c.L_z) true
  hb        : BufOk regions image m.b_ptr (c.t * c.t * c.L_B) false
  hwout     : BufOk regions image m.w_out_ptr (c.t * c.L_w) true
  hwork     : BufOk regions image m.work_ptr c.workWords true
  hro_desc  : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 112) → ¬m.ModRange c a
  hro_zmat  : ∀ a, InRange a m.z_mat_ptr (m.z_mat_ptr + 8 * (c.k * c.k * c.L_Z)) → ¬m.ModRange c a
  hro_vin   : ∀ a, InRange a m.v_in_ptr (m.v_in_ptr + 8 * (c.k * c.L_v_in)) → ¬m.ModRange c a
  hro_b     : ∀ a, InRange a m.b_ptr (m.b_ptr + 8 * (c.t * c.t * c.L_B)) → ¬m.ModRange c a
  hdisj_zw  : CompRoundMem.Disj m.z_vec_ptr (8 * (c.k * c.L_z)) m.work_ptr (8 * c.workWords)
  hdisj_wz  : CompRoundMem.Disj m.w_out_ptr (8 * (c.t * c.L_w)) m.z_vec_ptr (8 * (c.k * c.L_z))
  hdisj_ww  : CompRoundMem.Disj m.w_out_ptr (8 * (c.t * c.L_w)) m.work_ptr (8 * c.workWords)

end PrimalLiftVMem

def plOffLiftFromV  : Nat := 0
def plOffTriBacksub : Nat := 56
def plOffPrimalLift : Nat := 432

/-- Fall-through core (`55` instrs) of `primalLiftFromVJalrCode`:
runs `triBacksubCode` (`Z z = v_in`) followed by `primalLiftVecCode` (`w_out = B_prefix * z`). -/
def primalLiftFromVCore : List Instruction :=
  -- Prologue (0..5)
  [ .base (.LD   .x5  .x10 (104 : BitVec 12))          -- 0:  work_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))          -- 1:  save ra
  , .base (.SD   .x5  .x8  (8   : BitVec 12))          -- 2:  save s0
  , .base (.SD   .x5  .x9  (16  : BitVec 12))          -- 3:  save s1
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))          -- 4:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))          -- 5:  s1 = work_ptr
  -- Stage 1: TriBacksub (6..28)
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 6:  k
  , .base (.SD   .x9  .x5  (24  : BitVec 12))          -- 7:  sub[0] = k
  , .base (.LD   .x5  .x8  (16  : BitVec 12))          -- 8:  L_Z
  , .base (.SD   .x9  .x5  (32  : BitVec 12))          -- 9:  sub[1] = L_Z
  , .base (.LD   .x6  .x8  (24  : BitVec 12))          -- 10: L_v_in
  , .base (.SD   .x9  .x6  (40  : BitVec 12))          -- 11: sub[2] = L_v_in
  , .base (.LD   .x6  .x8  (32  : BitVec 12))          -- 12: L_z
  , .base (.SD   .x9  .x6  (48  : BitVec 12))          -- 13: sub[3] = L_z
  , .base (.LD   .x7  .x8  (40  : BitVec 12))          -- 14: L_acc
  , .base (.SD   .x9  .x7  (56  : BitVec 12))          -- 15: sub[4] = L_acc
  , .base (.BGEU .x5  .x6  (relBranchOff 16 18))       -- 16: if L_Z >= L_z goto 18
  , .base (.ADDI .x5  .x6  (0   : BitVec 12))          -- 17: x5 = L_z
  , .base (.SD   .x9  .x5  (64  : BitVec 12))          -- 18: sub[5] = max(L_Z, L_z)
  , .base (.LD   .x5  .x8  (64  : BitVec 12))          -- 19: z_mat_ptr
  , .base (.SD   .x9  .x5  (72  : BitVec 12))          -- 20: sub[6] = z_mat_ptr
  , .base (.LD   .x5  .x8  (72  : BitVec 12))          -- 21: v_in_ptr
  , .base (.SD   .x9  .x5  (80  : BitVec 12))          -- 22: sub[7] = v_in_ptr
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 23: z_vec_ptr
  , .base (.SD   .x9  .x5  (88  : BitVec 12))          -- 24: sub[8] = z_vec_ptr
  , .base (.ADDI .x5  .x9  (104 : BitVec 12))          -- 25: sub_scr
  , .base (.SD   .x9  .x5  (96  : BitVec 12))          -- 26: sub[9] = sub_scr
  , .base (.ADDI .x10 .x9  (24  : BitVec 12))          -- 27: a0 = sub_desc
  , .base (.JAL  .x1  (relJalOff 28 plOffTriBacksub))  -- 28: call triBacksubCode
  -- Stage 2: PrimalLiftVec (29..51)
  , .base (.LD   .x5  .x8  (0   : BitVec 12))          -- 29: t
  , .base (.SD   .x9  .x5  (24  : BitVec 12))          -- 30: sub[0] = t
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 31: k
  , .base (.SD   .x9  .x5  (32  : BitVec 12))          -- 32: sub[1] = k
  , .base (.LD   .x5  .x8  (48  : BitVec 12))          -- 33: L_B
  , .base (.SD   .x9  .x5  (40  : BitVec 12))          -- 34: sub[2] = L_B
  , .base (.LD   .x6  .x8  (32  : BitVec 12))          -- 35: L_z
  , .base (.SD   .x9  .x6  (48  : BitVec 12))          -- 36: sub[3] = L_z
  , .base (.LD   .x7  .x8  (56  : BitVec 12))          -- 37: L_w
  , .base (.SD   .x9  .x7  (56  : BitVec 12))          -- 38: sub[4] = L_w
  , .base (.BGEU .x5  .x6  (relBranchOff 39 41))       -- 39: if L_B >= L_z goto 41
  , .base (.ADDI .x5  .x6  (0   : BitVec 12))          -- 40: x5 = L_z
  , .base (.SD   .x9  .x5  (64  : BitVec 12))          -- 41: sub[5] = max(L_B, L_z)
  , .base (.LD   .x5  .x8  (88  : BitVec 12))          -- 42: b_ptr
  , .base (.SD   .x9  .x5  (72  : BitVec 12))          -- 43: sub[6] = b_ptr
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 44: z_vec_ptr
  , .base (.SD   .x9  .x5  (80  : BitVec 12))          -- 45: sub[7] = z_vec_ptr
  , .base (.LD   .x5  .x8  (96  : BitVec 12))          -- 46: w_out_ptr
  , .base (.SD   .x9  .x5  (88  : BitVec 12))          -- 47: sub[8] = w_out_ptr
  , .base (.ADDI .x5  .x9  (104 : BitVec 12))          -- 48: sub_scr
  , .base (.SD   .x9  .x5  (96  : BitVec 12))          -- 49: sub[9] = sub_scr
  , .base (.ADDI .x10 .x9  (24  : BitVec 12))          -- 50: a0 = sub_desc
  , .base (.JAL  .x1  (relJalOff 51 plOffPrimalLift))  -- 51: call primalLiftVecCode
  -- Epilogue (52..54)
  , .base (.LD   .x1  .x9  (0   : BitVec 12))          -- 52: restore ra
  , .base (.LD   .x8  .x9  (8   : BitVec 12))          -- 53: restore s0
  , .base (.LD   .x9  .x9  (16  : BitVec 12))          -- 54: restore s1 LAST
  ]

def primalLiftFromVJalrCode : List Instruction := jalrWrapCode primalLiftFromVCore

/-- Self-contained relocatable Primal Lift bundle (`663` instrs):
- offset `0`:   `primalLiftFromVJalrCode` (`56` instrs)
- offset `56`:  `primalBacksubJalrCode` (`triBacksubCode`, `376` instrs)
- offset `432`: `primalLiftFromZJalrCode` (`primalLiftVecCode`, `231` instrs) -/
def primalLiftBundleCode : List Instruction :=
  primalLiftFromVJalrCode ++ triBacksubCode ++ primalLiftVecCode

/-- Complete unified Primal 2-Call `JALR` Mega-Bundle (`1,908` instrs):
- offset `0`:    `primalCompressJalrCode` (within `primalCompressBundleCode`, `1,245` instrs)
- offset `1245`: `primalLiftFromVJalrCode` (within `primalLiftBundleCode`, `663` instrs)
- offset `1301`: `primalBacksubJalrCode` (`triBacksubCode`)
- offset `1677`: `primalLiftFromZJalrCode` (`primalLiftVecCode`) -/
def primalMegaBundleCode : List Instruction :=
  primalCompressBundleCode ++ primalLiftBundleCode

theorem primalLiftFromVCore_length : primalLiftFromVCore.length = 55 := rfl
theorem primalLiftFromVJalrCode_length : primalLiftFromVJalrCode.length = 56 := rfl

theorem primalLiftBundleCode_length : primalLiftBundleCode.length = 663 := by
  unfold primalLiftBundleCode
  simp only [List.length_append, primalLiftFromVJalrCode_length, triBacksubCode_length, primalLiftVecCode_length]

theorem primalMegaBundleCode_length : primalMegaBundleCode.length = 1908 := by
  unfold primalMegaBundleCode
  simp only [List.length_append, primalCompressBundleCode_length, primalLiftBundleCode_length]

theorem primalLiftBundleCode_encodable : primalLiftBundleCode.all isEncodable = true := by
  unfold primalLiftBundleCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨jalrWrapCode_encodable (by decide), triBacksubCode_encodable⟩, primalLiftVecCode_encodable⟩

theorem primalMegaBundleCode_encodable : primalMegaBundleCode.all isEncodable = true := by
  unfold primalMegaBundleCode
  simp only [List.all_append, primalCompressBundleCode_encodable, primalLiftBundleCode_encodable, Bool.and_self]

theorem primalLiftBundleCode_preservesSp : codePreservesSp primalLiftBundleCode = true := by
  unfold primalLiftBundleCode
  exact codePreservesSp_append (codePreservesSp_append
    (jalrWrapCode_preservesSp (by decide)) triBacksubCode_preservesSp) primalLiftVecCode_preservesSp

/-- Cycle upper bound for `primalLiftFromVJalrCode`. -/
def primalLiftFromVJalrCyc (c : PrimalLiftVCfg) : Nat :=
  56 + triBacksubTotalCyc c.tbCfg + liftVecTotalCyc c.lvCfg

private theorem pl_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pl_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem pl_sext12_24 : signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 := by decide
private theorem pl_sext12_104 : signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 104 := by decide

private theorem pl_sext12 (n : Nat) (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)

/-- Helper: execute `BGEU x5, x6, +2; ADDI x5, x6, 0` computing `x5 := max a b`. -/
private theorem step_max_x5_x6 {regions : MemoryRegions} {image : Image} {base idx a b : Nat} {s : State}
    (hsl : SliceAt image base primalLiftFromVCore)
    (h1 : fetch image s = some (.base (.BGEU .x5 .x6 (relBranchOff idx (idx + 2)))))
    (h2 : ∀ u, u.pc = pcAt (base + idx + 1) → fetch image u = some (.base (.ADDI .x5 .x6 (0 : BitVec 12))))
    (hpc : s.pc = pcAt (base + idx))
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 a) (hx6 : s.getReg .x6 = BitVec.ofNat 64 b) :
    ∃ s' : State, GuardedRunsLe regions image s s' 2 2 ∧
      s'.pc = pcAt (base + (idx + 2)) ∧ s'.mem = s.mem ∧
      s'.getReg .x5 = BitVec.ofNat 64 (max a b) ∧
      (∀ r, r ≠ .x5 → s'.getReg r = s.getReg r) := by
  have _ := hsl
  by_cases hge : b ≤ a
  · have hge' : (s.getReg .x6).toNat ≤ (s.getReg .x5).toNat := by
      rw [hx5, hx6, bv64_toNat_eq ha, bv64_toNat_eq hb]; exact hge
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ :=
      step_bgeu_taken_ex (regions := regions) h1 hpc hge' (pl_pcAt_br base rfl (by omega) (by omega))
    exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by decide) (by decide), hp1, hm1,
      by rw [hr1 .x5, hx5, Nat.max_eq_left hge], fun r _ => hr1 r⟩
  · have hlt' : (s.getReg .x5).toNat < (s.getReg .x6).toNat := by
      rw [hx5, hx6, bv64_toNat_eq ha, bv64_toNat_eq hb]; omega
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) h1 hpc hlt'
    obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_mv_ex (regions := regions) (h2 t1 hp1) hp1 (by decide)
    exact ⟨t2, GuardedRunsLe.of_exact (rt1.thenDo rt2), by simpa only [Nat.add_assoc] using hp2,
      hm2.trans hm1, by rw [hx5_2, hr1 .x6, hx6, Nat.max_eq_right (by omega)],
      fun r h5 => (hr2 r h5).trans (hr1 r)⟩

private theorem pl_copy_field {regions : MemoryRegions} {image : Image} {base off srcIdx dstIdx : Nat}
    {c : PrimalLiftVCfg} {m : PrimalLiftVMem} {s0 st : State}
    (hsl : SliceAt image base primalLiftFromVCore) (hm : m.Ok regions image c)
    (hmem0 : MemExcept s0 st (m.ModRange c))
    (hs0 : st.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hs1 : st.getReg .x9 = BitVec.ofNat 64 m.work_ptr)
    (hld : fetch image st = some (.base (.LD .x5 .x8 (BitVec.ofNat 12 (8 * srcIdx)))))
    (hsd : ∀ u, u.pc = pcAt (base + off + 1) → fetch image u = some (.base (.SD .x9 .x5 (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + off))
    (hsrc : srcIdx < 14) (hdst : 3 ≤ dstIdx) (hdst_lt : dstIdx < 13) :
    ∃ u : State, GuardedRuns regions image st u 2 2 ∧ u.pc = pcAt (base + (off + 2)) ∧
      rdW u (m.work_ptr + 8 * dstIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      u.getReg .x5 = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.work_ptr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, r ≠ .x5 → u.getReg r = st.getReg r) ∧
      MemExcept s0 u (m.ModRange c) := by
  have _ := hsl
  have hw_lt : dstIdx < c.workWords := by unfold PrimalLiftVCfg.workWords; omega
  have hdesc_eq : rdW st (m.desc_ptr + 8 * srcIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) :=
    hmem0.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word hld hpc hm.hdesc hsrc (by omega) hs0 (by decide)
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word (hsd t1 hp1) hp1 hm.hwork hw_lt (by omega) ((hr1 .x9 (by decide)).trans hs1)
  have hmem_u : MemExcept s0 u (m.ModRange c) :=
    hmem0.trans (fun a ha hnot => (hfr a ha (fun heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans
      (by unfold rdW MachineState.getMem; rw [hm1]))
  exact ⟨u, rt1.thenDo ru, by simpa only [Nat.add_assoc] using hpu,
    hwr.trans (hx5_1.trans hdesc_eq), (hru .x5).trans (hx5_1.trans hdesc_eq),
    fun a ha hne => (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r h5 => (hru r).trans (hr1 r h5), hmem_u⟩

private theorem pl_copy_field_reg {regions : MemoryRegions} {image : Image} {base off srcIdx dstIdx : Nat}
    {c : PrimalLiftVCfg} {m : PrimalLiftVMem} {s0 st : State} {reg : Reg}
    (hsl : SliceAt image base primalLiftFromVCore) (hm : m.Ok regions image c)
    (hmem0 : MemExcept s0 st (m.ModRange c))
    (hs0 : st.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hs1 : st.getReg .x9 = BitVec.ofNat 64 m.work_ptr)
    (hreg_ne : reg ≠ .x0 ∧ reg ≠ .x8 ∧ reg ≠ .x9)
    (hld : fetch image st = some (.base (.LD reg .x8 (BitVec.ofNat 12 (8 * srcIdx)))))
    (hsd : ∀ u, u.pc = pcAt (base + off + 1) → fetch image u = some (.base (.SD .x9 reg (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + off))
    (hsrc : srcIdx < 14) (hdst : 3 ≤ dstIdx) (hdst_lt : dstIdx < 13) :
    ∃ u : State, GuardedRuns regions image st u 2 2 ∧ u.pc = pcAt (base + (off + 2)) ∧
      rdW u (m.work_ptr + 8 * dstIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      u.getReg reg = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.work_ptr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, r ≠ reg → u.getReg r = st.getReg r) ∧
      MemExcept s0 u (m.ModRange c) := by
  have _ := hsl
  have hw_lt : dstIdx < c.workWords := by unfold PrimalLiftVCfg.workWords; omega
  have hdesc_eq : rdW st (m.desc_ptr + 8 * srcIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) :=
    hmem0.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  obtain ⟨t1, rt1, hp1, hm1, hreg_1, hr1⟩ := step_ld_word hld hpc hm.hdesc hsrc (by omega) hs0 hreg_ne.1
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word (hsd t1 hp1) hp1 hm.hwork hw_lt (by omega) ((hr1 .x9 hreg_ne.2.2.symm).trans hs1)
  have hmem_u : MemExcept s0 u (m.ModRange c) :=
    hmem0.trans (fun a ha hnot => (hfr a ha (fun heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans
      (by unfold rdW MachineState.getMem; rw [hm1]))
  exact ⟨u, rt1.thenDo ru, by simpa only [Nat.add_assoc] using hpu,
    hwr.trans (hreg_1.trans hdesc_eq), (hru reg).trans (hreg_1.trans hdesc_eq),
    fun a ha hne => (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r hne => (hru r).trans (hr1 r hne), hmem_u⟩

private theorem pl_hbase_tb {base : Nat} (h : 0x1000 + 4 * (base + 663) < 2 ^ 64) :
    0x1000 + 4 * (base + plOffTriBacksub + primalBacksubJalrCode.length) < 2 ^ 64 := by
  have hlen : primalBacksubJalrCode.length = 376 := triBacksubCode_length
  rw [hlen, plOffTriBacksub, Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) h

private theorem pl_hbase_lv {base : Nat} (h : 0x1000 + 4 * (base + 663) < 2 ^ 64) :
    0x1000 + 4 * (base + plOffPrimalLift + primalLiftFromZJalrCode.length) < 2 ^ 64 := by
  change 0x1000 + 4 * (base + plOffPrimalLift + primalLiftVecCode.length) < 2 ^ 64
  rw [primalLiftVecCode_length]; unfold plOffPrimalLift; omega

private theorem pl_ret_ge_663 {base off : Nat} (hoff : off ≤ 663) (h : 0x1000 + 4 * (base + 663) < 2 ^ 64) :
    0x1000 ≤ (pcAt (base + off)).toNat := by
  unfold pcAt; rw [bv64_toNat_eq (by omega)]; omega

private theorem pl_stage1_backsub {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : PrimalLiftVCfg} {m : PrimalLiftVMem} {s0 s1 : State} {z_ex : Nat → Int}
    (hslice : SliceAt image base primalLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + 663) < 2 ^ 64)
    (hpc : s1.pc = pcAt (base + 6)) (hmem : MemExcept s0 s1 (m.ModRange c))
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hs1 : s1.getReg .x9 = BitVec.ofNat 64 m.work_ptr)
    (hZii_pos : ∀ i < c.k, 0 < getS s0 (m.z_mat_ptr + 8 * ((i * c.k + i) * c.L_Z)) c.L_Z)
    (hsol : ∀ i < c.k, getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in =
      ∑ j ∈ Finset.Ico i c.k, getS s0 (m.z_mat_ptr + 8 * ((i * c.k + j) * c.L_Z)) c.L_Z * z_ex j)
    (hfit_rhs : ∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in -
        ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : ∀ i < c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 (23 + triBacksubTotalCyc c.tbCfg) (23 + triBacksubTotalCyc c.tbCfg) ∧
      s2.pc = pcAt (base + 29) ∧ MemExcept s0 s2 (m.ModRange c) ∧
      (∀ j < 3, rdW s2 (m.work_ptr + 8 * j) = rdW s1 (m.work_ptr + 8 * j)) ∧
      (∀ r, IsFullCalleeSaved r → r ≠ .x1 → s2.getReg r = s1.getReg r) ∧
      (∀ i < c.k, getS s2 (m.z_vec_ptr + 8 * (i * c.L_z)) c.L_z = z_ex i) := by
  have hsl : SliceAt image base primalLiftFromVCore := jalrWrap_body hslice.left.left
  have hsl_tb : SliceAt image (base + plOffTriBacksub) triBacksubCode := by
    have h := hslice.left.right; rwa [primalLiftFromVJalrCode_length] at h
  have hw_lt : 13 ≤ c.workWords := by unfold PrimalLiftVCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hw1, _, hf1, hr1, hm1⟩ := pl_copy_field hsl hm hmem hs0 hs1 (off := 6) (srcIdx := 1) (dstIdx := 3) (fetch_of_slice hsl (k := 6) (by decide) hpc) (fun u hu => fetch_of_slice hsl (k := 7) (by decide) hu) hpc (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hp2, hw2, hx5_2, hf2, hr2, hm2⟩ := pl_copy_field hsl hm hm1 ((hr1 .x8 (by decide)).trans hs0) ((hr1 .x9 (by decide)).trans hs1) (off := 8) (srcIdx := 2) (dstIdx := 4) (fetch_of_slice hsl (k := 8) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 9) (by decide) hu) hp1 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hp3, hw3, _, hf3, hr3, hm3⟩ := pl_copy_field_reg (reg := .x6) hsl hm hm2 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)) ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)) (by decide) (off := 10) (srcIdx := 3) (dstIdx := 5) (fetch_of_slice hsl (k := 10) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 11) (by decide) hu) hp2 (by decide) (by decide) (by decide)
  obtain ⟨t4, rt4, hp4, hw4, hx6_4, hf4, hr4, hm4⟩ := pl_copy_field_reg (reg := .x6) hsl hm hm3 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0))) ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))) (by decide) (off := 12) (srcIdx := 4) (dstIdx := 6) (fetch_of_slice hsl (k := 12) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hm5⟩ := pl_copy_field_reg (reg := .x7) hsl hm hm4 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))) ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))) (by decide) (off := 14) (srcIdx := 5) (dstIdx := 7) (fetch_of_slice hsl (k := 14) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 15) (by decide) hu) hp4 (by decide) (by decide) (by decide)
  have hLZ_lt : c.L_Z < 2 ^ 64 := by have := hc.htb.hLm_fit; have := hc.htb.hLacc_bound; dsimp only [PrimalLiftVCfg.tbCfg, TriBacksubCfg.L_m] at *; omega
  have hLz_lt : c.L_z < 2 ^ 64 := by have := hc.htb.hLm_fit; have := hc.htb.hLacc_bound; dsimp only [PrimalLiftVCfg.tbCfg, TriBacksubCfg.L_m] at *; omega
  obtain ⟨t6, rt6, hp6, hm6_eq, hx5_6, hr6⟩ := step_max_x5_x6 hsl (idx := 16) (fetch_of_slice hsl (k := 16) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 17) (by decide) hu) hp5 hLZ_lt hLz_lt ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans (hx5_2.trans hdesc.hLZ)))) ((hr5 .x6 (by decide)).trans (hx6_4.trans hdesc.hLz))
  have hs0_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))))
  have hs1_6 : t6.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))
  obtain ⟨t7, rt7, hp7, hw7, hf7, hr7⟩ := step_sd_word (i := 8) (fetch_of_slice hsl (k := 18) (by decide) hp6) hp6 hm.hwork (by omega) (by decide) hs1_6
  have hm7 : MemExcept s0 t7 (m.ModRange c) :=
    (hm5.trans (MemExcept.of_mem_eq hm6_eq _)).trans (fun a ha hnot => hf7 a ha (fun heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hm8⟩ := pl_copy_field hsl hm hm7 ((hr7 .x8).trans hs0_6) ((hr7 .x9).trans hs1_6) (off := 19) (srcIdx := 8) (dstIdx := 9) (fetch_of_slice hsl (k := 19) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 20) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hp9, hw9, _, hf9, hr9, hm9⟩ := pl_copy_field hsl hm hm8 ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hs0_6)) ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6)) (off := 21) (srcIdx := 9) (dstIdx := 10) (fetch_of_slice hsl (k := 21) (by decide) hp8) (fun u hu => fetch_of_slice hsl (k := 22) (by decide) hu) hp8 (by decide) (by decide) (by decide)
  obtain ⟨t10, rt10, hp10, hw10, _, hf10, hr10, hm10⟩ := pl_copy_field hsl hm hm9 ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hs0_6))) ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6))) (off := 23) (srcIdx := 10) (dstIdx := 11) (fetch_of_slice hsl (k := 23) (by decide) hp9) (fun u hu => fetch_of_slice hsl (k := 24) (by decide) hu) hp9 (by decide) (by decide) (by decide)
  have hs1_10 : t10.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6)))
  obtain ⟨t11, rt11, hp11, hm11, hx5_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hw12, hf12, hr12⟩ := step_sd_word (i := 12) (fetch_of_slice hsl (k := 26) (by decide) hp11) hp11 hm.hwork (by omega) (by decide) ((hr11 .x9 (by decide)).trans hs1_10)
  obtain ⟨t13, rt13, hp13, hm13, hx10_13, hr13⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, rt14, hp14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hp13) hp13 (pl_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm14_s0 : MemExcept s0 t14 (m.ModRange c) :=
    hm10.trans (fun a ha hnot => by
      rw [show rdW t14 a = rdW t12 a by unfold rdW MachineState.getMem; rw [hm14, hm13],
          hf12 a ha (fun heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩)))]
      unfold rdW MachineState.getMem; rw [hm11])
  let tbM : TriBacksubMem := { desc_ptr := m.subDescPtr, z_mat_ptr := m.z_mat_ptr, v_ptr := m.v_in_ptr, z_vec_ptr := m.z_vec_ptr, scratch_ptr := m.subScrPtr }
  have htb_ok : tbM.Ok regions image c.tbCfg := by
    have hscr_le : c.tbCfg.scratchWords ≤ c.subScratchWords := le_max_left _ _
    dsimp only [PrimalLiftVCfg.tbCfg] at hscr_le
    have hk_pos : 0 < c.k := hc.htb.hk_pos
    have hpos_zm : 0 < c.k * c.k * c.L_Z := Nat.mul_pos (Nat.mul_pos hk_pos hk_pos) hc.htb.hLZ_pos
    have hpos_v : 0 < c.k * c.L_v_in := Nat.mul_pos hk_pos hc.htb.hLv_pos
    have hpos_z : 0 < c.k * c.L_z := Nat.mul_pos hk_pos hc.htb.hLz_pos
    have hpos_scr : 0 < c.tbCfg.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
    dsimp only [PrimalLiftVCfg.tbCfg] at hpos_scr
    refine ⟨hm.hwork.toRead.sub (off := 3) (n := 10) (by unfold PrimalLiftVCfg.workWords; omega),
      hm.hzmat, hm.hvin, hm.hzvec,
      hm.hwork.sub (off := 13) (n := c.tbCfg.scratchWords) (by unfold PrimalLiftVCfg.workWords; dsimp only [PrimalLiftVCfg.tbCfg]; omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [tbM, PrimalLiftVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h; exact hm.hro_zmat (max m.z_vec_ptr m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
    · dsimp only [tbM, PrimalLiftVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h; exact hm.hro_vin (max m.z_vec_ptr m.v_in_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
    · dsimp only [tbM, PrimalLiftVCfg.tbCfg]; rcases hm.hdisj_zw with h | h <;> [left; right] <;> unfold PrimalLiftVMem.subDescPtr at * <;> (try unfold PrimalLiftVCfg.workWords at h) <;> omega
    · dsimp only [tbM, PrimalLiftVCfg.tbCfg]; rcases hm.hdisj_zw with h | h <;> [left; right] <;> unfold PrimalLiftVMem.subScrPtr at * <;> (try unfold PrimalLiftVCfg.workWords at h) <;> omega
    · dsimp only [tbM, PrimalLiftVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h; exact hm.hro_zmat (max m.subScrPtr m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold PrimalLiftVMem.subScrPtr at h ⊢; omega, by unfold PrimalLiftVMem.subScrPtr at h; unfold PrimalLiftVMem.subScrPtr PrimalLiftVCfg.workWords; omega⟩))
    · dsimp only [tbM, PrimalLiftVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h; exact hm.hro_vin (max m.subScrPtr m.v_in_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold PrimalLiftVMem.subScrPtr at h ⊢; omega, by unfold PrimalLiftVMem.subScrPtr at h; unfold PrimalLiftVMem.subScrPtr PrimalLiftVCfg.workWords; omega⟩))
    · right; dsimp only [tbM]; unfold PrimalLiftVMem.subDescPtr PrimalLiftVMem.subScrPtr; omega
  have hlt64 := hm.hwork.lt_pow64
  have htb_desc : tbM.DescMatches c.tbCfg t14 := by
    have hmeq : ∀ a, rdW t14 a = rdW t12 a := fun a => by unfold rdW MachineState.getMem; rw [hm14, hm13]
    have hmeq11 : ∀ a, rdW t11 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm11]
    have hmeq6 : ∀ a, rdW t6 a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm6_eq]
    unfold TriBacksubMem.DescMatches; dsimp only [tbM, PrimalLiftVCfg.tbCfg, PrimalLiftVMem.subDescPtr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 24 + 0 = m.work_ptr + 8 * 3 by omega, hw1]; exact hdesc.hk
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.work_ptr + 24 + 8 = m.work_ptr + 8 * 4 by omega, hw2]; exact hdesc.hLZ
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 24 + 16 = m.work_ptr + 8 * 5 by omega, hw3]; exact hdesc.hLv
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), show m.work_ptr + 24 + 24 = m.work_ptr + 8 * 6 by omega, hw4]; exact hdesc.hLz
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, show m.work_ptr + 24 + 32 = m.work_ptr + 8 * 7 by omega, hw5]; exact hdesc.hLacc
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.work_ptr + 24 + 40 = m.work_ptr + 8 * 8 by omega, hw7, hx5_6]
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show m.work_ptr + 24 + 48 = m.work_ptr + 8 * 9 by omega, hw8]; exact hdesc.hzmat
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), show m.work_ptr + 24 + 56 = m.work_ptr + 8 * 10 by omega, hw9]; exact hdesc.hvin
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, show m.work_ptr + 24 + 64 = m.work_ptr + 8 * 11 by omega, hw10]; exact hdesc.hzvec
    · rw [hmeq, show m.work_ptr + 24 + 72 = m.work_ptr + 8 * 12 by omega, hw12, hx5_11, hs1_10, pl_sext12_104, bv64_add]
  have hzmat_t14 : ∀ i < c.k, ∀ j < c.k, getS t14 (tbM.zMatEntry c.tbCfg i j) c.tbCfg.L_Z = getS s0 (m.z_mat_ptr + 8 * ((i * c.k + j) * c.L_Z)) c.L_Z := fun i hi j hj =>
    getS_congr_ptr fun w hw => hm14_s0.rdW_eq (by have hlt := (htb_ok.zMatEntry_buf hi hj).lt_pow64; dsimp only [TriBacksubMem.zMatEntry, tbM, PrimalLiftVCfg.tbCfg] at hw hlt ⊢; omega) (hm.hro_zmat _ (by
      have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at h1
      have h2 : (i * c.k + j + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2
      dsimp only [TriBacksubMem.zMatEntry, tbM, PrimalLiftVCfg.tbCfg] at hw ⊢; exact ⟨by omega, by omega⟩))
  have hvin_t14 : ∀ i < c.k, getS t14 (tbM.vEntry c.tbCfg i) c.tbCfg.L_v = getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in := fun i hi =>
    getS_congr_ptr fun w hw => hm14_s0.rdW_eq (by have hlt := (htb_ok.vEntry_buf hi).lt_pow64; dsimp only [TriBacksubMem.vEntry, tbM, PrimalLiftVCfg.tbCfg] at hw hlt ⊢; omega) (hm.hro_vin _ (by
      have h1 : (i + 1) * c.L_v_in ≤ c.k * c.L_v_in := Nat.mul_le_mul_right c.L_v_in hi; rw [Nat.succ_mul] at h1
      dsimp only [TriBacksubMem.vEntry, tbM, PrimalLiftVCfg.tbCfg] at hw ⊢; exact ⟨by omega, by omega⟩))
  obtain ⟨s2, rs2, hps2, hfull2, hmod2, hz_out⟩ :=
    primalBacksubJalr_spec (retPC := pcAt (base + 29)) hsl_tb hc.htb htb_ok htb_desc
      (pl_hbase_tb hbase) (pl_ret_ge_663 (by decide) hbase) (pcAt_aligned4 _)
      hp14 (by rw [hx1_14])
      (by rw [hr14 .x10 (by decide), hx10_13, hr12 .x9, hr11 .x9 (by decide), hs1_10, pl_sext12_24, bv64_add])
      (fun i hi => by dsimp only [PrimalLiftVCfg.tbCfg] at hi; rw [hzmat_t14 i hi i hi]; exact hZii_pos i hi)
      (fun i hi => by
        dsimp only [PrimalLiftVCfg.tbCfg] at hi
        rw [hvin_t14 i hi, hsol i hi]
        exact Finset.sum_congr rfl fun j hj => by rw [hzmat_t14 i hi j (Finset.mem_Ico.mp hj).2])
      (fun i hi m' hm' => by
        dsimp only [PrimalLiftVCfg.tbCfg] at hi hm'
        rw [hvin_t14 i hi]
        have hs : (∑ t ∈ Finset.range m', getS t14 (tbM.zMatEntry c.tbCfg i (i + 1 + t)) c.tbCfg.L_Z * z_ex (i + 1 + t)) =
            ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t) :=
          Finset.sum_congr rfl fun t ht => by rw [hzmat_t14 i hi (i + 1 + t) (by have := Finset.mem_range.mp ht; omega)]
        rw [hs]; exact hfit_rhs i hi m' hm') hz_fit
  have r_a := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
  have r_b := (((((rt7.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo (rt13.thenDo rt14)
  have hpre := (((GuardedRunsLe.of_exact r_a).thenDo rt6).thenDo (GuardedRunsLe.of_exact r_b)).thenDo rs2
  have hscr_le : c.tbCfg.scratchWords ≤ c.subScratchWords := le_max_left _ _
  refine ⟨s2, hpre.mono (by omega) (by omega), hps2,
    hm14_s0.trans (hmod2.mono fun a ha => by
      unfold TriBacksubMem.ModRange at ha; dsimp only [tbM, PrimalLiftVCfg.tbCfg] at ha hscr_le
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨by unfold PrimalLiftVMem.subScrPtr at *; omega, by unfold PrimalLiftVMem.subScrPtr PrimalLiftVCfg.workWords at *; omega⟩)),
    fun j hj => by
      rw [hmod2.rdW_eq (by omega) (by
            unfold TriBacksubMem.ModRange; dsimp only [tbM, PrimalLiftVCfg.tbCfg]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rcases hm.hdisj_zw with hd | hd <;> (try unfold PrimalLiftVCfg.workWords at hd) <;> omega
            · unfold PrimalLiftVMem.subScrPtr at h1; omega),
          show rdW t14 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm14, hm13],
          hf12 _ (by omega) (by omega), show rdW t11 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm11],
          hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega),
          hf7 _ (by omega) (by omega), show rdW t6 _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hm6_eq],
          hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega),
          hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega)],
    fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 := by
        rcases hr with rfl | hcs; · decide
        · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hfull2 r hr).trans ((hr14 r h1).trans ((hr13 r hne.2.2.2).trans ((hr12 r).trans ((hr11 r hne.1).trans
        ((hr10 r hne.1).trans ((hr9 r hne.1).trans ((hr8 r hne.1).trans ((hr7 r).trans ((hr6 r hne.1).trans
          ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))))))))),
    hz_out⟩

private theorem pl_stage2_lift {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : PrimalLiftVCfg} {m : PrimalLiftVMem} {s0 s2 : State} {z_ex : Nat → Int}
    (hslice : SliceAt image base primalLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + 663) < 2 ^ 64)
    (hpc : s2.pc = pcAt (base + 29)) (hmem : MemExcept s0 s2 (m.ModRange c))
    (hs0 : s2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hs1 : s2.getReg .x9 = BitVec.ofNat 64 m.work_ptr)
    (hz_s2 : ∀ i < c.k, getS s2 (m.z_vec_ptr + 8 * (i * c.L_z)) c.L_z = z_ex i)
    (hfit_w : ∀ r < c.t, ∀ m' ≤ c.k,
      -(2 ^ (64 * c.L_w - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) ∧
      (∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) < (2 ^ (64 * c.L_w - 1) : Int)) :
    ∃ s3 : State, GuardedRunsLe regions image s2 s3 (23 + liftVecTotalCyc c.lvCfg) (23 + liftVecTotalCyc c.lvCfg) ∧
      s3.pc = pcAt (base + 52) ∧ MemExcept s0 s3 (m.ModRange c) ∧
      (∀ j < 3, rdW s3 (m.work_ptr + 8 * j) = rdW s2 (m.work_ptr + 8 * j)) ∧
      (∀ r, IsFullCalleeSaved r → r ≠ .x1 → s3.getReg r = s2.getReg r) ∧
      (∀ i < c.k, getS s3 (m.z_vec_ptr + 8 * (i * c.L_z)) c.L_z = z_ex i) ∧
      (∀ r < c.t, getS s3 (m.w_out_ptr + 8 * (r * c.L_w)) c.L_w =
        ∑ j ∈ Finset.range c.k, getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) := by
  have hsl : SliceAt image base primalLiftFromVCore := jalrWrap_body hslice.left.left
  have hsl_lv : SliceAt image (base + plOffPrimalLift) primalLiftVecCode := by
    have h := hslice.right; rwa [List.length_append, primalLiftFromVJalrCode_length, triBacksubCode_length] at h
  have hw_lt : 13 ≤ c.workWords := by unfold PrimalLiftVCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hw1, _, hf1, hr1, hm1⟩ := pl_copy_field hsl hm hmem hs0 hs1 (off := 29) (srcIdx := 0) (dstIdx := 3) (fetch_of_slice hsl (k := 29) (by decide) hpc) (fun u hu => fetch_of_slice hsl (k := 30) (by decide) hu) hpc (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hp2, hw2, _, hf2, hr2, hm2⟩ := pl_copy_field hsl hm hm1 ((hr1 .x8 (by decide)).trans hs0) ((hr1 .x9 (by decide)).trans hs1) (off := 31) (srcIdx := 1) (dstIdx := 4) (fetch_of_slice hsl (k := 31) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 32) (by decide) hu) hp1 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hp3, hw3, hx5_3, hf3, hr3, hm3⟩ := pl_copy_field hsl hm hm2 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)) ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)) (off := 33) (srcIdx := 6) (dstIdx := 5) (fetch_of_slice hsl (k := 33) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 34) (by decide) hu) hp2 (by decide) (by decide) (by decide)
  obtain ⟨t4, rt4, hp4, hw4, hx6_4, hf4, hr4, hm4⟩ := pl_copy_field_reg (reg := .x6) hsl hm hm3 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0))) ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))) (by decide) (off := 35) (srcIdx := 4) (dstIdx := 6) (fetch_of_slice hsl (k := 35) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 36) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hm5⟩ := pl_copy_field_reg (reg := .x7) hsl hm hm4 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))) ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))) (by decide) (off := 37) (srcIdx := 7) (dstIdx := 7) (fetch_of_slice hsl (k := 37) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 38) (by decide) hu) hp4 (by decide) (by decide) (by decide)
  have hLB_lt : c.L_B < 2 ^ 64 := by have := hc.hlv.hLv_ge; have := hc.hlv.hLv_bound; dsimp only [PrimalLiftVCfg.lvCfg, LiftVecCfg.L_m] at *; omega
  have hLz_lt : c.L_z < 2 ^ 64 := by have := hc.hlv.hLv_ge; have := hc.hlv.hLv_bound; dsimp only [PrimalLiftVCfg.lvCfg, LiftVecCfg.L_m] at *; omega
  obtain ⟨t6, rt6, hp6, hm6_eq, hx5_6, hr6⟩ := step_max_x5_x6 hsl (idx := 39) (fetch_of_slice hsl (k := 39) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 40) (by decide) hu) hp5 hLB_lt hLz_lt ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans (hx5_3.trans hdesc.hLB))) ((hr5 .x6 (by decide)).trans (hx6_4.trans hdesc.hLz))
  have hs0_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))))
  have hs1_6 : t6.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))
  obtain ⟨t7, rt7, hp7, hw7, hf7, hr7⟩ := step_sd_word (i := 8) (fetch_of_slice hsl (k := 41) (by decide) hp6) hp6 hm.hwork (by omega) (by decide) hs1_6
  have hm7 : MemExcept s0 t7 (m.ModRange c) :=
    (hm5.trans (MemExcept.of_mem_eq hm6_eq _)).trans (fun a ha hnot => hf7 a ha (fun heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hm8⟩ := pl_copy_field hsl hm hm7 ((hr7 .x8).trans hs0_6) ((hr7 .x9).trans hs1_6) (off := 42) (srcIdx := 11) (dstIdx := 9) (fetch_of_slice hsl (k := 42) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 43) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hp9, hw9, _, hf9, hr9, hm9⟩ := pl_copy_field hsl hm hm8 ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hs0_6)) ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6)) (off := 44) (srcIdx := 10) (dstIdx := 10) (fetch_of_slice hsl (k := 44) (by decide) hp8) (fun u hu => fetch_of_slice hsl (k := 45) (by decide) hu) hp8 (by decide) (by decide) (by decide)
  obtain ⟨t10, rt10, hp10, hw10, _, hf10, hr10, hm10⟩ := pl_copy_field hsl hm hm9 ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hs0_6))) ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6))) (off := 46) (srcIdx := 12) (dstIdx := 11) (fetch_of_slice hsl (k := 46) (by decide) hp9) (fun u hu => fetch_of_slice hsl (k := 47) (by decide) hu) hp9 (by decide) (by decide) (by decide)
  have hs1_10 : t10.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6)))
  obtain ⟨t11, rt11, hp11, hm11, hx5_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 48) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hw12, hf12, hr12⟩ := step_sd_word (i := 12) (fetch_of_slice hsl (k := 49) (by decide) hp11) hp11 hm.hwork (by omega) (by decide) ((hr11 .x9 (by decide)).trans hs1_10)
  obtain ⟨t13, rt13, hp13, hm13, hx10_13, hr13⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 50) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, rt14, hp14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 51) (by decide) hp13) hp13 (pl_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm14_s0 : MemExcept s0 t14 (m.ModRange c) :=
    hm10.trans (fun a ha hnot => by
      rw [show rdW t14 a = rdW t12 a by unfold rdW MachineState.getMem; rw [hm14, hm13],
          hf12 a ha (fun heq => hnot (Or.inr (Or.inr ⟨by omega, by omega⟩)))]
      unfold rdW MachineState.getMem; rw [hm11])
  let lvM : LiftVecMem := { desc_ptr := m.subDescPtr, b_ptr := m.b_ptr, z_ptr := m.z_vec_ptr, v_ptr := m.w_out_ptr, scratch_ptr := m.subScrPtr }
  have hscr_le : c.lvCfg.scratchWords ≤ c.subScratchWords := le_max_right _ _
  have hlv_ok : lvM.Ok regions image c.lvCfg := by
    have hscr_le' := hscr_le; dsimp only [PrimalLiftVCfg.lvCfg] at hscr_le'
    have ht_pos : 0 < c.t := lt_of_lt_of_le hc.htb.hk_pos hc.hlv.hk_le_t
    have hpos_b : 0 < c.t * c.t * c.L_B := Nat.mul_pos (Nat.mul_pos ht_pos ht_pos) hc.hlv.hLB_pos
    have hpos_w : 0 < c.t * c.L_w := Nat.mul_pos ht_pos (by have := hc.hlv.hLv_ge; have := hc.hlv.hLB_pos; dsimp only [PrimalLiftVCfg.lvCfg, LiftVecCfg.L_m] at *; omega)
    have hpos_scr : 0 < c.lvCfg.scratchWords := by unfold LiftVecCfg.scratchWords; omega
    dsimp only [PrimalLiftVCfg.lvCfg] at hpos_scr
    refine ⟨hm.hwork.toRead.sub (off := 3) (n := 10) (by unfold PrimalLiftVCfg.workWords; omega),
      hm.hb, hm.hzvec.toRead, hm.hwout,
      hm.hwork.sub (off := 13) (n := c.lvCfg.scratchWords) (by unfold PrimalLiftVCfg.workWords; dsimp only [PrimalLiftVCfg.lvCfg]; omega),
      ?_, hm.hdisj_wz, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [lvM, PrimalLiftVCfg.lvCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h; exact hm.hro_b (max m.w_out_ptr m.b_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · dsimp only [lvM, PrimalLiftVCfg.lvCfg]; rcases hm.hdisj_ww with h | h <;> [left; right] <;> unfold PrimalLiftVMem.subDescPtr at * <;> (try unfold PrimalLiftVCfg.workWords at h) <;> omega
    · dsimp only [lvM, PrimalLiftVCfg.lvCfg]; rcases hm.hdisj_ww with h | h <;> [left; right] <;> unfold PrimalLiftVMem.subScrPtr at * <;> (try unfold PrimalLiftVCfg.workWords at h) <;> omega
    · dsimp only [lvM, PrimalLiftVCfg.lvCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h; exact hm.hro_b (max m.subScrPtr m.b_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold PrimalLiftVMem.subScrPtr at h ⊢; omega, by unfold PrimalLiftVMem.subScrPtr at h; unfold PrimalLiftVMem.subScrPtr PrimalLiftVCfg.workWords; omega⟩))
    · dsimp only [lvM, PrimalLiftVCfg.lvCfg]; rcases hm.hdisj_zw with h | h <;> [right; left] <;> unfold PrimalLiftVMem.subScrPtr at * <;> (try unfold PrimalLiftVCfg.workWords at h) <;> omega
    · right; dsimp only [lvM]; unfold PrimalLiftVMem.subDescPtr PrimalLiftVMem.subScrPtr; omega
  have hlt64 := hm.hwork.lt_pow64
  have hlv_desc : lvM.DescMatches c.lvCfg t14 := by
    have hmeq : ∀ a, rdW t14 a = rdW t12 a := fun a => by unfold rdW MachineState.getMem; rw [hm14, hm13]
    have hmeq11 : ∀ a, rdW t11 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm11]
    have hmeq6 : ∀ a, rdW t6 a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm6_eq]
    unfold LiftVecMem.DescMatches; dsimp only [lvM, PrimalLiftVCfg.lvCfg, PrimalLiftVMem.subDescPtr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 24 + 0 = m.work_ptr + 8 * 3 by omega, hw1]; exact hdesc.ht
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.work_ptr + 24 + 8 = m.work_ptr + 8 * 4 by omega, hw2]; exact hdesc.hk
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 24 + 16 = m.work_ptr + 8 * 5 by omega, hw3]; exact hdesc.hLB
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, hf5 _ (by omega) (by omega), show m.work_ptr + 24 + 24 = m.work_ptr + 8 * 6 by omega, hw4]; exact hdesc.hLz
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hmeq6, show m.work_ptr + 24 + 32 = m.work_ptr + 8 * 7 by omega, hw5]; exact hdesc.hLw
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.work_ptr + 24 + 40 = m.work_ptr + 8 * 8 by omega, hw7, hx5_6]
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show m.work_ptr + 24 + 48 = m.work_ptr + 8 * 9 by omega, hw8]; exact hdesc.hbptr
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, hf10 _ (by omega) (by omega), show m.work_ptr + 24 + 56 = m.work_ptr + 8 * 10 by omega, hw9]; exact hdesc.hzvec
    · rw [hmeq, hf12 _ (by omega) (by omega), hmeq11, show m.work_ptr + 24 + 64 = m.work_ptr + 8 * 11 by omega, hw10]; exact hdesc.hwout
    · rw [hmeq, show m.work_ptr + 24 + 72 = m.work_ptr + 8 * 12 by omega, hw12, hx5_11, hs1_10, pl_sext12_104, bv64_add]
  have hb_t14 : ∀ r < c.t, ∀ j < c.k, getS t14 (lvM.bEntry c.lvCfg r j) c.lvCfg.L_B = getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B := fun r hr j hj =>
    getS_congr_ptr fun w hw => hm14_s0.rdW_eq (by have hlt := (hlv_ok.bEntry_buf hr (lt_of_lt_of_le hj hc.hlv.hk_le_t)).lt_pow64; dsimp only [LiftVecMem.bEntry, lvM, PrimalLiftVCfg.lvCfg] at hw hlt ⊢; omega) (hm.hro_b _ (by
      have h1 : (r + 1) * c.t ≤ c.t * c.t := Nat.mul_le_mul_right c.t hr; rw [Nat.succ_mul] at h1
      have h2 : (r * c.t + j + 1) * c.L_B ≤ c.t * c.t * c.L_B := Nat.mul_le_mul_right c.L_B (by have := hc.hlv.hk_le_t; dsimp only [PrimalLiftVCfg.lvCfg] at this; omega)
      rw [Nat.succ_mul] at h2; dsimp only [LiftVecMem.bEntry, lvM, PrimalLiftVCfg.lvCfg] at hw ⊢; exact ⟨by omega, by omega⟩))
  have hz_t14 : ∀ j < c.k, getS t14 (lvM.zEntry c.lvCfg j) c.lvCfg.L_z = z_ex j := fun j hj => by
    rw [← hz_s2 j hj]
    refine getS_congr_ptr fun w hw => ?_
    dsimp only [LiftVecMem.zEntry, lvM, PrimalLiftVCfg.lvCfg] at hw ⊢
    have hlt_z : m.z_vec_ptr + 8 * (j * c.L_z) + 8 * w < 2 ^ 64 := by have hlt := (hlv_ok.zEntry_buf hj).lt_pow64; dsimp only [LiftVecMem.zEntry, lvM, PrimalLiftVCfg.lvCfg] at hlt; omega
    have hnw : ∀ idx < 13, m.z_vec_ptr + 8 * (j * c.L_z) + 8 * w ≠ m.work_ptr + 8 * idx := fun idx hidx heq => by
      have h1 : (j + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hj; rw [Nat.succ_mul] at h1
      rcases hm.hdisj_zw with hd | hd <;> (try unfold PrimalLiftVCfg.workWords at hd) <;> omega
    rw [show rdW t14 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm14, hm13],
        hf12 _ hlt_z (hnw 12 (by decide)), show rdW t11 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm11],
        hf10 _ hlt_z (hnw 11 (by decide)), hf9 _ hlt_z (hnw 10 (by decide)), hf8 _ hlt_z (hnw 9 (by decide)),
        hf7 _ hlt_z (hnw 8 (by decide)), show rdW t6 _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hm6_eq],
        hf5 _ hlt_z (hnw 7 (by decide)), hf4 _ hlt_z (hnw 6 (by decide)), hf3 _ hlt_z (hnw 5 (by decide)),
        hf2 _ hlt_z (hnw 4 (by decide)), hf1 _ hlt_z (hnw 3 (by decide))]
  obtain ⟨s3, rs3, hps3, hfull3, hmod3, hw_out⟩ :=
    primalLiftFromZJalr_spec (retPC := pcAt (base + 52)) hsl_lv hc.hlv hlv_ok hlv_desc
      (pl_hbase_lv hbase) (pl_ret_ge_663 (by decide) hbase) (pcAt_aligned4 _)
      hp14 (by rw [hx1_14])
      (by rw [hr14 .x10 (by decide), hx10_13, hr12 .x9, hr11 .x9 (by decide), hs1_10, pl_sext12_24, bv64_add])
      (fun r hr m' hm' => by
        dsimp only [PrimalLiftVCfg.lvCfg] at hr hm'
        have hs : (∑ j ∈ Finset.range m', getS t14 (lvM.bEntry c.lvCfg r j) c.lvCfg.L_B * getS t14 (lvM.zEntry c.lvCfg j) c.lvCfg.L_z) =
            ∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j :=
          Finset.sum_congr rfl fun j hj => by
            have hjk : j < c.k := lt_of_lt_of_le (Finset.mem_range.mp hj) hm'
            rw [hb_t14 r hr j hjk, hz_t14 j hjk]
        rw [hs]; exact hfit_w r hr m' hm')
  have r_a := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
  have r_b := (((((rt7.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo (rt13.thenDo rt14)
  have hpre := (((GuardedRunsLe.of_exact r_a).thenDo rt6).thenDo (GuardedRunsLe.of_exact r_b)).thenDo rs3
  refine ⟨s3, hpre.mono (by omega) (by omega), hps3,
    hm14_s0.trans (hmod3.mono fun a ha => by
      unfold LiftVecMem.ModRange at ha; dsimp only [lvM, PrimalLiftVCfg.lvCfg] at ha hscr_le
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨by unfold PrimalLiftVMem.subScrPtr at *; omega, by unfold PrimalLiftVMem.subScrPtr PrimalLiftVCfg.workWords at *; omega⟩)),
    fun j hj => by
      rw [hmod3.rdW_eq (by omega) (by
            unfold LiftVecMem.ModRange; dsimp only [lvM, PrimalLiftVCfg.lvCfg]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rcases hm.hdisj_ww with hd | hd <;> (try unfold PrimalLiftVCfg.workWords at hd) <;> omega
            · unfold PrimalLiftVMem.subScrPtr at h1; omega),
          show rdW t14 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm14, hm13],
          hf12 _ (by omega) (by omega), show rdW t11 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm11],
          hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega),
          hf7 _ (by omega) (by omega), show rdW t6 _ = rdW t5 _ by unfold rdW MachineState.getMem; rw [hm6_eq],
          hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega),
          hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega)],
    fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 := by
        rcases hr with rfl | hcs; · decide
        · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hfull3 r hr).trans ((hr14 r h1).trans ((hr13 r hne.2.2.2).trans ((hr12 r).trans ((hr11 r hne.1).trans
        ((hr10 r hne.1).trans ((hr9 r hne.1).trans ((hr8 r hne.1).trans ((hr7 r).trans ((hr6 r hne.1).trans
          ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))))))))),
    fun i hi => by
      rw [← hz_t14 i hi]
      exact getS_congr_ptr fun w hw => hmod3.rdW_eq (by have hlt := (hlv_ok.zEntry_buf hi).lt_pow64; dsimp only [LiftVecMem.zEntry, lvM, PrimalLiftVCfg.lvCfg] at hlt ⊢; omega) (by
        unfold LiftVecMem.ModRange; dsimp only [LiftVecMem.zEntry, lvM, PrimalLiftVCfg.lvCfg] at hscr_le ⊢
        have h1 : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at h1
        rintro (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩)
        · rcases hm.hdisj_wz with hd | hd <;> omega
        · rcases hm.hdisj_zw with hd | hd <;> unfold PrimalLiftVMem.subScrPtr at * <;> (try unfold PrimalLiftVCfg.workWords at hd) <;> omega),
    fun r hr => by
      have hwo : getS s3 (m.w_out_ptr + 8 * (r * c.L_w)) c.L_w =
          ∑ j ∈ Finset.range c.k, getS t14 (lvM.bEntry c.lvCfg r j) c.lvCfg.L_B * getS t14 (lvM.zEntry c.lvCfg j) c.lvCfg.L_z := hw_out r hr
      rw [hwo]
      exact Finset.sum_congr rfl fun j hj => by rw [hb_t14 r hr j (Finset.mem_range.mp hj), hz_t14 j (Finset.mem_range.mp hj)]⟩

/-- **Master Relocatable Single-Call Spec for `primalLiftFromVJalrCode` (`triBacksub → primalLiftVec`):**
Solves `Z z = v_in` (reading Yukon `output_bytes` zero-copy!) and computes exact `w_out = B_prefix * z`
in ONE `JALR x0, ra, 0` call, preserving `IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`), zero stack! -/
theorem primalLiftFromVJalr_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : PrimalLiftVCfg} {m : PrimalLiftVMem} {s0 : State}
    {retPC : BitVec 64} {z_ex : Nat → Int}
    (hslice : SliceAt image base primalLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + primalLiftBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hZii_pos : ∀ i < c.k, 0 < getS s0 (m.z_mat_ptr + 8 * ((i * c.k + i) * c.L_Z)) c.L_Z)
    (hsol : ∀ i < c.k, getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in =
      ∑ j ∈ Finset.Ico i c.k, getS s0 (m.z_mat_ptr + 8 * ((i * c.k + j) * c.L_Z)) c.L_Z * z_ex j)
    (hfit_rhs : ∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in -
        ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : ∀ i < c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int))
    (hfit_w : ∀ r < c.t, ∀ m' ≤ c.k,
      -(2 ^ (64 * c.L_w - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) ∧
      (∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) < (2 ^ (64 * c.L_w - 1) : Int)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (primalLiftFromVJalrCyc c) (primalLiftFromVJalrCyc c) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getS sf (m.z_vec_ptr + 8 * (i * c.L_z)) c.L_z = z_ex i) ∧
      (∀ r < c.t, getS sf (m.w_out_ptr + 8 * (r * c.L_w)) c.L_w =
        ∑ j ∈ Finset.range c.k, getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) := by
  have hdrv : SliceAt image base primalLiftFromVJalrCode := hslice.left.left
  have hsl : SliceAt image base primalLiftFromVCore := jalrWrap_body hdrv
  have hb663 : 0x1000 + 4 * (base + 663) < 2 ^ 64 := by rwa [primalLiftBundleCode_length] at hbase
  have hw_lt : 3 ≤ c.workWords := by unfold PrimalLiftVCfg.workWords; omega
  have hlt64 := hm.hwork.lt_pow64
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  -- Prologue (0..5 -> 6)
  obtain ⟨p1, rp1, hpp1, hmp1, hx5_1, hrp1⟩ := step_ld_word (i := 13) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hm.hdesc (by decide) (by decide) hx10 (by decide)
  rw [hdesc.hwork] at hx5_1
  obtain ⟨p2, rp2, hpp2, hw0, hf0, hrp2⟩ := step_sd_word (i := 0) (fetch_of_slice hsl (k := 1) (by decide) hpp1) hpp1 hm.hwork (by omega) (by decide) hx5_1
  obtain ⟨p3, rp3, hpp3, hw1, hf1, hrp3⟩ := step_sd_word (i := 1) (fetch_of_slice hsl (k := 2) (by decide) hpp2) hpp2 hm.hwork (by omega) (by decide) ((hrp2 .x5).trans hx5_1)
  obtain ⟨p4, rp4, hpp4, hw2, hf2, hrp4⟩ := step_sd_word (i := 2) (fetch_of_slice hsl (k := 3) (by decide) hpp3) hpp3 hm.hwork (by omega) (by decide) ((hrp3 .x5).trans ((hrp2 .x5).trans hx5_1))
  obtain ⟨p5, rp5, hpp5, hmp5, hx8_5, hrp5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpp4) hpp4 (by decide)
  obtain ⟨s1, rp6, hps1, hmp6, hx9_6, hrp6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpp5) hpp5 (by decide)
  have hmem_s1 : MemExcept s0 s1 (m.ModRange c) := fun a ha hnot => by
    have hnw : ∀ j < 3, a ≠ m.work_ptr + 8 * j := fun j hj heq => hnot (Or.inr (Or.inr ⟨by omega, by unfold PrimalLiftVCfg.workWords; omega⟩))
    rw [show rdW s1 a = rdW p4 a by unfold rdW MachineState.getMem; rw [hmp6, hmp5],
        hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hmp1]
  have hs0_1 : s1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
    (hrp6 .x8 (by decide)).trans (hx8_5.trans ((hrp4 .x10).trans ((hrp3 .x10).trans ((hrp2 .x10).trans ((hrp1 .x10 (by decide)).trans hx10)))))
  have hs1_1 : s1.getReg .x9 = BitVec.ofNat 64 m.work_ptr :=
    hx9_6.trans ((hrp5 .x5 (by decide)).trans ((hrp4 .x5).trans ((hrp3 .x5).trans ((hrp2 .x5).trans hx5_1))))
  have hsv1 : rdW s1 (m.work_ptr + 0) = s0.getReg .x1 ∧ rdW s1 (m.work_ptr + 8) = s0.getReg .x8 ∧ rdW s1 (m.work_ptr + 16) = s0.getReg .x9 := by
    have hmeq : ∀ a, rdW s1 a = rdW p4 a := fun a => by unfold rdW MachineState.getMem; rw [hmp6, hmp5]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmeq, hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.work_ptr + 0 = m.work_ptr + 8 * 0 by omega, hw0, hrp1 .x1 (by decide)]
    · rw [hmeq, hf2 _ (by omega) (by omega), show m.work_ptr + 8 = m.work_ptr + 8 * 1 by omega, hw1, hrp2 .x8, hrp1 .x8 (by decide)]
    · rw [hmeq, show m.work_ptr + 16 = m.work_ptr + 8 * 2 by omega, hw2, hrp3 .x9, hrp2 .x9, hrp1 .x9 (by decide)]
  -- Stage 1 & Stage 2
  obtain ⟨s2, r1, hps2, hmem2, hsv2, hcs2, hz2⟩ :=
    pl_stage1_backsub hslice hc hm hdesc hb663 (by simpa only [Nat.add_assoc] using hps1) hmem_s1 hs0_1 hs1_1 hZii_pos hsol hfit_rhs hz_fit
  obtain ⟨s3, r2, hps3, hmem3, hsv3, hcs3, hz3, hw3⟩ :=
    pl_stage2_lift hslice hc hm hdesc hb663 hps2 hmem2 ((hcs2 .x8 (Or.inr (by decide)) (by decide)).trans hs0_1)
      ((hcs2 .x9 (Or.inr (by decide)) (by decide)).trans hs1_1) hz2 hfit_w
  -- Epilogue (52..54 -> 55)
  have hs1_3 : s3.getReg .x9 = BitVec.ofNat 64 m.work_ptr :=
    (hcs3 .x9 (Or.inr (by decide)) (by decide)).trans ((hcs2 .x9 (Or.inr (by decide)) (by decide)).trans hs1_1)
  obtain ⟨e1, re1, hpe1, hme1, hx1_e1, hre1⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 52) (by decide) hps3) hps3 hm.hwork.toRead (by omega) (by decide) hs1_3 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_e2, hre2⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 53) (by decide) hpe1) hpe1 hm.hwork.toRead (by omega) (by decide) ((hre1 .x9 (by decide)).trans hs1_3) (by decide)
  obtain ⟨s4, re3, hps4, hme3, hx9_s4, hre3⟩ := step_ld_word (i := 2) (fetch_of_slice hsl (k := 54) (by decide) hpe2) hpe2 hm.hwork.toRead (by omega) (by decide) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hs1_3)) (by decide)
  have hm4_3 : s4.mem = s3.mem := hme3.trans (hme2.trans hme1)
  have hfull_s4 : ∀ r, IsFullCalleeSaved r → s4.getReg r = s0.getReg r := fun r hr => by
    have hnot189 : r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → s4.getReg r = s0.getReg r := fun h1 h8 h9 => by
      have hne5 : r ≠ .x5 := (fullCalleeSaved_ne_temp hr).1
      exact (hre3 r h9).trans ((hre2 r h8).trans ((hre1 r h1).trans ((hcs3 r hr h1).trans ((hcs2 r hr h1).trans
        ((hrp6 r h9).trans ((hrp5 r h8).trans ((hrp4 r).trans ((hrp3 r).trans ((hrp2 r).trans (hrp1 r hne5))))))))))
    by_cases h1 : r = .x1
    · subst h1; rw [hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, hsv3 0 (by decide), hsv2 0 (by decide)]; exact hsv1.1
    · by_cases h8 : r = .x8
      · subst h8; rw [hre3 .x8 (by decide), hx8_e2, show rdW e1 _ = rdW s3 _ by unfold rdW MachineState.getMem; rw [hme1], hsv3 1 (by decide), hsv2 1 (by decide)]; exact hsv1.2.1
      · by_cases h9 : r = .x9
        · subst h9; rw [hx9_s4, show rdW e2 _ = rdW s3 _ by unfold rdW MachineState.getMem; rw [hme2, hme1], hsv3 2 (by decide), hsv2 2 (by decide)]; exact hsv1.2.2
        · exact hnot189 h1 h8 h9
  have r_pro := ((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6
  have r_core := (((GuardedRunsLe.of_exact r_pro).thenDo r1).thenDo r2).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  obtain ⟨sf, r_tot, hpf, hmf, _, hfull_f, hmod_f⟩ :=
    jalrWrap_spec hdrv r_core (by rw [primalLiftFromVCore_length]; simpa only [Nat.add_assoc] using hps4)
      ((hfull_s4 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_s4 (hmem3.trans (MemExcept.of_mem_eq hm4_3 _))
  refine ⟨sf, r_tot.mono (by unfold primalLiftFromVJalrCyc; omega) (by unfold primalLiftFromVJalrCyc; omega),
    hpf, hfull_f, hmod_f,
    fun i hi => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm4_3]).trans (hz3 i hi),
    fun r hr => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm4_3]).trans (hw3 r hr)⟩

-- =====================================================================
-- Section 5: End-to-End Yukon `output_bytes` → `primalLiftFromVJalr` → HSVP Transfer
-- =====================================================================

/-- **End-to-End Yukon `output_bytes` → Single-Call `primalLiftFromVJalr` → Primal HSVP Transfer:**
Connects a qualifying short vector in `Challenge.lean`'s `output_bytes` buffer (at
`m.v_in_ptr = HermiteSVP.riscvDimensionOutputBase p c.k`, `c.L_v_in = HermiteSVP.outputLimbs p a b`,
ZERO copy!) directly through `primalLiftFromVJalr_spec` into `primal_hsvp_transfer_approx_prefix_upperTriangular_of_qr`! -/
theorem primalLiftFromVJalr_yukon_hsvp_transfer {regions : MemoryRegions} {image : Image}
    {base p a b : Nat} {c : PrimalLiftVCfg} {m : PrimalLiftVMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base primalLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + primalLiftBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hv_ptr : m.v_in_ptr = HermiteSVP.riscvDimensionOutputBase p c.k)
    (hLv : c.L_v_in = HermiteSVP.outputLimbs p a b)
    (Z_basis : IntMatrix c.k) (hZ_tri : Z_basis.IsUpperTriangular)
    (hZ_mem : ∀ i j : Fin c.k, i.val ≤ j.val →
      getS s0 (m.z_mat_ptr + 8 * ((i.val * c.k + j.val) * c.L_Z)) c.L_Z = Z_basis i j)
    (hZii_pos : ∀ i : Fin c.k, 0 < Z_basis i i)
    (hshort_yukon : HermiteSVP.HermiteShortVector a b Z_basis
      (HermiteSVP.riscvDimensionOutput p c.k a b s0))
    (hfit_tb : ∀ z_ex : Nat → Int,
      (∀ i < c.k, getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in =
        ∑ j ∈ Finset.Ico i c.k, getS s0 (m.z_mat_ptr + 8 * ((i * c.k + j) * c.L_Z)) c.L_Z * z_ex j) →
      (∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
        let rem := getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in -
          ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t);
        -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int)) ∧
      (∀ i < c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) ∧
      (∀ r < c.t, ∀ m' ≤ c.k,
        -(2 ^ (64 * c.L_w - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) ∧
        (∑ j ∈ Finset.range m', getS s0 (m.b_ptr + 8 * ((r * c.t + j) * c.L_B)) c.L_B * z_ex j) < (2 ^ (64 * c.L_w - 1) : Int)))
    -- Algebraic Primal HSVP transfer hypotheses
    (B Q A_orig : Square c.t) (U : IntMatrix c.t)
    (hQ : Qᵀ * Q = 1) (hU : |(U.det : ℝ)| = 1) (hfac : B * castIntMatrix U = Q * A_orig)
    (hB_red : ∀ r j : Fin c.t, (getS s0 (m.b_ptr + 8 * ((r.val * c.t + j.val) * c.L_B)) c.L_B : ℝ) = (B * castIntMatrix U) r j)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin c.t, 0 < A_orig i i)
    {α_sel : ℝ} (hg : prefixGeoMean (fun i => A_orig i i) c.k ≤ α_sel * prefixGeoMean (fun i => A_orig i i) c.t)
    (d : Fin c.k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (F_tot : Square c.k) {s γ η δ_det : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ_fact : castIntMatrix Z_basis = (1 + F_tot) * (s • diagonalScale d (leading A_orig hc.hlv.hk_le_t)))
    (hFtri : F_tot.IsUpperTriangular) (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin c.k, |F_tot i i|) / (c.k : ℝ) ≤ δ_det)
    (hshort_l2 : ∀ z : Fin c.k → ℤ,
      (∀ i : Fin c.k, ∑ j : Fin c.k, Z_basis i j * z j = HermiteSVP.riscvDimensionOutput p c.k a b s0 i) →
      l2Norm (castIntMatrix Z_basis *ᵥ realVec z) ≤ γ * rootDet |(castIntMatrix Z_basis).det| c.k) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (primalLiftFromVJalrCyc c) (primalLiftFromVJalrCyc c) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      let w_out : Fin c.t → ℤ := fun r => getS sf (m.w_out_ptr + 8 * (r.val * c.L_w)) c.L_w
      Z_basis.det ≠ 0 ∧
      realVec w_out ≠ 0 ∧
      l2Norm (realVec w_out) ≤
        ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin c.k, d i) c.k * α_sel * γ *
          rootDet |B.det| c.t := by
  let tbM : TriBacksubMem := { desc_ptr := m.subDescPtr, z_mat_ptr := m.z_mat_ptr, v_ptr := m.v_in_ptr, z_vec_ptr := m.z_vec_ptr, scratch_ptr := m.subScrPtr }
  obtain ⟨hread, hbr⟩ := yukonOutputRead_bridge (c := c.tbCfg) (m := tbM) (sZ := s0) (state := s0)
    hv_ptr hLv Z_basis hZ_tri hZ_mem
  obtain ⟨z_ex, ⟨i_nz, hi_nz, hz_nz⟩, hsol⟩ := hbr hshort_yukon
  dsimp only [TriBacksubMem.vEntry, TriBacksubMem.zMatEntry, tbM, PrimalLiftVCfg.tbCfg] at hread hsol
  obtain ⟨hfit_rhs, hz_fit, hfit_w⟩ := hfit_tb z_ex hsol
  obtain ⟨sf, r_tot, hpf, hfull, hmod, hz_sf, hw_sf⟩ :=
    primalLiftFromVJalr_spec hslice hc hm hdesc hbase hpc hra halign hx10
      (fun i hi => by rw [hZ_mem ⟨i, hi⟩ ⟨i, hi⟩ le_rfl]; exact hZii_pos ⟨i, hi⟩)
      hsol hfit_rhs hz_fit hfit_w
  let z_fin : Fin c.k → ℤ := fun j => z_ex j.val
  have hz_fin_ne : z_fin ≠ 0 := fun h0 => hz_nz (congrFun h0 ⟨i_nz, hi_nz⟩)
  have hlin_z : ∀ i : Fin c.k, ∑ j : Fin c.k, Z_basis i j * z_fin j = HermiteSVP.riscvDimensionOutput p c.k a b s0 i := by
    intro i
    rw [← hread i, hsol i.val i.isLt]
    have hfin : (∑ j : Fin c.k, Z_basis i j * z_fin j) =
        ∑ j ∈ Finset.range c.k, if hj : j < c.k then Z_basis i ⟨j, hj⟩ * z_ex j else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceDIte, z_fin]
    rw [hfin]
    have hsub : Finset.Ico i.val c.k ⊆ Finset.range c.k := fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j hj => by
        have ⟨hij, hjk⟩ := Finset.mem_Ico.mp hj
        simp only [hjk, ↓reduceDIte]; rw [hZ_mem i ⟨j, hjk⟩ hij]
    · intro j hj hnot
      have hjk : j < c.k := Finset.mem_range.mp hj
      have hlt : j < i.val := by simp only [Finset.mem_Ico, not_and_or, not_le] at hnot; omega
      simp only [hjk, ↓reduceDIte]
      rw [hZ_tri (show (⟨j, hjk⟩ : Fin c.k) < i from hlt), zero_mul]
  have hkt : c.k ≤ c.t := hc.hlv.hk_le_t
  obtain ⟨hZdet, hBu_ne, hBu_le⟩ :=
    primal_hsvp_transfer_approx_prefix_upperTriangular_of_qr hc.htb.hk_pos hkt
      B Q A_orig U hQ hU hfac htri hpos hg d hd Z_basis F_tot hs hγ hZ_fact hFtri hF hη havg
      hz_fin_ne (hshort_l2 z_fin hlin_z)
  let B_red_int : IntMatrix c.t := Matrix.of fun r j => getS s0 (m.b_ptr + 8 * ((r.val * c.t + j.val) * c.L_B)) c.L_B
  have hBred_cast : castIntMatrix B_red_int = B * castIntMatrix U := by
    ext r j; exact hB_red r j
  have hw_eq_Bu : realVec (fun r : Fin c.t => getS sf (m.w_out_ptr + 8 * (r.val * c.L_w)) c.L_w) =
      B *ᵥ realVec (U *ᵥ padVec hkt z_fin) := by
    have h1 := primalLiftVec_eq_mulVec_pad hkt B_red_int z_fin
      (fun r : Fin c.t => getS sf (m.w_out_ptr + 8 * (r.val * c.L_w)) c.L_w) (fun r => by
        rw [hw_sf r.val r.isLt]
        exact Finset.sum_congr rfl fun j hj => by
          have hjk : j < c.k := Finset.mem_range.mp hj
          rw [dite_eq_left hjk]; rfl)
    exact h1.trans (by rw [hBred_cast, ← Matrix.mulVec_mulVec, castIntMatrix_mulVec])
  refine ⟨sf, r_tot, hpf, hfull, hmod, hZdet, ?_, ?_⟩
  · rw [hw_eq_Bu]; exact hBu_ne
  · rw [hw_eq_Bu]; exact hBu_le

end Compressor.Adapters
