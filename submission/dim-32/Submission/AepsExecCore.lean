import Submission.CommonDefs
import Submission.BlockLLLDefs
import Submission.EnumBase
import Submission.Fetch0
import Submission.Dim33Schedules
import Submission.Data
import Submission.AepsBounds
import Submission.AepsScheduleBounds
import Submission.EuclidBridge

/-!
# Core `aeps_exec` Definitions, Standalone Routines & Pure-Math Bridges (`AepsExecCore`)

Extracted from `AepsExec.lean` so all definitions (`AepsExecCtx`, `AepsInv`, `AepsMod`,
`AepsBasisInv`), schedule decoding (`decodeOp`, `schedHdr`, `schedOps`, `data_ops_eq_sched`),
standalone RV64IM routines (`aeps_prologue`, `aeps_ret`, `aeps_sched_init`, `aeps_copy_out`,
`aeps_exit_ecall`, `aeps_entry_init`, `aeps_transpose`, `aeps_dispatch_op`), and pure-math
`OpSpec` bridge lemmas compile in parallel with `BigInt*`, `GenBareiss`, `BlockLLL`,
`PrimalBlockEnum`, and `EuclidAsm`.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds
open HermiteSVP.ScheduleSoundness HermiteSVP.Dim33Schedules
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.Compose
open HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm

theorem aeps_tb_slot {regions : MemoryRegions} {tb L : Nat}
    (htb : BufOk regions tb (48 * L) true) (slot w : Nat) (hw : slot + w ≤ 48) :
    BufOk regions (tb + slot * (8 * L)) (w * L) true := by
  have h := htb.sub (off := slot * L) (n := w * L) (by nlinarith)
  rwa [show tb + 8 * (slot * L) = tb + slot * (8 * L) by ring] at h

/-! ## 1. Schedule Word Decoding (`Data.lean` ↔ `Dim33Schedules.lean`) -/

/-- Decode a 64-bit packed schedule word `(type << 16) | (a << 8) | c` into an `AepsOp`. -/
def decodeOp (w : Nat) : AepsOp :=
  match w >>> 16 with
  | 0 => .lll ((w >>> 8) &&& 0xff) (w &&& 0xff)
  | 1 => .primalSvp ((w >>> 8) &&& 0xff) (w &&& 0xff)
  | _ => .dualSvp ((w >>> 8) &&& 0xff) (w &&& 0xff)

/-- Schedule table header `(start, count)` for `29 ≤ k ≤ 33`. -/
def schedHdr (k : Nat) : Nat × Nat :=
  match k with
  | 29 => (5, 6)
  | 30 => (11, 10)
  | 31 => (21, 17)
  | 32 => (38, 28)
  | 33 => (66, 56)
  | _ => (0, 0)

/-- Flat schedule opcode list for `29 ≤ k ≤ 33`. -/
def schedOps (k : Nat) : List AepsOp :=
  match k with
  | 29 => ops29
  | 30 => ops30
  | 31 => ops31
  | 32 => ops32
  | 33 => ops33
  | _ => []

/-- Exact match between `image.dataWord (8 * (k - 29))` and `schedHdr k`. -/
theorem data_hdr_eq (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    image.dataWord (8 * (k - 29)) =
      BitVec.ofNat 64 ((schedHdr k).1 * 2 ^ 16 + (schedHdr k).2) := by
  interval_cases k
  · simpa [schedHdr] using dataWord_0
  · simpa [schedHdr] using dataWord_1
  · simpa [schedHdr] using dataWord_2
  · simpa [schedHdr] using dataWord_3
  · simpa [schedHdr] using dataWord_4

/-- `decodeOp` of a `dataWord` matches `schedOps k` elementwise for `29 ≤ k ≤ 33`. -/
theorem data_ops_eq_sched (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    (List.range (schedHdr k).2).map
      (fun i => decodeOp (image.dataWord (8 * ((schedHdr k).1 + i))).toNat) =
    schedOps k := by
  interval_cases k
  · -- k = 29: start = 5, count = 6
    simp [schedHdr, schedOps, ops29, List.range_succ,
      dataWord_5, dataWord_6, dataWord_7, dataWord_8, dataWord_9, dataWord_10, decodeOp]
  · -- k = 30: start = 11, count = 10
    simp [schedHdr, schedOps, ops30, List.range_succ,
      dataWord_11, dataWord_12, dataWord_13, dataWord_14, dataWord_15, dataWord_16,
      dataWord_17, dataWord_18, dataWord_19, dataWord_20, decodeOp]
  · -- k = 31: start = 21, count = 17
    simp [schedHdr, schedOps, ops31, List.range_succ,
      dataWord_21, dataWord_22, dataWord_23, dataWord_24, dataWord_25, dataWord_26,
      dataWord_27, dataWord_28, dataWord_29, dataWord_30, dataWord_31, dataWord_32,
      dataWord_33, dataWord_34, dataWord_35, dataWord_36, dataWord_37, decodeOp]
  · -- k = 32: start = 38, count = 28
    simp [schedHdr, schedOps, ops32, List.range_succ,
      dataWord_38, dataWord_39, dataWord_40, dataWord_41, dataWord_42, dataWord_43,
      dataWord_44, dataWord_45, dataWord_46, dataWord_47, dataWord_48, dataWord_49,
      dataWord_50, dataWord_51, dataWord_52, dataWord_53, dataWord_54, dataWord_55,
      dataWord_56, dataWord_57, dataWord_58, dataWord_59, dataWord_60, dataWord_61,
      dataWord_62, dataWord_63, dataWord_64, dataWord_65, decodeOp]
  · -- k = 33: start = 66, count = 56
    simp [schedHdr, schedOps, ops33, List.range_succ,
      dataWord_66, dataWord_67, dataWord_68, dataWord_69, dataWord_70, dataWord_71,
      dataWord_72, dataWord_73, dataWord_74, dataWord_75, dataWord_76, dataWord_77,
      dataWord_78, dataWord_79, dataWord_80, dataWord_81, dataWord_82, dataWord_83,
      dataWord_84, dataWord_85, dataWord_86, dataWord_87, dataWord_88, dataWord_89,
      dataWord_90, dataWord_91, dataWord_92, dataWord_93, dataWord_94, dataWord_95,
      dataWord_96, dataWord_97, dataWord_98, dataWord_99, dataWord_100, dataWord_101,
      dataWord_102, dataWord_103, dataWord_104, dataWord_105, dataWord_106, dataWord_107,
      dataWord_108, dataWord_109, dataWord_110, dataWord_111, dataWord_112, dataWord_113,
      dataWord_114, dataWord_115, dataWord_116, dataWord_117, dataWord_118, dataWord_119,
      dataWord_120, dataWord_121, decodeOp]

/-- Every packed schedule opcode word for `29 ≤ k ≤ 33` fits in 24 bits. -/
theorem data_ops_lt_pow24 (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    ∀ i ∈ List.range (schedHdr k).2,
      (image.dataWord (8 * ((schedHdr k).1 + i))).toNat < 2 ^ 24 := by
  interval_cases k
  · simp [schedHdr, List.range_succ,
      dataWord_5, dataWord_6, dataWord_7, dataWord_8, dataWord_9, dataWord_10]
  · simp [schedHdr, List.range_succ,
      dataWord_11, dataWord_12, dataWord_13, dataWord_14, dataWord_15, dataWord_16,
      dataWord_17, dataWord_18, dataWord_19, dataWord_20]
  · simp [schedHdr, List.range_succ,
      dataWord_21, dataWord_22, dataWord_23, dataWord_24, dataWord_25, dataWord_26,
      dataWord_27, dataWord_28, dataWord_29, dataWord_30, dataWord_31, dataWord_32,
      dataWord_33, dataWord_34, dataWord_35, dataWord_36, dataWord_37]
  · simp [schedHdr, List.range_succ,
      dataWord_38, dataWord_39, dataWord_40, dataWord_41, dataWord_42, dataWord_43,
      dataWord_44, dataWord_45, dataWord_46, dataWord_47, dataWord_48, dataWord_49,
      dataWord_50, dataWord_51, dataWord_52, dataWord_53, dataWord_54, dataWord_55,
      dataWord_56, dataWord_57, dataWord_58, dataWord_59, dataWord_60, dataWord_61,
      dataWord_62, dataWord_63, dataWord_64, dataWord_65]
  · simp [schedHdr, List.range_succ,
      dataWord_66, dataWord_67, dataWord_68, dataWord_69, dataWord_70, dataWord_71,
      dataWord_72, dataWord_73, dataWord_74, dataWord_75, dataWord_76, dataWord_77,
      dataWord_78, dataWord_79, dataWord_80, dataWord_81, dataWord_82, dataWord_83,
      dataWord_84, dataWord_85, dataWord_86, dataWord_87, dataWord_88, dataWord_89,
      dataWord_90, dataWord_91, dataWord_92, dataWord_93, dataWord_94, dataWord_95,
      dataWord_96, dataWord_97, dataWord_98, dataWord_99, dataWord_100, dataWord_101,
      dataWord_102, dataWord_103, dataWord_104, dataWord_105, dataWord_106, dataWord_107,
      dataWord_108, dataWord_109, dataWord_110, dataWord_111, dataWord_112, dataWord_113,
      dataWord_114, dataWord_115, dataWord_116, dataWord_117, dataWord_118, dataWord_119,
      dataWord_120, dataWord_121]

/-- Extract field `a` from `decodeOp`. -/
theorem decodeOp_a (w : Nat) :
    (w / 256) % 256 = (match decodeOp w with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) := by
  unfold decodeOp
  have h : (w >>> 8) &&& 0xff = (w / 256) % 256 := by
    rw [Nat.shiftRight_eq_div_pow, show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  match w >>> 16 with
  | 0 | 1 | _ + 2 => exact h.symm

/-- Extract field `c` from `decodeOp`. -/
theorem decodeOp_c (w : Nat) :
    w % 256 = (match decodeOp w with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c) := by
  unfold decodeOp
  have h : w &&& 0xff = w % 256 := by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  match w >>> 16 with
  | 0 | 1 | _ + 2 => exact h.symm

/-! ## 2. Context, Memory Footprint, and Symbolic Cycle Costs -/

theorem readB_of_mem_eq {s1 s2 : State} {bBase k : Nat} (h : s1.mem = s2.mem) :
    readB s1 bBase k = readB s2 bBase k := by
  funext r c; simp only [readB, rdW, MachineState.getMem, h]

theorem getS_of_mem_eq {s1 s2 : State} {addr n : Nat} (h : s1.mem = s2.mem) :
    getS s1 addr n = getS s2 addr n :=
  getS_congr (s := s2) (s' := s1) fun _ _ => by simp only [rdW, MachineState.getMem, h]

theorem bAddr_le_end_en {bBase k r c : Nat} (hr : r < k) (hc : c < k) :
    bBase ≤ bAddr bBase k r c ∧ bAddr bBase k r c + 8 ≤ bBase + 8 * (k * k) := by
  unfold bAddr
  have h1 : r * k + c + 1 ≤ k * k := by
    calc r * k + c + 1 ≤ r * k + k := by omega
      _ = (r + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k hr
  have h2 : r * (8 * k) = 8 * (r * k) := by ring
  omega

/-- Complete memory footprint modified by `aeps_exec` (never touches `dataBase`,
`T_ZERO`, `T_ONE`, or saved `ra` at `sb + 256`). -/
def AepsMod (bBase mBase nBase eBase euBuf k L sb tb addr : Nat) : Prop :=
  InRange addr bBase (bBase + 8 * (k * k)) ∨
  InRange addr mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
  InRange addr nBase (nBase + 136 * (8 * L)) ∨
  InRange addr eBase (eBase + (5 * k + 1) * (8 * L)) ∨
  InRange addr euBuf (euBuf + 8 * k) ∨
  (InRange addr tb (tb + 48 * (8 * L)) ∧
    ¬InRange addr (tb + 28 * (8 * L)) (tb + 31 * (8 * L))) ∨
  (InRange addr sb (sb + 512) ∧ addr ≠ sb + 256)

theorem bareissHdr_in_sb {sb a : Nat} (h : BareissHdr sb a) :
    InRange a sb (sb + 256) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> simp only [InRange] at * <;> omega

theorem bareissMod_to_aepsMod {bBase mBase nBase eBase euBuf k L sb tb a : Nat}
    (hL30 : L = 30) (h : BareissMod mBase k L sb tb a) :
    AepsMod bBase mBase nBase eBase euBuf k L sb tb a := by
  rcases h with h|h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · have hsb := bareissHdr_in_sb h; simp only [InRange] at hsb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))

theorem blockLLLMod_to_aepsMod {bBase mBase nBase eBase euBuf k L sb tb a : Nat}
    (hL30 : L = 30) (h : BlockLLLMod bBase mBase k L sb tb a) :
    AepsMod bBase mBase nBase eBase euBuf k L sb tb a := by
  rcases h with h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · have hsb := bareissHdr_in_sb h; simp only [InRange] at hsb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))

theorem enumMod_to_aepsMod {bBase mBase nBase eBase euBuf k L sb tb a : Nat}
    (hL30 : L = 30) (h : EnumMod eBase k L sb tb a) :
    AepsMod bBase mBase nBase eBase euBuf k L sb tb a := by
  rcases h with h|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rcases h with h|h|h <;> simp only [InRange] at h ⊢ <;> omega, by rcases h with h|h|h <;> simp only [InRange] at h ⊢ <;> omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases h with rfl|rfl|rfl|rfl|rfl|h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact ⟨⟨by omega, by omega⟩, by omega⟩ | (simp only [InRange] at h; exact ⟨⟨by omega, by omega⟩, by omega⟩)))))))

theorem getS_eq_rdW_toInt_of_abs_lt {s : State} {ptr L : Nat} (hL : 1 ≤ L)
    (habs : |getS s ptr L| < (2 : Int) ^ 63) :
    getS s ptr L = (rdW s ptr).toInt := by
  have hmodU : getU s ptr L % 2 ^ 64 = (rdW s ptr).toNat := by
    have hL' : L = (L - 1) + 1 := by omega
    rw [hL']
    unfold getU
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one]
    have hdvd : 2 ^ 64 ∣ ∑ k ∈ Finset.range (L - 1), (rdW s (ptr + 8 * (k + 1))).toNat * 2 ^ (64 * (k + 1)) :=
      Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (rdW s ptr).isLt]
  have hmodS : getS s ptr L % (2 ^ 64 : Int) = ((rdW s ptr).toNat : Int) := by
    unfold getS; dsimp only
    split_ifs
    · exact_mod_cast hmodU
    · have hsub : ((getU s ptr L : Int) - (2 ^ (64 * L) : Nat)) % (2 ^ 64 : Int) =
          (getU s ptr L : Int) % (2 ^ 64 : Int) := by
        have hd : (2 ^ 64 : Int) ∣ ((2 ^ (64 * L) : Nat) : Int) := by
          exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 64 ≤ 64 * L)
        rcases hd with ⟨q, hq⟩
        rw [hq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
      rw [hsub]; exact_mod_cast hmodU
  have htoInt : (rdW s ptr).toInt =
      if (rdW s ptr).toNat < 2 ^ 63 then ((rdW s ptr).toNat : Int) else ((rdW s ptr).toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  rw [htoInt]
  have ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hlt64 : ((rdW s ptr).toNat : Int) < 2 ^ 64 := by exact_mod_cast (rdW s ptr).isLt
  have hge0 : (0 : Int) ≤ ((rdW s ptr).toNat : Int) := Nat.cast_nonneg _
  split_ifs with hlt <;> omega

theorem bv64_slt_of_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    split_ifs <;> omega
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    split_ifs <;> omega
  rw [ha', hb']; simp

def lbl_aeps_do_dual : Nat := 2773

theorem fetch_of_pc {s : State} {idx : Nat} {instr : Instruction}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hidx : idx < 2 ^ 40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some instr) :
    fetch image s = some instr :=
  fetch_of_code image s idx instr hidx hpc hdec

theorem schedHdr_bounds (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    (schedHdr k).1 < 2 ^ 16 ∧ (schedHdr k).2 < 256 := by
  interval_cases k <;> decide

theorem schedOps_len_eq (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    (schedOps k).length = (schedHdr k).2 := by
  interval_cases k <;> decide

theorem schedOps_wf (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    ∀ op ∈ schedOps k, match op with
      | .lll a c => a < c ∧ c ≤ k
      | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16
      | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16 := by
  have hall : (schedOps k).all (fun op => match op with
      | .lll a c => decide (a < c ∧ c ≤ k)
      | .primalSvp a c => decide (a < c ∧ c ≤ k ∧ c - a ≤ 16)
      | .dualSvp a c => decide (a < c ∧ c ≤ k ∧ c - a ≤ 16)) = true := by
    interval_cases k <;> decide
  intro op hop
  have h := List.all_eq_true.mp hall op hop
  cases op <;> simpa using h

theorem schedHdr_off_lt (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) (i : Nat)
    (hi : i < (schedHdr k).2) : 8 * ((schedHdr k).1 + i) + 7 < dataLen := by
  interval_cases k <;> (simp [schedHdr] at hi ⊢; unfold dataLen; omega)

theorem schedOps_counts_le (k : Nat) (h1 : 29 ≤ k) (h2 : k ≤ 33) :
    ((schedOps k).countP fun | .lll _ _ => true | _ => false) * (46 * 10 ^ 17) +
    ((schedOps k).countP fun | .primalSvp _ _ => true | _ => false) * (23 * 10 ^ 17) +
    ((schedOps k).countP fun | .dualSvp _ _ => true | _ => false) * 0 ≤
    198 * 10 ^ 18 := by
  interval_cases k <;> decide

theorem not_enumHdr_of_off {sb off : Nat}
    (h : off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) :
    ¬EnumHdr sb (sb + off) := by
  unfold EnumHdr InRange
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem not_enumMod_of_hdr_off {eBase k L sb tb off : Nat}
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 512 ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hoff : off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) :
    ¬EnumMod eBase k L sb tb (sb + off) := by
  simp only [EnumMod, EnumTmp, EnumHdr, InRange]
  rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases he_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega

theorem sext12_neg29_toNat : (signExtend12 (4067 : BitVec 12)).toNat = 2 ^ 64 - 29 := by
  have hmsb : (4067 : BitVec 12).msb = true := by
    rw [BitVec.msb_eq_toNat]; norm_num
  simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte, BitVec.toNat_setWidth]
  norm_num

theorem sext12_neg1_toNat : (signExtend12 (4095 : BitVec 12)).toNat = 2 ^ 64 - 1 := by
  have hmsb : (4095 : BitVec 12).msb = true := by
    rw [BitVec.msb_eq_toNat]; norm_num
  simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte, BitVec.toNat_setWidth]
  norm_num

theorem sext12_neg1024 : 0#64 + signExtend12 (3072 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1024) := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (3072 : BitVec 12).msb = true := by
    rw [BitVec.msb_eq_toNat]; norm_num
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, signExtend12, BitVec.toNat_signExtend,
    hmsb, ↓reduceIte, BitVec.toNat_setWidth]
  norm_num

theorem sext12_255_toNat : (signExtend12 (255 : BitVec 12)).toNat = 2 ^ 8 - 1 := by
  have hmsb : (255 : BitVec 12).msb = false := by
    rw [BitVec.msb_eq_toNat]; norm_num
  simp only [signExtend12, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_setWidth]
  norm_num

theorem bv64_add_neg29 {k : Nat} (hk29 : 29 ≤ k) (hk33 : k ≤ 33) :
    BitVec.ofNat 64 k + signExtend12 (4067 : BitVec 12) = BitVec.ofNat 64 (k - 29) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq (by omega), sext12_neg29_toNat, bv64_toNat_eq (by omega)]
  rw [show k + (2 ^ 64 - 29) = (k - 29) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv64_shl3 {x : Nat} (hx : 8 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< BitVec.toNat (3 : BitVec 6) = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq hx,
      show BitVec.toNat (3 : BitVec 6) = 3 by norm_num, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

theorem bv64_shr16 {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> BitVec.toNat (16 : BitVec 6) = BitVec.ofNat 64 (x / 65536) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hx, bv64_toNat_eq (by omega),
      show BitVec.toNat (16 : BitVec 6) = 16 by norm_num, Nat.shiftRight_eq_div_pow]

theorem bv64_shr8 {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> BitVec.toNat (8 : BitVec 6) = BitVec.ofNat 64 (x / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hx, bv64_toNat_eq (by omega),
      show BitVec.toNat (8 : BitVec 6) = 8 by norm_num, Nat.shiftRight_eq_div_pow]

theorem bv64_and255 {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& signExtend12 (255 : BitVec 12) = BitVec.ofNat 64 (x % 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_toNat_eq hx, bv64_toNat_eq (by omega), sext12_255_toNat,
      Nat.and_two_pow_sub_one_eq_mod]

theorem bv64_add_neg1 {rem : Nat} (hrem : rem + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (rem + 1) + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 rem := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hrem, sext12_neg1_toNat, bv64_toNat_eq (by omega)]
  rw [show rem + 1 + (2 ^ 64 - 1) = rem + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Static memory layout and disjointness context for `aeps_exec` (`2719..2789`). -/
structure AepsExecCtx (regions : MemoryRegions)
    (bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat) : Prop where
  hb : BufOk regions bBase (k * k) true
  hm : BufOk regions mBase (k * (k + 1) / 2 * L) true
  hn : BufOk regions nBase (136 * L) true
  he : BufOk regions eBase ((5 * k + 1) * L) true
  heu : BufOk regions euBuf k true
  htb : BufOk regions tb (48 * L) true
  h_tone : BufOk regions (tb + 30 * (8 * L)) L false
  hhdr : AepsHdrOk regions sb
  hdata_ok : BufOk regions dataBase (dataLen / 8) false
  hdataBase_eq : dataBase = 2 ^ 64 - 1024
  hnBase_eq : nBase = mBase + k * (k + 1) / 2 * (8 * L)
  heuBuf_eq : euBuf = nBase + 136 * (8 * L)
  hL30 : L = 30
  hk2 : 2 ≤ k
  hk33 : k ≤ 33
  -- Pairwise region disjointness
  hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 48 * (8 * L) ≤ bBase
  hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase
  hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase
  hb_n : bBase + 8 * (k * k) ≤ nBase ∨ nBase + 136 * (8 * L) ≤ bBase
  hb_e : bBase + 8 * (k * k) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ bBase
  hb_eu : bBase + 8 * (k * k) ≤ euBuf ∨ euBuf + 8 * k ≤ bBase
  hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ mBase
  hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase
  hm_e : mBase + k * (k + 1) / 2 * (8 * L) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ mBase
  hn_tb : nBase + 136 * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ nBase
  hn_hdr : nBase + 136 * (8 * L) ≤ sb ∨ sb + 512 ≤ nBase
  hn_e : nBase + 136 * (8 * L) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ nBase
  he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase
  he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 512 ≤ eBase
  htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb
  heu_hdr : euBuf + 8 * k ≤ sb ∨ sb + 512 ≤ euBuf
  heu_tb : euBuf + 8 * k ≤ tb ∨ tb + 48 * (8 * L) ≤ euBuf
  heu_e : euBuf + 8 * k ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ euBuf
  hdata_disj : ∀ a, AepsMod bBase mBase nBase eBase euBuf k L sb tb a → a < dataBase

/-- Register + header + basis invariant maintained across the `aeps_exec` loop. -/
def AepsInv {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (s : State) : Prop :=
  s.getReg .x8 = BitVec.ofNat 64 k ∧
  s.getReg .x9 = BitVec.ofNat 64 L ∧
  s.getReg .x18 = BitVec.ofNat 64 (8 * L) ∧
  s.getReg .x19 = BitVec.ofNat 64 bBase ∧
  s.getReg .x21 = BitVec.ofNat 64 sb ∧
  s.getReg .x22 = BitVec.ofNat 64 tb ∧
  s.getReg .x23 = BitVec.ofNat 64 eBase ∧
  s.getReg .x24 = BitVec.ofNat 64 mBase ∧
  s.getReg .x25 = 99#64 ∧
  s.getReg .x26 = 100#64 ∧
  s.getReg .x27 = BitVec.ofNat 64 (8 * k) ∧
  rdW s (sb + 280) = BitVec.ofNat 64 nBase ∧
  rdW s (sb + 368) = BitVec.ofNat 64 euBuf ∧
  getS s (tb + 28 * (8 * L)) L = 0 ∧
  getS s (tb + 28 * (8 * L)) (2 * L) = 0 ∧
  getS s (tb + 30 * (8 * L)) L = 1 ∧
  (∀ off, off + 7 < dataLen → rdW s (dataBase + off) = image.dataWord off) ∧
  (Matrix.of (readB s bBase k)).det ≠ 0 ∧
  (∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
  (BlllBdBounds (readB s bBase k) ∧
    ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108)

/-! ## 3. Prologue (`2719..2729`), Epilogue (`2788..2789`), and Schedule Header (`2745..2755`) -/

/-- `aeps_exec` prologue (`2719..2729`): saves `ra` at `sb+256`, computes and stores
`nBase = mBase + (k*(k+1)/2)*(8*L)` at `sb+280`, and `euBuf = nBase + 136*(8*L)` at `sb+368`. -/
theorem aeps_prologue {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase ret : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_exec))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 17 17 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2730) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => a = sb + 256 ∨ a = sb + 280 ∨ a = sb + 368) ∧
      rdW sf (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (sb + 280) = BitVec.ofNat 64 nBase ∧
      rdW sf (sb + 368) = BitVec.ofNat 64 euBuf := by
  have hL30 := ctx.hL30; have hk2 := ctx.hk2; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have h256w := ctx.hhdr.slot (off := 32) (by decide)
  have h280w := ctx.hhdr.slot (off := 35) (by decide)
  have h368w := ctx.hhdr.slot (off := 46) (by decide)
  have htri_lt : k * (k + 1) < 2 ^ 64 := by nlinarith
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
  have hn_lt : nBase + 136 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hn.lt_pow64; nlinarith
  -- 2719: SD x21 x1 256
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 2719) (addr := sb + 256) (by omega) hpc dec_2719
    (by rw [hx21, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (off := 256) (by decide)]) h256w.1 h256w.2.1 h256w.2.2.1
  -- 2720..2724: x5 := mBase + (k*(k+1)/2)*(8*L) = nBase
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 2720) (rd := .x5) (val := BitVec.ofNat 64 (k + 1)) (by omega) hpc1 dec_2720 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 .x8).trans hx8, sext12_one, bv64_add]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 2721) (rd := .x5) (val := BitVec.ofNat 64 (k * (k + 1))) (by omega) hpc2 dec_2721 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr2 .x8 (by decide)).trans ((hr1 .x8).trans hx8), hx5_2, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 2722) (rd := .x5) (val := BitVec.ofNat 64 (k * (k + 1) / 2)) (by omega) hpc3 dec_2722 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_3]; congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, bv64_toNat_eq htri_lt, Nat.shiftRight_eq_div_pow]; omega) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 2723) (rd := .x5) (val := BitVec.ofNat 64 (k * (k + 1) / 2 * (8 * L))) (by omega) hpc4 dec_2723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_4, (hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hx18))), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 2724) (rd := .x5) (val := BitVec.ofNat 64 nBase) (by omega) hpc5 dec_2724 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans ((hr3 .x24 (by decide)).trans ((hr2 .x24 (by decide)).trans ((hr1 .x24).trans hx24)))), hx5_5, bv64_add, ← ctx.hnBase_eq]) (by decide)
  -- 2725: SD x21 x5 280
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6) (idx := 2725) (addr := sb + 280) (by omega) hpc6 dec_2725
    (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21))))), show (280 : BitVec 12) = BitVec.ofNat 12 280 from rfl, bv64_add_sext12_nat (off := 280) (by decide)]) h280w.1 h280w.2.1 h280w.2.2.1
  -- 2726..2729: x6 := nBase + 136*(8*L) = euBuf; SD x21 x6 368
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 2726) (rd := .x6) (val := 136#64) (by omega) hpc7 dec_2726 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 2727) (rd := .x6) (val := BitVec.ofNat 64 (136 * (8 * L))) (by omega) hpc8 dec_2727 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx6_8, (hr8 .x18 (by decide)).trans ((hr7 .x18).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hx18))))))), show (136#64 : BitVec 64) = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 2728) (rd := .x6) (val := BitVec.ofNat 64 euBuf) (by omega) hpc9 dec_2728 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5).trans hx5_6)), hx6_9, bv64_add, ← ctx.heuBuf_eq]) (by decide)
  obtain ⟨sf, r11, hpcf, hwrf, hfrf, hrf⟩ := step_sd_ex (regions := regions) (s := s10) (idx := 2729) (addr := sb + 368) (by omega) hpc10 dec_2729
    (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21))))))))), show (368 : BitVec 12) = BitVec.ofNat 12 368 from rfl, bv64_add_sext12_nat (off := 368) (by decide)]) h368w.1 h368w.2.1 h368w.2.2.1
  have r_all := (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11
  refine ⟨sf, (GuardedRunsLe.of_exact r_all).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hn => (hrf r).trans ((hr10 r hn.2).trans ((hr9 r hn.2).trans ((hr8 r hn.2).trans ((hr7 r).trans ((hr6 r hn.1).trans ((hr5 r hn.1).trans ((hr4 r hn.1).trans ((hr3 r hn.1).trans ((hr2 r hn.1).trans (hr1 r)))))))))),
    fun a ha hnot => by
      rw [hfrf a ha (by omega), show rdW s10 a = rdW s7 a by simp [rdW, MachineState.getMem, hm10, hm9, hm8],
          hfr7 a ha (by omega), show rdW s6 a = rdW s1 a by simp [rdW, MachineState.getMem, hm6, hm5, hm4, hm3, hm2],
          hfr1 a ha (by omega)],
    by rw [hfrf (sb + 256) (by omega) (by omega), show rdW s10 (sb + 256) = rdW s7 (sb + 256) by simp [rdW, MachineState.getMem, hm10, hm9, hm8],
           hfr7 (sb + 256) (by omega) (by omega), show rdW s6 (sb + 256) = rdW s1 (sb + 256) by simp [rdW, MachineState.getMem, hm6, hm5, hm4, hm3, hm2], hwr1, hra],
    by rw [hfrf (sb + 280) (by omega) (by omega), show rdW s10 (sb + 280) = rdW s7 (sb + 280) by simp [rdW, MachineState.getMem, hm10, hm9, hm8], hwr7, hx5_6],
    by rw [hwrf, hx6_10]⟩

/-- `aeps_ret` (`2788..2789`): restore `ra` from `sb + 256` and return. -/
theorem aeps_ret {regions : MemoryRegions} {sb ret : Nat} {s : State}
    (hhdr : AepsHdrOk regions sb) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_ret))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h256 : rdW s (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 2 2 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧
      (∀ r, r ≠ .x1 → sf.getReg r = s.getReg r) := by
  have h256r := hhdr.slot (off := 32) (by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2788) (addr := sb + 256) (by omega) hpc dec_2788
    (by rw [hx21, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (off := 256) (by decide)]) h256r.1 h256r.2.1 h256r.2.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 2789) (target := ret) (by omega) hpc1 dec_2789 (hx1_1.trans h256) hret
  exact ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2, hm2.trans hm1,
    fun r h1 => (hr2 r).trans (hr1 r h1)⟩

/-- `aeps_table` (`2745..2755`): look up `schedHdr k` in the packed data table and initialize
`sb[288] := dataBase + 8 * start` and `sb[296] := count`. -/
theorem aeps_sched_init {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hk29 : 29 ≤ k) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_table))
    (hinv : AepsInv ctx s) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 11 11 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => a = sb + 288 ∨ a = sb + 296) ∧
      rdW sf (sb + 288) = BitVec.ofNat 64 (dataBase + 8 * (schedHdr k).1) ∧
      rdW sf (sb + 296) = BitVec.ofNat 64 (schedHdr k).2 := by
  have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have h288w := ctx.hhdr.slot (off := 36) (by decide)
  have h296w := ctx.hhdr.slot (off := 37) (by decide)
  have hslot_d := ctx.hdata_ok.word (show k - 29 < dataLen / 8 by unfold dataLen; omega)
  have hhdr_eq : rdW s (dataBase + 8 * (k - 29)) =
      BitVec.ofNat 64 ((schedHdr k).1 * 2 ^ 16 + (schedHdr k).2) :=
    (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (8 * (k - 29)) (by unfold dataLen; omega)).trans (data_hdr_eq k hk29 hk33)
  have ⟨h_start_lt, h_cnt_lt⟩ := schedHdr_bounds k hk29 hk33
  have h_s2 : BitVec.ofNat 64 k + signExtend12 (4067 : BitVec 12) = BitVec.ofNat 64 (k - 29) :=
    bv64_add_neg29 hk29 hk33
  have h_s3 : BitVec.ofNat 64 (k - 29) <<< BitVec.toNat (3 : BitVec 6) = BitVec.ofNat 64 (8 * (k - 29)) :=
    bv64_shl3 (by omega)
  have h_s6 : BitVec.ofNat 64 ((schedHdr k).1 * 2 ^ 16 + (schedHdr k).2) >>> BitVec.toNat (16 : BitVec 6) = BitVec.ofNat 64 (schedHdr k).1 := by
    rw [bv64_shr16 (by omega)]; congr 1; omega
  have h_s7 : BitVec.ofNat 64 (schedHdr k).1 <<< BitVec.toNat (3 : BitVec 6) = BitVec.ofNat 64 (8 * (schedHdr k).1) :=
    bv64_shl3 (by omega)
  have h_s9 : BitVec.ofNat 64 ((schedHdr k).1 * 2 ^ 16 + (schedHdr k).2) &&& signExtend12 (255 : BitVec 12) = BitVec.ofNat 64 (schedHdr k).2 := by
    rw [bv64_and255 (by omega)]; congr 1; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 2745) (rd := .x5) (val := BitVec.ofNat 64 dataBase) (by omega) hpc dec_2745 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, ctx.hdataBase_eq, sext12_neg1024]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 2746) (rd := .x6) (val := BitVec.ofNat 64 (k - 29)) (by omega) hpc1 dec_2746 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 .x8 (by decide)).trans hinv.1, h_s2]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 2747) (rd := .x6) (val := BitVec.ofNat 64 (8 * (k - 29))) (by omega) hpc2 dec_2747 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx6_2, h_s3]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 2748) (rd := .x6) (val := BitVec.ofNat 64 (dataBase + 8 * (k - 29))) (by omega) hpc3 dec_2748 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1), hx6_3, bv64_add]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 2749) (addr := dataBase + 8 * (k - 29)) (by omega) hpc4 dec_2749
    (by rw [hx6_4, sext12_zero, BitVec.add_zero]) hslot_d.1 hslot_d.2.1 hslot_d.2.2 (by decide)
  have hx7_val : s5.getReg .x7 = BitVec.ofNat 64 ((schedHdr k).1 * 2 ^ 16 + (schedHdr k).2) :=
    hx7_5.trans (by simp only [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]; exact hhdr_eq)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 2750) (rd := .x10) (val := BitVec.ofNat 64 (schedHdr k).1) (by omega) hpc5 dec_2750 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx7_val, h_s6]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 2751) (rd := .x10) (val := BitVec.ofNat 64 (8 * (schedHdr k).1)) (by omega) hpc6 dec_2751 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx10_6, h_s7]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 2752) (rd := .x10) (val := BitVec.ofNat 64 (dataBase + 8 * (schedHdr k).1)) (by omega) hpc7 dec_2752 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))), hx10_7, bv64_add]) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 2753) (rd := .x11) (val := BitVec.ofNat 64 (schedHdr k).2) (by omega) hpc8 dec_2753 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_val)), h_s9]) (by decide)
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9) (idx := 2754) (addr := sb + 288) (by omega) hpc9 dec_2754
    (by rw [(hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)))))))), show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_sext12_nat (off := 288) (by decide)]) h288w.1 h288w.2.1 h288w.2.2.1
  obtain ⟨sf, r11, hpcf, hwrf, hfrf, hrf⟩ := step_sd_ex (regions := regions) (s := s10) (idx := 2755) (addr := sb + 296) (by omega) hpc10 dec_2755
    (by rw [(hr10 .x21).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1))))))))), show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_sext12_nat (off := 296) (by decide)]) h296w.1 h296w.2.1 h296w.2.2.1
  have r_all := (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11
  refine ⟨sf, (GuardedRunsLe.of_exact r_all).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrf r).trans ((hr10 r).trans ((hr9 r hn.2.2.2.2).trans ((hr8 r hn.2.2.2.1).trans ((hr7 r hn.2.2.2.1).trans ((hr6 r hn.2.2.2.1).trans ((hr5 r hn.2.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.2.1).trans ((hr2 r hn.2.1).trans (hr1 r hn.1)))))))))),
    fun a ha hnot => by
      rw [hfrf a ha (by omega), hfr10 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hfrf (sb + 288) (by omega) (by omega), hwr10, (hr9 .x10 (by decide)).trans hx10_8],
    by rw [hwrf, (hr10 .x11).trans hx11_9]⟩

/-! ## 4. Top-Level `run_aeps_exec` (`2719..2789`) -/

/-! ## 10. Modular `OpSpec` Bridge Lemmas (Row-Major RV64IM → Column-Major `ScheduleSoundness`) -/

/-- Package a `BlockLLL` window-unimodular reduction into `OpSpec (.lll a c)` on the
transposed column-major basis `Matrix.of B ᵀ`. -/
theorem opSpec_lll_of_blll_lovasz {k a c : Nat} {R : Nat → ℝ}
    {B B' : Fin k → Fin k → Int}
    (hunimod : UnimodularOnWindow (Matrix.of B)ᵀ (Matrix.of B')ᵀ a c)
    (hlov : ∀ i j, a ≤ i → i < j → j < c →
      ∀ (hi : i < k) (hj : j < k),
        (gsNormSq (Matrix.of B')ᵀ ⟨i, hi⟩ : ℝ) ≤
          (50 / 37 : ℝ) ^ (j - i) * (gsNormSq (Matrix.of B')ᵀ ⟨j, hj⟩ : ℝ)) :
    OpSpec k R (.lll a c) (Matrix.of B)ᵀ (Matrix.of B')ᵀ :=
  ⟨hunimod, hlov⟩

/-- Package a primal block enumeration + Euclidean insertion step into `OpSpec (.primalSvp a c)`
on the transposed column-major basis `Matrix.of B ᵀ`. -/
theorem opSpec_primal_of_windowDet {k a c : Nat} {R : Nat → ℝ}
    (hac : a < c) (hck : c ≤ k)
    {B B' : Fin k → Fin k → Int}
    (hunimod : UnimodularOnWindow (Matrix.of B)ᵀ (Matrix.of B')ᵀ a c)
    (hbnd : windowDet (Matrix.of B')ᵀ a (a + 1) (by omega) (by omega) ≤
      R (c - a) * (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((1 : ℝ) / ((c - a : Nat) : ℝ))) :
    OpSpec k R (.primalSvp a c) (Matrix.of B)ᵀ (Matrix.of B')ᵀ :=
  ⟨by omega, by omega, hck, hunimod, hbnd⟩

/-- Package a dual table + dual block enumeration + Euclidean insertion step into
`OpSpec (.dualSvp a c)` on the transposed column-major basis `Matrix.of B ᵀ`. -/
theorem opSpec_dual_of_windowDet {k a c : Nat} {R : Nat → ℝ}
    (hac : a < c) (hck : c ≤ k)
    {B B' : Fin k → Fin k → Int}
    (hunimod : UnimodularOnWindow (Matrix.of B)ᵀ (Matrix.of B')ᵀ a c)
    (hbnd : windowDet (Matrix.of B')ᵀ a (c - 1) (by omega) (by omega) ≤
      R (c - a) * (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ (((c - a - 1 : Nat) : ℝ) / ((c - a : Nat) : ℝ))) :
    OpSpec k R (.dualSvp a c) (Matrix.of B)ᵀ (Matrix.of B')ᵀ :=
  ⟨by omega, by omega, hck, hunimod, hbnd⟩

/-- Package `block_lll(0, k)` followed by `primalSvp(0, min k 16)` into
`ExecOps k R (compile false 0 k (treeSmall k))` for all `2 ≤ k ≤ 28`. -/
theorem execOps_treeSmall_of_lll_primal {k : Nat} {R : Nat → ℝ}
    {B0 B1 Bf : Matrix (Fin k) (Fin k) Int}
    (hlll : OpSpec k R (.lll 0 k) B0 B1)
    (hpr : OpSpec k R (.primalSvp 0 (min k 16)) B1 Bf) :
    ExecOps k R (compile false 0 k (treeSmall k)) B0 Bf := by
  unfold treeSmall
  split_ifs with hk16
  · have hmin : min k 16 = k := Nat.min_eq_left hk16
    rw [hmin] at hpr
    exact ExecOps.cons hlll (ExecOps.cons hpr (ExecOps.nil Bf))
  · have hmin : min k 16 = 16 := Nat.min_eq_right (by omega)
    rw [hmin] at hpr
    have hsub : OpSpec k R (.lll 0 16) B1 B1 :=
      opSpec_lll_of_subwindow (by omega : 0 ≤ 0) (by omega : 16 ≤ k) hlll.2
    exact ExecOps.cons hlll (ExecOps.cons hsub (ExecOps.cons hpr (ExecOps.nil Bf)))

/-- Exact `#532` end-to-end basis invariant for `dim-33` DP-tree AEPS (`L = 30`):
preserved across all ops of `treeSmall (k < 29)` and `ops29..ops33` starting from
`|B_0[i][j]| < 2^25` (`rowSqQ ≤ 33 * 2^50`). -/
def AepsBasisInv {k : Nat} (B : Fin k → Fin k → Int) : Prop :=
  (Matrix.of B).det ≠ 0 ∧
  (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) ∧
  (∀ m (hm : m ≤ k), m ≤ 31 → bD (gramMat B) m ≤ (2 : Int) ^ 1723) ∧
  (∀ (hk32 : 32 ≤ k), bD (gramMat B) 32 ≤ (2 : Int) ^ 1770) ∧
  (∀ (hk33 : 33 ≤ k), bD (gramMat B) 33 ≤ (2 : Int) ^ 1817) ∧
  (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108)

/-! ## 12. Unconditional `a = 0` `hwin` Discharge, Size-Reduced Entry Bound, and Phased Loop -/

/-- Unconditional `gsSqQ B 0 ≥ 1` for any full-rank integer basis `B` (`0 < k`). -/
theorem aeps_gsSqQ_zero_ge_one {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hk0 : 0 < k) :
    (1 : ℚ) ≤ gsSqQ B 0 hk0 := by
  have hrow0 : ∃ col : Fin k, B ⟨0, hk0⟩ col ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk0⟩ fun col => by
      simpa [Matrix.of_apply] using hall col)
  obtain ⟨col0, hne⟩ := hrow0
  have h1 : (1 : ℚ) ≤ (B ⟨0, hk0⟩ col0 : ℚ) ^ 2 := by
    have habs : (1 : Int) ≤ |B ⟨0, hk0⟩ col0| := Int.one_le_abs hne
    have hq : (1 : ℚ) ≤ |(B ⟨0, hk0⟩ col0 : ℚ)| := by exact_mod_cast habs
    nlinarith [sq_abs (B ⟨0, hk0⟩ col0 : ℚ)]
  have hle : (B ⟨0, hk0⟩ col0 : ℚ) ^ 2 ≤ rowSqQ B 0 hk0 := by
    rw [rowSqQ_eq_sum]
    exact Finset.single_le_sum (f := fun c : Fin k => ((B ⟨0, hk0⟩ c : Int) : ℚ) ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ col0)
  have heq := rowSqQ_eq_bStar_sum B hdet hk0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at heq
  linarith

/-- Unconditional `hwin` discharge for `block_lll(0, k)` (`a = 0`, `c = k ≤ 33`)
whenever every initial row of `B_start` satisfies `rowSqQ ≤ 2^65` (true for any `dim-33`
input basis since `33 * 2^50 ≤ 2^65`). -/
theorem aeps_small_hwin_uncond {k : Nat} (hk33 : k ≤ 33) (B_start : Fin k → Fin k → Int)
    (hstart : ∀ r (hr : r < k), rowSqQ B_start r hr ≤ (2 : ℚ) ^ 65) :
    ∀ (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k),
      SameRowLat B_start B → (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
      BlllBdBounds B →
      (∀ r : Fin k, (r.val < 0 ∨ k ≤ r.val) → ∀ col : Fin k, B r col = B_start r col) →
      (∀ r (hr : r < k), 0 ≤ r → r < k →
        rowSqQ B r hr ≤ 9 * (2 : ℚ) ^ 59 ∨
        ∀ col : Fin k, B ⟨r, hr⟩ col = B_start ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ t, 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat B) t ^ 2 -
          (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      SrRowCert B i (by omega) := by
  intro B i hi _ hdet hgs _ _ hsrc hred hlov _
  have hrow_i : rowSqQ B i hi ≤ (2 : ℚ) ^ 65 := by
    rcases hsrc i hi (Nat.zero_le i) hi with hle | heq
    · exact hle.trans (by norm_num)
    · have hr_eq : rowSqQ B i hi = rowSqQ B_start i hi := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        exact Finset.sum_congr rfl fun col _ => by rw [heq col]
      rw [hr_eq]; exact hstart i hi
  have hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega) := aeps_gsSqQ_zero_ge_one B hdet (by omega)
  have hratio : ∀ j (hji : j < i), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by
    intro j hji l hl
    exact blll_gsSqQ_ratio_99_window (a := 0) B hdet (Nat.zero_le l) hl.le (by omega)
      (fun t ht1 htj => by simpa [show t - 1 + 1 = t by omega] using hred t (by omega) (t - 1) (by omega))
      (fun t ht1 htj => hlov t ht1 (by omega))
  exact Or.inl (aeps_hwin_a0_uncond B hk33 hi hgs hrow_i hgs0 hratio)

/-- Any size-reduced basis `B` in dimension `k < 29` with `gsSqQ ≤ 2^59` satisfies
`|B r col| ≤ 2^31` (giving `M_B = 2^31` and `9821 * M_B < 2^45 < 2^63` for `aeps_small_path`). -/
theorem aeps_lll_entry_le_2p31 {k : Nat} (hlt29 : k < 29) (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hred : ∀ r (hr : r < k), ∀ l, l < r →
      2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) :
    ∀ r col : Fin k, (B r col).natAbs ≤ 2 ^ 31 := by
  intro r col
  have hrow_le : rowSqQ B r.val r.isLt ≤ (2 : ℚ) ^ 62 := by
    rw [rowSqQ_eq_bStar_sum B hdet r.isLt]
    have hsum : ∑ l : Fin r.val, gsMuQ B r.val l.val r.isLt (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
        (r.val : ℚ) * ((1 / 4 : ℚ) * (2 : ℚ) ^ 59) := by
      calc ∑ l : Fin r.val, gsMuQ B r.val l.val r.isLt (by omega) ^ 2 * gsSqQ B l.val (by omega)
          ≤ ∑ _l : Fin r.val, ((1 / 4 : ℚ) * (2 : ℚ) ^ 59) := Finset.sum_le_sum fun l _ => by
            have hD_pos : (0 : ℚ) < (bD (gramMat B) (l.val + 1) : ℚ) := by
              exact_mod_cast bD_gram_pos B hdet (by omega)
            have hm := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l.val < k) r.isLt l.isLt.le
            have hredQ : (2 : ℚ) * |(minorB (gramMat B) l.val r.val l.val : ℚ)| ≤
                (bD (gramMat B) (l.val + 1) : ℚ) := by
              exact_mod_cast hred r.val r.isLt l.val l.isLt
            rw [hm, abs_mul, abs_of_pos hD_pos] at hredQ
            have hmu_le : |gsMuQ B r.val l.val r.isLt (by omega)| ≤ 1 / 2 := by nlinarith
            have hmu_sq : gsMuQ B r.val l.val r.isLt (by omega) ^ 2 ≤ 1 / 4 := by
              have h1 : gsMuQ B r.val l.val r.isLt (by omega) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg _) hmu_le 2
                simpa [sq_abs] using this
              linarith
            exact mul_le_mul hmu_sq (hgs l.val (by omega))
              (bStar_props B hdet l.val (by omega)).2.1.le (by norm_num)
        _ = (r.val : ℚ) * ((1 / 4 : ℚ) * (2 : ℚ) ^ 59) := by simp
    have hr27 : (r.val : ℚ) ≤ 27 := by exact_mod_cast (by omega : r.val ≤ 27)
    have hgsr := hgs r.val r.isLt
    nlinarith
  have hsq : ((B r col).natAbs : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 31) ^ 2 := by
    have h1 : (B r col : ℚ) ^ 2 ≤ rowSqQ B r.val r.isLt := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (f := fun c : Fin k => ((B r c : Int) : ℚ) ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ col)
    have habs : (B r col : ℚ) ^ 2 = ((B r col).natAbs : ℚ) ^ 2 := by
      rw [← sq_abs (B r col : ℚ)]
      congr 1
      have h := congrArg (Int.cast (R := ℚ)) (Int.abs_eq_natAbs (B r col))
      simpa using h
    rw [← habs]; linarith [show ((2 : ℚ) ^ 31) ^ 2 = (2 : ℚ) ^ 62 by norm_num]
  have hle_q : ((B r col).natAbs : ℚ) ≤ (2 : ℚ) ^ 31 := by
    nlinarith [Nat.cast_nonneg (α := ℚ) (B r col).natAbs]
  exact_mod_cast hle_q

/-! ## 13. Unconditional `OpSpec` Bridges (`LLL(0, k)`, `PrimalSVP`, `DualSVP`) -/

/-- `SameRowLat B0 B` on a full-rank basis implies `UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B)ᵀ 0 k`. -/
theorem unimodularOnWindow_full_of_sameRowLat {k : Nat}
    {B0 B : Fin k → Fin k → Int} (hdet : (Matrix.of B0).det ≠ 0)
    (hsame : SameRowLat B0 B) :
    UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B)ᵀ 0 k := by
  choose c hc using hsame.1
  choose d hd using hsame.2
  let U : Matrix (Fin k) (Fin k) Int := Matrix.of fun i j => c j i
  let V : Matrix (Fin k) (Fin k) Int := Matrix.of fun i j => d j i
  have hBU : (Matrix.of B)ᵀ = (Matrix.of B0)ᵀ * U := by
    ext r j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, U]
    rw [hc j r]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB0V : (Matrix.of B0)ᵀ = (Matrix.of B)ᵀ * V := by
    ext r j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, V]
    rw [hd j r]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hdet_eq : (Matrix.of B0).det = (Matrix.of B0).det * (U.det * V.det) := by
    have h1 := congrArg Matrix.det hB0V
    rw [hBU, Matrix.mul_assoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    exact h1
  have hUV : U.det * V.det = 1 := by
    have hsub : (Matrix.of B0).det * (U.det * V.det - 1) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hsub).resolve_left hdet
    linarith
  have habs1 : |U.det| = 1 := by
    have hnat : U.det.natAbs * V.det.natAbs = 1 := by
      rw [← Int.natAbs_mul, hUV]; rfl
    have hU1 : U.det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hnat
    rw [Int.abs_eq_natAbs, hU1]; rfl
  refine ⟨U, ⟨?_, ?_, habs1⟩, hBU⟩
  · intro j hj; exfalso; exact hj ⟨Nat.zero_le _, j.isLt⟩
  · intro j _ _ i hi; exfalso; omega

/-- `EnumBounds.primalBlockTail B c x a` equals `EuclidBridge.primalSqNormQ B a c x`. -/
theorem primalBlockTail_eq_primalSqNormQ {k a c : Nat}
    (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hck : c ≤ k) (x : Nat → Int) :
    primalBlockTail B c x a = primalSqNormQ B a c x := by
  unfold primalBlockTail primalSqNormQ
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_Ico.mp hs
  have hsk : s < k := lt_of_lt_of_le hs'.2 hck
  rw [dif_pos hsk, ← HermiteSVP.EuclidGS.gsSqQ_eq_gsSqN B hsk]
  congr 1
  unfold primalCoord
  rw [Finset.sum_eq_sum_Ico_succ_bot hs'.2]
  have hss : uN B s s = 1 := by
    unfold uN; simp
  rw [hss, one_mul]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_Ico.mp hu
  have huk : u < k := lt_of_lt_of_le hu'.2 hck
  rw [dif_pos huk]
  have hlt : s < u := by omega
  have huN_eq : uN B s u = gsMuQ B u s huk hsk := by
    unfold uN muN
    rw [if_pos hlt, dif_pos ⟨huk, hsk⟩]
  rw [huN_eq, mul_comm]

/-- Hermite existence for the primal window `[a, c)` (`1 ≤ c - a ≤ 16`) by reversing
indices in `Dim33Schedules.hermiteWindow_of_dim`. -/
theorem primal_hermite_windowDet {k a c : Nat}
    (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hac : a < c) (hck : c ≤ k) (hd16 : c - a ≤ 16) :
    ∃ x : Nat → Int, (∃ t ∈ Finset.Ico a c, x t ≠ 0) ∧
      (primalSqNormQ B a c x : ℝ) ≤
        (hermiteR (c - a)) ^ 2 *
          (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((2 : ℝ) / ((c - a : Nat) : ℝ)) := by
  have hH := HermiteSVP.Dim33Schedules.hermiteWindow_of_dim (a := a) (d := c - a) (by omega) hd16
  rw [show a + (c - a) = c by omega] at hH
  let rev : Nat → Nat := fun j => a + c - 1 - j
  have hrev_mem : ∀ j ∈ Finset.Ico a c, rev j ∈ Finset.Ico a c := fun j hj => by
    have hj' := Finset.mem_Ico.mp hj
    simp only [Finset.mem_Ico, rev]; omega
  have hrev_inv : ∀ j ∈ Finset.Ico a c, rev (rev j) = j := fun j hj => by
    have hj' := Finset.mem_Ico.mp hj
    simp only [rev]; omega
  have hpos : ∀ j ∈ Finset.Ico a c, 0 < gsSqN B (rev j) := fun j hj =>
    gsSqN_pos B hdet (lt_of_lt_of_le (Finset.mem_Ico.mp (hrev_mem j hj)).2 hck)
  have hdiag : ∀ j ∈ Finset.Ico a c, uN B (rev j) (rev j) = 1 := fun j _ => by
    unfold uN; simp
  obtain ⟨y, ⟨t0, ht0_mem, ht0_ne⟩, hle⟩ :=
    hH (fun j => gsSqN B (rev j)) (fun s j => uN B (rev j) (rev s)) hpos hdiag
  let x : Nat → Int := fun t => if a ≤ t ∧ t < c then y (rev t) else 0
  refine ⟨x, ⟨rev t0, hrev_mem t0 ht0_mem, ?_⟩, ?_⟩
  · have hm := Finset.mem_Ico.mp (hrev_mem t0 ht0_mem)
    simp only [x, if_pos hm, hrev_inv t0 ht0_mem]
    exact ht0_ne
  · have hsum_eq : (primalSqNormQ B a c x : ℝ) =
        ∑ j ∈ Finset.Ico a c,
          ((gsSqN B (rev j) : ℚ) : ℝ) *
            (∑ s ∈ Finset.Ico a (j + 1), ((uN B (rev j) (rev s) : ℚ) : ℝ) * (y s : ℝ)) ^ 2 := by
      unfold primalSqNormQ
      push_cast
      refine Finset.sum_bij (fun j _ => rev j) hrev_mem
        (fun j1 hj1 j2 hj2 heq => by
          have := congrArg rev heq
          rwa [hrev_inv j1 hj1, hrev_inv j2 hj2] at this)
        (fun j hj => ⟨rev j, hrev_mem j hj, hrev_inv j hj⟩)
        (fun j hj => ?_)
      rw [hrev_inv j hj]
      congr 1
      unfold primalCoord
      push_cast
      congr 1
      refine Finset.sum_bij (fun s _ => rev s)
        (fun s hs => by
          have hj' := Finset.mem_Ico.mp hj
          have hs' := Finset.mem_Ico.mp hs
          simp only [Finset.mem_Ico, rev]; omega)
        (fun s1 hs1 s2 hs2 heq => by
          have hj' := Finset.mem_Ico.mp hj
          have hs1' := Finset.mem_Ico.mp hs1
          have hs2' := Finset.mem_Ico.mp hs2
          have := congrArg rev heq
          simp only [rev] at this; omega)
        (fun s hs => by
          have hj' := Finset.mem_Ico.mp hj
          have hs' := Finset.mem_Ico.mp hs
          refine ⟨rev s, ?_, by dsimp only [rev] at hs' ⊢; omega⟩
          simp only [Finset.mem_Ico]; dsimp only [rev] at hs' ⊢; omega)
        (fun s hs => by
          have hj' := Finset.mem_Ico.mp hj
          have hs' := Finset.mem_Ico.mp hs
          have hsm : a ≤ s ∧ s < c := ⟨by omega, hs'.2⟩
          simp only [x, if_pos hsm, hrev_inv s (Finset.mem_Ico.mpr hsm)])
    have hprod_eq : (∏ j ∈ Finset.Ico a c, ((gsSqN B (rev j) : ℚ) : ℝ)) =
        (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ 2 := by
      have hbij : ∏ j ∈ Finset.Ico a c, ((gsSqN B (rev j) : ℚ) : ℝ) =
          ∏ j ∈ Finset.Ico a c, ((gsSqN B j : ℚ) : ℝ) :=
        Finset.prod_bij (fun j _ => rev j) hrev_mem
          (fun j1 hj1 j2 hj2 heq => by
            have := congrArg rev heq
            rwa [hrev_inv j1 hj1, hrev_inv j2 hj2] at this)
          (fun j hj => ⟨rev j, hrev_mem j hj, hrev_inv j hj⟩)
          (fun _ _ => rfl)
      rw [hbij, ← prod_gsSqN_eq_windowDet_sq B hdet (by omega) hck]
      push_cast; rfl
    rw [hsum_eq]
    have hD0 : 0 ≤ windowDet (Matrix.of B)ᵀ a c (by omega) hck :=
      windowDet_nonneg _ a c (by omega) hck
    have hrpow : ((windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ 2) ^ ((1 : ℝ) / ((c - a : Nat) : ℝ)) =
        (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((2 : ℝ) / ((c - a : Nat) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
      congr 1; ring
    rw [hprod_eq, hrpow] at hle
    exact hle

theorem rowTr_eq_of_lt_a {k a c : Nat} (B : Fin k → Fin k → Int)
    {U : Matrix (Fin k) (Fin k) Int} (hU : IsWindowUnimodular k a c U)
    (r : Nat) (hr : r < a) {hrk : r < k} (col : Fin k) :
    rowTr B U ⟨r, hrk⟩ col = B ⟨r, hrk⟩ col :=
  EuclidBridge.rowTr_lt B hU ⟨r, hrk⟩ hr col

theorem rowTr_eq_of_ge_c {k a c : Nat} (B : Fin k → Fin k → Int)
    {U : Matrix (Fin k) (Fin k) Int} (hU : IsWindowUnimodular k a c U)
    (r : Nat) (hr : c ≤ r) {hrk : r < k} (col : Fin k) :
    rowTr B U ⟨r, hrk⟩ col = B ⟨r, hrk⟩ col := by
  unfold rowTr
  have hne : ¬ (a ≤ (⟨r, hrk⟩ : Fin k).val ∧ (⟨r, hrk⟩ : Fin k).val < c) := fun h => by dsimp at h; omega
  simp [hU.id_outside ⟨r, hrk⟩ hne]

/-- Bridge primal block enumeration optimality + `run_primal_euclid_insert` into
`ScheduleSoundness.OpSpec k hermiteR (.primalSvp a c) (Matrix.of B)ᵀ (Matrix.of B')ᵀ`. -/
theorem opSpec_primal_of_pe_euclid {k a c : Nat}
    {B B' : Fin k → Fin k → Int} (hdet : (Matrix.of B).det ≠ 0)
    (hac : a < c) (hck : c ≤ k) (hd16 : c - a ≤ 16)
    {U : Matrix (Fin k) (Fin k) Int} (hU : IsWindowUnimodular k a c U)
    (hB' : B' = rowTr B U)
    {g : Int} (hg : g ≠ 0) (x : Nat → Int)
    (hcombo : ∀ col : Fin k,
      g * B' ⟨a, by omega⟩ col =
        ∑ t ∈ Finset.Ico a c, if h : t < k then x t * B ⟨t, h⟩ col else 0)
    (hopt : ∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
      primalBlockTail B c x a ≤ primalBlockTail B c y a) :
    OpSpec k hermiteR (.primalSvp a c) (Matrix.of B)ᵀ (Matrix.of B')ᵀ := by
  have hunimod : UnimodularOnWindow (Matrix.of B)ᵀ (Matrix.of B')ᵀ a c := by
    refine ⟨U, hU, ?_⟩
    ext r j
    rw [hB']; simp [rowTr, Matrix.mul_apply, mul_comm]
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [hB']; exact det_rowTr_ne B hU hdet
  have hgs_le : gsSqQ B' a (by omega) ≤ primalSqNormQ B a c x := by
    exact HermiteSVP.EuclidGS.gsSqQ_primal_upper_of_combo B B' hdet hdet'
      (a := a) (p := a) (c := c) le_rfl hac hck
      (fun r hr => funext fun col => by rw [hB']; exact rowTr_eq_of_lt_a B hU r hr col)
      x hg (fun col => by
        have hc := congrArg ((↑) : Int → ℚ) (hcombo col)
        push_cast at hc
        simpa [apply_dite ((↑) : Int → ℚ)] using hc)
  obtain ⟨y, ⟨ty, hty_mem, hty_ne⟩, hy_le⟩ := primal_hermite_windowDet B hdet hac hck hd16
  have hty' := Finset.mem_Ico.mp hty_mem
  have hpr_le : primalSqNormQ B a c x ≤ primalSqNormQ B a c y := by
    rw [← primalBlockTail_eq_primalSqNormQ B hdet hck x,
        ← primalBlockTail_eq_primalSqNormQ B hdet hck y]
    exact hopt y ⟨ty, hty'.1, hty'.2, hty_ne⟩
  have hsq_le : (gsSqQ B' a (by omega) : ℝ) ≤
      (hermiteR (c - a)) ^ 2 *
        (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((2 : ℝ) / ((c - a : Nat) : ℝ)) :=
    (show (gsSqQ B' a (by omega) : ℝ) ≤ (primalSqNormQ B a c y : ℝ) by
      exact_mod_cast hgs_le.trans hpr_le).trans hy_le
  have hfr' : FullRank (Matrix.of B')ᵀ := by
    unfold FullRank
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose]
    exact mul_self_pos.mpr hdet'
  have hwd_sq : windowDet (Matrix.of B')ᵀ a (a + 1) (by omega) (by omega) ^ 2 =
      (gsSqQ B' a (by omega) : ℝ) := by
    rw [windowDet_sq_eq_prod_gsNormSq _ hfr' (by omega) (by omega)]
    have hico : Finset.Ico a (a + 1) = {a} := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hico, Finset.prod_singleton, dif_pos (by omega)]
    exact congrArg ((↑) : ℚ → ℝ) (gsNormSq_transpose_eq B' hdet' ⟨a, by omega⟩)
  have hD0 : 0 ≤ windowDet (Matrix.of B)ᵀ a c (by omega) hck :=
    windowDet_nonneg _ a c (by omega) hck
  have hR0 : 0 ≤ hermiteR (c - a) := (hermiteR_pos (c - a)).le
  have hwd_le : windowDet (Matrix.of B')ᵀ a (a + 1) (by omega) (by omega) ≤
      hermiteR (c - a) *
        (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((1 : ℝ) / ((c - a : Nat) : ℝ)) := by
    have hrhs_sq : (hermiteR (c - a) *
        (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((1 : ℝ) / ((c - a : Nat) : ℝ))) ^ 2 =
        (hermiteR (c - a)) ^ 2 *
          (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((2 : ℝ) / ((c - a : Nat) : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hD0]
      congr 2; ring
    have hsq2 : windowDet (Matrix.of B')ᵀ a (a + 1) (by omega) (by omega) ^ 2 ≤
        (hermiteR (c - a) *
          (windowDet (Matrix.of B)ᵀ a c (by omega) hck) ^ ((1 : ℝ) / ((c - a : Nat) : ℝ))) ^ 2 := by
      rw [hwd_sq, hrhs_sq]; exact hsq_le
    nlinarith [windowDet_nonneg (Matrix.of B')ᵀ a (a + 1) (by omega) (by omega),
      mul_nonneg hR0 (Real.rpow_nonneg hD0 ((1 : ℝ) / ((c - a : Nat) : ℝ)))]
  exact opSpec_primal_of_windowDet hac hck hunimod hwd_le

/-- Copy loop (`61..69`): copies `k` words from `bBase` (row `0`) to `outBase`, then enters `70`. -/
theorem aeps_copy_out {regions : MemoryRegions} {bBase outBase k : Nat}
    (hb : BufOk regions bBase k false) (ho : BufOk regions outBase k true)
    (hdisj : bBase + 8 * k ≤ outBase ∨ outBase + 8 * k ≤ bBase)
    (hk_lt : k < 2 ^ 60) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 61))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 outBase) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (2 + 8 * k + 1) (2 + 8 * k + 1) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 70) ∧
      (∀ j, j < k → rdW sf (outBase + 8 * j) = rdW s (bBase + 8 * j)) := by
  have hb_lt : bBase + 8 * k ≤ 2 ^ 64 := by have := hb.lt_pow64; omega
  have ho_lt : outBase + 8 * k ≤ 2 ^ 64 := by have := ho.lt_pow64; omega
  obtain ⟨s0, r0, hpc0, hm0, hx5_0, hr0⟩ := step_alu_ex (regions := regions) (s := s) (idx := 61) (rd := .x5) (val := 0#64) (by omega) hpc dec_61 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  have hloop : ∀ (rem j : Nat) (st : State),
      j + rem = k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 62) →
      st.getReg .x5 = BitVec.ofNat 64 j →
      st.getReg .x8 = BitVec.ofNat 64 k →
      st.getReg .x19 = BitVec.ofNat 64 bBase →
      st.getReg .x20 = BitVec.ofNat 64 outBase →
      (∀ i, i < j → rdW st (outBase + 8 * i) = rdW s (bBase + 8 * i)) →
      (∀ i, i < k → rdW st (bBase + 8 * i) = rdW s (bBase + 8 * i)) →
      ∃ sf : State,
        GuardedRunsLe regions st sf (8 * rem + 1) (8 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 70) ∧
        (∀ i, i < k → rdW sf (outBase + 8 * i) = rdW s (bBase + 8 * i)) := by
    intro rem; induction rem with
    | zero =>
      intro j st hj hpcst hx5 hx8s hx19s hx20s hout _
      have hjk : j = k := by omega
      obtain ⟨sf, rf, hpcf, hmf, _⟩ := step_br_ex (regions := regions) (s := st) (idx := 62) (target := 70) (by omega) hpcst dec_62 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5, hx8s, hjk, bv64_slt_of_lt (by omega) (by omega)]; simp only [lt_self_iff_false, decide_false, ↓reduceIte, hpcst]
            rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
            exact congrArg st.setPC (pc_branch_fwd (idx := 62) (target := 70) (off := 32) (by decide) (by decide)))
      exact ⟨sf, (GuardedRunsLe.of_exact rf).mono (by omega) (by omega), hpcf,
        fun i hi => by simp [rdW, MachineState.getMem, hmf]; exact hout i (by omega)⟩
    | succ rem ih =>
      intro j st hj hpcst hx5 hx8s hx19s hx20s hout hbin
      have hjk : j < k := by omega
      have hbr := hb.word hjk
      have how := ho.word hjk
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := st) (idx := 62) (target := 63) (by omega) hpcst dec_62 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5, hx8s, bv64_slt_of_lt (by omega) (by omega)]; simp only [decide_eq_true hjk, Bool.true_eq_false, ↓reduceIte, hpcst]; rfl)
      obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 63) (rd := .x6) (val := BitVec.ofNat 64 (8 * j)) (by omega) hpct1 dec_63 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrt1 .x5).trans hx5]; congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega : j < 2 ^ 64)]; omega) (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 64) (rd := .x7) (val := BitVec.ofNat 64 (bBase + 8 * j)) (by omega) hpct2 dec_64 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hx19s), hx6_2, bv64_add]) (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx10_4, hrt4⟩ := step_ld_ex (regions := regions) (s := t3) (idx := 65) (addr := bBase + 8 * j) (by omega) hpct3 dec_65
        (by rw [hx7_3, sext12_zero, BitVec.add_zero]) hbr.1 hbr.2.1 hbr.2.2 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 66) (rd := .x7) (val := BitVec.ofNat 64 (outBase + 8 * j)) (by omega) hpct4 dec_66 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrt4 .x20 (by decide)).trans ((hrt3 .x20 (by decide)).trans ((hrt2 .x20 (by decide)).trans ((hrt1 .x20).trans hx20s))), (hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans hx6_2), bv64_add]) (by decide)
      obtain ⟨t6, rt6, hpct6, hwr6, hfr6, hrt6⟩ := step_sd_ex (regions := regions) (s := t5) (idx := 67) (addr := outBase + 8 * j) (by omega) hpct5 dec_67
        (by rw [hx7_5, sext12_zero, BitVec.add_zero]) how.1 how.2.1 how.2.2
      obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 68) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpct6 dec_68 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5))))), sext12_one, bv64_add]) (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_j_ex (regions := regions) (s := t7) (idx := 69) (target := 62) (by omega) hpct7 dec_69 (pc_jal_bwd (off := 2097124) (by decide) (by decide) (by omega) (by decide))
      obtain ⟨sf, rf, hpcf, houtsf⟩ := ih (j + 1) t8 (by omega) hpct8 ((hrt8 .x5).trans hx5_7)
        ((hrt8 .x8).trans ((hrt7 .x8 (by decide)).trans ((hrt6 .x8).trans ((hrt5 .x8 (by decide)).trans ((hrt4 .x8 (by decide)).trans ((hrt3 .x8 (by decide)).trans ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hx8s))))))))
        ((hrt8 .x19).trans ((hrt7 .x19 (by decide)).trans ((hrt6 .x19).trans ((hrt5 .x19 (by decide)).trans ((hrt4 .x19 (by decide)).trans ((hrt3 .x19 (by decide)).trans ((hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hx19s))))))))
        ((hrt8 .x20).trans ((hrt7 .x20 (by decide)).trans ((hrt6 .x20).trans ((hrt5 .x20 (by decide)).trans ((hrt4 .x20 (by decide)).trans ((hrt3 .x20 (by decide)).trans ((hrt2 .x20 (by decide)).trans ((hrt1 .x20).trans hx20s))))))))
        (fun i hi => by
          rw [show rdW t8 (outBase + 8 * i) = rdW t6 (outBase + 8 * i) by simp only [rdW, MachineState.getMem, hmt8, hmt7]]
          by_cases hij : i = j
          · subst hij
            rw [hwr6, (hrt5 .x10 (by decide)).trans hx10_4,
                show rdW t3 (bBase + 8 * i) = rdW st (bBase + 8 * i) by simp only [rdW, MachineState.getMem, hmt3, hmt2, hmt1]]
            exact hbin i hjk
          · rw [hfr6 _ (by omega) (by omega),
                show rdW t5 (outBase + 8 * i) = rdW st (outBase + 8 * i) by simp only [rdW, MachineState.getMem, hmt5, hmt4, hmt3, hmt2, hmt1]]
            exact hout i (by omega))
        (fun i hi => by
          rw [show rdW t8 (bBase + 8 * i) = rdW t6 (bBase + 8 * i) by simp only [rdW, MachineState.getMem, hmt8, hmt7],
              hfr6 _ (by omega) (by rcases hdisj with h|h <;> omega),
              show rdW t5 (bBase + 8 * i) = rdW st (bBase + 8 * i) by simp only [rdW, MachineState.getMem, hmt5, hmt4, hmt3, hmt2, hmt1]]
          exact hbin i hi)
      exact ⟨sf, ((GuardedRunsLe.of_exact (rt1.thenDo (rt2.thenDo (rt3.thenDo (rt4.thenDo (rt5.thenDo (rt6.thenDo (rt7.thenDo rt8)))))))).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcf, houtsf⟩
  obtain ⟨sf, rf, hpcf, houtsf⟩ := hloop k 0 s0 (by omega) hpc0 hx5_0
    ((hr0 .x8 (by decide)).trans hx8) ((hr0 .x19 (by decide)).trans hx19) ((hr0 .x20 (by decide)).trans hx20)
    (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun i _ => by simp [rdW, MachineState.getMem, hm0])
  exact ⟨sf, ((GuardedRunsLe.of_exact r0).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, houtsf⟩

/-- Exit sequence (`70..71 → ECALL at 72`): sets `x5 := 1, x10 := 0` and stops at `ECALL`
matching `RiscvMain.certificate_of_aeps_exec`'s `hrun_ge2` postcondition. -/
theorem aeps_exit_ecall {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 70)) :
    ∃ sf : State, GuardedRunsLe regions s sf 2 2 ∧
      fetch Gen.image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64 ∧
      sf.mem = s.mem := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 70) (rd := .x5) (val := 1#64) (by omega) hpc dec_70 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 71) (rd := .x10) (val := 0#64) (by omega) hpc1 dec_71 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  exact ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by simp only [instructionCycles]; omega), fetch_of_pc hpc2 (by omega) dec_72,
    (hr2 .x5 (by decide)).trans hx5_1, hx10_2, hm2.trans hm1⟩

/-! ## 8. Entry Initialization (`0..32`), In-Place Transpose (`33..52`), and `run_dim33_program` (`0..72`) -/

/-- Entry register & constant initialization (`0..32`):
sets `x8 = k, x9 = 30, x18 = 8*30, x19 = bBase, x20 = outBase, x21 = sb, x22 = tb = sb+512,
x23 = eBase = tb+48*(8*30), x24 = mBase = eBase+(5*k+1)*(8*30), x25 = 99, x26 = 100, x27 = 8*k`,
zeroes `T_ZERO` (`tb[28..30)`) and initializes `T_ONE` (`tb[30] := 1`). -/
theorem aeps_entry_init {regions : MemoryRegions}
    {inPtr outBase sb bBase tb eBase mBase k L : Nat}
    (hL30 : L = 30) (hk33 : k ≤ 33)
    (hb_eq : bBase = inPtr + 8)
    (htb_eq : tb = sb + 512)
    (he_eq : eBase = tb + 48 * (8 * L))
    (hm_eq : mBase = eBase + (5 * k + 1) * (8 * L))
    (htb : BufOk regions tb (48 * L) true)
    (hm_lt : mBase < 2 ^ 64)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 inPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 sb) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (39 + (3 + 6 * (2 * L)) + (3 + 6 * L)) (39 + (3 + 6 * (2 * L)) + (3 + 6 * L)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 33) ∧
      MemExcept s sf (fun a => InRange a (tb + 28 * (8 * L)) (tb + 31 * (8 * L))) ∧
      sf.getReg .x8 = BitVec.ofNat 64 k ∧
      sf.getReg .x9 = BitVec.ofNat 64 L ∧
      sf.getReg .x18 = BitVec.ofNat 64 (8 * L) ∧
      sf.getReg .x19 = BitVec.ofNat 64 bBase ∧
      sf.getReg .x20 = BitVec.ofNat 64 outBase ∧
      sf.getReg .x21 = BitVec.ofNat 64 sb ∧
      sf.getReg .x22 = BitVec.ofNat 64 tb ∧
      sf.getReg .x23 = BitVec.ofNat 64 eBase ∧
      sf.getReg .x24 = BitVec.ofNat 64 mBase ∧
      sf.getReg .x25 = 99#64 ∧
      sf.getReg .x26 = 100#64 ∧
      sf.getReg .x27 = BitVec.ofNat 64 (8 * k) ∧
      getS sf (tb + 28 * (8 * L)) L = 0 ∧
      getS sf (tb + 28 * (8 * L)) (2 * L) = 0 ∧
      getS sf (tb + 30 * (8 * L)) L = 1 := by
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := htb.lt_pow64; nlinarith
  have htz_buf : BufOk regions (tb + 28 * (8 * L)) (2 * L) true := aeps_tb_slot htb 28 2 (by decide)
  have hto_buf : BufOk regions (tb + 30 * (8 * L)) L true := by simpa using aeps_tb_slot htb 30 1 (by decide)
  have hto_w0 := hto_buf.word (by omega : 0 < L)
  -- 0..17: setup x8, x9, x18..x27
  obtain ⟨s1, r1, hpc1, hm1, hx8_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 0) (rd := .x8) (val := BitVec.ofNat 64 k) (by omega) hpc dec_0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx12, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx9_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1) (rd := .x9) (val := BitVec.ofNat 64 L) (by omega) hpc1 dec_1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, hL30]; rfl) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx18_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 2) (rd := .x18) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpc2 dec_2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx9_2, hL30]; rfl) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx19_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 3) (rd := .x19) (val := BitVec.ofNat 64 bBase) (by omega) hpc3 dec_3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (off := 8) (by decide), ← hb_eq]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx20_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 4) (rd := .x20) (val := BitVec.ofNat 64 outBase) (by omega) hpc4 dec_4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx21_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 5) (rd := .x21) (val := BitVec.ofNat 64 sb) (by omega) hpc5 dec_5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx22_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 6) (rd := .x22) (val := BitVec.ofNat 64 tb) (by omega) hpc6 dec_6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx21_6, show (512 : BitVec 12) = BitVec.ofNat 12 512 from rfl, bv64_add_sext12_nat (off := 512) (by decide), ← htb_eq]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 7) (rd := .x5) (val := 48#64) (by omega) hpc7 dec_7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 8) (rd := .x5) (val := BitVec.ofNat 64 (48 * (8 * L))) (by omega) hpc8 dec_8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_8, (hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans hx18_3)))), show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx23_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 9) (rd := .x23) (val := BitVec.ofNat 64 eBase) (by omega) hpc9 dec_9 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hx22_7), hx5_9, bv64_add, ← he_eq]) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 10) (rd := .x5) (val := 5#64) (by omega) hpc10 dec_10 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 11) (rd := .x5) (val := BitVec.ofNat 64 (5 * k)) (by omega) hpc11 dec_11 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_11, (hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hx8_1))))))))), show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 12) (rd := .x5) (val := BitVec.ofNat 64 (5 * k + 1)) (by omega) hpc12 dec_12 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_12, sext12_one, bv64_add]) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 13) (rd := .x5) (val := BitVec.ofNat 64 ((5 * k + 1) * (8 * L))) (by omega) hpc13 dec_13 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_13, (hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans hx18_3))))))))), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx24_15, hr15⟩ := step_alu_ex (regions := regions) (s := s14) (idx := 14) (rd := .x24) (val := BitVec.ofNat 64 mBase) (by omega) hpc14 dec_14 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr14 .x23 (by decide)).trans ((hr13 .x23 (by decide)).trans ((hr12 .x23 (by decide)).trans ((hr11 .x23 (by decide)).trans hx23_10))), hx5_14, bv64_add, ← hm_eq]) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx25_16, hr16⟩ := step_alu_ex (regions := regions) (s := s15) (idx := 15) (rd := .x25) (val := 99#64) (by omega) hpc15 dec_15 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx26_17, hr17⟩ := step_alu_ex (regions := regions) (s := s16) (idx := 16) (rd := .x26) (val := 100#64) (by omega) hpc16 dec_16 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  have hx8_17 : s17.getReg .x8 = BitVec.ofNat 64 k :=
    (hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hx8_1)))))))))))))))
  have h8k_bv : BitVec.ofNat 64 k <<< BitVec.toNat (3 : BitVec 6) = BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show BitVec.toNat (3 : BitVec 6) = 3 by decide, Nat.shiftLeft_eq]
    omega
  obtain ⟨s18, r18, hpc18, hm18, hx27_18, hr18⟩ := step_alu_ex (regions := regions) (s := s17) (idx := 17) (rd := .x27) (val := BitVec.ofNat 64 (8 * k)) (by omega) hpc17 dec_17 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx8_17, h8k_bv]) (by decide)
  -- Collect regs at s18
  have h18_x8 : s18.getReg .x8 = BitVec.ofNat 64 k := (hr18 .x8 (by decide)).trans hx8_17
  have h18_x9 : s18.getReg .x9 = BitVec.ofNat 64 L := (hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans hx9_2)))))))))))))))
  have h18_x18 : s18.getReg .x18 = BitVec.ofNat 64 (8 * L) := (hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans hx18_3))))))))))))))
  have h18_x19 : s18.getReg .x19 = BitVec.ofNat 64 bBase := (hr18 .x19 (by decide)).trans ((hr17 .x19 (by decide)).trans ((hr16 .x19 (by decide)).trans ((hr15 .x19 (by decide)).trans ((hr14 .x19 (by decide)).trans ((hr13 .x19 (by decide)).trans ((hr12 .x19 (by decide)).trans ((hr11 .x19 (by decide)).trans ((hr10 .x19 (by decide)).trans ((hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hx19_4)))))))))))))
  have h18_x20 : s18.getReg .x20 = BitVec.ofNat 64 outBase := (hr18 .x20 (by decide)).trans ((hr17 .x20 (by decide)).trans ((hr16 .x20 (by decide)).trans ((hr15 .x20 (by decide)).trans ((hr14 .x20 (by decide)).trans ((hr13 .x20 (by decide)).trans ((hr12 .x20 (by decide)).trans ((hr11 .x20 (by decide)).trans ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans hx20_5))))))))))))
  have h18_x21 : s18.getReg .x21 = BitVec.ofNat 64 sb := (hr18 .x21 (by decide)).trans ((hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans ((hr14 .x21 (by decide)).trans ((hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans hx21_6)))))))))))
  have h18_x22 : s18.getReg .x22 = BitVec.ofNat 64 tb := (hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans ((hr16 .x22 (by decide)).trans ((hr15 .x22 (by decide)).trans ((hr14 .x22 (by decide)).trans ((hr13 .x22 (by decide)).trans ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hx22_7))))))))))
  have h18_x23 : s18.getReg .x23 = BitVec.ofNat 64 eBase := (hr18 .x23 (by decide)).trans ((hr17 .x23 (by decide)).trans ((hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans ((hr13 .x23 (by decide)).trans ((hr12 .x23 (by decide)).trans ((hr11 .x23 (by decide)).trans hx23_10)))))))
  have h18_x24 : s18.getReg .x24 = BitVec.ofNat 64 mBase := (hr18 .x24 (by decide)).trans ((hr17 .x24 (by decide)).trans ((hr16 .x24 (by decide)).trans hx24_15))
  have h18_x25 : s18.getReg .x25 = 99#64 := (hr18 .x25 (by decide)).trans ((hr17 .x25 (by decide)).trans hx25_16)
  have h18_x26 : s18.getReg .x26 = 100#64 := (hr18 .x26 (by decide)).trans hx26_17
  have hm18_s : s18.mem = s.mem := by simp [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  -- 18..22: bi_zero(tb[28], 2*L)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := s18) (idx := 18) (rd := .x10) (val := 28#64) (by omega) hpc18 dec_18 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 19) (rd := .x10) (val := BitVec.ofNat 64 (28 * (8 * L))) (by omega) hpcz1 dec_19 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans h18_x18, show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 20) (rd := .x10) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpcz2 dec_20 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans h18_x22), hx10_z2, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 21) (rd := .x11) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcz3 dec_21 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans h18_x9)), hL30]; rfl) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 22) (target := lbl_bi_zero) (by omega) hpcz4 dec_22 (pc_jal_fwd (idx := 22) (target := lbl_bi_zero) (off := 276) (by decide) (by decide)) (by decide)
  obtain ⟨tz, rtz, hpctz, hregtz, hmemtz, htz_zero⟩ :=
    run_bi_zero htz_buf (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have htz_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → tz.getReg r = s18.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregtz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans (hrz1 r hn.2.1)))))
  -- 23..27: bi_zero(tb[30], L)
  obtain ⟨o1, ro1, hpco1, hmo1, hx10_o1, hro1⟩ := step_alu_ex (regions := regions) (s := tz) (idx := 23) (rd := .x10) (val := 30#64) (by omega) hpctz dec_23 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨o2, ro2, hpco2, hmo2, hx10_o2, hro2⟩ := step_alu_ex (regions := regions) (s := o1) (idx := 24) (rd := .x10) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpco1 dec_24 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_o1, (hro1 .x18 (by decide)).trans ((htz_cs .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18_x18), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨o3, ro3, hpco3, hmo3, hx10_o3, hro3⟩ := step_alu_ex (regions := regions) (s := o2) (idx := 25) (rd := .x10) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpco2 dec_25 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hro2 .x22 (by decide)).trans ((hro1 .x22 (by decide)).trans ((htz_cs .x22 (by simp [IsCalleeSaved]) (by decide)).trans h18_x22)), hx10_o2, bv64_add]) (by decide)
  obtain ⟨o4, ro4, hpco4, hmo4, hx11_o4, hro4⟩ := step_alu_ex (regions := regions) (s := o3) (idx := 26) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpco3 dec_26 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hro3 .x9 (by decide)).trans ((hro2 .x9 (by decide)).trans ((hro1 .x9 (by decide)).trans ((htz_cs .x9 (by simp [IsCalleeSaved]) (by decide)).trans h18_x9))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨o5, ro5, hpco5, hmo5, hx1_o5, hro5⟩ := step_jal_ex (regions := regions) (s := o4) (idx := 27) (target := lbl_bi_zero) (by omega) hpco4 dec_27 (pc_jal_fwd (idx := 27) (target := lbl_bi_zero) (off := 256) (by decide) (by decide)) (by decide)
  obtain ⟨to1, rto1, hpcto1, hregto1, hmemto1, hto1_zero⟩ :=
    run_bi_zero hto_buf (by omega) (by omega) hpco5 hx1_o5
      ((hro5 .x10 (by decide)).trans ((hro4 .x10 (by decide)).trans hx10_o3))
      ((hro5 .x11 (by decide)).trans hx11_o4)
  have hto_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → to1.getReg r = s18.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregto1 r hn.1).trans ((hro5 r h1).trans ((hro4 r hn.2.2).trans ((hro3 r hn.2.1).trans ((hro2 r hn.2.1).trans ((hro1 r hn.2.1).trans (htz_cs r hr h1))))))
  -- 28..32: SD (tb + 30*(8*L)) 1
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_alu_ex (regions := regions) (s := to1) (idx := 28) (rd := .x5) (val := 30#64) (by omega) hpcto1 dec_28 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 29) (rd := .x5) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpcf1 dec_29 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_f1, (hrf1 .x18 (by decide)).trans ((hto_cs .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18_x18), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx5_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 30) (rd := .x5) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpcf2 dec_30 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans ((hto_cs .x22 (by simp [IsCalleeSaved]) (by decide)).trans h18_x22)), hx5_f2, bv64_add]) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx6_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 31) (rd := .x6) (val := 1#64) (by omega) hpcf3 dec_31 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨sf, rff, hpcsf, hwrf, hfrf, hrff⟩ := step_sd_ex (regions := regions) (s := f4) (idx := 32) (addr := tb + 30 * (8 * L)) (by omega) hpcf4 dec_32
    (by rw [(hrf4 .x5 (by decide)).trans hx5_f3, sext12_zero, BitVec.add_zero]) hto_w0.1 hto_w0.2.1 hto_w0.2.2
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s18.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrff r).trans ((hrf4 r hn.2).trans ((hrf3 r hn.1).trans ((hrf2 r hn.1).trans ((hrf1 r hn.1).trans (hto_cs r hr h1)))))
  have htz_sf : getU sf (tb + 28 * (8 * L)) (2 * L) = 0 := by
    rw [getU_congr (s := tz) (s' := sf) fun l hl => by
          rw [hfrf _ (by omega) (by omega),
              show rdW f4 (tb + 28 * (8 * L) + 8 * l) = rdW to1 (tb + 28 * (8 * L) + 8 * l) by simp only [rdW, MachineState.getMem, hmf4, hmf3, hmf2, hmf1],
              hmemto1 (tb + 28 * (8 * L) + 8 * l) (by omega) (Or.inl (by omega))]
          simp only [rdW, MachineState.getMem, hmo5, hmo4, hmo3, hmo2, hmo1]]
    exact htz_zero
  have htz_sf_L : getU sf (tb + 28 * (8 * L)) L = 0 :=
    (getU_eq_zero_iff sf _ L).mpr fun l hl => (getU_eq_zero_iff sf _ (2 * L)).mp htz_sf l (by omega)
  have hto_sf : getU sf (tb + 30 * (8 * L)) L = 1 := by
    rw [show getU sf (tb + 30 * (8 * L)) L =
        ∑ k ∈ Finset.range ((L - 1) + 1), (rdW sf (tb + 30 * (8 * L) + 8 * k)).toNat * 2 ^ (64 * k) by
          unfold getU; rw [show Finset.range L = Finset.range ((L - 1) + 1) by congr 1; omega]]
    rw [Finset.sum_range_succ']
    have h0 : (rdW sf (tb + 30 * (8 * L) + 8 * 0)).toNat * 2 ^ (64 * 0) = 1 := by
      simp [hwrf, hx6_f4]
    have hrest : ∑ k ∈ Finset.range (L - 1), (rdW sf (tb + 30 * (8 * L) + 8 * (k + 1))).toNat * 2 ^ (64 * (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk' := Finset.mem_range.mp hk
        have hzk : rdW sf (tb + 30 * (8 * L) + 8 * (k + 1)) = 0#64 := by
          rw [hfrf _ (by omega) (by omega),
              show rdW f4 (tb + 30 * (8 * L) + 8 * (k + 1)) = rdW to1 (tb + 30 * (8 * L) + 8 * (k + 1)) by simp only [rdW, MachineState.getMem, hmf4, hmf3, hmf2, hmf1]]
          exact (getU_eq_zero_iff to1 _ L).mp hto1_zero (k + 1) (by omega)
        simp [hzk]
    omega
  have hmem_s_sf : MemExcept s sf (fun a => InRange a (tb + 28 * (8 * L)) (tb + 31 * (8 * L))) :=
    (MemExcept.of_mem_eq hm18_s _).trans ((MemExcept.of_mem_eq (by simp [hmz5, hmz4, hmz3, hmz2, hmz1]) _).trans
      ((MemExcept.of_memOnlyIn hmemtz fun a h1 h2 => ⟨by omega, by omega⟩).trans
      ((MemExcept.of_mem_eq (by simp [hmo5, hmo4, hmo3, hmo2, hmo1]) _).trans
      ((MemExcept.of_memOnlyIn hmemto1 fun a h1 h2 => ⟨by omega, by omega⟩).trans
      ((MemExcept.of_mem_eq (by simp [hmf4, hmf3, hmf2, hmf1]) _).trans
        (fun a ha hn => hfrf a ha (by simp only [InRange] at hn; omega)))))))
  have r_all := (((GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo (r4.thenDo (r5.thenDo (r6.thenDo (r7.thenDo (r8.thenDo (r9.thenDo (r10.thenDo (r11.thenDo (r12.thenDo (r13.thenDo (r14.thenDo (r15.thenDo (r16.thenDo (r17.thenDo r18)))))))))))))))))).thenDo
    ((GuardedRunsLe.of_exact (rz1.thenDo (rz2.thenDo (rz3.thenDo (rz4.thenDo rz5))))).thenDo rtz)).thenDo
    ((GuardedRunsLe.of_exact (ro1.thenDo (ro2.thenDo (ro3.thenDo (ro4.thenDo ro5))))).thenDo rto1)).thenDo
    (GuardedRunsLe.of_exact (rf1.thenDo (rf2.thenDo (rf3.thenDo (rf4.thenDo rff)))))
  exact ⟨sf, r_all.mono (by omega) (by simp only [instructionCycles]; omega), hpcsf, hmem_s_sf,
    (hcs_sf .x8 (by simp [IsCalleeSaved]) (by decide)).trans h18_x8,
    (hcs_sf .x9 (by simp [IsCalleeSaved]) (by decide)).trans h18_x9,
    (hcs_sf .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18_x18,
    (hcs_sf .x19 (by simp [IsCalleeSaved]) (by decide)).trans h18_x19,
    (hcs_sf .x20 (by simp [IsCalleeSaved]) (by decide)).trans h18_x20,
    (hcs_sf .x21 (by simp [IsCalleeSaved]) (by decide)).trans h18_x21,
    (hcs_sf .x22 (by simp [IsCalleeSaved]) (by decide)).trans h18_x22,
    (hcs_sf .x23 (by simp [IsCalleeSaved]) (by decide)).trans h18_x23,
    (hcs_sf .x24 (by simp [IsCalleeSaved]) (by decide)).trans h18_x24,
    (hcs_sf .x25 (by simp [IsCalleeSaved]) (by decide)).trans h18_x25,
    (hcs_sf .x26 (by simp [IsCalleeSaved]) (by decide)).trans h18_x26,
    (hcs_sf .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27_18,
    by unfold getS; rw [htz_sf_L]; simp,
    by unfold getS; rw [htz_sf]; simp,
    by unfold getS; rw [hto_sf, hL30]; norm_num⟩

/-- Any basis whose row squared norms are at most `2^108` satisfies `EntriesFit 63`
(both row-major and transposed). -/
theorem entriesFit_63_of_rowSqQ_le {k : Nat} (B : Fin k → Fin k → Int)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) :
    EntriesFit 63 (fun i j => B j i) := by
  intro i j
  have hsq : ((B j i : Int) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 108 := by
    have hmem : ((B j i : Int) : ℚ) ^ 2 ≤ ∑ c : Fin k, ((B j c : Int) : ℚ) ^ 2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg ((B j c : Int) : ℚ)) (Finset.mem_univ i)
    have hr := hrows j.val j.isLt
    rw [rowSqQ_eq_sum] at hr
    exact le_trans hmem hr
  have hlt : ((B j i : Int) : ℚ) ^ 2 < ((2 ^ 63 : Nat) : ℚ) ^ 2 := by
    calc ((B j i : Int) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 108 := hsq
      _ < ((2 ^ 63 : Nat) : ℚ) ^ 2 := by norm_num
  have habs : ((B j i).natAbs : ℚ) < ((2 ^ 63 : Nat) : ℚ) := by
    have h1 : ((B j i).natAbs : ℚ) ^ 2 = ((B j i : Int) : ℚ) ^ 2 := by
      have h0 : (((B j i).natAbs ^ 2 : Nat) : Int) = (B j i) ^ 2 := Int.natAbs_sq (B j i)
      have := congrArg (Int.cast (R := ℚ)) h0
      simpa using this
    nlinarith [Nat.cast_nonneg (α := ℚ) (B j i).natAbs]
  exact_mod_cast habs

/-! ## 9. Concrete Transpose (`33..52`) and Opcode Dispatch (`2756..2772`) -/

theorem aeps_transpose_inner {regions : MemoryRegions} {bBase k : Nat}
    (hb : BufOk regions bBase (k * k) true) (hk33 : k ≤ 33) (s : State) :
    ∀ (rem i j : Nat) (st : State),
      i < k → i < j → j + rem = k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_tr_j) →
      st.getReg .x5 = BitVec.ofNat 64 i →
      st.getReg .x6 = BitVec.ofNat 64 j →
      st.getReg .x8 = BitVec.ofNat 64 k →
      st.getReg .x19 = BitVec.ofNat 64 bBase →
      st.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      (∀ r c : Fin k,
        readB st bBase k r c =
          if (r.val < i ∧ c.val < k) ∨ (r.val = i ∧ c.val < j ∧ i < c.val) ∨
             (c.val < i ∧ r.val < k) ∨ (c.val = i ∧ r.val < j ∧ i < r.val)
          then readB s bBase k c r else readB s bBase k r c) →
      ∃ (sf : State) (cy : Nat),
        GuardedRunsLe regions st sf cy cy ∧
        cy ≤ 1 + 17 * rem ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_tr_inext) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x5 → r ≠ .x6 → sf.getReg r = st.getReg r) ∧
        sf.getReg .x5 = BitVec.ofNat 64 i ∧
        MemExcept st sf (fun a => InRange a bBase (bBase + 8 * k * k)) ∧
        (∀ r c : Fin k,
          readB sf bBase k r c =
            if (r.val ≤ i ∧ c.val < k) ∨ (c.val ≤ i ∧ r.val < k)
            then readB s bBase k c r else readB s bBase k r c) := by
  have hb_lt : bBase + 8 * (k * k) ≤ 2 ^ 64 := by have := hb.lt_pow64; omega
  have hword_ij : ∀ i j, i < k → j < k →
      bBase + (i * (8 * k) + 8 * j) + 8 ≤ MEMORY_BYTES ∧
      (bBase + (i * (8 * k) + 8 * j)) % 8 = 0 ∧
      regions.permits image (bBase + (i * (8 * k) + 8 * j)) 8 true = true ∧
      regions.permits image (bBase + (i * (8 * k) + 8 * j)) 8 false = true := fun i j hi hj => by
    have hw := hb.word (show i * k + j < k * k by nlinarith)
    have hwr := hb.toRead.word (show i * k + j < k * k by nlinarith)
    have heq : bBase + 8 * (i * k + j) = bBase + (i * (8 * k) + 8 * j) := by ring
    rw [heq] at hw hwr
    exact ⟨hw.1, hw.2.1, hw.2.2, hwr.2.2⟩
  intro rem; induction rem with
  | zero =>
    intro i j st hi hij hjk hpcst hx5 hx6 hx8s hx19s hx27s hBinv
    have hjeq : j = k := by omega
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := st) (idx := 36) (target := lbl_tr_inext) (by omega) hpcst dec_36 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6, hx8s, hjeq, bv64_slt_of_lt (by omega) (by omega)]; simp only [lt_self_iff_false, decide_false, ↓reduceIte, hpcst]
          rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
          exact congrArg st.setPC (pc_branch_fwd (idx := 36) (target := lbl_tr_inext) (off := 60) (by decide) (by decide)))
    refine ⟨sf, 1, GuardedRunsLe.of_exact rf, by omega, hpcf, fun r _ _ _ => hrf r, (hrf .x5).trans hx5,
      MemExcept.of_mem_eq hmf _, fun r c => ?_⟩
    rw [readB_of_mem_eq hmf, hBinv r c]
    by_cases hcond : (r.val ≤ i ∧ c.val < k) ∨ (c.val ≤ i ∧ r.val < k)
    · rw [ite_eq_left hcond]
      by_cases hdiag : r.val = i ∧ c.val = i
      · have : r = c := Fin.ext (by omega); subst this; split_ifs <;> rfl
      · rw [ite_eq_left (by rcases hcond with ⟨h1, h2⟩|⟨h1, h2⟩ <;> rcases Nat.lt_or_eq_of_le h1 with hlt|heq <;> omega)]
    · rw [ite_eq_right hcond, ite_eq_right (by omega)]
  | succ rem ih =>
    intro i j st hi hij hjk hpcst hx5 hx6 hx8s hx19s hx27s hBinv
    have hjk_lt : j < k := by omega
    have hwij := hword_ij i j hi hjk_lt
    have hwji := hword_ij j i hjk_lt hi
    let a_ij := bBase + (i * (8 * k) + 8 * j)
    let a_ji := bBase + (j * (8 * k) + 8 * i)
    have hdisj_addr : a_ij + 8 ≤ a_ji ∨ a_ji + 8 ≤ a_ij := by
      have h1 : (bBase + 8 * (i * k + j)) ≠ (bBase + 8 * (j * k + i)) := by
        intro h; have : i * k + j = j * k + i := by omega
        nlinarith
      have h2 : bBase + 8 * (i * k + j) = a_ij := by dsimp [a_ij]; ring
      have h3 : bBase + 8 * (j * k + i) = a_ji := by dsimp [a_ji]; ring
      omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := st) (idx := 36) (target := 37) (by omega) hpcst dec_36 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6, hx8s, bv64_slt_of_lt (by omega) (by omega)]; simp only [decide_eq_true hjk_lt, Bool.true_eq_false, ↓reduceIte, hpcst]; rfl)
    obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 37) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpct1 dec_37 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt1 .x5).trans hx5, (hrt1 .x27).trans hx27s, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 38) (rd := .x28) (val := BitVec.ofNat 64 (8 * j)) (by omega) hpct2 dec_38 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6)]; congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega : j < 2 ^ 64)]; omega) (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 39) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k) + 8 * j)) (by omega) hpct3 dec_39 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt3 .x7 (by decide)).trans hx7_2, hx28_3, bv64_add]) (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 40) (rd := .x7) (val := BitVec.ofNat 64 a_ij) (by omega) hpct4 dec_40 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt4 .x19 (by decide)).trans ((hrt3 .x19 (by decide)).trans ((hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hx19s))), hx7_4, bv64_add]) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx28_6, hrt6⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 41) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k))) (by omega) hpct5 dec_41 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt5 .x6 (by decide)).trans ((hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6)))), (hrt5 .x27 (by decide)).trans ((hrt4 .x27 (by decide)).trans ((hrt3 .x27 (by decide)).trans ((hrt2 .x27 (by decide)).trans ((hrt1 .x27).trans hx27s)))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 42) (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpct6 dec_42 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5)))))]
          congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega : i < 2 ^ 64)]; omega) (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hx28_8, hrt8⟩ := step_alu_ex (regions := regions) (s := t7) (idx := 43) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k) + 8 * i)) (by omega) hpct7 dec_43 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt7 .x28 (by decide)).trans hx28_6, hx29_7, bv64_add]) (by decide)
    obtain ⟨t9, rt9, hpct9, hmt9, hx28_9, hrt9⟩ := step_alu_ex (regions := regions) (s := t8) (idx := 44) (rd := .x28) (val := BitVec.ofNat 64 a_ji) (by omega) hpct8 dec_44 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt8 .x19 (by decide)).trans ((hrt7 .x19 (by decide)).trans ((hrt6 .x19 (by decide)).trans ((hrt5 .x19 (by decide)).trans ((hrt4 .x19 (by decide)).trans ((hrt3 .x19 (by decide)).trans ((hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hx19s))))))), hx28_8, bv64_add]) (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hx29_10, hrt10⟩ := step_ld_ex (regions := regions) (s := t9) (idx := 45) (addr := a_ij) (by omega) hpct9 dec_45
      (by rw [(hrt9 .x7 (by decide)).trans ((hrt8 .x7 (by decide)).trans ((hrt7 .x7 (by decide)).trans ((hrt6 .x7 (by decide)).trans hx7_5))), sext12_zero, BitVec.add_zero]) hwij.1 hwij.2.1 hwij.2.2.2 (by decide)
    obtain ⟨t11, rt11, hpct11, hmt11, hx30_11, hrt11⟩ := step_ld_ex (regions := regions) (s := t10) (idx := 46) (addr := a_ji) (by omega) hpct10 dec_46
      (by rw [(hrt10 .x28 (by decide)).trans hx28_9, sext12_zero, BitVec.add_zero]) hwji.1 hwji.2.1 hwji.2.2.2 (by decide)
    obtain ⟨t12, rt12, hpct12, hwr12, hfr12, hrt12⟩ := step_sd_ex (regions := regions) (s := t11) (idx := 47) (addr := a_ij) (by omega) hpct11 dec_47
      (by rw [(hrt11 .x7 (by decide)).trans ((hrt10 .x7 (by decide)).trans ((hrt9 .x7 (by decide)).trans ((hrt8 .x7 (by decide)).trans ((hrt7 .x7 (by decide)).trans ((hrt6 .x7 (by decide)).trans hx7_5))))), sext12_zero, BitVec.add_zero]) hwij.1 hwij.2.1 hwij.2.2.1
    obtain ⟨t13, rt13, hpct13, hwr13, hfr13, hrt13⟩ := step_sd_ex (regions := regions) (s := t12) (idx := 48) (addr := a_ji) (by omega) hpct12 dec_48
      (by rw [(hrt12 .x28).trans ((hrt11 .x28 (by decide)).trans ((hrt10 .x28 (by decide)).trans hx28_9)), sext12_zero, BitVec.add_zero]) hwji.1 hwji.2.1 hwji.2.2.1
    obtain ⟨t14, rt14, hpct14, hmt14, hx6_14, hrt14⟩ := step_alu_ex (regions := regions) (s := t13) (idx := 49) (rd := .x6) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpct13 dec_49 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrt13 .x6).trans ((hrt12 .x6).trans ((hrt11 .x6 (by decide)).trans ((hrt10 .x6 (by decide)).trans ((hrt9 .x6 (by decide)).trans ((hrt8 .x6 (by decide)).trans ((hrt7 .x6 (by decide)).trans ((hrt6 .x6 (by decide)).trans ((hrt5 .x6 (by decide)).trans ((hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6)))))))))))), sext12_one, bv64_add]) (by decide)
    obtain ⟨t15, rt15, hpct15, hmt15, hrt15⟩ := step_j_ex (regions := regions) (s := t14) (idx := 50) (target := lbl_tr_j) (by omega) hpct14 dec_50 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by decide))
    have hmt9_st : t9.mem = st.mem := by simp [hmt9, hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
    have hmem_step : MemExcept st t15 (fun a => InRange a bBase (bBase + 8 * k * k)) := fun a ha hn => by
      have ha_ij_in : InRange a_ij bBase (bBase + 8 * k * k) := ⟨by dsimp [a_ij]; omega, by dsimp [a_ij]; nlinarith⟩
      have ha_ji_in : InRange a_ji bBase (bBase + 8 * k * k) := ⟨by dsimp [a_ji]; omega, by dsimp [a_ji]; nlinarith⟩
      rw [show rdW t15 a = rdW t13 a by simp only [rdW, MachineState.getMem, hmt15, hmt14],
          hfr13 a ha (fun heq => hn (heq ▸ ha_ji_in)),
          hfr12 a ha (fun heq => hn (heq ▸ ha_ij_in))]
      simp only [rdW, MachineState.getMem, hmt11, hmt10, hmt9_st]
    have hreg_step : ∀ r, IsCalleeSaved r → r ≠ .x5 → r ≠ .x6 → t15.getReg r = st.getReg r := fun r hr h5 h6 => by
      have hn : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrt15 r).trans ((hrt14 r h6).trans ((hrt13 r).trans ((hrt12 r).trans ((hrt11 r hn.2.2.2).trans ((hrt10 r hn.2.2.1).trans ((hrt9 r hn.2.1).trans ((hrt8 r hn.2.1).trans ((hrt7 r hn.2.2.1).trans ((hrt6 r hn.2.1).trans ((hrt5 r hn.1).trans ((hrt4 r hn.1).trans ((hrt3 r hn.2.1).trans ((hrt2 r hn.1).trans (hrt1 r))))))))))))))
    have hB_t15 : ∀ r c : Fin k,
        readB t15 bBase k r c =
          if (r.val < i ∧ c.val < k) ∨ (r.val = i ∧ c.val < j + 1 ∧ i < c.val) ∨
             (c.val < i ∧ r.val < k) ∨ (c.val = i ∧ r.val < j + 1 ∧ i < r.val)
          then readB s bBase k c r else readB s bBase k r c := fun r c => by
      by_cases h1 : r.val = i ∧ c.val = j
      · have haddr_eq : bAddr bBase k r.val c.val = a_ij := by dsimp [bAddr, a_ij]; rw [h1.1, h1.2]
        have hval : rdW t15 a_ij = rdW st a_ji := by
          rw [show rdW t15 a_ij = rdW t13 a_ij by simp only [rdW, MachineState.getMem, hmt15, hmt14],
              hfr13 a_ij (by dsimp [a_ij]; nlinarith) (by rcases hdisj_addr with h|h <;> omega),
              hwr12, hx30_11]
          simp only [rdW, MachineState.getMem, hmt10, hmt9_st]
        change (rdW t15 (bAddr bBase k r.val c.val)).toInt = _
        rw [haddr_eq, hval, ite_eq_left (by omega)]
        have hji := hBinv c r
        have hne_ji : ¬((c.val < i ∧ r.val < k) ∨ (c.val = i ∧ r.val < j ∧ i < r.val) ∨ (r.val < i ∧ c.val < k) ∨ (r.val = i ∧ c.val < j ∧ i < c.val)) := by omega
        rw [ite_eq_right hne_ji] at hji
        have ha_eq : bAddr bBase k c.val r.val = a_ji := by dsimp [bAddr, a_ji]; rw [h1.1, h1.2]
        simpa [readB, ha_eq] using hji
      · by_cases h2 : r.val = j ∧ c.val = i
        · have haddr_eq : bAddr bBase k r.val c.val = a_ji := by dsimp [bAddr, a_ji]; rw [h2.1, h2.2]
          have hval : rdW t15 a_ji = rdW st a_ij := by
            rw [show rdW t15 a_ji = rdW t13 a_ji by simp only [rdW, MachineState.getMem, hmt15, hmt14],
                hwr13, (hrt12 .x29).trans ((hrt11 .x29 (by decide)).trans hx29_10)]
            simp only [rdW, MachineState.getMem, hmt9_st]
          change (rdW t15 (bAddr bBase k r.val c.val)).toInt = _
          rw [haddr_eq, hval, ite_eq_left (by omega)]
          have hij' := hBinv c r
          have hne_ij : ¬((c.val < i ∧ r.val < k) ∨ (c.val = i ∧ r.val < j ∧ i < r.val) ∨ (r.val < i ∧ c.val < k) ∨ (r.val = i ∧ c.val < j ∧ i < c.val)) := by omega
          rw [ite_eq_right hne_ij] at hij'
          have ha_eq : bAddr bBase k c.val r.val = a_ij := by dsimp [bAddr, a_ij]; rw [h2.1, h2.2]
          simpa [readB, ha_eq] using hij'
        · have hne1 : bAddr bBase k r.val c.val ≠ a_ij := by
            dsimp [bAddr, a_ij]; intro h
            have : r.val * k + c.val = i * k + j := by nlinarith
            rcases lt_trichotomy r.val i with hlt | heq | hgt
            · nlinarith [c.isLt]
            · rw [heq] at this; exact h1 ⟨heq, by omega⟩
            · nlinarith [hjk_lt]
          have hne2 : bAddr bBase k r.val c.val ≠ a_ji := by
            dsimp [bAddr, a_ji]; intro h
            have : r.val * k + c.val = j * k + i := by nlinarith
            rcases lt_trichotomy r.val j with hlt | heq | hgt
            · nlinarith [c.isLt]
            · rw [heq] at this; exact h2 ⟨heq, by omega⟩
            · nlinarith [hi]
          have hrc_lt : bAddr bBase k r.val c.val < 2 ^ 64 := by
            have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt; omega
          have hkeep : rdW t15 (bAddr bBase k r.val c.val) = rdW st (bAddr bBase k r.val c.val) := by
            rw [show rdW t15 (bAddr bBase k r.val c.val) = rdW t13 (bAddr bBase k r.val c.val) by simp only [rdW, MachineState.getMem, hmt15, hmt14],
                hfr13 _ hrc_lt hne2, hfr12 _ hrc_lt hne1]
            simp only [rdW, MachineState.getMem, hmt11, hmt10, hmt9_st]
          change (rdW t15 (bAddr bBase k r.val c.val)).toInt = _
          rw [hkeep]
          have hprev := hBinv r c
          change (rdW st (bAddr bBase k r.val c.val)).toInt = _ at hprev
          rw [hprev]; congr 1; apply propext; omega
    obtain ⟨sf, cy_r, rrf, hcy_r, hpcf, hregf, hx5f, hmemf, hBf⟩ := ih i (j + 1) t15 hi (by omega) (by omega) hpct15
      ((hrt15 .x5).trans ((hrt14 .x5 (by decide)).trans ((hrt13 .x5).trans ((hrt12 .x5).trans ((hrt11 .x5 (by decide)).trans ((hrt10 .x5 (by decide)).trans ((hrt9 .x5 (by decide)).trans ((hrt8 .x5 (by decide)).trans ((hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5)))))))))))))))
      ((hrt15 .x6).trans hx6_14)
      (hreg_step .x8 (by simp [IsCalleeSaved]) (by decide) (by decide) |>.trans hx8s)
      (hreg_step .x19 (by simp [IsCalleeSaved]) (by decide) (by decide) |>.trans hx19s)
      (hreg_step .x27 (by simp [IsCalleeSaved]) (by decide) (by decide) |>.trans hx27s)
      hB_t15
    exact ⟨sf, 17 + cy_r, ((GuardedRunsLe.of_exact (rt1.thenDo (rt2.thenDo (rt3.thenDo (rt4.thenDo (rt5.thenDo (rt6.thenDo (rt7.thenDo (rt8.thenDo (rt9.thenDo (rt10.thenDo (rt11.thenDo (rt12.thenDo (rt13.thenDo (rt14.thenDo rt15))))))))))))))).thenDo rrf).mono (by omega) (by simp only [instructionCycles]; omega),
      by omega, hpcf, fun r hr h5 h6 => (hregf r hr h5 h6).trans (hreg_step r hr h5 h6),
      hx5f, hmem_step.trans hmemf, hBf⟩

/-- Concrete in-place matrix transpose (`33..52`): swaps `B[i][j]` and `B[j][i]` for all
`0 ≤ i < j < k`, preserving `readB` determinant/row-lattice equivalence and all callee-saved
registers, and leaving memory outside `[bBase, bBase + 8*k*k)` untouched. -/
theorem aeps_transpose {regions : MemoryRegions} {bBase k : Nat}
    (hb : BufOk regions bBase (k * k) true) (hk33 : k ≤ 33) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 33))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k)) :
    ∃ (sf : State) (cy : Nat),
      GuardedRunsLe regions s sf cy cy ∧
      cy ≤ 2 + k * (5 + 17 * k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_tr_done) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => InRange a bBase (bBase + 8 * k * k)) ∧
      (∀ r c : Fin k, readB sf bBase k r c = readB s bBase k c r) := by
  -- 33: ADDI x5 x0 0 (i := 0)
  obtain ⟨s0, r0, hpc0, hm0, hx5_0, hr0⟩ := step_alu_ex (regions := regions) (s := s) (idx := 33) (rd := .x5) (val := 0#64) (by omega) hpc dec_33 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  -- Outer loop `34..52`: iterate `i = 0..k-1`
  have houter : ∀ (rem i : Nat) (st : State),
      i + rem = k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_tr_i) →
      st.getReg .x5 = BitVec.ofNat 64 i →
      st.getReg .x8 = BitVec.ofNat 64 k →
      st.getReg .x19 = BitVec.ofNat 64 bBase →
      st.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      (∀ r c : Fin k,
        readB st bBase k r c =
          if (r.val < i ∧ c.val < k) ∨ (c.val < i ∧ r.val < k)
          then readB s bBase k c r else readB s bBase k r c) →
      ∃ (sf : State) (cy : Nat),
        GuardedRunsLe regions st sf cy cy ∧
        cy ≤ 1 + rem * (5 + 17 * k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_tr_done) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x5 → r ≠ .x6 → sf.getReg r = st.getReg r) ∧
        MemExcept st sf (fun a => InRange a bBase (bBase + 8 * k * k)) ∧
        (∀ r c : Fin k, readB sf bBase k r c = readB s bBase k c r) := by
    intro rem; induction rem with
    | zero =>
      intro i st hi hpcst hx5 hx8s _ _ hBinv
      have hieq : i = k := by omega
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := st) (idx := 34) (target := lbl_tr_done) (by omega) hpcst dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5, hx8s, hieq, bv64_slt_of_lt (by omega) (by omega)]; simp only [lt_self_iff_false, decide_false, ↓reduceIte, hpcst]
            rw [show (76 : BitVec 13) = BitVec.ofNat 13 76 from rfl]
            exact congrArg st.setPC (pc_branch_fwd (idx := 34) (target := lbl_tr_done) (off := 76) (by decide) (by decide)))
      exact ⟨sf, 1, GuardedRunsLe.of_exact rf, by omega, hpcf, fun r _ _ _ => hrf r, MemExcept.of_mem_eq hmf _,
        fun r c => by rw [readB_of_mem_eq hmf, hBinv r c, ite_eq_left (Or.inl ⟨by omega, c.isLt⟩)]⟩
    | succ rem ih =>
      intro i st hi hpcst hx5 hx8s hx19s hx27s hBinv
      have hik : i < k := by omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := st) (idx := 34) (target := 35) (by omega) hpcst dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5, hx8s, bv64_slt_of_lt (by omega) (by omega)]; simp only [decide_eq_true hik, Bool.true_eq_false, ↓reduceIte, hpcst]; rfl)
      obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 35) (rd := .x6) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpct1 dec_35 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrt1 .x5).trans hx5, sext12_one, bv64_add]) (by decide)
      obtain ⟨mi, cy_i, rmi, hcy_i, hpcmi, hregmi, hx5mi, hmemmi, hBmi⟩ :=
        aeps_transpose_inner hb hk33 s (k - (i + 1)) i (i + 1) t2 hik (by omega) (by omega) hpct2
          ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5)) hx6_2
          ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hx8s))
          ((hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hx19s))
          ((hrt2 .x27 (by decide)).trans ((hrt1 .x27).trans hx27s))
          (fun r c => by
            rw [readB_of_mem_eq (hmt2.trans hmt1), hBinv r c]; congr 1; apply propext; omega)
      obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := mi) (idx := 51) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcmi dec_51 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [hx5mi, sext12_one, bv64_add]) (by decide)
      obtain ⟨n2, rn2, hpcn2, hmn2, hrn2⟩ := step_j_ex (regions := regions) (s := n1) (idx := 52) (target := lbl_tr_i) (by omega) hpcn1 dec_52 (pc_jal_bwd (off := 2097080) (by decide) (by decide) (by omega) (by decide))
      obtain ⟨sf, cy_r, rrf, hcy_r, hpcf, hregf, hmemf, hBf⟩ := ih (i + 1) n2 (by omega) hpcn2 ((hrn2 .x5).trans hx5_n1)
        ((hrn2 .x8).trans ((hrn1 .x8 (by decide)).trans ((hregmi .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hx8s)))))
        ((hrn2 .x19).trans ((hrn1 .x19 (by decide)).trans ((hregmi .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans ((hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hx19s)))))
        ((hrn2 .x27).trans ((hrn1 .x27 (by decide)).trans ((hregmi .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans ((hrt2 .x27 (by decide)).trans ((hrt1 .x27).trans hx27s)))))
        (fun r c => by
          rw [readB_of_mem_eq (hmn2.trans hmn1), hBmi r c]; congr 1; apply propext; omega)
      exact ⟨sf, 2 + cy_i + 2 + cy_r,
        ((((GuardedRunsLe.of_exact (rt1.thenDo rt2)).thenDo rmi).thenDo (GuardedRunsLe.of_exact (rn1.thenDo rn2))).thenDo rrf).mono (by omega) (by simp only [instructionCycles]; omega),
        by
          have hmul : k - (i + 1) ≤ k := by omega
          have h1 : 17 * (k - (i + 1)) ≤ 17 * k := Nat.mul_le_mul_left 17 hmul
          have h2 : (rem + 1) * (5 + 17 * k) = 5 + 17 * k + rem * (5 + 17 * k) := by ring
          omega,
        hpcf, fun r hr h5 h6 => (hregf r hr h5 h6).trans ((hrn2 r).trans ((hrn1 r h5).trans ((hregmi r hr h5 h6).trans ((hrt2 r h6).trans (hrt1 r))))),
        (MemExcept.of_mem_eq (hmt2.trans hmt1) _).trans (hmemmi.trans ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans hmemf)), hBf⟩
  obtain ⟨sf, cy, rcy, hcy, hpcf, hregf, hmemf, hBf⟩ := houter k 0 s0 (by omega) hpc0 hx5_0
    ((hr0 .x8 (by decide)).trans hx8) ((hr0 .x19 (by decide)).trans hx19) ((hr0 .x27 (by decide)).trans hx27)
    (fun r c => by simp [readB, rdW, MachineState.getMem, hm0])
  exact ⟨sf, 1 + cy, ((GuardedRunsLe.of_exact r0).thenDo rcy).mono (by omega) (by simp only [instructionCycles]; omega), by omega, hpcf,
    fun r hr => (hregf r hr (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      (hr0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)),
    (MemExcept.of_mem_eq hm0 _).trans hmemf, hBf⟩

/-- Concrete opcode fetch/unpack/dispatch (`2756..2772`):
loads `rem = sb[296]`, `ptr = sb[288]`, `w = *ptr`, writes `sb[288] := ptr + 8`,
`sb[296] := rem - 1`, `sb[264] := a`, `sb[272] := c`, and jumps to
`lbl_aeps_do_lll` (`2778`), `lbl_aeps_do_primal` (`2780`), or `lbl_aeps_do_dual` (`2773`). -/
theorem aeps_dispatch_op {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase ptr rem w : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hptr_ok : ptr + 8 ≤ MEMORY_BYTES ∧ ptr % 8 = 0 ∧ regions.permits image ptr 8 false = true)
    (hptr_lt : ptr + 8 ≤ 2 ^ 64)
    (hw_lt : w < 2 ^ 24)
    (hrem_lt : rem + 1 < 2 ^ 64)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h288 : rdW s (sb + 288) = BitVec.ofNat 64 ptr)
    (h296 : rdW s (sb + 296) = BitVec.ofNat 64 (rem + 1))
    (hw : rdW s ptr = BitVec.ofNat 64 w) :
    ∃ (sf : State) (cy : Nat),
      GuardedRunsLe regions s sf cy cy ∧
      cy ≤ 17 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (match decodeOp w with
        | .lll _ _ => lbl_aeps_do_lll
        | .primalSvp _ _ => lbl_aeps_do_primal
        | .dualSvp _ _ => lbl_aeps_do_dual)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => a = sb + 264 ∨ a = sb + 272 ∨ a = sb + 288 ∨ a = sb + 296) ∧
      rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
      rdW sf (sb + 296) = BitVec.ofNat 64 rem ∧
      rdW sf (sb + 264) = BitVec.ofNat 64 ((w / 256) % 256) ∧
      rdW sf (sb + 272) = BitVec.ofNat 64 (w % 256) := by
  have hh_lt := ctx.hhdr.lt_pow64
  have h264w := ctx.hhdr.slot (off := 33) (by decide)
  have h272w := ctx.hhdr.slot (off := 34) (by decide)
  have h288w := ctx.hhdr.slot (off := 36) (by decide)
  have h296w := ctx.hhdr.slot (off := 37) (by decide)
  have h288r := ctx.hhdr.slot (off := 36) (by decide)
  have h296r := ctx.hhdr.slot (off := 37) (by decide)
  have hrem_ne : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
    omega
  -- 2756..2763: load rem, ptr, w; update ptr+8 and rem-1
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2756) (addr := sb + 296) (by omega) hpc dec_2756
    (by rw [hx21, show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_sext12_nat (off := 296) (by decide)]) h296r.1 h296r.2.1 h296r.2.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2757) (target := 2758) (by omega) hpc1 dec_2757 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_1, h296, getReg_x0]; simp only [beq_iff_eq, hrem_ne, ↓reduceIte]; rw [hpc1, pc_add4])
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 2758) (addr := sb + 288) (by omega) hpc2 dec_2758
    (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21), show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_sext12_nat (off := 288) (by decide)]) h288r.1 h288r.2.1 h288r.2.2.2 (by decide)
  have hx6_val : s3.getReg .x6 = BitVec.ofNat 64 ptr := hx6_3.trans (by rw [show rdW s2 (sb + 288) = rdW s (sb + 288) by simp only [rdW, MachineState.getMem, hm2, hm1], h288])
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 2759) (addr := ptr) (by omega) hpc3 dec_2759
    (by rw [hx6_val, sext12_zero, BitVec.add_zero]) hptr_ok.1 hptr_ok.2.1 hptr_ok.2.2 (by decide)
  have hx7_val : s4.getReg .x7 = BitVec.ofNat 64 w := hx7_4.trans (by rw [show rdW s3 ptr = rdW s ptr by simp only [rdW, MachineState.getMem, hm3, hm2, hm1], hw])
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 2760) (rd := .x6) (val := BitVec.ofNat 64 (ptr + 8)) (by omega) hpc4 dec_2760 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr4 .x6 (by decide)).trans hx6_val, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (off := 8) (by decide)]) (by decide)
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5) (idx := 2761) (addr := sb + 288) (by omega) hpc5 dec_2761
    (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21)))), show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_sext12_nat (off := 288) (by decide)]) h288w.1 h288w.2.1 h288w.2.2.1
  have h_rem_dec : BitVec.ofNat 64 (rem + 1) + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 rem :=
    bv64_add_neg1 hrem_lt
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 2762) (rd := .x5) (val := BitVec.ofNat 64 rem) (by omega) hpc6 dec_2762 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr6 .x5).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h296))))), h_rem_dec]) (by decide)
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 2763) (addr := sb + 296) (by omega) hpc7 dec_2763
    (by rw [(hr7 .x21 (by decide)).trans ((hr6 .x21).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21)))))), show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_sext12_nat (off := 296) (by decide)]) h296w.1 h296w.2.1 h296w.2.2.1
  -- 2764..2769: unpack c, a, type; write sb[264] := a, sb[272] := c
  have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 w :=
    (hr8 .x7).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7).trans ((hr5 .x7 (by decide)).trans hx7_val)))
  have h_s9 : BitVec.ofNat 64 w &&& signExtend12 (255 : BitVec 12) = BitVec.ofNat 64 (w % 256) :=
    bv64_and255 (by omega)
  have h_s10 : BitVec.ofNat 64 w >>> BitVec.toNat (8 : BitVec 6) = BitVec.ofNat 64 (w / 256) :=
    bv64_shr8 (by omega)
  have h_s11 : BitVec.ofNat 64 (w / 256) &&& signExtend12 (255 : BitVec 12) = BitVec.ofNat 64 ((w / 256) % 256) :=
    bv64_and255 (by omega)
  have h_s12 : BitVec.ofNat 64 w >>> BitVec.toNat (16 : BitVec 6) = BitVec.ofNat 64 (w / 65536) :=
    bv64_shr16 (by omega)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 2764) (rd := .x10) (val := BitVec.ofNat 64 (w % 256)) (by omega) hpc8 dec_2764 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx7_8, h_s9]) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 2765) (rd := .x11) (val := BitVec.ofNat 64 (w / 256)) (by omega) hpc9 dec_2765 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr9 .x7 (by decide)).trans hx7_8, h_s10]) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 2766) (rd := .x11) (val := BitVec.ofNat 64 ((w / 256) % 256)) (by omega) hpc10 dec_2766 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx11_10, h_s11]) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 2767) (rd := .x12) (val := BitVec.ofNat 64 (w / 65536)) (by omega) hpc11 dec_2767 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)), h_s12]) (by decide)
  have hx21_12 : s12.getReg .x21 = BitVec.ofNat 64 sb :=
    (hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21)))))))))))
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12) (idx := 2768) (addr := sb + 264) (by omega) hpc12 dec_2768
    (by rw [hx21_12, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264w.1 h264w.2.1 h264w.2.2.1
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (regions := regions) (s := s13) (idx := 2769) (addr := sb + 272) (by omega) hpc13 dec_2769
    (by rw [(hr13 .x21).trans hx21_12, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272w.1 h272w.2.1 h272w.2.2.1
  have h14_x12 : s14.getReg .x12 = BitVec.ofNat 64 (w / 65536) := (hr14 .x12).trans ((hr13 .x12).trans hx12_12)
  have hmem_s14 : MemExcept s s14 (fun a => a = sb + 264 ∨ a = sb + 272 ∨ a = sb + 288 ∨ a = sb + 296) := fun a ha hn => by
    rw [hfr14 a ha (by omega), hfr13 a ha (by omega),
        show rdW s12 a = rdW s8 a by simp only [rdW, MachineState.getMem, hm12, hm11, hm10, hm9],
        hfr8 a ha (by omega),
        show rdW s7 a = rdW s6 a by simp only [rdW, MachineState.getMem, hm7],
        hfr6 a ha (by omega)]
    simp only [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]
  have hcs_s14 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s14.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hr14 r).trans ((hr13 r).trans ((hr12 r hn.2.2.2.2.2).trans ((hr11 r hn.2.2.2.2.1).trans ((hr10 r hn.2.2.2.2.1).trans ((hr9 r hn.2.2.2.1).trans ((hr8 r).trans ((hr7 r hn.1).trans ((hr6 r).trans ((hr5 r hn.2.1).trans ((hr4 r hn.2.2.1).trans ((hr3 r hn.2.1).trans ((hr2 r).trans (hr1 r hn.1)))))))))))))
  have h288_14 : rdW s14 (sb + 288) = BitVec.ofNat 64 (ptr + 8) := by
    rw [hfr14 _ (by omega) (by omega), hfr13 _ (by omega) (by omega),
        show rdW s12 (sb + 288) = rdW s8 (sb + 288) by simp only [rdW, MachineState.getMem, hm12, hm11, hm10, hm9],
        hfr8 _ (by omega) (by omega),
        show rdW s7 (sb + 288) = rdW s6 (sb + 288) by simp only [rdW, MachineState.getMem, hm7],
        hwr6, hx6_5]
  have h296_14 : rdW s14 (sb + 296) = BitVec.ofNat 64 rem := by
    rw [hfr14 _ (by omega) (by omega), hfr13 _ (by omega) (by omega),
        show rdW s12 (sb + 296) = rdW s8 (sb + 296) by simp only [rdW, MachineState.getMem, hm12, hm11, hm10, hm9],
        hwr8, hx5_7]
  have h264_14 : rdW s14 (sb + 264) = BitVec.ofNat 64 ((w / 256) % 256) := by
    rw [hfr14 _ (by omega) (by omega), hwr13, (hr12 .x11 (by decide)).trans hx11_11]
  have h272_14 : rdW s14 (sb + 272) = BitVec.ofNat 64 (w % 256) := by
    rw [hwr14, (hr13 .x10).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9)))]
  have r14_all := GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo (r4.thenDo (r5.thenDo (r6.thenDo (r7.thenDo (r8.thenDo (r9.thenDo (r10.thenDo (r11.thenDo (r12.thenDo (r13.thenDo r14)))))))))))))
  -- 2770..2772: branch on type = w / 65536
  have hshr : w >>> 16 = w / 65536 := Nat.shiftRight_eq_div_pow w 16
  by_cases ht0 : w / 65536 = 0
  · obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s14) (idx := 2770) (target := lbl_aeps_do_lll) (by omega) hpc14 dec_2770 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h14_x12, ht0, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpc14]
          rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
          exact congrArg s14.setPC (pc_branch_fwd (idx := 2770) (target := lbl_aeps_do_lll) (off := 32) (by decide) (by decide)))
    exact ⟨sf, 15, (r14_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by simp only [instructionCycles]; omega), by omega, by simpa [decodeOp, hshr, ht0] using hpcf,
      fun r hr h1 => (hrf r).trans (hcs_s14 r hr h1), hmem_s14.trans (MemExcept.of_mem_eq hmf _),
      by simpa [rdW, MachineState.getMem, hmf] using h288_14,
      by simpa [rdW, MachineState.getMem, hmf] using h296_14,
      by simpa [rdW, MachineState.getMem, hmf] using h264_14,
      by simpa [rdW, MachineState.getMem, hmf] using h272_14⟩
  · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := s14) (idx := 2770) (target := 2771) (by omega) hpc14 dec_2770 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h14_x12, getReg_x0]
          have hne : BitVec.ofNat 64 (w / 65536) ≠ 0#64 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; exact ht0 (by omega)
          simp only [beq_iff_eq, hne, ↓reduceIte]; rw [hpc14, pc_add4])
    obtain ⟨b2, rb2, hpcb2, hmb2, hx13_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 2771) (rd := .x13) (val := 1#64) (by omega) hpcb1 dec_2771 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
    by_cases ht1 : w / 65536 = 1
    · obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := b2) (idx := 2772) (target := lbl_aeps_do_primal) (by omega) hpcb2 dec_2772 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans h14_x12), ht1, hx13_b2]; simp only [beq_self_eq_true, ite_true, hpcb2]
            rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
            exact congrArg b2.setPC (pc_branch_fwd (idx := 2772) (target := lbl_aeps_do_primal) (off := 32) (by decide) (by decide)))
      have hmb : sf.mem = s14.mem := hmf.trans (hmb2.trans hmb1)
      exact ⟨sf, 17, (r14_all.thenDo (GuardedRunsLe.of_exact (rb1.thenDo (rb2.thenDo rf)))).mono (by omega) (by simp only [instructionCycles]; omega), by omega, by simpa [decodeOp, hshr, ht0, ht1] using hpcf,
        fun r hr h1 => (hrf r).trans ((hrb2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrb1 r).trans (hcs_s14 r hr h1))),
        hmem_s14.trans (MemExcept.of_mem_eq hmb _),
        by simpa [rdW, MachineState.getMem, hmb] using h288_14,
        by simpa [rdW, MachineState.getMem, hmb] using h296_14,
        by simpa [rdW, MachineState.getMem, hmb] using h264_14,
        by simpa [rdW, MachineState.getMem, hmb] using h272_14⟩
    · obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := b2) (idx := 2772) (target := lbl_aeps_do_dual) (by omega) hpcb2 dec_2772 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans h14_x12), hx13_b2]
            have hne : BitVec.ofNat 64 (w / 65536) ≠ 1#64 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; exact ht1 (by omega)
            simp only [beq_iff_eq, hne, ↓reduceIte]; unfold lbl_aeps_do_dual; rw [hpcb2, pc_add4])
      have hmb : sf.mem = s14.mem := hmf.trans (hmb2.trans hmb1)
      exact ⟨sf, 17, (r14_all.thenDo (GuardedRunsLe.of_exact (rb1.thenDo (rb2.thenDo rf)))).mono (by omega) (by simp only [instructionCycles]; omega), by omega, by simpa [decodeOp, hshr, ht0, ht1] using hpcf,
        fun r hr h1 => (hrf r).trans ((hrb2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrb1 r).trans (hcs_s14 r hr h1))),
        hmem_s14.trans (MemExcept.of_mem_eq hmb _),
        by simpa [rdW, MachineState.getMem, hmb] using h288_14,
        by simpa [rdW, MachineState.getMem, hmb] using h296_14,
        by simpa [rdW, MachineState.getMem, hmb] using h264_14,
        by simpa [rdW, MachineState.getMem, hmb] using h272_14⟩


end HermiteSVP.Gen
