import Submission.Machine
import Submission.Bridge

/-!
# `Solve` — the scored deterministic run at cutoff two

`Machine.run_core` proves the twenty-six emitted instructions carry a known
integer snapshot of the register file to two committed output words. This file
instantiates it at the challenge's *own* initial state, memory regions and
output decoder, for each of the three admitted layouts

  `(p, k) ∈ {(1, 1), (2, 1), (2, 2)}`,

and discharges the determinant-relative length bound with
`RiscvChallenge.blend_short`.

At `k = 1` the four loads reach past the one-entry basis buffer into the output
and scratch regions. Both are reserved and permitted, and
`riscvDimensionInitial` zeroes them — the image embeds no data, so the
read-only data window starts at `2^64`. The loaded words are therefore exactly
`0`, the blend flag is gated to `0` by `k − 1`, and the program returns the
single basis entry unchanged.
-/

namespace HermiteSVP.Solve

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

/-! ## Small arithmetic bridges -/

/-- A byte address below `2^63` reads back from its 64-bit image unchanged. -/
theorem toInt_ofNat_lt {m : Nat} (h : m < 2 ^ 63) :
    (BitVec.ofNat 64 m : Word).toInt = (m : Int) := by
  rw [← BitVec.ofInt_natCast]
  refine toInt_iw (le_trans (by norm_num) (Int.natCast_nonneg m)) ?_
  exact_mod_cast h

/-- `x0` is hardwired to zero, so its snapshot is zero in every state. -/
theorem snap_x0 (s : State) : snapOf s .x0 = 0 := by
  show (s.getReg Reg.x0).toInt = 0
  rw [show s.getReg Reg.x0 = (0 : Word) from rfl]
  decide

/-- A register holding a small byte address has that address as its snapshot. -/
theorem snap_ofNat {s : State} {r : Reg} {m : Nat} (hr : s.getReg r = BitVec.ofNat 64 m)
    (h : m < 2 ^ 63) : snapOf s r = (m : Int) := by
  show (s.getReg r).toInt = _
  rw [hr]
  exact toInt_ofNat_lt h

/-- Both admitted precisions pack one signed limb per basis entry. -/
theorem inputLimbs_eq {p : Nat} (hp0 : 0 < p) (hp : p ≤ 2) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- … and one limb per output coordinate at `γ = 4305369/10000`. -/
theorem outputLimbs_eq {p : Nat} (hp0 : 0 < p) (hp : p ≤ 2) :
    outputLimbs p 4305369 10000 = 1 := by
  interval_cases p <;> decide

/-- The submitted image embeds no data, so its read-only window is empty. -/
theorem dataBase_image : Riscv.dataBase Machine.image = 2 ^ 64 := by
  have hlen : Machine.image.data.length = 0 := rfl
  unfold Riscv.dataBase
  rw [hlen]
  unfold MEMORY_BYTES
  norm_num

/-- Every aligned word from the output buffer upwards starts out zero. -/
theorem initial_zero {p k : Nat} (basis : Basis k) (S a b : Nat) {addr : Nat}
    (hlo : riscvDimensionOutputBase p k ≤ addr) (hhi : addr < 2 ^ 64) :
    (riscvDimensionInitial p Machine.image basis S a b).getMem (BitVec.ofNat 64 addr)
      = iw 0 := by
  have hdb : addr < Riscv.dataBase Machine.image := by rw [dataBase_image]; exact hhi
  change (if _ then dimensionInputWord p basis _ else _) = _
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]
  rw [if_neg (by omega), if_neg (by omega)]
  decide

/-! ## The emitted flag is the blend selector -/

/-- At `k = 1` the `k − 1` gate kills the emitted flag outright. -/
theorem flagOf_one (D : Int) : Machine.flagOf D 1 = 0 := by
  unfold Machine.flagOf; ring

/-- … and the mathematical selector is `0` there as well. -/
theorem blendFlag_one (d : Int) : RiscvChallenge.blendFlag d 1 = 0 := by
  unfold RiscvChallenge.blendFlag
  split_ifs <;> omega

/-- At `k = 2` the emitted product of the two `SLT` flags *is* the window
selector of `Bridge`. -/
theorem flagOf_two (D : Int) : Machine.flagOf D 2 = RiscvChallenge.blendFlag D 2 := by
  unfold Machine.flagOf RiscvChallenge.blendFlag
  split_ifs <;> omega

/-! ## The scored run -/

set_option maxHeartbeats 1000000 in
/-- **The scored deterministic run.** One image and one budget cover every
admitted precision and dimension through cutoff two. -/
theorem run {p k W : Nat} (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (basis : Basis k) (input : RiscvDimensionInput p basis) (hW : 32 ≤ W) :
    let result := execute Machine.image W
      (riscvDimensionInitial p Machine.image basis 3392 4305369 10000)
      (some (dimensionRegions p k Machine.image 3392 4305369 10000))
    result.exit = .success ∧
      HermiteShortVector 4305369 10000 basis
        (riscvDimensionOutput p k 4305369 10000 result.state) ∧
      result.cycles ≤ 32 := by
  have hp0 : 0 < p := lt_of_lt_of_le pos hkp
  have hil : inputLimbs p = 1 := inputLimbs_eq hp0 hp
  have hol : outputLimbs p 4305369 10000 = 1 := outputLimbs_eq hp0 hp
  obtain ⟨hdet, hfits⟩ := input
  -- layout numerals, uniform in the dimension
  have hdib : DIMENSION_INPUT_BASE = 2097152 := rfl
  have hib : ∀ kk : Nat, inputBytes p kk = 8 * (1 + kk * kk) := by
    intro kk; unfold inputBytes; rw [hil, Nat.mul_one]
  have hob : ∀ kk : Nat, outputBytes p kk 4305369 10000 = 8 * kk := by
    intro kk; unfold outputBytes; rw [hol, Nat.mul_one]
  have hbase : ∀ kk : Nat, riscvDimensionOutputBase p kk = 2097152 + 8 * (1 + kk * kk) := by
    intro kk; unfold riscvDimensionOutputBase; rw [hib kk, hdib]
  have hfx : ∀ kk : Nat, fixedSpaceBits p kk Machine.image 4305369 10000
      = 33 * 64 + 8 * (104 + 8 * (1 + kk * kk) + 8 * kk) := by
    intro kk
    unfold fixedSpaceBits WORD_BITS
    rw [show Machine.image.byteSize = 104 from rfl, hib kk, hob kk]
  -- the single-limb output decoder
  have hdecode : ∀ (st : State) (i : Fin k),
      riscvDimensionOutput p k 4305369 10000 st i
        = (st.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i.val))).toInt := by
    intro st i
    simp only [riscvDimensionOutput, hol, decodeSigned, Nat.mul_one, Nat.add_zero]
  -- the two admitted dimensions
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · -- ### `k = 1`: a single basis entry, the flag gated off
    have b1 := hbase 1
    have o1 := hob 1
    have i1 := hib 1
    have f1 := hfx 1
    have e00 := RiscvChallenge.entry_abs_le hp0 hp basis hfits 0 0
    obtain ⟨lo0, hi0⟩ := range_of_bnd e00 (by norm_num)
    obtain ⟨hexit, hcycles, hm0, hm1⟩ :=
      Machine.run_core (regions := dimensionRegions p 1 Machine.image 3392 4305369 10000)
        (s := riscvDimensionInitial p Machine.image basis 3392 4305369 10000) (W := W)
        (riscvDimensionOutputBase p 1) (basis 0 0) 0 0 0 1
        (hpc := rfl) (hx0 := snap_x0 _)
        (hx10 := by simpa using snap_ofNat (m := 2097152) rfl (by norm_num))
        (hx11 := snap_ofNat rfl (by omega))
        (hx12 := by simpa using snap_ofNat (m := 1) rfl (by norm_num))
        (hP := Starter.initial_entry hkp hp Machine.image basis 3392 4305369 10000 0 0)
        (hQ := initial_zero basis 3392 4305369 10000 (by omega) (by norm_num))
        (hR := initial_zero basis 3392 4305369 10000 (by omega) (by norm_num))
        (hS := initial_zero basis 3392 4305369 10000 (by omega) (by norm_num))
        (pL0 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL1 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pL2 := Hoare.permits_output Machine.image (by omega) (by omega) false)
        (pL3 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pS0 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS1 := Hoare.permits_scratch Machine.image (by omega) (by omega) true)
        (hfit := by unfold MEMORY_BYTES; omega)
        (halign := by omega)
        (hPb := e00) (hQb := by norm_num) (hRb := by norm_num) (hSb := by norm_num)
        (hkk := Or.inl rfl) (hW := hW)
    refine ⟨hexit, ?_, hcycles⟩
    refine RiscvChallenge.blend_short pos hkp hp basis hdet hfits _ ?_
    rw [show (⟨0, pos⟩ : Fin 1) = 0 from rfl]
    refine Fin.forall_fin_one.mpr ?_
    rw [hdecode, show riscvDimensionOutputBase p 1 + 8 * ((0 : Fin 1) : Fin 1).val
        = riscvDimensionOutputBase p 1 from rfl, hm0, flagOf_one,
      show basis 0 0 + 0 * ((basis 0 0 * 0 - 0 * 0) - basis 0 0) = basis 0 0 from by ring,
      toInt_iw lo0 hi0, blendFlag_one]
    ring
  · -- ### `k = 2`: the full determinant-window blend
    have hp2 : p = 2 := by omega
    subst hp2
    have b2 := hbase 2
    have o2 := hob 2
    have i2 := hib 2
    have hdetfin : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 :=
      Matrix.det_fin_two basis
    have e00 := RiscvChallenge.entry_abs_le hp0 hp basis hfits 0 0
    have e01 := RiscvChallenge.entry_abs_le hp0 hp basis hfits 0 1
    have e10 := RiscvChallenge.entry_abs_le hp0 hp basis hfits 1 0
    have e11 := RiscvChallenge.entry_abs_le hp0 hp basis hfits 1 1
    obtain ⟨lo0, hi0⟩ :=
      range_of_bnd (Machine.blend_bound e00 e10 e01 e11 (Or.inr rfl)) (by norm_num)
    obtain ⟨lo1, hi1⟩ :=
      range_of_bnd (Machine.blend_bound' (D := basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0)
        e10 (Or.inr rfl)) (by norm_num)
    obtain ⟨hexit, hcycles, hm0, hm1⟩ :=
      Machine.run_core (regions := dimensionRegions 2 2 Machine.image 3392 4305369 10000)
        (s := riscvDimensionInitial 2 Machine.image basis 3392 4305369 10000) (W := W)
        (riscvDimensionOutputBase 2 2)
        (basis 0 0) (basis 1 0) (basis 0 1) (basis 1 1) 2
        (hpc := rfl) (hx0 := snap_x0 _)
        (hx10 := by simpa using snap_ofNat (m := 2097152) rfl (by norm_num))
        (hx11 := snap_ofNat rfl (by omega))
        (hx12 := by simpa using snap_ofNat (m := 2) rfl (by norm_num))
        (hP := Starter.initial_entry hkp hp Machine.image basis 3392 4305369 10000 0 0)
        (hQ := Starter.initial_entry hkp hp Machine.image basis 3392 4305369 10000 1 0)
        (hR := Starter.initial_entry hkp hp Machine.image basis 3392 4305369 10000 0 1)
        (hS := Starter.initial_entry hkp hp Machine.image basis 3392 4305369 10000 1 1)
        (pL0 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL1 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL2 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL3 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pS0 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS1 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (hfit := by unfold MEMORY_BYTES; omega)
        (halign := by omega)
        (hPb := e00) (hQb := e10) (hRb := e01) (hSb := e11)
        (hkk := Or.inr rfl) (hW := hW)
    refine ⟨hexit, ?_, hcycles⟩
    refine RiscvChallenge.blend_short pos hkp hp basis hdet hfits _ ?_
    rw [show (⟨0, pos⟩ : Fin 2) = 0 from rfl]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hdecode, show riscvDimensionOutputBase 2 2 + 8 * ((0 : Fin 2) : Fin 2).val
          = riscvDimensionOutputBase 2 2 from rfl, hm0, toInt_iw lo0 hi0, flagOf_two, ← hdetfin,
        if_pos (show ((0 : Fin 2) : Fin 2).val = 0 from rfl)]
    · rw [hdecode, show riscvDimensionOutputBase 2 2 + 8 * ((1 : Fin 2) : Fin 2).val
          = riscvDimensionOutputBase 2 2 + 8 from rfl, hm1, toInt_iw lo1 hi1, flagOf_two,
        ← hdetfin, if_neg (show ¬(((1 : Fin 2) : Fin 2).val = 0) from by decide)]
      ring

end HermiteSVP.Solve
