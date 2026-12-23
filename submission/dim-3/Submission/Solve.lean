import Submission.Machine
import Submission.Short

/-!
# `Solve` — the scored deterministic run at cutoff three

`Machine.run_core` proves the seventy-four emitted instructions carry a known
integer snapshot of the register file to three committed output words, and that
those words are exactly the three coordinates of `Spec.prog` at the dimension
word the contract leaves in `x12`. This file instantiates it at the challenge's
*own* initial state, memory regions and output decoder, for each of the six
admitted layouts

  `(p, k)` with `1 ≤ k ≤ p ≤ 3`,

and discharges the determinant-relative length bound with
`RiscvChallenge.prog_short_one` / `prog_short_two` / `prog_short_three`.

Only `k` matters: at every admitted precision `b(p) = 17`, so `inputLimbs p = 1`
and `outputLimbs p 3548 1 = 1`, which makes the whole layout a function of the
dimension alone.

The image reads a fixed `3 × 3` window with row stride `8k`. At `k < 3` the
tail of that window reaches past the `k × k` basis buffer into the reserved
output and scratch regions. Both are permitted and `riscvDimensionInitial`
zeroes them — the image embeds no data, so the read-only window starts at
`2 ^ 64` — so the loaded words are exactly `0` and the virtual matrix is
`diag(B, I)` once the image's own selectors have patched the diagonal. At
`k = 2` the third slot of row zero aliases `B₁₀`; the mask `m₀₂ · [k ≥ 3]`
clears it.
-/

namespace HermiteSVP.Solve

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

/-! ## Small arithmetic bridges -/

/-- A byte address below `2 ^ 63` reads back from its 64-bit image unchanged. -/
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

/-- Every admitted precision packs one signed limb per basis entry. -/
theorem inputLimbs_eq {p : Nat} (hp0 : 0 < p) (hp : p ≤ 3) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- … and one limb per output coordinate at `γ = 3548/1`. -/
theorem outputLimbs_eq {p : Nat} (hp0 : 0 < p) (hp : p ≤ 3) : outputLimbs p 3548 1 = 1 := by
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

/-! ## The scored run -/

set_option maxHeartbeats 4000000 in
/-- **The scored deterministic run.** One image and one budget cover every
admitted precision and dimension through cutoff three. -/
theorem run {p k W : Nat} (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (basis : Basis k) (input : RiscvDimensionInput p basis) (hW : 98 ≤ W) :
    let result := execute Machine.image W
      (riscvDimensionInitial p Machine.image basis 5312 3548 1)
      (some (dimensionRegions p k Machine.image 5312 3548 1))
    result.exit = .success ∧
      HermiteShortVector 3548 1 basis (riscvDimensionOutput p k 3548 1 result.state) ∧
      result.cycles ≤ 98 := by
  have hp0 : 0 < p := lt_of_lt_of_le pos hkp
  have hil : inputLimbs p = 1 := inputLimbs_eq hp0 hp
  have hol : outputLimbs p 3548 1 = 1 := outputLimbs_eq hp0 hp
  have hentries := RiscvChallenge.entries_le hkp hp basis input pos
  have hdet : basis.det ≠ 0 := input.1
  have hz : |(0 : Int)| ≤ 131071 := by norm_num
  -- layout numerals, uniform in the precision
  have hdib : DIMENSION_INPUT_BASE = 2097152 := rfl
  have hib : ∀ kk : Nat, inputBytes p kk = 8 * (1 + kk * kk) := by
    intro kk; unfold inputBytes; rw [hil, Nat.mul_one]
  have hob : ∀ kk : Nat, outputBytes p kk 3548 1 = 8 * kk := by
    intro kk; unfold outputBytes; rw [hol, Nat.mul_one]
  have hbase : ∀ kk : Nat, riscvDimensionOutputBase p kk = 2097152 + 8 * (1 + kk * kk) := by
    intro kk; unfold riscvDimensionOutputBase; rw [hib kk, hdib]
  have hfx : ∀ kk : Nat, fixedSpaceBits p kk Machine.image 3548 1
      = 33 * 64 + 8 * (296 + 8 * (1 + kk * kk) + 8 * kk) := by
    intro kk
    unfold fixedSpaceBits WORD_BITS
    rw [show Machine.image.byteSize = 296 from rfl, hib kk, hob kk]
  -- the single-limb output decoder
  have hdecode : ∀ (st : State) (i : Fin k),
      riscvDimensionOutput p k 3548 1 st i
        = (st.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i.val))).toInt := by
    intro st i
    simp only [riscvDimensionOutput, hol, decodeSigned, Nat.mul_one, Nat.add_zero]
  -- the three admitted dimensions
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · -- ### `k = 1`: one basis entry; the virtual matrix is `diag(B₀₀, 1, 1)`
    have b1 := hbase 1
    have o1 := hob 1
    have i1 := hib 1
    have f1 := hfx 1
    have e00 := hentries 0 0
    obtain ⟨hexit, hcycles, hm0, _hm1, _hm2⟩ :=
      Machine.run_core (regions := dimensionRegions p 1 Machine.image 5312 3548 1)
        (s := riscvDimensionInitial p Machine.image basis 5312 3548 1) (W := W)
        (riscvDimensionOutputBase p 1) 1
        (basis 0 0) 0 0 0 0 0 0 0 0
        (hpc := rfl) (hx0 := snap_x0 _)
        (hx10 := by simpa using snap_ofNat (m := 2097152) rfl (by norm_num))
        (hx11 := snap_ofNat rfl (by omega))
        (hx12 := by simpa using snap_ofNat (m := 1) rfl (by norm_num))
        (hk := by omega)
        (hM00 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 0 0)
        (hM01 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM02 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM10 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM11 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM12 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM20 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM21 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM22 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (pL00 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL01 := Hoare.permits_output Machine.image (by omega) (by omega) false)
        (pL02 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pL10 := Hoare.permits_output Machine.image (by omega) (by omega) false)
        (pL11 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pL12 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pL20 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pL21 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pL22 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pS0 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS1 := Hoare.permits_scratch Machine.image (by omega) (by omega) true)
        (pS2 := Hoare.permits_scratch Machine.image (by omega) (by omega) true)
        (hfit := by unfold MEMORY_BYTES; omega)
        (halign := by omega)
        (h00 := e00) (h01 := hz) (h02 := hz) (h10 := hz) (h11 := hz) (h12 := hz)
        (h20 := hz) (h21 := hz) (h22 := hz)
        (hW := hW)
    refine ⟨hexit, ?_, hcycles⟩
    rw [Nat.cast_one] at hm0
    obtain ⟨lo0, hi0⟩ :=
      range_of_bnd (Machine.prog_fst_bnd (kk := 1) e00 hz hz hz hz hz hz hz hz) (by norm_num)
    refine RiscvChallenge.prog_short_one basis hdet _ ?_
    rw [hdecode, show riscvDimensionOutputBase p 1 + 8 * (0 : Fin 1).val
        = riscvDimensionOutputBase p 1 from rfl, hm0, toInt_iw lo0 hi0]
  · -- ### `k = 2`: the third slot of row zero aliases `B₁₀`, and is masked out
    have b2 := hbase 2
    have o2 := hob 2
    have i2 := hib 2
    have f2 := hfx 2
    have e00 := hentries 0 0
    have e01 := hentries 0 1
    have e10 := hentries 1 0
    have e11 := hentries 1 1
    obtain ⟨hexit, hcycles, hm0, hm1, _hm2⟩ :=
      Machine.run_core (regions := dimensionRegions p 2 Machine.image 5312 3548 1)
        (s := riscvDimensionInitial p Machine.image basis 5312 3548 1) (W := W)
        (riscvDimensionOutputBase p 2) 2
        (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 0) (basis 1 1) 0 0 0 0
        (hpc := rfl) (hx0 := snap_x0 _)
        (hx10 := by simpa using snap_ofNat (m := 2097152) rfl (by norm_num))
        (hx11 := snap_ofNat rfl (by omega))
        (hx12 := by simpa using snap_ofNat (m := 2) rfl (by norm_num))
        (hk := by omega)
        (hM00 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 0 0)
        (hM01 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 0 1)
        (hM02 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 1 0)
        (hM10 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 1 0)
        (hM11 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 1 1)
        (hM12 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM20 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM21 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (hM22 := initial_zero basis 5312 3548 1 (by omega) (by norm_num))
        (pL00 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL01 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL02 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL10 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL11 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL12 := Hoare.permits_output Machine.image (by omega) (by omega) false)
        (pL20 := Hoare.permits_output Machine.image (by omega) (by omega) false)
        (pL21 := Hoare.permits_output Machine.image (by omega) (by omega) false)
        (pL22 := Hoare.permits_scratch Machine.image (by omega) (by omega) false)
        (pS0 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS1 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS2 := Hoare.permits_scratch Machine.image (by omega) (by omega) true)
        (hfit := by unfold MEMORY_BYTES; omega)
        (halign := by omega)
        (h00 := e00) (h01 := e01) (h02 := e10) (h10 := e10) (h11 := e11) (h12 := hz)
        (h20 := hz) (h21 := hz) (h22 := hz)
        (hW := hW)
    refine ⟨hexit, ?_, hcycles⟩
    rw [Nat.cast_ofNat] at hm0 hm1
    obtain ⟨lo0, hi0⟩ :=
      range_of_bnd (Machine.prog_fst_bnd (kk := 2) e00 e01 e10 e10 e11 hz hz hz hz) (by norm_num)
    obtain ⟨lo1, hi1⟩ :=
      range_of_bnd (Machine.prog_snd_bnd (kk := 2) e00 e01 e10 e10 e11 hz hz hz hz) (by norm_num)
    refine RiscvChallenge.prog_short_two basis hdet hentries _ ?_ ?_
    · rw [hdecode, show riscvDimensionOutputBase p 2 + 8 * (0 : Fin 2).val
          = riscvDimensionOutputBase p 2 from rfl, hm0, toInt_iw lo0 hi0]
    · rw [hdecode, show riscvDimensionOutputBase p 2 + 8 * (1 : Fin 2).val
          = riscvDimensionOutputBase p 2 + 8 from rfl, hm1, toInt_iw lo1 hi1]
  · -- ### `k = 3`: the virtual matrix is the basis itself
    have hp3 : p = 3 := by omega
    subst hp3
    have b3 := hbase 3
    have o3 := hob 3
    have i3 := hib 3
    have f3 := hfx 3
    have e00 := hentries 0 0
    have e01 := hentries 0 1
    have e02 := hentries 0 2
    have e10 := hentries 1 0
    have e11 := hentries 1 1
    have e12 := hentries 1 2
    have e20 := hentries 2 0
    have e21 := hentries 2 1
    have e22 := hentries 2 2
    obtain ⟨hexit, hcycles, hm0, hm1, hm2⟩ :=
      Machine.run_core (regions := dimensionRegions 3 3 Machine.image 5312 3548 1)
        (s := riscvDimensionInitial 3 Machine.image basis 5312 3548 1) (W := W)
        (riscvDimensionOutputBase 3 3) 3
        (basis 0 0) (basis 0 1) (basis 0 2) (basis 1 0) (basis 1 1) (basis 1 2)
        (basis 2 0) (basis 2 1) (basis 2 2)
        (hpc := rfl) (hx0 := snap_x0 _)
        (hx10 := by simpa using snap_ofNat (m := 2097152) rfl (by norm_num))
        (hx11 := snap_ofNat rfl (by omega))
        (hx12 := by simpa using snap_ofNat (m := 3) rfl (by norm_num))
        (hk := by omega)
        (hM00 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 0 0)
        (hM01 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 0 1)
        (hM02 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 0 2)
        (hM10 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 1 0)
        (hM11 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 1 1)
        (hM12 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 1 2)
        (hM20 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 2 0)
        (hM21 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 2 1)
        (hM22 := Starter.initial_entry hkp hp Machine.image basis 5312 3548 1 2 2)
        (pL00 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL01 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL02 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL10 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL11 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL12 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL20 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL21 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pL22 := Hoare.permits_input Machine.image (by omega) (by omega) false)
        (pS0 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS1 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (pS2 := Hoare.permits_output Machine.image (by omega) (by omega) true)
        (hfit := by unfold MEMORY_BYTES; omega)
        (halign := by omega)
        (h00 := e00) (h01 := e01) (h02 := e02) (h10 := e10) (h11 := e11) (h12 := e12)
        (h20 := e20) (h21 := e21) (h22 := e22)
        (hW := hW)
    refine ⟨hexit, ?_, hcycles⟩
    rw [Nat.cast_ofNat] at hm0 hm1 hm2
    obtain ⟨lo0, hi0⟩ :=
      range_of_bnd (Machine.prog_fst_bnd (kk := 3) e00 e01 e02 e10 e11 e12 e20 e21 e22)
        (by norm_num)
    obtain ⟨lo1, hi1⟩ :=
      range_of_bnd (Machine.prog_snd_bnd (kk := 3) e00 e01 e02 e10 e11 e12 e20 e21 e22)
        (by norm_num)
    obtain ⟨lo2, hi2⟩ :=
      range_of_bnd (Machine.prog_thd_bnd (kk := 3) e00 e01 e02 e10 e11 e12 e20 e21 e22)
        (by norm_num)
    refine RiscvChallenge.prog_short_three basis hdet hentries _ ?_ ?_ ?_
    · rw [hdecode, show riscvDimensionOutputBase 3 3 + 8 * (0 : Fin 3).val
          = riscvDimensionOutputBase 3 3 from rfl, hm0, toInt_iw lo0 hi0]
    · rw [hdecode, show riscvDimensionOutputBase 3 3 + 8 * (1 : Fin 3).val
          = riscvDimensionOutputBase 3 3 + 8 from rfl, hm1, toInt_iw lo1 hi1]
    · rw [hdecode, show riscvDimensionOutputBase 3 3 + 8 * (2 : Fin 3).val
          = riscvDimensionOutputBase 3 3 + 16 from rfl, hm2, toInt_iw lo2 hi2]

end HermiteSVP.Solve
