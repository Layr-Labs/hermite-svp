import Submission.DataTable

/-! Linear O(N) bridge from `RiscvArtifact.data_join_10_0` (`image.data`) to `dataTableWords`. -/
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

namespace HermiteSVP.Gen
open Riscv

private def checkBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 w : Nat) : Bool :=
  (b0 < 256) && (b1 < 256) && (b2 < 256) && (b3 < 256) &&
  (b4 < 256) && (b5 < 256) && (b6 < 256) && (b7 < 256) &&
  (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
   b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936 == w)

private def checkDataBytes : List Nat → List Nat → Bool
  | [], [] => true
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs, w :: ws =>
      checkBytes8 b0 b1 b2 b3 b4 b5 b6 b7 w && checkDataBytes bs ws
  | _, _ => false

private theorem checkDataBytes_ok :
    checkDataBytes RiscvArtifact.data_join_10_0 dataTableWords.toList = true := by
  decide

private theorem bv8_toNat_of_lt {b : Nat} (hb : b < 256) : (BitVec.ofNat 8 b).toNat = b := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb

private theorem checkDataBytes_word :
    ∀ (bs ws : List Nat) (idx : Nat),
      checkDataBytes bs ws = true →
      idx < ws.length →
      ∑ j ∈ Finset.range 8, (((bs.map (BitVec.ofNat 8))[8 * idx + j]?).getD 0).toNat * 2 ^ (8 * j) =
        ws.getD idx 0 := by
  intro bs ws
  induction ws generalizing bs with
  | nil => intro idx _ h; simp at h
  | cons w ws ih =>
    intro idx hchk hlt
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs' =>
      simp only [checkDataBytes, Bool.and_eq_true] at hchk
      cases idx with
      | zero =>
        simp only [checkBytes8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hsum⟩ := hchk.1
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.mul_zero,
          List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.getD_eq_getElem?_getD]
        rw [bv8_toNat_of_lt h0, bv8_toNat_of_lt h1, bv8_toNat_of_lt h2, bv8_toNat_of_lt h3,
            bv8_toNat_of_lt h4, bv8_toNat_of_lt h5, bv8_toNat_of_lt h6, bv8_toNat_of_lt h7]
        omega
      | succ k =>
        have hrec := ih bs' k hchk.2 (by simp at hlt; omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hrec ⊢
        refine (Finset.sum_congr rfl fun j _ => ?_).trans hrec
        have hidx : 8 * (k + 1) + j = (8 * k + j) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
        rw [hidx]; simp [List.map_cons]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp [checkDataBytes] at hchk

private theorem dataTableWords_size : dataTableWords.toList.length = 6960 := by decide

theorem dataWord_eq_table (idx : Nat) (h : idx < 6960) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  unfold Image.dataWord
  have hdata : image.data = RiscvArtifact.data_join_10_0.map (BitVec.ofNat 8) := image_data_eq
  rw [hdata]
  have h1 := checkDataBytes_word RiscvArtifact.data_join_10_0 dataTableWords.toList idx
    checkDataBytes_ok (by rw [dataTableWords_size]; exact h)
  have hsz : idx < dataTableWords.size := by rw [← Array.length_toList, dataTableWords_size]; exact h
  have hlt_l : idx < dataTableWords.toList.length := by rw [dataTableWords_size]; exact h
  have h2 : dataTableWords.getD idx 0 = dataTableWords.toList.getD idx 0 := by
    rw [Array.getD, dite_eq_left hsz, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_l]
    rfl
  rw [h2, ← h1]

end HermiteSVP.Gen
