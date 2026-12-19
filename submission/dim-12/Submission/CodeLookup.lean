import RiscvArtifact
import RiscvMachine

namespace HermiteSVP.LLL12
open Riscv RiscvArtifact

private theorem len_c0 : code_0.length = 32 := rfl
private theorem len_c1 : code_1.length = 32 := rfl
private theorem len_c2 : code_2.length = 32 := rfl
private theorem len_c3 : code_3.length = 32 := rfl
private theorem len_c4 : code_4.length = 32 := rfl
private theorem len_c5 : code_5.length = 32 := rfl
private theorem len_c6 : code_6.length = 32 := rfl
private theorem len_c7 : code_7.length = 32 := rfl
private theorem len_c8 : code_8.length = 32 := rfl
private theorem len_c9 : code_9.length = 32 := rfl
private theorem len_c10 : code_10.length = 32 := rfl
private theorem len_c11 : code_11.length = 32 := rfl
private theorem len_c12 : code_12.length = 32 := rfl
private theorem len_c13 : code_13.length = 32 := rfl
private theorem len_c14 : code_14.length = 32 := rfl
private theorem len_c15 : code_15.length = 32 := rfl
private theorem len_c16 : code_16.length = 32 := rfl
private theorem len_c17 : code_17.length = 32 := rfl
private theorem len_c18 : code_18.length = 32 := rfl
private theorem len_c19 : code_19.length = 32 := rfl
private theorem len_c20 : code_20.length = 32 := rfl
private theorem len_c21 : code_21.length = 32 := rfl
private theorem len_c22 : code_22.length = 32 := rfl
private theorem len_c23 : code_23.length = 32 := rfl
private theorem len_c24 : code_24.length = 32 := rfl
private theorem len_c25 : code_25.length = 25 := rfl
private theorem len_0_0 : code_join_0_0.length = 64 := by rw [code_join_0_0, List.length_append, len_c0, len_c1]
private theorem len_0_1 : code_join_0_1.length = 64 := by rw [code_join_0_1, List.length_append, len_c2, len_c3]
private theorem len_0_2 : code_join_0_2.length = 64 := by rw [code_join_0_2, List.length_append, len_c4, len_c5]
private theorem len_0_3 : code_join_0_3.length = 64 := by rw [code_join_0_3, List.length_append, len_c6, len_c7]
private theorem len_0_4 : code_join_0_4.length = 64 := by rw [code_join_0_4, List.length_append, len_c8, len_c9]
private theorem len_0_5 : code_join_0_5.length = 64 := by rw [code_join_0_5, List.length_append, len_c10, len_c11]
private theorem len_0_6 : code_join_0_6.length = 64 := by rw [code_join_0_6, List.length_append, len_c12, len_c13]
private theorem len_0_7 : code_join_0_7.length = 64 := by rw [code_join_0_7, List.length_append, len_c14, len_c15]
private theorem len_0_8 : code_join_0_8.length = 64 := by rw [code_join_0_8, List.length_append, len_c16, len_c17]
private theorem len_0_9 : code_join_0_9.length = 64 := by rw [code_join_0_9, List.length_append, len_c18, len_c19]
private theorem len_0_10 : code_join_0_10.length = 64 := by rw [code_join_0_10, List.length_append, len_c20, len_c21]
private theorem len_0_11 : code_join_0_11.length = 64 := by rw [code_join_0_11, List.length_append, len_c22, len_c23]
private theorem len_0_12 : code_join_0_12.length = 57 := by rw [code_join_0_12, List.length_append, len_c24, len_c25]
private theorem len_1_0 : code_join_1_0.length = 128 := by rw [code_join_1_0, List.length_append, len_0_0, len_0_1]
private theorem len_1_1 : code_join_1_1.length = 128 := by rw [code_join_1_1, List.length_append, len_0_2, len_0_3]
private theorem len_1_2 : code_join_1_2.length = 128 := by rw [code_join_1_2, List.length_append, len_0_4, len_0_5]
private theorem len_1_3 : code_join_1_3.length = 128 := by rw [code_join_1_3, List.length_append, len_0_6, len_0_7]
private theorem len_1_4 : code_join_1_4.length = 128 := by rw [code_join_1_4, List.length_append, len_0_8, len_0_9]
private theorem len_1_5 : code_join_1_5.length = 128 := by rw [code_join_1_5, List.length_append, len_0_10, len_0_11]
private theorem len_2_0 : code_join_2_0.length = 256 := by rw [code_join_2_0, List.length_append, len_1_0, len_1_1]
private theorem len_2_1 : code_join_2_1.length = 256 := by rw [code_join_2_1, List.length_append, len_1_2, len_1_3]
private theorem len_2_2 : code_join_2_2.length = 256 := by rw [code_join_2_2, List.length_append, len_1_4, len_1_5]
private theorem len_3_0 : code_join_3_0.length = 512 := by rw [code_join_3_0, List.length_append, len_2_0, len_2_1]
private theorem len_3_1 : code_join_3_1.length = 313 := by rw [code_join_3_1, List.length_append, len_2_2, len_0_12]
private theorem len_4_0 : code_join_4_0.length = 825 := by rw [code_join_4_0, List.length_append, len_3_0, len_3_1]

theorem artifact_code_len : RiscvArtifact.image.code.length = 825 := by
  simp only [RiscvArtifact.image, List.length_map, len_4_0]

theorem artifact_data_len : RiscvArtifact.image.data.length = 0 := rfl

private theorem get_left {α} {l1 l2 : List α} {i n : Nat} (hl : l1.length = n) (hi : i < n) :
    (l1 ++ l2)[i]? = l1[i]? := List.getElem?_append_left (by omega)

private theorem get_right {α} {l1 l2 : List α} {i n : Nat} (hl : l1.length = n) (hi : n ≤ i) :
    (l1 ++ l2)[i]? = l2[i - n]? := by
  rw [List.getElem?_append_right (by omega), hl]

/-- O(log N) lookup of any chunk  and offset  inside . -/
def chunkList : Nat → List Nat
  | 0 => code_0 | 1 => code_1 | 2 => code_2 | 3 => code_3
  | 4 => code_4 | 5 => code_5 | 6 => code_6 | 7 => code_7
  | 8 => code_8 | 9 => code_9 | 10 => code_10 | 11 => code_11
  | 12 => code_12 | 13 => code_13 | 14 => code_14 | 15 => code_15
  | 16 => code_16 | 17 => code_17 | 18 => code_18 | 19 => code_19
  | 20 => code_20 | 21 => code_21 | 22 => code_22 | 23 => code_23
  | 24 => code_24 | _ => code_25

private theorem code_chunk_0 (off : Nat) (hoff : off < 32) :
    code_join_4_0[0 + off]? = code_0[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_left len_0_0 (by omega)]
  rw [code_join_0_0, get_left len_c0 (by omega)]
  exact congrArg (fun k => code_0[k]?) (by omega)
private theorem code_chunk_1 (off : Nat) (hoff : off < 32) :
    code_join_4_0[32 + off]? = code_1[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_left len_0_0 (by omega)]
  rw [code_join_0_0, get_right len_c0 (by omega)]
  exact congrArg (fun k => code_1[k]?) (by omega)
private theorem code_chunk_2 (off : Nat) (hoff : off < 32) :
    code_join_4_0[64 + off]? = code_2[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_right len_0_0 (by omega)]
  rw [code_join_0_1, get_left len_c2 (by omega)]
  exact congrArg (fun k => code_2[k]?) (by omega)
private theorem code_chunk_3 (off : Nat) (hoff : off < 32) :
    code_join_4_0[96 + off]? = code_3[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_right len_0_0 (by omega)]
  rw [code_join_0_1, get_right len_c2 (by omega)]
  exact congrArg (fun k => code_3[k]?) (by omega)
private theorem code_chunk_4 (off : Nat) (hoff : off < 32) :
    code_join_4_0[128 + off]? = code_4[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_left len_0_2 (by omega)]
  rw [code_join_0_2, get_left len_c4 (by omega)]
  exact congrArg (fun k => code_4[k]?) (by omega)
private theorem code_chunk_5 (off : Nat) (hoff : off < 32) :
    code_join_4_0[160 + off]? = code_5[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_left len_0_2 (by omega)]
  rw [code_join_0_2, get_right len_c4 (by omega)]
  exact congrArg (fun k => code_5[k]?) (by omega)
private theorem code_chunk_6 (off : Nat) (hoff : off < 32) :
    code_join_4_0[192 + off]? = code_6[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_right len_0_2 (by omega)]
  rw [code_join_0_3, get_left len_c6 (by omega)]
  exact congrArg (fun k => code_6[k]?) (by omega)
private theorem code_chunk_7 (off : Nat) (hoff : off < 32) :
    code_join_4_0[224 + off]? = code_7[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_right len_0_2 (by omega)]
  rw [code_join_0_3, get_right len_c6 (by omega)]
  exact congrArg (fun k => code_7[k]?) (by omega)
private theorem code_chunk_8 (off : Nat) (hoff : off < 32) :
    code_join_4_0[256 + off]? = code_8[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_left len_0_4 (by omega)]
  rw [code_join_0_4, get_left len_c8 (by omega)]
  exact congrArg (fun k => code_8[k]?) (by omega)
private theorem code_chunk_9 (off : Nat) (hoff : off < 32) :
    code_join_4_0[288 + off]? = code_9[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_left len_0_4 (by omega)]
  rw [code_join_0_4, get_right len_c8 (by omega)]
  exact congrArg (fun k => code_9[k]?) (by omega)
private theorem code_chunk_10 (off : Nat) (hoff : off < 32) :
    code_join_4_0[320 + off]? = code_10[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_right len_0_4 (by omega)]
  rw [code_join_0_5, get_left len_c10 (by omega)]
  exact congrArg (fun k => code_10[k]?) (by omega)
private theorem code_chunk_11 (off : Nat) (hoff : off < 32) :
    code_join_4_0[352 + off]? = code_11[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_right len_0_4 (by omega)]
  rw [code_join_0_5, get_right len_c10 (by omega)]
  exact congrArg (fun k => code_11[k]?) (by omega)
private theorem code_chunk_12 (off : Nat) (hoff : off < 32) :
    code_join_4_0[384 + off]? = code_12[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_left len_0_6 (by omega)]
  rw [code_join_0_6, get_left len_c12 (by omega)]
  exact congrArg (fun k => code_12[k]?) (by omega)
private theorem code_chunk_13 (off : Nat) (hoff : off < 32) :
    code_join_4_0[416 + off]? = code_13[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_left len_0_6 (by omega)]
  rw [code_join_0_6, get_right len_c12 (by omega)]
  exact congrArg (fun k => code_13[k]?) (by omega)
private theorem code_chunk_14 (off : Nat) (hoff : off < 32) :
    code_join_4_0[448 + off]? = code_14[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_right len_0_6 (by omega)]
  rw [code_join_0_7, get_left len_c14 (by omega)]
  exact congrArg (fun k => code_14[k]?) (by omega)
private theorem code_chunk_15 (off : Nat) (hoff : off < 32) :
    code_join_4_0[480 + off]? = code_15[off]? := by
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_right len_0_6 (by omega)]
  rw [code_join_0_7, get_right len_c14 (by omega)]
  exact congrArg (fun k => code_15[k]?) (by omega)
private theorem code_chunk_16 (off : Nat) (hoff : off < 32) :
    code_join_4_0[512 + off]? = code_16[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_left len_0_8 (by omega)]
  rw [code_join_0_8, get_left len_c16 (by omega)]
  exact congrArg (fun k => code_16[k]?) (by omega)
private theorem code_chunk_17 (off : Nat) (hoff : off < 32) :
    code_join_4_0[544 + off]? = code_17[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_left len_0_8 (by omega)]
  rw [code_join_0_8, get_right len_c16 (by omega)]
  exact congrArg (fun k => code_17[k]?) (by omega)
private theorem code_chunk_18 (off : Nat) (hoff : off < 32) :
    code_join_4_0[576 + off]? = code_18[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_right len_0_8 (by omega)]
  rw [code_join_0_9, get_left len_c18 (by omega)]
  exact congrArg (fun k => code_18[k]?) (by omega)
private theorem code_chunk_19 (off : Nat) (hoff : off < 32) :
    code_join_4_0[608 + off]? = code_19[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_right len_0_8 (by omega)]
  rw [code_join_0_9, get_right len_c18 (by omega)]
  exact congrArg (fun k => code_19[k]?) (by omega)
private theorem code_chunk_20 (off : Nat) (hoff : off < 32) :
    code_join_4_0[640 + off]? = code_20[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_left len_0_10 (by omega)]
  rw [code_join_0_10, get_left len_c20 (by omega)]
  exact congrArg (fun k => code_20[k]?) (by omega)
private theorem code_chunk_21 (off : Nat) (hoff : off < 32) :
    code_join_4_0[672 + off]? = code_21[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_left len_0_10 (by omega)]
  rw [code_join_0_10, get_right len_c20 (by omega)]
  exact congrArg (fun k => code_21[k]?) (by omega)
private theorem code_chunk_22 (off : Nat) (hoff : off < 32) :
    code_join_4_0[704 + off]? = code_22[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_right len_0_10 (by omega)]
  rw [code_join_0_11, get_left len_c22 (by omega)]
  exact congrArg (fun k => code_22[k]?) (by omega)
private theorem code_chunk_23 (off : Nat) (hoff : off < 32) :
    code_join_4_0[736 + off]? = code_23[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_right len_0_10 (by omega)]
  rw [code_join_0_11, get_right len_c22 (by omega)]
  exact congrArg (fun k => code_23[k]?) (by omega)
private theorem code_chunk_24 (off : Nat) (hoff : off < 32) :
    code_join_4_0[768 + off]? = code_24[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_0_12, get_left len_c24 (by omega)]
  exact congrArg (fun k => code_24[k]?) (by omega)
private theorem code_chunk_25 (off : Nat) (hoff : off < 25) :
    code_join_4_0[800 + off]? = code_25[off]? := by
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_0_12, get_right len_c24 (by omega)]
  exact congrArg (fun k => code_25[k]?) (by omega)

theorem code_at_eq (idx : Nat) (w : Nat) (hidx : idx < 825)
    (hchunk : (chunkList (idx / 32))[idx % 32]? = some w) :
    RiscvArtifact.image.code[idx]? = some (BitVec.ofNat 32 w) := by
  simp only [RiscvArtifact.image, List.getElem?_map]
  have h1 : code_join_4_0[idx]? = (chunkList (idx / 32))[idx % 32]? := by
    have hq : idx / 32 < 26 := by omega
    have hmod : idx % 32 < 32 := Nat.mod_lt _ (by decide)
    generalize hq_eq : idx / 32 = q at hq ⊢
    generalize hr_eq : idx % 32 = r at hmod ⊢
    have hsplit : idx = 32 * q + r := by omega
    rw [hsplit]
    interval_cases q
    · exact code_chunk_0 r hmod
    · exact code_chunk_1 r hmod
    · exact code_chunk_2 r hmod
    · exact code_chunk_3 r hmod
    · exact code_chunk_4 r hmod
    · exact code_chunk_5 r hmod
    · exact code_chunk_6 r hmod
    · exact code_chunk_7 r hmod
    · exact code_chunk_8 r hmod
    · exact code_chunk_9 r hmod
    · exact code_chunk_10 r hmod
    · exact code_chunk_11 r hmod
    · exact code_chunk_12 r hmod
    · exact code_chunk_13 r hmod
    · exact code_chunk_14 r hmod
    · exact code_chunk_15 r hmod
    · exact code_chunk_16 r hmod
    · exact code_chunk_17 r hmod
    · exact code_chunk_18 r hmod
    · exact code_chunk_19 r hmod
    · exact code_chunk_20 r hmod
    · exact code_chunk_21 r hmod
    · exact code_chunk_22 r hmod
    · exact code_chunk_23 r hmod
    · exact code_chunk_24 r hmod
    · exact code_chunk_25 r (by omega)
  rw [h1, hchunk]; rfl

theorem decode_at (idx : Nat) (w : Nat) (instr : Instruction)
    (hidx : idx < 825)
    (hchunk : (chunkList (idx / 32))[idx % 32]? = some w)
    (hdec : decodeInstruction (BitVec.ofNat 32 w) = some instr) :
    (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some instr := by
  rw [code_at_eq idx w hidx hchunk]; exact hdec

end HermiteSVP.LLL12
