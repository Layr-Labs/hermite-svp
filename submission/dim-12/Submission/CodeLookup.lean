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
private theorem len_c25 : code_25.length = 32 := rfl
private theorem len_c26 : code_26.length = 32 := rfl
private theorem len_c27 : code_27.length = 32 := rfl
private theorem len_c28 : code_28.length = 32 := rfl
private theorem len_c29 : code_29.length = 32 := rfl
private theorem len_c30 : code_30.length = 32 := rfl
private theorem len_c31 : code_31.length = 32 := rfl
private theorem len_c32 : code_32.length = 32 := rfl
private theorem len_c33 : code_33.length = 32 := rfl
private theorem len_c34 : code_34.length = 32 := rfl
private theorem len_c35 : code_35.length = 32 := rfl
private theorem len_c36 : code_36.length = 32 := rfl
private theorem len_c37 : code_37.length = 32 := rfl
private theorem len_c38 : code_38.length = 28 := rfl
private theorem len_0_0 : code_join_0_0.length = 64 := by rw [code_join_0_0, List.length_append, len_c0, len_c1]
private theorem len_0_1 : code_join_0_1.length = 64 := by rw [code_join_0_1, List.length_append, len_c2, len_c3]
private theorem len_1_0 : code_join_1_0.length = 128 := by rw [code_join_1_0, List.length_append, len_0_0, len_0_1]
private theorem len_0_2 : code_join_0_2.length = 64 := by rw [code_join_0_2, List.length_append, len_c4, len_c5]
private theorem len_0_3 : code_join_0_3.length = 64 := by rw [code_join_0_3, List.length_append, len_c6, len_c7]
private theorem len_1_1 : code_join_1_1.length = 128 := by rw [code_join_1_1, List.length_append, len_0_2, len_0_3]
private theorem len_2_0 : code_join_2_0.length = 256 := by rw [code_join_2_0, List.length_append, len_1_0, len_1_1]
private theorem len_0_4 : code_join_0_4.length = 64 := by rw [code_join_0_4, List.length_append, len_c8, len_c9]
private theorem len_0_5 : code_join_0_5.length = 64 := by rw [code_join_0_5, List.length_append, len_c10, len_c11]
private theorem len_1_2 : code_join_1_2.length = 128 := by rw [code_join_1_2, List.length_append, len_0_4, len_0_5]
private theorem len_0_6 : code_join_0_6.length = 64 := by rw [code_join_0_6, List.length_append, len_c12, len_c13]
private theorem len_0_7 : code_join_0_7.length = 64 := by rw [code_join_0_7, List.length_append, len_c14, len_c15]
private theorem len_1_3 : code_join_1_3.length = 128 := by rw [code_join_1_3, List.length_append, len_0_6, len_0_7]
private theorem len_2_1 : code_join_2_1.length = 256 := by rw [code_join_2_1, List.length_append, len_1_2, len_1_3]
private theorem len_3_0 : code_join_3_0.length = 512 := by rw [code_join_3_0, List.length_append, len_2_0, len_2_1]
private theorem len_0_8 : code_join_0_8.length = 64 := by rw [code_join_0_8, List.length_append, len_c16, len_c17]
private theorem len_0_9 : code_join_0_9.length = 64 := by rw [code_join_0_9, List.length_append, len_c18, len_c19]
private theorem len_1_4 : code_join_1_4.length = 128 := by rw [code_join_1_4, List.length_append, len_0_8, len_0_9]
private theorem len_0_10 : code_join_0_10.length = 64 := by rw [code_join_0_10, List.length_append, len_c20, len_c21]
private theorem len_0_11 : code_join_0_11.length = 64 := by rw [code_join_0_11, List.length_append, len_c22, len_c23]
private theorem len_1_5 : code_join_1_5.length = 128 := by rw [code_join_1_5, List.length_append, len_0_10, len_0_11]
private theorem len_2_2 : code_join_2_2.length = 256 := by rw [code_join_2_2, List.length_append, len_1_4, len_1_5]
private theorem len_0_12 : code_join_0_12.length = 64 := by rw [code_join_0_12, List.length_append, len_c24, len_c25]
private theorem len_0_13 : code_join_0_13.length = 64 := by rw [code_join_0_13, List.length_append, len_c26, len_c27]
private theorem len_1_6 : code_join_1_6.length = 128 := by rw [code_join_1_6, List.length_append, len_0_12, len_0_13]
private theorem len_0_14 : code_join_0_14.length = 64 := by rw [code_join_0_14, List.length_append, len_c28, len_c29]
private theorem len_0_15 : code_join_0_15.length = 64 := by rw [code_join_0_15, List.length_append, len_c30, len_c31]
private theorem len_1_7 : code_join_1_7.length = 128 := by rw [code_join_1_7, List.length_append, len_0_14, len_0_15]
private theorem len_2_3 : code_join_2_3.length = 256 := by rw [code_join_2_3, List.length_append, len_1_6, len_1_7]
private theorem len_3_1 : code_join_3_1.length = 512 := by rw [code_join_3_1, List.length_append, len_2_2, len_2_3]
private theorem len_4_0 : code_join_4_0.length = 1024 := by rw [code_join_4_0, List.length_append, len_3_0, len_3_1]
private theorem len_0_16 : code_join_0_16.length = 64 := by rw [code_join_0_16, List.length_append, len_c32, len_c33]
private theorem len_0_17 : code_join_0_17.length = 64 := by rw [code_join_0_17, List.length_append, len_c34, len_c35]
private theorem len_1_8 : code_join_1_8.length = 128 := by rw [code_join_1_8, List.length_append, len_0_16, len_0_17]
private theorem len_0_18 : code_join_0_18.length = 64 := by rw [code_join_0_18, List.length_append, len_c36, len_c37]
private theorem len_1_9 : code_join_1_9.length = 92 := by rw [code_join_1_9, List.length_append, len_0_18, len_c38]
private theorem len_2_4 : code_join_2_4.length = 220 := by rw [code_join_2_4, List.length_append, len_1_8, len_1_9]
private theorem len_5_0 : code_join_5_0.length = 1244 := by rw [code_join_5_0, List.length_append, len_4_0, len_2_4]

theorem artifact_code_len : RiscvArtifact.image.code.length = 1244 := by
  simp only [RiscvArtifact.image, List.length_map, len_5_0]

theorem artifact_data_len : RiscvArtifact.image.data.length = 0 := rfl

private theorem get_left {α} {l1 l2 : List α} {i n : Nat} (hl : l1.length = n) (hi : i < n) :
    (l1 ++ l2)[i]? = l1[i]? := List.getElem?_append_left (by omega)

private theorem get_right {α} {l1 l2 : List α} {i n : Nat} (hl : l1.length = n) (hi : n ≤ i) :
    (l1 ++ l2)[i]? = l2[i - n]? := by
  rw [List.getElem?_append_right (by omega), hl]

def chunkList : Nat → List Nat
  | 0 => code_0
  | 1 => code_1
  | 2 => code_2
  | 3 => code_3
  | 4 => code_4
  | 5 => code_5
  | 6 => code_6
  | 7 => code_7
  | 8 => code_8
  | 9 => code_9
  | 10 => code_10
  | 11 => code_11
  | 12 => code_12
  | 13 => code_13
  | 14 => code_14
  | 15 => code_15
  | 16 => code_16
  | 17 => code_17
  | 18 => code_18
  | 19 => code_19
  | 20 => code_20
  | 21 => code_21
  | 22 => code_22
  | 23 => code_23
  | 24 => code_24
  | 25 => code_25
  | 26 => code_26
  | 27 => code_27
  | 28 => code_28
  | 29 => code_29
  | 30 => code_30
  | 31 => code_31
  | 32 => code_32
  | 33 => code_33
  | 34 => code_34
  | 35 => code_35
  | 36 => code_36
  | 37 => code_37
  | _ => code_38

private theorem code_chunk_0 (off : Nat) (hoff : off < 32) :
    code_join_5_0[0 + off]? = code_0[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_left len_0_0 (by omega)]
  rw [code_join_0_0, get_left len_c0 (by omega)]
  exact congrArg (fun k => code_0[k]?) (by omega)
private theorem code_chunk_1 (off : Nat) (hoff : off < 32) :
    code_join_5_0[32 + off]? = code_1[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_left len_0_0 (by omega)]
  rw [code_join_0_0, get_right len_c0 (by omega)]
  exact congrArg (fun k => code_1[k]?) (by omega)
private theorem code_chunk_2 (off : Nat) (hoff : off < 32) :
    code_join_5_0[64 + off]? = code_2[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_right len_0_0 (by omega)]
  rw [code_join_0_1, get_left len_c2 (by omega)]
  exact congrArg (fun k => code_2[k]?) (by omega)
private theorem code_chunk_3 (off : Nat) (hoff : off < 32) :
    code_join_5_0[96 + off]? = code_3[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_left len_1_0 (by omega)]
  rw [code_join_1_0, get_right len_0_0 (by omega)]
  rw [code_join_0_1, get_right len_c2 (by omega)]
  exact congrArg (fun k => code_3[k]?) (by omega)
private theorem code_chunk_4 (off : Nat) (hoff : off < 32) :
    code_join_5_0[128 + off]? = code_4[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_left len_0_2 (by omega)]
  rw [code_join_0_2, get_left len_c4 (by omega)]
  exact congrArg (fun k => code_4[k]?) (by omega)
private theorem code_chunk_5 (off : Nat) (hoff : off < 32) :
    code_join_5_0[160 + off]? = code_5[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_left len_0_2 (by omega)]
  rw [code_join_0_2, get_right len_c4 (by omega)]
  exact congrArg (fun k => code_5[k]?) (by omega)
private theorem code_chunk_6 (off : Nat) (hoff : off < 32) :
    code_join_5_0[192 + off]? = code_6[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_right len_0_2 (by omega)]
  rw [code_join_0_3, get_left len_c6 (by omega)]
  exact congrArg (fun k => code_6[k]?) (by omega)
private theorem code_chunk_7 (off : Nat) (hoff : off < 32) :
    code_join_5_0[224 + off]? = code_7[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_left len_2_0 (by omega)]
  rw [code_join_2_0, get_right len_1_0 (by omega)]
  rw [code_join_1_1, get_right len_0_2 (by omega)]
  rw [code_join_0_3, get_right len_c6 (by omega)]
  exact congrArg (fun k => code_7[k]?) (by omega)
private theorem code_chunk_8 (off : Nat) (hoff : off < 32) :
    code_join_5_0[256 + off]? = code_8[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_left len_0_4 (by omega)]
  rw [code_join_0_4, get_left len_c8 (by omega)]
  exact congrArg (fun k => code_8[k]?) (by omega)
private theorem code_chunk_9 (off : Nat) (hoff : off < 32) :
    code_join_5_0[288 + off]? = code_9[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_left len_0_4 (by omega)]
  rw [code_join_0_4, get_right len_c8 (by omega)]
  exact congrArg (fun k => code_9[k]?) (by omega)
private theorem code_chunk_10 (off : Nat) (hoff : off < 32) :
    code_join_5_0[320 + off]? = code_10[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_right len_0_4 (by omega)]
  rw [code_join_0_5, get_left len_c10 (by omega)]
  exact congrArg (fun k => code_10[k]?) (by omega)
private theorem code_chunk_11 (off : Nat) (hoff : off < 32) :
    code_join_5_0[352 + off]? = code_11[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_left len_1_2 (by omega)]
  rw [code_join_1_2, get_right len_0_4 (by omega)]
  rw [code_join_0_5, get_right len_c10 (by omega)]
  exact congrArg (fun k => code_11[k]?) (by omega)
private theorem code_chunk_12 (off : Nat) (hoff : off < 32) :
    code_join_5_0[384 + off]? = code_12[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_left len_0_6 (by omega)]
  rw [code_join_0_6, get_left len_c12 (by omega)]
  exact congrArg (fun k => code_12[k]?) (by omega)
private theorem code_chunk_13 (off : Nat) (hoff : off < 32) :
    code_join_5_0[416 + off]? = code_13[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_left len_0_6 (by omega)]
  rw [code_join_0_6, get_right len_c12 (by omega)]
  exact congrArg (fun k => code_13[k]?) (by omega)
private theorem code_chunk_14 (off : Nat) (hoff : off < 32) :
    code_join_5_0[448 + off]? = code_14[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_right len_0_6 (by omega)]
  rw [code_join_0_7, get_left len_c14 (by omega)]
  exact congrArg (fun k => code_14[k]?) (by omega)
private theorem code_chunk_15 (off : Nat) (hoff : off < 32) :
    code_join_5_0[480 + off]? = code_15[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_left len_3_0 (by omega)]
  rw [code_join_3_0, get_right len_2_0 (by omega)]
  rw [code_join_2_1, get_right len_1_2 (by omega)]
  rw [code_join_1_3, get_right len_0_6 (by omega)]
  rw [code_join_0_7, get_right len_c14 (by omega)]
  exact congrArg (fun k => code_15[k]?) (by omega)
private theorem code_chunk_16 (off : Nat) (hoff : off < 32) :
    code_join_5_0[512 + off]? = code_16[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_left len_0_8 (by omega)]
  rw [code_join_0_8, get_left len_c16 (by omega)]
  exact congrArg (fun k => code_16[k]?) (by omega)
private theorem code_chunk_17 (off : Nat) (hoff : off < 32) :
    code_join_5_0[544 + off]? = code_17[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_left len_0_8 (by omega)]
  rw [code_join_0_8, get_right len_c16 (by omega)]
  exact congrArg (fun k => code_17[k]?) (by omega)
private theorem code_chunk_18 (off : Nat) (hoff : off < 32) :
    code_join_5_0[576 + off]? = code_18[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_right len_0_8 (by omega)]
  rw [code_join_0_9, get_left len_c18 (by omega)]
  exact congrArg (fun k => code_18[k]?) (by omega)
private theorem code_chunk_19 (off : Nat) (hoff : off < 32) :
    code_join_5_0[608 + off]? = code_19[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_left len_1_4 (by omega)]
  rw [code_join_1_4, get_right len_0_8 (by omega)]
  rw [code_join_0_9, get_right len_c18 (by omega)]
  exact congrArg (fun k => code_19[k]?) (by omega)
private theorem code_chunk_20 (off : Nat) (hoff : off < 32) :
    code_join_5_0[640 + off]? = code_20[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_left len_0_10 (by omega)]
  rw [code_join_0_10, get_left len_c20 (by omega)]
  exact congrArg (fun k => code_20[k]?) (by omega)
private theorem code_chunk_21 (off : Nat) (hoff : off < 32) :
    code_join_5_0[672 + off]? = code_21[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_left len_0_10 (by omega)]
  rw [code_join_0_10, get_right len_c20 (by omega)]
  exact congrArg (fun k => code_21[k]?) (by omega)
private theorem code_chunk_22 (off : Nat) (hoff : off < 32) :
    code_join_5_0[704 + off]? = code_22[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_right len_0_10 (by omega)]
  rw [code_join_0_11, get_left len_c22 (by omega)]
  exact congrArg (fun k => code_22[k]?) (by omega)
private theorem code_chunk_23 (off : Nat) (hoff : off < 32) :
    code_join_5_0[736 + off]? = code_23[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_left len_2_2 (by omega)]
  rw [code_join_2_2, get_right len_1_4 (by omega)]
  rw [code_join_1_5, get_right len_0_10 (by omega)]
  rw [code_join_0_11, get_right len_c22 (by omega)]
  exact congrArg (fun k => code_23[k]?) (by omega)
private theorem code_chunk_24 (off : Nat) (hoff : off < 32) :
    code_join_5_0[768 + off]? = code_24[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_left len_1_6 (by omega)]
  rw [code_join_1_6, get_left len_0_12 (by omega)]
  rw [code_join_0_12, get_left len_c24 (by omega)]
  exact congrArg (fun k => code_24[k]?) (by omega)
private theorem code_chunk_25 (off : Nat) (hoff : off < 32) :
    code_join_5_0[800 + off]? = code_25[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_left len_1_6 (by omega)]
  rw [code_join_1_6, get_left len_0_12 (by omega)]
  rw [code_join_0_12, get_right len_c24 (by omega)]
  exact congrArg (fun k => code_25[k]?) (by omega)
private theorem code_chunk_26 (off : Nat) (hoff : off < 32) :
    code_join_5_0[832 + off]? = code_26[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_left len_1_6 (by omega)]
  rw [code_join_1_6, get_right len_0_12 (by omega)]
  rw [code_join_0_13, get_left len_c26 (by omega)]
  exact congrArg (fun k => code_26[k]?) (by omega)
private theorem code_chunk_27 (off : Nat) (hoff : off < 32) :
    code_join_5_0[864 + off]? = code_27[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_left len_1_6 (by omega)]
  rw [code_join_1_6, get_right len_0_12 (by omega)]
  rw [code_join_0_13, get_right len_c26 (by omega)]
  exact congrArg (fun k => code_27[k]?) (by omega)
private theorem code_chunk_28 (off : Nat) (hoff : off < 32) :
    code_join_5_0[896 + off]? = code_28[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_right len_1_6 (by omega)]
  rw [code_join_1_7, get_left len_0_14 (by omega)]
  rw [code_join_0_14, get_left len_c28 (by omega)]
  exact congrArg (fun k => code_28[k]?) (by omega)
private theorem code_chunk_29 (off : Nat) (hoff : off < 32) :
    code_join_5_0[928 + off]? = code_29[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_right len_1_6 (by omega)]
  rw [code_join_1_7, get_left len_0_14 (by omega)]
  rw [code_join_0_14, get_right len_c28 (by omega)]
  exact congrArg (fun k => code_29[k]?) (by omega)
private theorem code_chunk_30 (off : Nat) (hoff : off < 32) :
    code_join_5_0[960 + off]? = code_30[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_right len_1_6 (by omega)]
  rw [code_join_1_7, get_right len_0_14 (by omega)]
  rw [code_join_0_15, get_left len_c30 (by omega)]
  exact congrArg (fun k => code_30[k]?) (by omega)
private theorem code_chunk_31 (off : Nat) (hoff : off < 32) :
    code_join_5_0[992 + off]? = code_31[off]? := by
  rw [code_join_5_0, get_left len_4_0 (by omega)]
  rw [code_join_4_0, get_right len_3_0 (by omega)]
  rw [code_join_3_1, get_right len_2_2 (by omega)]
  rw [code_join_2_3, get_right len_1_6 (by omega)]
  rw [code_join_1_7, get_right len_0_14 (by omega)]
  rw [code_join_0_15, get_right len_c30 (by omega)]
  exact congrArg (fun k => code_31[k]?) (by omega)
private theorem code_chunk_32 (off : Nat) (hoff : off < 32) :
    code_join_5_0[1024 + off]? = code_32[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_left len_1_8 (by omega)]
  rw [code_join_1_8, get_left len_0_16 (by omega)]
  rw [code_join_0_16, get_left len_c32 (by omega)]
  exact congrArg (fun k => code_32[k]?) (by omega)
private theorem code_chunk_33 (off : Nat) (hoff : off < 32) :
    code_join_5_0[1056 + off]? = code_33[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_left len_1_8 (by omega)]
  rw [code_join_1_8, get_left len_0_16 (by omega)]
  rw [code_join_0_16, get_right len_c32 (by omega)]
  exact congrArg (fun k => code_33[k]?) (by omega)
private theorem code_chunk_34 (off : Nat) (hoff : off < 32) :
    code_join_5_0[1088 + off]? = code_34[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_left len_1_8 (by omega)]
  rw [code_join_1_8, get_right len_0_16 (by omega)]
  rw [code_join_0_17, get_left len_c34 (by omega)]
  exact congrArg (fun k => code_34[k]?) (by omega)
private theorem code_chunk_35 (off : Nat) (hoff : off < 32) :
    code_join_5_0[1120 + off]? = code_35[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_left len_1_8 (by omega)]
  rw [code_join_1_8, get_right len_0_16 (by omega)]
  rw [code_join_0_17, get_right len_c34 (by omega)]
  exact congrArg (fun k => code_35[k]?) (by omega)
private theorem code_chunk_36 (off : Nat) (hoff : off < 32) :
    code_join_5_0[1152 + off]? = code_36[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_right len_1_8 (by omega)]
  rw [code_join_1_9, get_left len_0_18 (by omega)]
  rw [code_join_0_18, get_left len_c36 (by omega)]
  exact congrArg (fun k => code_36[k]?) (by omega)
private theorem code_chunk_37 (off : Nat) (hoff : off < 32) :
    code_join_5_0[1184 + off]? = code_37[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_right len_1_8 (by omega)]
  rw [code_join_1_9, get_left len_0_18 (by omega)]
  rw [code_join_0_18, get_right len_c36 (by omega)]
  exact congrArg (fun k => code_37[k]?) (by omega)
private theorem code_chunk_38 (off : Nat) (hoff : off < 28) :
    code_join_5_0[1216 + off]? = code_38[off]? := by
  rw [code_join_5_0, get_right len_4_0 (by omega)]
  rw [code_join_2_4, get_right len_1_8 (by omega)]
  rw [code_join_1_9, get_right len_0_18 (by omega)]
  exact congrArg (fun k => code_38[k]?) (by omega)

theorem code_at_eq (idx : Nat) (w : Nat) (hidx : idx < 1244)
    (hchunk : (chunkList (idx / 32))[idx % 32]? = some w) :
    RiscvArtifact.image.code[idx]? = some (BitVec.ofNat 32 w) := by
  simp only [RiscvArtifact.image, List.getElem?_map]
  have h1 : code_join_5_0[idx]? = (chunkList (idx / 32))[idx % 32]? := by
    have hq : idx / 32 < 39 := by omega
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
    · exact code_chunk_25 r hmod
    · exact code_chunk_26 r hmod
    · exact code_chunk_27 r hmod
    · exact code_chunk_28 r hmod
    · exact code_chunk_29 r hmod
    · exact code_chunk_30 r hmod
    · exact code_chunk_31 r hmod
    · exact code_chunk_32 r hmod
    · exact code_chunk_33 r hmod
    · exact code_chunk_34 r hmod
    · exact code_chunk_35 r hmod
    · exact code_chunk_36 r hmod
    · exact code_chunk_37 r hmod
    · exact code_chunk_38 r (by omega)
  rw [h1, hchunk]; rfl

theorem decode_at (idx : Nat) (w : Nat) (instr : Instruction)
    (hidx : idx < 1244)
    (hchunk : (chunkList (idx / 32))[idx % 32]? = some w)
    (hdec : decodeInstruction (BitVec.ofNat 32 w) = some instr) :
    (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some instr := by
  rw [code_at_eq idx w hidx hchunk]; exact hdec

end HermiteSVP.LLL12
