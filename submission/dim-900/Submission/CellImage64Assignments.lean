import Submission.CellControlAssign64
import Submission.CellImage64Decoded

set_option autoImplicit false
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellIndex64

theorem assign_input_coordinates : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[299+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 299 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_input_rows : ∀i (hi : i < (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))).length),
    (image.code[293+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 293 (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))) (by rfl)

theorem assign_gram_products : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[363+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 363 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_gram_columns : ∀i (hi : i < (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0))).length),
    (image.code[343+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 343 (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0))) (by rfl)

theorem assign_gram_rows : ∀i (hi : i < (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))).length),
    (image.code[337+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 337 (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))) (by rfl)

theorem assign_zero_nu_columns : ∀i (hi : i < (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0))).length),
    (image.code[520+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 520 (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0))) (by rfl)

theorem assign_zero_nu_rows : ∀i (hi : i < (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))).length),
    (image.code[514+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 514 (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))) (by rfl)

theorem assign_schur_sigma : ∀i (hi : i < (CellControlAssign64.block ⟨8,by decide⟩ (.literal (1))).length),
    (image.code[644+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨8,by decide⟩ (.literal (1)))[i]) :=
  decoded_slice image 644 (CellControlAssign64.block ⟨8,by decide⟩ (.literal (1))) (by rfl)

theorem assign_schur_columns : ∀i (hi : i < (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0))).length),
    (image.code[560+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 560 (CellControlAssign64.block ⟨5,by decide⟩ (.literal (0))) (by rfl)

theorem assign_schur_rows : ∀i (hi : i < (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))).length),
    (image.code[551+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 551 (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))) (by rfl)

theorem assign_copy_determinants : ∀i (hi : i < (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))).length),
    (image.code[949+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 949 (CellControlAssign64.block ⟨6,by decide⟩ (.literal (0))) (by rfl)

theorem assign_stage_active_row : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[1012+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 1012 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_size_basis_coordinates : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[1361+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 1361 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_size_nu_prefix : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[1473+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 1473 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_size_columns : ∀i (hi : i < (CellControlAssign64.block ⟨4,by decide⟩ (.literal (0))).length),
    (image.code[1078+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨4,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 1078 (CellControlAssign64.block ⟨4,by decide⟩ (.literal (0))) (by rfl)

theorem assign_commit_active_row : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[1688+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 1688 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_swap_basis_coordinates : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[2358+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 2358 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_swap_nu_prefix : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[2455+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 2455 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

theorem assign_swap_nu_tail : ∀i (hi : i < (CellControlAssign64.block ⟨6,by decide⟩ (.control ⟨10,by decide⟩ (0))).length),
    (image.code[2552+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.control ⟨10,by decide⟩ (0)))[i]) :=
  decoded_slice image 2552 (CellControlAssign64.block ⟨6,by decide⟩ (.control ⟨10,by decide⟩ (0))) (by rfl)

theorem assign_output_coordinates : ∀i (hi : i < (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))).length),
    (image.code[2989+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0)))[i]) :=
  decoded_slice image 2989 (CellControlAssign64.block ⟨7,by decide⟩ (.literal (0))) (by rfl)

end HermiteSVP.Lll.CellImage64
