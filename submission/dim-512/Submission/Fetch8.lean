import Submission.Code

/-! Decoded instruction lemmas for `fp_enum_wrap_loc` (160) & `FullSD-160` (`3828..4131`). -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_3828 : (image.code[3828]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3828 (by unfold codeLen; omega)]; rfl
theorem dec_3829 : (image.code[3829]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 3829 (by unfold codeLen; omega)]; rfl
theorem dec_3830 : (image.code[3830]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 3830 (by unfold codeLen; omega)]; rfl
theorem dec_3831 : (image.code[3831]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (384 : BitVec 12))) := by rw [root_getElem?_eq 3831 (by unfold codeLen; omega)]; rfl
theorem dec_3832 : (image.code[3832]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 3832 (by unfold codeLen; omega)]; rfl
theorem dec_3833 : (image.code[3833]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 3833 (by unfold codeLen; omega)]; rfl
theorem dec_3834 : (image.code[3834]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (123 : BitVec 12))) := by rw [root_getElem?_eq 3834 (by unfold codeLen; omega)]; rfl
theorem dec_3835 : (image.code[3835]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (11 : BitVec 6))) := by rw [root_getElem?_eq 3835 (by unfold codeLen; omega)]; rfl
theorem dec_3836 : (image.code[3836]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (80 : BitVec 12))) := by rw [root_getElem?_eq 3836 (by unfold codeLen; omega)]; rfl
theorem dec_3837 : (image.code[3837]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x6)) := by rw [root_getElem?_eq 3837 (by unfold codeLen; omega)]; rfl
theorem dec_3838 : (image.code[3838]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (96 : BitVec 12))) := by rw [root_getElem?_eq 3838 (by unfold codeLen; omega)]; rfl
theorem dec_3839 : (image.code[3839]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x6)) := by rw [root_getElem?_eq 3839 (by unfold codeLen; omega)]; rfl
theorem dec_3840 : (image.code[3840]?).bind decodeInstruction = some (.base (.JAL .x0 (44 : BitVec 21))) := by rw [root_getElem?_eq 3840 (by unfold codeLen; omega)]; rfl
theorem dec_3841 : (image.code[3841]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3841 (by unfold codeLen; omega)]; rfl
theorem dec_3842 : (image.code[3842]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 3842 (by unfold codeLen; omega)]; rfl
theorem dec_3843 : (image.code[3843]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 3843 (by unfold codeLen; omega)]; rfl
theorem dec_3844 : (image.code[3844]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (384 : BitVec 12))) := by rw [root_getElem?_eq 3844 (by unfold codeLen; omega)]; rfl
theorem dec_3845 : (image.code[3845]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 3845 (by unfold codeLen; omega)]; rfl
theorem dec_3846 : (image.code[3846]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 3846 (by unfold codeLen; omega)]; rfl
theorem dec_3847 : (image.code[3847]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (123 : BitVec 12))) := by rw [root_getElem?_eq 3847 (by unfold codeLen; omega)]; rfl
theorem dec_3848 : (image.code[3848]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (11 : BitVec 6))) := by rw [root_getElem?_eq 3848 (by unfold codeLen; omega)]; rfl
theorem dec_3849 : (image.code[3849]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (80 : BitVec 12))) := by rw [root_getElem?_eq 3849 (by unfold codeLen; omega)]; rfl
theorem dec_3850 : (image.code[3850]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x6)) := by rw [root_getElem?_eq 3850 (by unfold codeLen; omega)]; rfl
theorem dec_3851 : (image.code[3851]?).bind decodeInstruction = some (.base (.SUB .x6 .x11 .x10)) := by rw [root_getElem?_eq 3851 (by unfold codeLen; omega)]; rfl
theorem dec_3852 : (image.code[3852]?).bind decodeInstruction = some (.base (.SD .x7 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 3852 (by unfold codeLen; omega)]; rfl
theorem dec_3853 : (image.code[3853]?).bind decodeInstruction = some (.base (.SD .x7 .x8 (8 : BitVec 12))) := by rw [root_getElem?_eq 3853 (by unfold codeLen; omega)]; rfl
theorem dec_3854 : (image.code[3854]?).bind decodeInstruction = some (.base (.SD .x7 .x10 (16 : BitVec 12))) := by rw [root_getElem?_eq 3854 (by unfold codeLen; omega)]; rfl
theorem dec_3855 : (image.code[3855]?).bind decodeInstruction = some (.base (.SD .x7 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 3855 (by unfold codeLen; omega)]; rfl
theorem dec_3856 : (image.code[3856]?).bind decodeInstruction = some (.base (.SD .x7 .x23 (32 : BitVec 12))) := by rw [root_getElem?_eq 3856 (by unfold codeLen; omega)]; rfl
theorem dec_3857 : (image.code[3857]?).bind decodeInstruction = some (.base (.SD .x7 .x26 (40 : BitVec 12))) := by rw [root_getElem?_eq 3857 (by unfold codeLen; omega)]; rfl
theorem dec_3858 : (image.code[3858]?).bind decodeInstruction = some (.base (.SD .x7 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 3858 (by unfold codeLen; omega)]; rfl
theorem dec_3859 : (image.code[3859]?).bind decodeInstruction = some (.base (.MUL .x12 .x10 .x18)) := by rw [root_getElem?_eq 3859 (by unfold codeLen; omega)]; rfl
theorem dec_3860 : (image.code[3860]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x12)) := by rw [root_getElem?_eq 3860 (by unfold codeLen; omega)]; rfl
theorem dec_3861 : (image.code[3861]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (93 : BitVec 12))) := by rw [root_getElem?_eq 3861 (by unfold codeLen; omega)]; rfl
theorem dec_3862 : (image.code[3862]?).bind decodeInstruction = some (.base (.SLLI .x14 .x13 (3 : BitVec 6))) := by rw [root_getElem?_eq 3862 (by unfold codeLen; omega)]; rfl
theorem dec_3863 : (image.code[3863]?).bind decodeInstruction = some (.base (.ADD .x14 .x12 .x14)) := by rw [root_getElem?_eq 3863 (by unfold codeLen; omega)]; rfl
theorem dec_3864 : (image.code[3864]?).bind decodeInstruction = some (.base (.LD .x15 .x14 (0 : BitVec 12))) := by rw [root_getElem?_eq 3864 (by unfold codeLen; omega)]; rfl
theorem dec_3865 : (image.code[3865]?).bind decodeInstruction = some (.base (.BNE .x15 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 3865 (by unfold codeLen; omega)]; rfl
theorem dec_3866 : (image.code[3866]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3866 (by unfold codeLen; omega)]; rfl
theorem dec_3867 : (image.code[3867]?).bind decodeInstruction = some (.base (.BGE .x13 .x0 (8172 : BitVec 13))) := by rw [root_getElem?_eq 3867 (by unfold codeLen; omega)]; rfl
theorem dec_3868 : (image.code[3868]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3868 (by unfold codeLen; omega)]; rfl
theorem dec_3869 : (image.code[3869]?).bind decodeInstruction = some (.base (.ADDI .x28 .x13 (4093 : BitVec 12))) := by rw [root_getElem?_eq 3869 (by unfold codeLen; omega)]; rfl
theorem dec_3870 : (image.code[3870]?).bind decodeInstruction = some (.base (.BGE .x28 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 3870 (by unfold codeLen; omega)]; rfl
theorem dec_3871 : (image.code[3871]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3871 (by unfold codeLen; omega)]; rfl
theorem dec_3872 : (image.code[3872]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 3872 (by unfold codeLen; omega)]; rfl
theorem dec_3873 : (image.code[3873]?).bind decodeInstruction = some (.base (.ADDI .x29 .x7 (64 : BitVec 12))) := by rw [root_getElem?_eq 3873 (by unfold codeLen; omega)]; rfl
theorem dec_3874 : (image.code[3874]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3874 (by unfold codeLen; omega)]; rfl
theorem dec_3875 : (image.code[3875]?).bind decodeInstruction = some (.base (.BGE .x13 .x6 (220 : BitVec 13))) := by rw [root_getElem?_eq 3875 (by unfold codeLen; omega)]; rfl
theorem dec_3876 : (image.code[3876]?).bind decodeInstruction = some (.base (.ADD .x14 .x10 .x13)) := by rw [root_getElem?_eq 3876 (by unfold codeLen; omega)]; rfl
theorem dec_3877 : (image.code[3877]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x18)) := by rw [root_getElem?_eq 3877 (by unfold codeLen; omega)]; rfl
theorem dec_3878 : (image.code[3878]?).bind decodeInstruction = some (.base (.ADD .x14 .x23 .x14)) := by rw [root_getElem?_eq 3878 (by unfold codeLen; omega)]; rfl
theorem dec_3879 : (image.code[3879]?).bind decodeInstruction = some (.base (.SLLI .x15 .x13 (6 : BitVec 6))) := by rw [root_getElem?_eq 3879 (by unfold codeLen; omega)]; rfl
theorem dec_3880 : (image.code[3880]?).bind decodeInstruction = some (.base (.ADD .x15 .x29 .x15)) := by rw [root_getElem?_eq 3880 (by unfold codeLen; omega)]; rfl
theorem dec_3881 : (image.code[3881]?).bind decodeInstruction = some (.base (.ADDI .x30 .x28 (6 : BitVec 12))) := by rw [root_getElem?_eq 3881 (by unfold codeLen; omega)]; rfl
theorem dec_3882 : (image.code[3882]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 3882 (by unfold codeLen; omega)]; rfl
theorem dec_3883 : (image.code[3883]?).bind decodeInstruction = some (.base (.BGE .x30 .x31 (28 : BitVec 13))) := by rw [root_getElem?_eq 3883 (by unfold codeLen; omega)]; rfl
theorem dec_3884 : (image.code[3884]?).bind decodeInstruction = some (.base (.SLLI .x31 .x30 (3 : BitVec 6))) := by rw [root_getElem?_eq 3884 (by unfold codeLen; omega)]; rfl
theorem dec_3885 : (image.code[3885]?).bind decodeInstruction = some (.base (.ADD .x31 .x14 .x31)) := by rw [root_getElem?_eq 3885 (by unfold codeLen; omega)]; rfl
theorem dec_3886 : (image.code[3886]?).bind decodeInstruction = some (.base (.LD .x5 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3886 (by unfold codeLen; omega)]; rfl
theorem dec_3887 : (image.code[3887]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (48 : BitVec 13))) := by rw [root_getElem?_eq 3887 (by unfold codeLen; omega)]; rfl
theorem dec_3888 : (image.code[3888]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (1 : BitVec 12))) := by rw [root_getElem?_eq 3888 (by unfold codeLen; omega)]; rfl
theorem dec_3889 : (image.code[3889]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 3889 (by unfold codeLen; omega)]; rfl
theorem dec_3890 : (image.code[3890]?).bind decodeInstruction = some (.base (.ADDI .x30 .x28 (5 : BitVec 12))) := by rw [root_getElem?_eq 3890 (by unfold codeLen; omega)]; rfl
theorem dec_3891 : (image.code[3891]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 3891 (by unfold codeLen; omega)]; rfl
theorem dec_3892 : (image.code[3892]?).bind decodeInstruction = some (.base (.BGE .x30 .x31 (72 : BitVec 13))) := by rw [root_getElem?_eq 3892 (by unfold codeLen; omega)]; rfl
theorem dec_3893 : (image.code[3893]?).bind decodeInstruction = some (.base (.SLLI .x31 .x30 (3 : BitVec 6))) := by rw [root_getElem?_eq 3893 (by unfold codeLen; omega)]; rfl
theorem dec_3894 : (image.code[3894]?).bind decodeInstruction = some (.base (.ADD .x31 .x14 .x31)) := by rw [root_getElem?_eq 3894 (by unfold codeLen; omega)]; rfl
theorem dec_3895 : (image.code[3895]?).bind decodeInstruction = some (.base (.LD .x5 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3895 (by unfold codeLen; omega)]; rfl
theorem dec_3896 : (image.code[3896]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (32 : BitVec 6))) := by rw [root_getElem?_eq 3896 (by unfold codeLen; omega)]; rfl
theorem dec_3897 : (image.code[3897]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 3897 (by unfold codeLen; omega)]; rfl
theorem dec_3898 : (image.code[3898]?).bind decodeInstruction = some (.base (.JAL .x0 (48 : BitVec 21))) := by rw [root_getElem?_eq 3898 (by unfold codeLen; omega)]; rfl
theorem dec_3899 : (image.code[3899]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3899 (by unfold codeLen; omega)]; rfl
theorem dec_3900 : (image.code[3900]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 3900 (by unfold codeLen; omega)]; rfl
theorem dec_3901 : (image.code[3901]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3901 (by unfold codeLen; omega)]; rfl
theorem dec_3902 : (image.code[3902]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (24 : BitVec 12))) := by rw [root_getElem?_eq 3902 (by unfold codeLen; omega)]; rfl
theorem dec_3903 : (image.code[3903]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (32 : BitVec 12))) := by rw [root_getElem?_eq 3903 (by unfold codeLen; omega)]; rfl
theorem dec_3904 : (image.code[3904]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3904 (by unfold codeLen; omega)]; rfl
theorem dec_3905 : (image.code[3905]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (32 : BitVec 6))) := by rw [root_getElem?_eq 3905 (by unfold codeLen; omega)]; rfl
theorem dec_3906 : (image.code[3906]?).bind decodeInstruction = some (.base (.SD .x15 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 3906 (by unfold codeLen; omega)]; rfl
theorem dec_3907 : (image.code[3907]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (48 : BitVec 12))) := by rw [root_getElem?_eq 3907 (by unfold codeLen; omega)]; rfl
theorem dec_3908 : (image.code[3908]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (56 : BitVec 12))) := by rw [root_getElem?_eq 3908 (by unfold codeLen; omega)]; rfl
theorem dec_3909 : (image.code[3909]?).bind decodeInstruction = some (.base (.JAL .x0 (76 : BitVec 21))) := by rw [root_getElem?_eq 3909 (by unfold codeLen; omega)]; rfl
theorem dec_3910 : (image.code[3910]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3910 (by unfold codeLen; omega)]; rfl
theorem dec_3911 : (image.code[3911]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 3911 (by unfold codeLen; omega)]; rfl
theorem dec_3912 : (image.code[3912]?).bind decodeInstruction = some (.base (.BGE .x30 .x31 (56 : BitVec 13))) := by rw [root_getElem?_eq 3912 (by unfold codeLen; omega)]; rfl
theorem dec_3913 : (image.code[3913]?).bind decodeInstruction = some (.base (.ADD .x31 .x28 .x30)) := by rw [root_getElem?_eq 3913 (by unfold codeLen; omega)]; rfl
theorem dec_3914 : (image.code[3914]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 3914 (by unfold codeLen; omega)]; rfl
theorem dec_3915 : (image.code[3915]?).bind decodeInstruction = some (.base (.BGE .x31 .x5 (20 : BitVec 13))) := by rw [root_getElem?_eq 3915 (by unfold codeLen; omega)]; rfl
theorem dec_3916 : (image.code[3916]?).bind decodeInstruction = some (.base (.SLLI .x31 .x31 (3 : BitVec 6))) := by rw [root_getElem?_eq 3916 (by unfold codeLen; omega)]; rfl
theorem dec_3917 : (image.code[3917]?).bind decodeInstruction = some (.base (.ADD .x31 .x14 .x31)) := by rw [root_getElem?_eq 3917 (by unfold codeLen; omega)]; rfl
theorem dec_3918 : (image.code[3918]?).bind decodeInstruction = some (.base (.LD .x5 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3918 (by unfold codeLen; omega)]; rfl
theorem dec_3919 : (image.code[3919]?).bind decodeInstruction = some (.base (.JAL .x0 (8 : BitVec 21))) := by rw [root_getElem?_eq 3919 (by unfold codeLen; omega)]; rfl
theorem dec_3920 : (image.code[3920]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3920 (by unfold codeLen; omega)]; rfl
theorem dec_3921 : (image.code[3921]?).bind decodeInstruction = some (.base (.SLLI .x31 .x30 (3 : BitVec 6))) := by rw [root_getElem?_eq 3921 (by unfold codeLen; omega)]; rfl
theorem dec_3922 : (image.code[3922]?).bind decodeInstruction = some (.base (.ADD .x31 .x15 .x31)) := by rw [root_getElem?_eq 3922 (by unfold codeLen; omega)]; rfl
theorem dec_3923 : (image.code[3923]?).bind decodeInstruction = some (.base (.SD .x31 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 3923 (by unfold codeLen; omega)]; rfl
theorem dec_3924 : (image.code[3924]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (1 : BitVec 12))) := by rw [root_getElem?_eq 3924 (by unfold codeLen; omega)]; rfl
theorem dec_3925 : (image.code[3925]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 3925 (by unfold codeLen; omega)]; rfl
theorem dec_3926 : (image.code[3926]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (48 : BitVec 12))) := by rw [root_getElem?_eq 3926 (by unfold codeLen; omega)]; rfl
theorem dec_3927 : (image.code[3927]?).bind decodeInstruction = some (.base (.SD .x15 .x0 (56 : BitVec 12))) := by rw [root_getElem?_eq 3927 (by unfold codeLen; omega)]; rfl
theorem dec_3928 : (image.code[3928]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (1 : BitVec 12))) := by rw [root_getElem?_eq 3928 (by unfold codeLen; omega)]; rfl
theorem dec_3929 : (image.code[3929]?).bind decodeInstruction = some (.base (.JAL .x0 (2096936 : BitVec 21))) := by rw [root_getElem?_eq 3929 (by unfold codeLen; omega)]; rfl
theorem dec_3930 : (image.code[3930]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 3930 (by unfold codeLen; omega)]; rfl
theorem dec_3931 : (image.code[3931]?).bind decodeInstruction = some (.base (.SLLI .x30 .x30 (10 : BitVec 6))) := by rw [root_getElem?_eq 3931 (by unfold codeLen; omega)]; rfl
theorem dec_3932 : (image.code[3932]?).bind decodeInstruction = some (.base (.ADD .x30 .x29 .x30)) := by rw [root_getElem?_eq 3932 (by unfold codeLen; omega)]; rfl
theorem dec_3933 : (image.code[3933]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3933 (by unfold codeLen; omega)]; rfl
theorem dec_3934 : (image.code[3934]?).bind decodeInstruction = some (.base (.BGE .x13 .x6 (136 : BitVec 13))) := by rw [root_getElem?_eq 3934 (by unfold codeLen; omega)]; rfl
theorem dec_3935 : (image.code[3935]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3935 (by unfold codeLen; omega)]; rfl
theorem dec_3936 : (image.code[3936]?).bind decodeInstruction = some (.base (.BGE .x14 .x13 (120 : BitVec 13))) := by rw [root_getElem?_eq 3936 (by unfold codeLen; omega)]; rfl
theorem dec_3937 : (image.code[3937]?).bind decodeInstruction = some (.base (.ADD .x15 .x10 .x13)) := by rw [root_getElem?_eq 3937 (by unfold codeLen; omega)]; rfl
theorem dec_3938 : (image.code[3938]?).bind decodeInstruction = some (.base (.ADDI .x31 .x15 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3938 (by unfold codeLen; omega)]; rfl
theorem dec_3939 : (image.code[3939]?).bind decodeInstruction = some (.base (.MUL .x15 .x15 .x31)) := by rw [root_getElem?_eq 3939 (by unfold codeLen; omega)]; rfl
theorem dec_3940 : (image.code[3940]?).bind decodeInstruction = some (.base (.SRLI .x15 .x15 (1 : BitVec 6))) := by rw [root_getElem?_eq 3940 (by unfold codeLen; omega)]; rfl
theorem dec_3941 : (image.code[3941]?).bind decodeInstruction = some (.base (.ADD .x31 .x10 .x14)) := by rw [root_getElem?_eq 3941 (by unfold codeLen; omega)]; rfl
theorem dec_3942 : (image.code[3942]?).bind decodeInstruction = some (.base (.ADD .x15 .x15 .x31)) := by rw [root_getElem?_eq 3942 (by unfold codeLen; omega)]; rfl
theorem dec_3943 : (image.code[3943]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (384 : BitVec 12))) := by rw [root_getElem?_eq 3943 (by unfold codeLen; omega)]; rfl
theorem dec_3944 : (image.code[3944]?).bind decodeInstruction = some (.base (.MUL .x15 .x15 .x31)) := by rw [root_getElem?_eq 3944 (by unfold codeLen; omega)]; rfl
theorem dec_3945 : (image.code[3945]?).bind decodeInstruction = some (.base (.ADD .x15 .x26 .x15)) := by rw [root_getElem?_eq 3945 (by unfold codeLen; omega)]; rfl
theorem dec_3946 : (image.code[3946]?).bind decodeInstruction = some (.base (.ADDI .x15 .x15 (344 : BitVec 12))) := by rw [root_getElem?_eq 3946 (by unfold codeLen; omega)]; rfl
theorem dec_3947 : (image.code[3947]?).bind decodeInstruction = some (.base (.ADDI .x31 .x13 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3947 (by unfold codeLen; omega)]; rfl
theorem dec_3948 : (image.code[3948]?).bind decodeInstruction = some (.base (.MUL .x31 .x13 .x31)) := by rw [root_getElem?_eq 3948 (by unfold codeLen; omega)]; rfl
theorem dec_3949 : (image.code[3949]?).bind decodeInstruction = some (.base (.SRLI .x31 .x31 (1 : BitVec 6))) := by rw [root_getElem?_eq 3949 (by unfold codeLen; omega)]; rfl
theorem dec_3950 : (image.code[3950]?).bind decodeInstruction = some (.base (.ADD .x31 .x31 .x14)) := by rw [root_getElem?_eq 3950 (by unfold codeLen; omega)]; rfl
theorem dec_3951 : (image.code[3951]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 3951 (by unfold codeLen; omega)]; rfl
theorem dec_3952 : (image.code[3952]?).bind decodeInstruction = some (.base (.MUL .x31 .x31 .x5)) := by rw [root_getElem?_eq 3952 (by unfold codeLen; omega)]; rfl
theorem dec_3953 : (image.code[3953]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x31)) := by rw [root_getElem?_eq 3953 (by unfold codeLen; omega)]; rfl
theorem dec_3954 : (image.code[3954]?).bind decodeInstruction = some (.base (.LD .x5 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 3954 (by unfold codeLen; omega)]; rfl
theorem dec_3955 : (image.code[3955]?).bind decodeInstruction = some (.base (.SD .x31 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 3955 (by unfold codeLen; omega)]; rfl
theorem dec_3956 : (image.code[3956]?).bind decodeInstruction = some (.base (.LD .x5 .x15 (8 : BitVec 12))) := by rw [root_getElem?_eq 3956 (by unfold codeLen; omega)]; rfl
theorem dec_3957 : (image.code[3957]?).bind decodeInstruction = some (.base (.SD .x31 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 3957 (by unfold codeLen; omega)]; rfl
theorem dec_3958 : (image.code[3958]?).bind decodeInstruction = some (.base (.LD .x5 .x15 (16 : BitVec 12))) := by rw [root_getElem?_eq 3958 (by unfold codeLen; omega)]; rfl
theorem dec_3959 : (image.code[3959]?).bind decodeInstruction = some (.base (.SD .x31 .x5 (16 : BitVec 12))) := by rw [root_getElem?_eq 3959 (by unfold codeLen; omega)]; rfl
theorem dec_3960 : (image.code[3960]?).bind decodeInstruction = some (.base (.LD .x5 .x15 (24 : BitVec 12))) := by rw [root_getElem?_eq 3960 (by unfold codeLen; omega)]; rfl
theorem dec_3961 : (image.code[3961]?).bind decodeInstruction = some (.base (.SD .x31 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 3961 (by unfold codeLen; omega)]; rfl
theorem dec_3962 : (image.code[3962]?).bind decodeInstruction = some (.base (.LD .x5 .x15 (32 : BitVec 12))) := by rw [root_getElem?_eq 3962 (by unfold codeLen; omega)]; rfl
theorem dec_3963 : (image.code[3963]?).bind decodeInstruction = some (.base (.SD .x31 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 3963 (by unfold codeLen; omega)]; rfl
theorem dec_3964 : (image.code[3964]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 3964 (by unfold codeLen; omega)]; rfl
theorem dec_3965 : (image.code[3965]?).bind decodeInstruction = some (.base (.JAL .x0 (2097036 : BitVec 21))) := by rw [root_getElem?_eq 3965 (by unfold codeLen; omega)]; rfl
theorem dec_3966 : (image.code[3966]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (1 : BitVec 12))) := by rw [root_getElem?_eq 3966 (by unfold codeLen; omega)]; rfl
theorem dec_3967 : (image.code[3967]?).bind decodeInstruction = some (.base (.JAL .x0 (2097020 : BitVec 21))) := by rw [root_getElem?_eq 3967 (by unfold codeLen; omega)]; rfl
theorem dec_3968 : (image.code[3968]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3968 (by unfold codeLen; omega)]; rfl
theorem dec_3969 : (image.code[3969]?).bind decodeInstruction = some (.base (.SD .x22 .x5 (1280 : BitVec 12))) := by rw [root_getElem?_eq 3969 (by unfold codeLen; omega)]; rfl
theorem dec_3970 : (image.code[3970]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1288 : BitVec 12))) := by rw [root_getElem?_eq 3970 (by unfold codeLen; omega)]; rfl
theorem dec_3971 : (image.code[3971]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1296 : BitVec 12))) := by rw [root_getElem?_eq 3971 (by unfold codeLen; omega)]; rfl
theorem dec_3972 : (image.code[3972]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1304 : BitVec 12))) := by rw [root_getElem?_eq 3972 (by unfold codeLen; omega)]; rfl
theorem dec_3973 : (image.code[3973]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1312 : BitVec 12))) := by rw [root_getElem?_eq 3973 (by unfold codeLen; omega)]; rfl
theorem dec_3974 : (image.code[3974]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1320 : BitVec 12))) := by rw [root_getElem?_eq 3974 (by unfold codeLen; omega)]; rfl
theorem dec_3975 : (image.code[3975]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1328 : BitVec 12))) := by rw [root_getElem?_eq 3975 (by unfold codeLen; omega)]; rfl
theorem dec_3976 : (image.code[3976]?).bind decodeInstruction = some (.base (.SD .x22 .x0 (1336 : BitVec 12))) := by rw [root_getElem?_eq 3976 (by unfold codeLen; omega)]; rfl
theorem dec_3977 : (image.code[3977]?).bind decodeInstruction = some (.base (.ADD .x8 .x6 .x0)) := by rw [root_getElem?_eq 3977 (by unfold codeLen; omega)]; rfl
theorem dec_3978 : (image.code[3978]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 3978 (by unfold codeLen; omega)]; rfl
theorem dec_3979 : (image.code[3979]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 3979 (by unfold codeLen; omega)]; rfl
theorem dec_3980 : (image.code[3980]?).bind decodeInstruction = some (.base (.ADD .x23 .x29 .x0)) := by rw [root_getElem?_eq 3980 (by unfold codeLen; omega)]; rfl
theorem dec_3981 : (image.code[3981]?).bind decodeInstruction = some (.base (.ADD .x26 .x30 .x0)) := by rw [root_getElem?_eq 3981 (by unfold codeLen; omega)]; rfl
theorem dec_3982 : (image.code[3982]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3982 (by unfold codeLen; omega)]; rfl
theorem dec_3983 : (image.code[3983]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x0)) := by rw [root_getElem?_eq 3983 (by unfold codeLen; omega)]; rfl
theorem dec_3984 : (image.code[3984]?).bind decodeInstruction = some (.base (.JAL .x1 (2089556 : BitVec 21))) := by rw [root_getElem?_eq 3984 (by unfold codeLen; omega)]; rfl
theorem dec_3985 : (image.code[3985]?).bind decodeInstruction = some (.base (.ADDI .x7 .x23 (4032 : BitVec 12))) := by rw [root_getElem?_eq 3985 (by unfold codeLen; omega)]; rfl
theorem dec_3986 : (image.code[3986]?).bind decodeInstruction = some (.base (.LD .x5 .x7 (56 : BitVec 12))) := by rw [root_getElem?_eq 3986 (by unfold codeLen; omega)]; rfl
theorem dec_3987 : (image.code[3987]?).bind decodeInstruction = some (.base (.LD .x6 .x7 (24 : BitVec 12))) := by rw [root_getElem?_eq 3987 (by unfold codeLen; omega)]; rfl
theorem dec_3988 : (image.code[3988]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (48 : BitVec 12))) := by rw [root_getElem?_eq 3988 (by unfold codeLen; omega)]; rfl
theorem dec_3989 : (image.code[3989]?).bind decodeInstruction = some (.base (.LD .x29 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 3989 (by unfold codeLen; omega)]; rfl
theorem dec_3990 : (image.code[3990]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (72 : BitVec 12))) := by rw [root_getElem?_eq 3990 (by unfold codeLen; omega)]; rfl
theorem dec_3991 : (image.code[3991]?).bind decodeInstruction = some (.base (.LD .x31 .x29 (104 : BitVec 12))) := by rw [root_getElem?_eq 3991 (by unfold codeLen; omega)]; rfl
theorem dec_3992 : (image.code[3992]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3992 (by unfold codeLen; omega)]; rfl
theorem dec_3993 : (image.code[3993]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (11 : BitVec 6))) := by rw [root_getElem?_eq 3993 (by unfold codeLen; omega)]; rfl
theorem dec_3994 : (image.code[3994]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (640 : BitVec 12))) := by rw [root_getElem?_eq 3994 (by unfold codeLen; omega)]; rfl
theorem dec_3995 : (image.code[3995]?).bind decodeInstruction = some (.base (.ADD .x12 .x5 .x12)) := by rw [root_getElem?_eq 3995 (by unfold codeLen; omega)]; rfl
theorem dec_3996 : (image.code[3996]?).bind decodeInstruction = some (.base (.SD .x5 .x12 (72 : BitVec 12))) := by rw [root_getElem?_eq 3996 (by unfold codeLen; omega)]; rfl
theorem dec_3997 : (image.code[3997]?).bind decodeInstruction = some (.base (.SLLI .x13 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 3997 (by unfold codeLen; omega)]; rfl
theorem dec_3998 : (image.code[3998]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3998 (by unfold codeLen; omega)]; rfl
theorem dec_3999 : (image.code[3999]?).bind decodeInstruction = some (.base (.BGE .x14 .x13 (32 : BitVec 13))) := by rw [root_getElem?_eq 3999 (by unfold codeLen; omega)]; rfl
theorem dec_4000 : (image.code[4000]?).bind decodeInstruction = some (.base (.SLLI .x15 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 4000 (by unfold codeLen; omega)]; rfl
theorem dec_4001 : (image.code[4001]?).bind decodeInstruction = some (.base (.ADD .x10 .x30 .x15)) := by rw [root_getElem?_eq 4001 (by unfold codeLen; omega)]; rfl
theorem dec_4002 : (image.code[4002]?).bind decodeInstruction = some (.base (.LD .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 4002 (by unfold codeLen; omega)]; rfl
theorem dec_4003 : (image.code[4003]?).bind decodeInstruction = some (.base (.ADD .x10 .x12 .x15)) := by rw [root_getElem?_eq 4003 (by unfold codeLen; omega)]; rfl
theorem dec_4004 : (image.code[4004]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 4004 (by unfold codeLen; omega)]; rfl
theorem dec_4005 : (image.code[4005]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 4005 (by unfold codeLen; omega)]; rfl
theorem dec_4006 : (image.code[4006]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 4006 (by unfold codeLen; omega)]; rfl
theorem dec_4007 : (image.code[4007]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 4007 (by unfold codeLen; omega)]; rfl
theorem dec_4008 : (image.code[4008]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (11 : BitVec 6))) := by rw [root_getElem?_eq 4008 (by unfold codeLen; omega)]; rfl
theorem dec_4009 : (image.code[4009]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (1136 : BitVec 12))) := by rw [root_getElem?_eq 4009 (by unfold codeLen; omega)]; rfl
theorem dec_4010 : (image.code[4010]?).bind decodeInstruction = some (.base (.ADD .x12 .x5 .x12)) := by rw [root_getElem?_eq 4010 (by unfold codeLen; omega)]; rfl
theorem dec_4011 : (image.code[4011]?).bind decodeInstruction = some (.base (.SD .x5 .x12 (104 : BitVec 12))) := by rw [root_getElem?_eq 4011 (by unfold codeLen; omega)]; rfl
theorem dec_4012 : (image.code[4012]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 4012 (by unfold codeLen; omega)]; rfl
theorem dec_4013 : (image.code[4013]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 4013 (by unfold codeLen; omega)]; rfl
theorem dec_4014 : (image.code[4014]?).bind decodeInstruction = some (.base (.BGE .x14 .x13 (24 : BitVec 13))) := by rw [root_getElem?_eq 4014 (by unfold codeLen; omega)]; rfl
theorem dec_4015 : (image.code[4015]?).bind decodeInstruction = some (.base (.SLLI .x15 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 4015 (by unfold codeLen; omega)]; rfl
theorem dec_4016 : (image.code[4016]?).bind decodeInstruction = some (.base (.ADD .x10 .x12 .x15)) := by rw [root_getElem?_eq 4016 (by unfold codeLen; omega)]; rfl
theorem dec_4017 : (image.code[4017]?).bind decodeInstruction = some (.base (.SD .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 4017 (by unfold codeLen; omega)]; rfl
theorem dec_4018 : (image.code[4018]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 4018 (by unfold codeLen; omega)]; rfl
theorem dec_4019 : (image.code[4019]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 4019 (by unfold codeLen; omega)]; rfl
theorem dec_4020 : (image.code[4020]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 4020 (by unfold codeLen; omega)]; rfl
theorem dec_4021 : (image.code[4021]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 4021 (by unfold codeLen; omega)]; rfl
theorem dec_4022 : (image.code[4022]?).bind decodeInstruction = some (.base (.BGE .x14 .x13 (48 : BitVec 13))) := by rw [root_getElem?_eq 4022 (by unfold codeLen; omega)]; rfl
theorem dec_4023 : (image.code[4023]?).bind decodeInstruction = some (.base (.ADD .x15 .x28 .x14)) := by rw [root_getElem?_eq 4023 (by unfold codeLen; omega)]; rfl
theorem dec_4024 : (image.code[4024]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 4024 (by unfold codeLen; omega)]; rfl
theorem dec_4025 : (image.code[4025]?).bind decodeInstruction = some (.base (.BGE .x15 .x13 (36 : BitVec 13))) := by rw [root_getElem?_eq 4025 (by unfold codeLen; omega)]; rfl
theorem dec_4026 : (image.code[4026]?).bind decodeInstruction = some (.base (.SLLI .x10 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 4026 (by unfold codeLen; omega)]; rfl
theorem dec_4027 : (image.code[4027]?).bind decodeInstruction = some (.base (.ADD .x10 .x31 .x10)) := by rw [root_getElem?_eq 4027 (by unfold codeLen; omega)]; rfl
theorem dec_4028 : (image.code[4028]?).bind decodeInstruction = some (.base (.LD .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 4028 (by unfold codeLen; omega)]; rfl
theorem dec_4029 : (image.code[4029]?).bind decodeInstruction = some (.base (.SLLI .x15 .x15 (3 : BitVec 6))) := by rw [root_getElem?_eq 4029 (by unfold codeLen; omega)]; rfl
theorem dec_4030 : (image.code[4030]?).bind decodeInstruction = some (.base (.ADD .x15 .x12 .x15)) := by rw [root_getElem?_eq 4030 (by unfold codeLen; omega)]; rfl
theorem dec_4031 : (image.code[4031]?).bind decodeInstruction = some (.base (.SD .x15 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 4031 (by unfold codeLen; omega)]; rfl
theorem dec_4032 : (image.code[4032]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 4032 (by unfold codeLen; omega)]; rfl
theorem dec_4033 : (image.code[4033]?).bind decodeInstruction = some (.base (.JAL .x0 (2097104 : BitVec 21))) := by rw [root_getElem?_eq 4033 (by unfold codeLen; omega)]; rfl
theorem dec_4034 : (image.code[4034]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (240 : BitVec 12))) := by rw [root_getElem?_eq 4034 (by unfold codeLen; omega)]; rfl
theorem dec_4035 : (image.code[4035]?).bind decodeInstruction = some (.base (.LD .x1 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 4035 (by unfold codeLen; omega)]; rfl
theorem dec_4036 : (image.code[4036]?).bind decodeInstruction = some (.base (.LD .x8 .x7 (8 : BitVec 12))) := by rw [root_getElem?_eq 4036 (by unfold codeLen; omega)]; rfl
theorem dec_4037 : (image.code[4037]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 4037 (by unfold codeLen; omega)]; rfl
theorem dec_4038 : (image.code[4038]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (752 : BitVec 12))) := by rw [root_getElem?_eq 4038 (by unfold codeLen; omega)]; rfl
theorem dec_4039 : (image.code[4039]?).bind decodeInstruction = some (.base (.LD .x23 .x7 (32 : BitVec 12))) := by rw [root_getElem?_eq 4039 (by unfold codeLen; omega)]; rfl
theorem dec_4040 : (image.code[4040]?).bind decodeInstruction = some (.base (.LD .x26 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 4040 (by unfold codeLen; omega)]; rfl
theorem dec_4041 : (image.code[4041]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 4041 (by unfold codeLen; omega)]; rfl
theorem dec_4042 : (image.code[4042]?).bind decodeInstruction = some (.base (.BEQ .x7 .x30 (32 : BitVec 13))) := by rw [root_getElem?_eq 4042 (by unfold codeLen; omega)]; rfl
theorem dec_4043 : (image.code[4043]?).bind decodeInstruction = some (.base (.LD .x31 .x29 (40 : BitVec 12))) := by rw [root_getElem?_eq 4043 (by unfold codeLen; omega)]; rfl
theorem dec_4044 : (image.code[4044]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (2047 : BitVec 12))) := by rw [root_getElem?_eq 4044 (by unfold codeLen; omega)]; rfl
theorem dec_4045 : (image.code[4045]?).bind decodeInstruction = some (.base (.BNE .x31 .x30 (24 : BitVec 13))) := by rw [root_getElem?_eq 4045 (by unfold codeLen; omega)]; rfl
theorem dec_4046 : (image.code[4046]?).bind decodeInstruction = some (.base (.LD .x31 .x29 (16 : BitVec 12))) := by rw [root_getElem?_eq 4046 (by unfold codeLen; omega)]; rfl
theorem dec_4047 : (image.code[4047]?).bind decodeInstruction = some (.base (.BGE .x31 .x7 (16 : BitVec 13))) := by rw [root_getElem?_eq 4047 (by unfold codeLen; omega)]; rfl
theorem dec_4048 : (image.code[4048]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (24 : BitVec 12))) := by rw [root_getElem?_eq 4048 (by unfold codeLen; omega)]; rfl
theorem dec_4049 : (image.code[4049]?).bind decodeInstruction = some (.base (.BGE .x7 .x30 (8 : BitVec 13))) := by rw [root_getElem?_eq 4049 (by unfold codeLen; omega)]; rfl
theorem dec_4050 : (image.code[4050]?).bind decodeInstruction = some (.base (.JAL .x0 (2088748 : BitVec 21))) := by rw [root_getElem?_eq 4050 (by unfold codeLen; omega)]; rfl
theorem dec_4051 : (image.code[4051]?).bind decodeInstruction = some (.base (.JAL .x0 (2088752 : BitVec 21))) := by rw [root_getElem?_eq 4051 (by unfold codeLen; omega)]; rfl
theorem dec_4052 : (image.code[4052]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 4052 (by unfold codeLen; omega)]; rfl
theorem dec_4053 : (image.code[4053]?).bind decodeInstruction = some (.base (.BEQ .x7 .x28 (72 : BitVec 13))) := by rw [root_getElem?_eq 4053 (by unfold codeLen; omega)]; rfl
theorem dec_4054 : (image.code[4054]?).bind decodeInstruction = some (.base (.JAL .x0 (2093436 : BitVec 21))) := by rw [root_getElem?_eq 4054 (by unfold codeLen; omega)]; rfl
theorem dec_4055 : (image.code[4055]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (136 : BitVec 12))) := by rw [root_getElem?_eq 4055 (by unfold codeLen; omega)]; rfl
theorem dec_4056 : (image.code[4056]?).bind decodeInstruction = some (.base (.JAL .x3 (2088556 : BitVec 21))) := by rw [root_getElem?_eq 4056 (by unfold codeLen; omega)]; rfl
theorem dec_4057 : (image.code[4057]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 4057 (by unfold codeLen; omega)]; rfl
theorem dec_4058 : (image.code[4058]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 4058 (by unfold codeLen; omega)]; rfl
theorem dec_4059 : (image.code[4059]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (192 : BitVec 12))) := by rw [root_getElem?_eq 4059 (by unfold codeLen; omega)]; rfl
theorem dec_4060 : (image.code[4060]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 4060 (by unfold codeLen; omega)]; rfl
theorem dec_4061 : (image.code[4061]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x7)) := by rw [root_getElem?_eq 4061 (by unfold codeLen; omega)]; rfl
theorem dec_4062 : (image.code[4062]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 4062 (by unfold codeLen; omega)]; rfl
theorem dec_4063 : (image.code[4063]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (256 : BitVec 12))) := by rw [root_getElem?_eq 4063 (by unfold codeLen; omega)]; rfl
theorem dec_4064 : (image.code[4064]?).bind decodeInstruction = some (.base (.SD .x6 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 4064 (by unfold codeLen; omega)]; rfl
theorem dec_4065 : (image.code[4065]?).bind decodeInstruction = some (.base (.SD .x6 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 4065 (by unfold codeLen; omega)]; rfl
theorem dec_4066 : (image.code[4066]?).bind decodeInstruction = some (.base (.SD .x6 .x11 (16 : BitVec 12))) := by rw [root_getElem?_eq 4066 (by unfold codeLen; omega)]; rfl
theorem dec_4067 : (image.code[4067]?).bind decodeInstruction = some (.base (.SD .x6 .x12 (24 : BitVec 12))) := by rw [root_getElem?_eq 4067 (by unfold codeLen; omega)]; rfl
theorem dec_4068 : (image.code[4068]?).bind decodeInstruction = some (.base (.SD .x6 .x30 (32 : BitVec 12))) := by rw [root_getElem?_eq 4068 (by unfold codeLen; omega)]; rfl
theorem dec_4069 : (image.code[4069]?).bind decodeInstruction = some (.base (.ADD .x7 .x13 .x13)) := by rw [root_getElem?_eq 4069 (by unfold codeLen; omega)]; rfl
theorem dec_4070 : (image.code[4070]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (48 : BitVec 12))) := by rw [root_getElem?_eq 4070 (by unfold codeLen; omega)]; rfl
theorem dec_4071 : (image.code[4071]?).bind decodeInstruction = some (.base (.JAL .x3 (2088548 : BitVec 21))) := by rw [root_getElem?_eq 4071 (by unfold codeLen; omega)]; rfl
theorem dec_4072 : (image.code[4072]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (2047 : BitVec 12))) := by rw [root_getElem?_eq 4072 (by unfold codeLen; omega)]; rfl
theorem dec_4073 : (image.code[4073]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 4073 (by unfold codeLen; omega)]; rfl
theorem dec_4074 : (image.code[4074]?).bind decodeInstruction = some (.base (.JAL .x3 (2088536 : BitVec 21))) := by rw [root_getElem?_eq 4074 (by unfold codeLen; omega)]; rfl
theorem dec_4075 : (image.code[4075]?).bind decodeInstruction = some (.base (.SD .x6 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 4075 (by unfold codeLen; omega)]; rfl
theorem dec_4076 : (image.code[4076]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 4076 (by unfold codeLen; omega)]; rfl
theorem dec_4077 : (image.code[4077]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (56 : BitVec 12))) := by rw [root_getElem?_eq 4077 (by unfold codeLen; omega)]; rfl
theorem dec_4078 : (image.code[4078]?).bind decodeInstruction = some (.base (.JAL .x3 (2088520 : BitVec 21))) := by rw [root_getElem?_eq 4078 (by unfold codeLen; omega)]; rfl
theorem dec_4079 : (image.code[4079]?).bind decodeInstruction = some (.base (.LD .x11 .x6 (56 : BitVec 12))) := by rw [root_getElem?_eq 4079 (by unfold codeLen; omega)]; rfl
theorem dec_4080 : (image.code[4080]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 4080 (by unfold codeLen; omega)]; rfl
theorem dec_4081 : (image.code[4081]?).bind decodeInstruction = some (.base (.ADDI .x29 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 4081 (by unfold codeLen; omega)]; rfl
theorem dec_4082 : (image.code[4082]?).bind decodeInstruction = some (.base (.BGE .x11 .x29 (60 : BitVec 13))) := by rw [root_getElem?_eq 4082 (by unfold codeLen; omega)]; rfl
theorem dec_4083 : (image.code[4083]?).bind decodeInstruction = some (.base (.LD .x30 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 4083 (by unfold codeLen; omega)]; rfl
theorem dec_4084 : (image.code[4084]?).bind decodeInstruction = some (.base (.ADD .x12 .x11 .x30)) := by rw [root_getElem?_eq 4084 (by unfold codeLen; omega)]; rfl
theorem dec_4085 : (image.code[4085]?).bind decodeInstruction = some (.base (.BLT .x12 .x28 (8 : BitVec 13))) := by rw [root_getElem?_eq 4085 (by unfold codeLen; omega)]; rfl
theorem dec_4086 : (image.code[4086]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 4086 (by unfold codeLen; omega)]; rfl
theorem dec_4087 : (image.code[4087]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 4087 (by unfold codeLen; omega)]; rfl
theorem dec_4088 : (image.code[4088]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 4088 (by unfold codeLen; omega)]; rfl
theorem dec_4089 : (image.code[4089]?).bind decodeInstruction = some (.base (.JAL .x1 (2093196 : BitVec 21))) := by rw [root_getElem?_eq 4089 (by unfold codeLen; omega)]; rfl
theorem dec_4090 : (image.code[4090]?).bind decodeInstruction = some (.base (.JAL .x3 (2088472 : BitVec 21))) := by rw [root_getElem?_eq 4090 (by unfold codeLen; omega)]; rfl
theorem dec_4091 : (image.code[4091]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (64 : BitVec 12))) := by rw [root_getElem?_eq 4091 (by unfold codeLen; omega)]; rfl
theorem dec_4092 : (image.code[4092]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (8120 : BitVec 13))) := by rw [root_getElem?_eq 4092 (by unfold codeLen; omega)]; rfl
theorem dec_4093 : (image.code[4093]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (56 : BitVec 12))) := by rw [root_getElem?_eq 4093 (by unfold codeLen; omega)]; rfl
theorem dec_4094 : (image.code[4094]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 4094 (by unfold codeLen; omega)]; rfl
theorem dec_4095 : (image.code[4095]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (56 : BitVec 12))) := by rw [root_getElem?_eq 4095 (by unfold codeLen; omega)]; rfl
theorem dec_4096 : (image.code[4096]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 4096 (by unfold codeLen; omega)]; rfl
theorem dec_4097 : (image.code[4097]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 4097 (by unfold codeLen; omega)]; rfl
theorem dec_4098 : (image.code[4098]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 4098 (by unfold codeLen; omega)]; rfl
theorem dec_4099 : (image.code[4099]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (56 : BitVec 12))) := by rw [root_getElem?_eq 4099 (by unfold codeLen; omega)]; rfl
theorem dec_4100 : (image.code[4100]?).bind decodeInstruction = some (.base (.JAL .x3 (2088432 : BitVec 21))) := by rw [root_getElem?_eq 4100 (by unfold codeLen; omega)]; rfl
theorem dec_4101 : (image.code[4101]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (56 : BitVec 12))) := by rw [root_getElem?_eq 4101 (by unfold codeLen; omega)]; rfl
theorem dec_4102 : (image.code[4102]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 4102 (by unfold codeLen; omega)]; rfl
theorem dec_4103 : (image.code[4103]?).bind decodeInstruction = some (.base (.BGE .x28 .x29 (68 : BitVec 13))) := by rw [root_getElem?_eq 4103 (by unfold codeLen; omega)]; rfl
theorem dec_4104 : (image.code[4104]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 4104 (by unfold codeLen; omega)]; rfl
theorem dec_4105 : (image.code[4105]?).bind decodeInstruction = some (.base (.LD .x30 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 4105 (by unfold codeLen; omega)]; rfl
theorem dec_4106 : (image.code[4106]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 4106 (by unfold codeLen; omega)]; rfl
theorem dec_4107 : (image.code[4107]?).bind decodeInstruction = some (.base (.SUB .x11 .x12 .x30)) := by rw [root_getElem?_eq 4107 (by unfold codeLen; omega)]; rfl
theorem dec_4108 : (image.code[4108]?).bind decodeInstruction = some (.base (.BGE .x11 .x29 (8 : BitVec 13))) := by rw [root_getElem?_eq 4108 (by unfold codeLen; omega)]; rfl
theorem dec_4109 : (image.code[4109]?).bind decodeInstruction = some (.base (.ADDI .x11 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 4109 (by unfold codeLen; omega)]; rfl
theorem dec_4110 : (image.code[4110]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 4110 (by unfold codeLen; omega)]; rfl
theorem dec_4111 : (image.code[4111]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 4111 (by unfold codeLen; omega)]; rfl
theorem dec_4112 : (image.code[4112]?).bind decodeInstruction = some (.base (.JAL .x1 (2093104 : BitVec 21))) := by rw [root_getElem?_eq 4112 (by unfold codeLen; omega)]; rfl
theorem dec_4113 : (image.code[4113]?).bind decodeInstruction = some (.base (.JAL .x3 (2088380 : BitVec 21))) := by rw [root_getElem?_eq 4113 (by unfold codeLen; omega)]; rfl
theorem dec_4114 : (image.code[4114]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (64 : BitVec 12))) := by rw [root_getElem?_eq 4114 (by unfold codeLen; omega)]; rfl
theorem dec_4115 : (image.code[4115]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (8028 : BitVec 13))) := by rw [root_getElem?_eq 4115 (by unfold codeLen; omega)]; rfl
theorem dec_4116 : (image.code[4116]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (56 : BitVec 12))) := by rw [root_getElem?_eq 4116 (by unfold codeLen; omega)]; rfl
theorem dec_4117 : (image.code[4117]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 4117 (by unfold codeLen; omega)]; rfl
theorem dec_4118 : (image.code[4118]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (56 : BitVec 12))) := by rw [root_getElem?_eq 4118 (by unfold codeLen; omega)]; rfl
theorem dec_4119 : (image.code[4119]?).bind decodeInstruction = some (.base (.JAL .x0 (2097076 : BitVec 21))) := by rw [root_getElem?_eq 4119 (by unfold codeLen; omega)]; rfl
theorem dec_4120 : (image.code[4120]?).bind decodeInstruction = some (.base (.LD .x10 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 4120 (by unfold codeLen; omega)]; rfl
theorem dec_4121 : (image.code[4121]?).bind decodeInstruction = some (.base (.LD .x11 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 4121 (by unfold codeLen; omega)]; rfl
theorem dec_4122 : (image.code[4122]?).bind decodeInstruction = some (.base (.LD .x12 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 4122 (by unfold codeLen; omega)]; rfl
theorem dec_4123 : (image.code[4123]?).bind decodeInstruction = some (.base (.LD .x30 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 4123 (by unfold codeLen; omega)]; rfl
theorem dec_4124 : (image.code[4124]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 4124 (by unfold codeLen; omega)]; rfl
theorem dec_4125 : (image.code[4125]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x30)) := by rw [root_getElem?_eq 4125 (by unfold codeLen; omega)]; rfl
theorem dec_4126 : (image.code[4126]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 4126 (by unfold codeLen; omega)]; rfl
theorem dec_4127 : (image.code[4127]?).bind decodeInstruction = some (.base (.SD .x6 .x12 (56 : BitVec 12))) := by rw [root_getElem?_eq 4127 (by unfold codeLen; omega)]; rfl
theorem dec_4128 : (image.code[4128]?).bind decodeInstruction = some (.base (.JAL .x0 (2093532 : BitVec 21))) := by rw [root_getElem?_eq 4128 (by unfold codeLen; omega)]; rfl
theorem dec_4129 : (image.code[4129]?).bind decodeInstruction = some (.base (.SUB .x7 .x12 .x30)) := by rw [root_getElem?_eq 4129 (by unfold codeLen; omega)]; rfl
theorem dec_4130 : (image.code[4130]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 4130 (by unfold codeLen; omega)]; rfl
theorem dec_4131 : (image.code[4131]?).bind decodeInstruction = some (.base (.JAL .x0 (2093692 : BitVec 21))) := by rw [root_getElem?_eq 4131 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
