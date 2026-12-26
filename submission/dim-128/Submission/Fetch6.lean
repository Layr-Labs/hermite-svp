import Submission.Code

/-! Decoded RV64IM instruction lemmas [3000..3357]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_3000 : (image.code[3000]?).bind decodeInstruction = some (.base (.ADDI .x10 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 3000 (by unfold codeLen; omega)]; rfl
theorem dec_3001 : (image.code[3001]?).bind decodeInstruction = some (.base (.SUB .x11 .x12 .x11)) := by rw [root_getElem?_eq 3001 (by unfold codeLen; omega)]; rfl
theorem dec_3002 : (image.code[3002]?).bind decodeInstruction = some (.base (.JAL .x1 (2095796 : BitVec 21))) := by rw [root_getElem?_eq 3002 (by unfold codeLen; omega)]; rfl
theorem dec_3003 : (image.code[3003]?).bind decodeInstruction = some (.base (.JAL .x3 (2092768 : BitVec 21))) := by rw [root_getElem?_eq 3003 (by unfold codeLen; omega)]; rfl
theorem dec_3004 : (image.code[3004]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 3004 (by unfold codeLen; omega)]; rfl
theorem dec_3005 : (image.code[3005]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 3005 (by unfold codeLen; omega)]; rfl
theorem dec_3006 : (image.code[3006]?).bind decodeInstruction = some (.base (.SUB .x11 .x11 .x10)) := by rw [root_getElem?_eq 3006 (by unfold codeLen; omega)]; rfl
theorem dec_3007 : (image.code[3007]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3007 (by unfold codeLen; omega)]; rfl
theorem dec_3008 : (image.code[3008]?).bind decodeInstruction = some (.base (.ADDI .x8 .x0 (36 : BitVec 12))) := by rw [root_getElem?_eq 3008 (by unfold codeLen; omega)]; rfl
theorem dec_3009 : (image.code[3009]?).bind decodeInstruction = some (.base (.LD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 3009 (by unfold codeLen; omega)]; rfl
theorem dec_3010 : (image.code[3010]?).bind decodeInstruction = some (.base (.ADDI .x22 .x21 (256 : BitVec 12))) := by rw [root_getElem?_eq 3010 (by unfold codeLen; omega)]; rfl
theorem dec_3011 : (image.code[3011]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 3011 (by unfold codeLen; omega)]; rfl
theorem dec_3012 : (image.code[3012]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 3012 (by unfold codeLen; omega)]; rfl
theorem dec_3013 : (image.code[3013]?).bind decodeInstruction = some (.base (.ADD .x19 .x22 .x6)) := by rw [root_getElem?_eq 3013 (by unfold codeLen; omega)]; rfl
theorem dec_3014 : (image.code[3014]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3014 (by unfold codeLen; omega)]; rfl
theorem dec_3015 : (image.code[3015]?).bind decodeInstruction = some (.base (.MUL .x27 .x8 .x6)) := by rw [root_getElem?_eq 3015 (by unfold codeLen; omega)]; rfl
theorem dec_3016 : (image.code[3016]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x27)) := by rw [root_getElem?_eq 3016 (by unfold codeLen; omega)]; rfl
theorem dec_3017 : (image.code[3017]?).bind decodeInstruction = some (.base (.ADD .x20 .x19 .x6)) := by rw [root_getElem?_eq 3017 (by unfold codeLen; omega)]; rfl
theorem dec_3018 : (image.code[3018]?).bind decodeInstruction = some (.base (.LD .x23 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 3018 (by unfold codeLen; omega)]; rfl
theorem dec_3019 : (image.code[3019]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x18)) := by rw [root_getElem?_eq 3019 (by unfold codeLen; omega)]; rfl
theorem dec_3020 : (image.code[3020]?).bind decodeInstruction = some (.base (.ADD .x24 .x23 .x6)) := by rw [root_getElem?_eq 3020 (by unfold codeLen; omega)]; rfl
theorem dec_3021 : (image.code[3021]?).bind decodeInstruction = some (.base (.ADD .x25 .x24 .x6)) := by rw [root_getElem?_eq 3021 (by unfold codeLen; omega)]; rfl
theorem dec_3022 : (image.code[3022]?).bind decodeInstruction = some (.base (.LD .x26 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 3022 (by unfold codeLen; omega)]; rfl
theorem dec_3023 : (image.code[3023]?).bind decodeInstruction = some (.base (.JAL .x1 (2093400 : BitVec 21))) := by rw [root_getElem?_eq 3023 (by unfold codeLen; omega)]; rfl
theorem dec_3024 : (image.code[3024]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (3600 : BitVec 12))) := by rw [root_getElem?_eq 3024 (by unfold codeLen; omega)]; rfl
theorem dec_3025 : (image.code[3025]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (3600 : BitVec 12))) := by rw [root_getElem?_eq 3025 (by unfold codeLen; omega)]; rfl
theorem dec_3026 : (image.code[3026]?).bind decodeInstruction = some (.base (.LD .x8 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 3026 (by unfold codeLen; omega)]; rfl
theorem dec_3027 : (image.code[3027]?).bind decodeInstruction = some (.base (.LD .x19 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 3027 (by unfold codeLen; omega)]; rfl
theorem dec_3028 : (image.code[3028]?).bind decodeInstruction = some (.base (.LD .x20 .x5 (128 : BitVec 12))) := by rw [root_getElem?_eq 3028 (by unfold codeLen; omega)]; rfl
theorem dec_3029 : (image.code[3029]?).bind decodeInstruction = some (.base (.LD .x21 .x5 (136 : BitVec 12))) := by rw [root_getElem?_eq 3029 (by unfold codeLen; omega)]; rfl
theorem dec_3030 : (image.code[3030]?).bind decodeInstruction = some (.base (.LD .x22 .x5 (144 : BitVec 12))) := by rw [root_getElem?_eq 3030 (by unfold codeLen; omega)]; rfl
theorem dec_3031 : (image.code[3031]?).bind decodeInstruction = some (.base (.LD .x23 .x5 (152 : BitVec 12))) := by rw [root_getElem?_eq 3031 (by unfold codeLen; omega)]; rfl
theorem dec_3032 : (image.code[3032]?).bind decodeInstruction = some (.base (.LD .x24 .x5 (160 : BitVec 12))) := by rw [root_getElem?_eq 3032 (by unfold codeLen; omega)]; rfl
theorem dec_3033 : (image.code[3033]?).bind decodeInstruction = some (.base (.LD .x25 .x5 (168 : BitVec 12))) := by rw [root_getElem?_eq 3033 (by unfold codeLen; omega)]; rfl
theorem dec_3034 : (image.code[3034]?).bind decodeInstruction = some (.base (.LD .x26 .x5 (176 : BitVec 12))) := by rw [root_getElem?_eq 3034 (by unfold codeLen; omega)]; rfl
theorem dec_3035 : (image.code[3035]?).bind decodeInstruction = some (.base (.LD .x27 .x5 (184 : BitVec 12))) := by rw [root_getElem?_eq 3035 (by unfold codeLen; omega)]; rfl
theorem dec_3036 : (image.code[3036]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 3036 (by unfold codeLen; omega)]; rfl
theorem dec_3037 : (image.code[3037]?).bind decodeInstruction = some (.base (.LD .x11 .x6 (104 : BitVec 12))) := by rw [root_getElem?_eq 3037 (by unfold codeLen; omega)]; rfl
theorem dec_3038 : (image.code[3038]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3038 (by unfold codeLen; omega)]; rfl
theorem dec_3039 : (image.code[3039]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 3039 (by unfold codeLen; omega)]; rfl
theorem dec_3040 : (image.code[3040]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 3040 (by unfold codeLen; omega)]; rfl
theorem dec_3041 : (image.code[3041]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2047 : BitVec 12))) := by rw [root_getElem?_eq 3041 (by unfold codeLen; omega)]; rfl
theorem dec_3042 : (image.code[3042]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3042 (by unfold codeLen; omega)]; rfl
theorem dec_3043 : (image.code[3043]?).bind decodeInstruction = some (.base (.JAL .x1 (2088008 : BitVec 21))) := by rw [root_getElem?_eq 3043 (by unfold codeLen; omega)]; rfl
theorem dec_3044 : (image.code[3044]?).bind decodeInstruction = some (.base (.JAL .x3 (2092604 : BitVec 21))) := by rw [root_getElem?_eq 3044 (by unfold codeLen; omega)]; rfl
theorem dec_3045 : (image.code[3045]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 3045 (by unfold codeLen; omega)]; rfl
theorem dec_3046 : (image.code[3046]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 3046 (by unfold codeLen; omega)]; rfl
theorem dec_3047 : (image.code[3047]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x7)) := by rw [root_getElem?_eq 3047 (by unfold codeLen; omega)]; rfl
theorem dec_3048 : (image.code[3048]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 3048 (by unfold codeLen; omega)]; rfl
theorem dec_3049 : (image.code[3049]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 3049 (by unfold codeLen; omega)]; rfl
theorem dec_3050 : (image.code[3050]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 3050 (by unfold codeLen; omega)]; rfl
theorem dec_3051 : (image.code[3051]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 3051 (by unfold codeLen; omega)]; rfl
theorem dec_3052 : (image.code[3052]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2046 : BitVec 12))) := by rw [root_getElem?_eq 3052 (by unfold codeLen; omega)]; rfl
theorem dec_3053 : (image.code[3053]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3053 (by unfold codeLen; omega)]; rfl
theorem dec_3054 : (image.code[3054]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 3054 (by unfold codeLen; omega)]; rfl
theorem dec_3055 : (image.code[3055]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2031 : BitVec 12))) := by rw [root_getElem?_eq 3055 (by unfold codeLen; omega)]; rfl
theorem dec_3056 : (image.code[3056]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3056 (by unfold codeLen; omega)]; rfl
theorem dec_3057 : (image.code[3057]?).bind decodeInstruction = some (.base (.JAL .x1 (2087952 : BitVec 21))) := by rw [root_getElem?_eq 3057 (by unfold codeLen; omega)]; rfl
theorem dec_3058 : (image.code[3058]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3058 (by unfold codeLen; omega)]; rfl
theorem dec_3059 : (image.code[3059]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 3059 (by unfold codeLen; omega)]; rfl
theorem dec_3060 : (image.code[3060]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 3060 (by unfold codeLen; omega)]; rfl
theorem dec_3061 : (image.code[3061]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 3061 (by unfold codeLen; omega)]; rfl
theorem dec_3062 : (image.code[3062]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 3062 (by unfold codeLen; omega)]; rfl
theorem dec_3063 : (image.code[3063]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 3063 (by unfold codeLen; omega)]; rfl
theorem dec_3064 : (image.code[3064]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3064 (by unfold codeLen; omega)]; rfl
theorem dec_3065 : (image.code[3065]?).bind decodeInstruction = some (.base (.JAL .x1 (2085616 : BitVec 21))) := by rw [root_getElem?_eq 3065 (by unfold codeLen; omega)]; rfl
theorem dec_3066 : (image.code[3066]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 3066 (by unfold codeLen; omega)]; rfl
theorem dec_3067 : (image.code[3067]?).bind decodeInstruction = some (.base (.JAL .x3 (2092512 : BitVec 21))) := by rw [root_getElem?_eq 3067 (by unfold codeLen; omega)]; rfl
theorem dec_3068 : (image.code[3068]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 3068 (by unfold codeLen; omega)]; rfl
theorem dec_3069 : (image.code[3069]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 3069 (by unfold codeLen; omega)]; rfl
theorem dec_3070 : (image.code[3070]?).bind decodeInstruction = some (.base (.SUB .x11 .x12 .x10)) := by rw [root_getElem?_eq 3070 (by unfold codeLen; omega)]; rfl
theorem dec_3071 : (image.code[3071]?).bind decodeInstruction = some (.base (.JAL .x1 (2096280 : BitVec 21))) := by rw [root_getElem?_eq 3071 (by unfold codeLen; omega)]; rfl
theorem dec_3072 : (image.code[3072]?).bind decodeInstruction = some (.base (.JAL .x3 (2092492 : BitVec 21))) := by rw [root_getElem?_eq 3072 (by unfold codeLen; omega)]; rfl
theorem dec_3073 : (image.code[3073]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 3073 (by unfold codeLen; omega)]; rfl
theorem dec_3074 : (image.code[3074]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3074 (by unfold codeLen; omega)]; rfl
theorem dec_3075 : (image.code[3075]?).bind decodeInstruction = some (.base (.JAL .x4 (2092608 : BitVec 21))) := by rw [root_getElem?_eq 3075 (by unfold codeLen; omega)]; rfl
theorem dec_3076 : (image.code[3076]?).bind decodeInstruction = some (.base (.JAL .x1 (2088716 : BitVec 21))) := by rw [root_getElem?_eq 3076 (by unfold codeLen; omega)]; rfl
theorem dec_3077 : (image.code[3077]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3077 (by unfold codeLen; omega)]; rfl
theorem dec_3078 : (image.code[3078]?).bind decodeInstruction = some (.base (.JAL .x3 (2092468 : BitVec 21))) := by rw [root_getElem?_eq 3078 (by unfold codeLen; omega)]; rfl
theorem dec_3079 : (image.code[3079]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (200 : BitVec 12))) := by rw [root_getElem?_eq 3079 (by unfold codeLen; omega)]; rfl
theorem dec_3080 : (image.code[3080]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 3080 (by unfold codeLen; omega)]; rfl
theorem dec_3081 : (image.code[3081]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3081 (by unfold codeLen; omega)]; rfl
theorem dec_3082 : (image.code[3082]?).bind decodeInstruction = some (.base (.JAL .x3 (2092452 : BitVec 21))) := by rw [root_getElem?_eq 3082 (by unfold codeLen; omega)]; rfl
theorem dec_3083 : (image.code[3083]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (200 : BitVec 12))) := by rw [root_getElem?_eq 3083 (by unfold codeLen; omega)]; rfl
theorem dec_3084 : (image.code[3084]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 3084 (by unfold codeLen; omega)]; rfl
theorem dec_3085 : (image.code[3085]?).bind decodeInstruction = some (.base (.ADDI .x21 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 3085 (by unfold codeLen; omega)]; rfl
theorem dec_3086 : (image.code[3086]?).bind decodeInstruction = some (.base (.ADDI .x8 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 3086 (by unfold codeLen; omega)]; rfl
theorem dec_3087 : (image.code[3087]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (17 : BitVec 12))) := by rw [root_getElem?_eq 3087 (by unfold codeLen; omega)]; rfl
theorem dec_3088 : (image.code[3088]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (136 : BitVec 12))) := by rw [root_getElem?_eq 3088 (by unfold codeLen; omega)]; rfl
theorem dec_3089 : (image.code[3089]?).bind decodeInstruction = some (.base (.ADDI .x22 .x21 (256 : BitVec 12))) := by rw [root_getElem?_eq 3089 (by unfold codeLen; omega)]; rfl
theorem dec_3090 : (image.code[3090]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 3090 (by unfold codeLen; omega)]; rfl
theorem dec_3091 : (image.code[3091]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 3091 (by unfold codeLen; omega)]; rfl
theorem dec_3092 : (image.code[3092]?).bind decodeInstruction = some (.base (.ADD .x19 .x22 .x5)) := by rw [root_getElem?_eq 3092 (by unfold codeLen; omega)]; rfl
theorem dec_3093 : (image.code[3093]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3093 (by unfold codeLen; omega)]; rfl
theorem dec_3094 : (image.code[3094]?).bind decodeInstruction = some (.base (.MUL .x27 .x8 .x6)) := by rw [root_getElem?_eq 3094 (by unfold codeLen; omega)]; rfl
theorem dec_3095 : (image.code[3095]?).bind decodeInstruction = some (.base (.MUL .x7 .x8 .x27)) := by rw [root_getElem?_eq 3095 (by unfold codeLen; omega)]; rfl
theorem dec_3096 : (image.code[3096]?).bind decodeInstruction = some (.base (.ADD .x20 .x19 .x7)) := by rw [root_getElem?_eq 3096 (by unfold codeLen; omega)]; rfl
theorem dec_3097 : (image.code[3097]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (48 : BitVec 12))) := by rw [root_getElem?_eq 3097 (by unfold codeLen; omega)]; rfl
theorem dec_3098 : (image.code[3098]?).bind decodeInstruction = some (.base (.MUL .x28 .x8 .x28)) := by rw [root_getElem?_eq 3098 (by unfold codeLen; omega)]; rfl
theorem dec_3099 : (image.code[3099]?).bind decodeInstruction = some (.base (.ADD .x23 .x20 .x28)) := by rw [root_getElem?_eq 3099 (by unfold codeLen; omega)]; rfl
theorem dec_3100 : (image.code[3100]?).bind decodeInstruction = some (.base (.MUL .x29 .x8 .x18)) := by rw [root_getElem?_eq 3100 (by unfold codeLen; omega)]; rfl
theorem dec_3101 : (image.code[3101]?).bind decodeInstruction = some (.base (.ADD .x24 .x23 .x29)) := by rw [root_getElem?_eq 3101 (by unfold codeLen; omega)]; rfl
theorem dec_3102 : (image.code[3102]?).bind decodeInstruction = some (.base (.ADD .x25 .x24 .x29)) := by rw [root_getElem?_eq 3102 (by unfold codeLen; omega)]; rfl
theorem dec_3103 : (image.code[3103]?).bind decodeInstruction = some (.base (.ADD .x26 .x25 .x29)) := by rw [root_getElem?_eq 3103 (by unfold codeLen; omega)]; rfl
theorem dec_3104 : (image.code[3104]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x8)) := by rw [root_getElem?_eq 3104 (by unfold codeLen; omega)]; rfl
theorem dec_3105 : (image.code[3105]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x13)) := by rw [root_getElem?_eq 3105 (by unfold codeLen; omega)]; rfl
theorem dec_3106 : (image.code[3106]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 3106 (by unfold codeLen; omega)]; rfl
theorem dec_3107 : (image.code[3107]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3107 (by unfold codeLen; omega)]; rfl
theorem dec_3108 : (image.code[3108]?).bind decodeInstruction = some (.base (.BGE .x6 .x5 (32 : BitVec 13))) := by rw [root_getElem?_eq 3108 (by unfold codeLen; omega)]; rfl
theorem dec_3109 : (image.code[3109]?).bind decodeInstruction = some (.base (.ADDI .x7 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 3109 (by unfold codeLen; omega)]; rfl
theorem dec_3110 : (image.code[3110]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x6)) := by rw [root_getElem?_eq 3110 (by unfold codeLen; omega)]; rfl
theorem dec_3111 : (image.code[3111]?).bind decodeInstruction = some (.base (.LD .x29 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3111 (by unfold codeLen; omega)]; rfl
theorem dec_3112 : (image.code[3112]?).bind decodeInstruction = some (.base (.ADD .x28 .x26 .x6)) := by rw [root_getElem?_eq 3112 (by unfold codeLen; omega)]; rfl
theorem dec_3113 : (image.code[3113]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 3113 (by unfold codeLen; omega)]; rfl
theorem dec_3114 : (image.code[3114]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 3114 (by unfold codeLen; omega)]; rfl
theorem dec_3115 : (image.code[3115]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 3115 (by unfold codeLen; omega)]; rfl
theorem dec_3116 : (image.code[3116]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (112 : BitVec 12))) := by rw [root_getElem?_eq 3116 (by unfold codeLen; omega)]; rfl
theorem dec_3117 : (image.code[3117]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (120 : BitVec 12))) := by rw [root_getElem?_eq 3117 (by unfold codeLen; omega)]; rfl
theorem dec_3118 : (image.code[3118]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (96 : BitVec 12))) := by rw [root_getElem?_eq 3118 (by unfold codeLen; omega)]; rfl
theorem dec_3119 : (image.code[3119]?).bind decodeInstruction = some (.base (.SD .x21 .x14 (104 : BitVec 12))) := by rw [root_getElem?_eq 3119 (by unfold codeLen; omega)]; rfl
theorem dec_3120 : (image.code[3120]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 3120 (by unfold codeLen; omega)]; rfl
theorem dec_3121 : (image.code[3121]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 3121 (by unfold codeLen; omega)]; rfl
theorem dec_3122 : (image.code[3122]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 3122 (by unfold codeLen; omega)]; rfl
theorem dec_3123 : (image.code[3123]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3123 (by unfold codeLen; omega)]; rfl
theorem dec_3124 : (image.code[3124]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3124 (by unfold codeLen; omega)]; rfl
theorem dec_3125 : (image.code[3125]?).bind decodeInstruction = some (.base (.JAL .x1 (2085088 : BitVec 21))) := by rw [root_getElem?_eq 3125 (by unfold codeLen; omega)]; rfl
theorem dec_3126 : (image.code[3126]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 3126 (by unfold codeLen; omega)]; rfl
theorem dec_3127 : (image.code[3127]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 3127 (by unfold codeLen; omega)]; rfl
theorem dec_3128 : (image.code[3128]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (108 : BitVec 13))) := by rw [root_getElem?_eq 3128 (by unfold codeLen; omega)]; rfl
theorem dec_3129 : (image.code[3129]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 3129 (by unfold codeLen; omega)]; rfl
theorem dec_3130 : (image.code[3130]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 3130 (by unfold codeLen; omega)]; rfl
theorem dec_3131 : (image.code[3131]?).bind decodeInstruction = some (.base (.BGE .x6 .x8 (80 : BitVec 13))) := by rw [root_getElem?_eq 3131 (by unfold codeLen; omega)]; rfl
theorem dec_3132 : (image.code[3132]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 3132 (by unfold codeLen; omega)]; rfl
theorem dec_3133 : (image.code[3133]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x27)) := by rw [root_getElem?_eq 3133 (by unfold codeLen; omega)]; rfl
theorem dec_3134 : (image.code[3134]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3134 (by unfold codeLen; omega)]; rfl
theorem dec_3135 : (image.code[3135]?).bind decodeInstruction = some (.base (.MUL .x28 .x6 .x28)) := by rw [root_getElem?_eq 3135 (by unfold codeLen; omega)]; rfl
theorem dec_3136 : (image.code[3136]?).bind decodeInstruction = some (.base (.ADD .x10 .x19 .x7)) := by rw [root_getElem?_eq 3136 (by unfold codeLen; omega)]; rfl
theorem dec_3137 : (image.code[3137]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x28)) := by rw [root_getElem?_eq 3137 (by unfold codeLen; omega)]; rfl
theorem dec_3138 : (image.code[3138]?).bind decodeInstruction = some (.base (.MUL .x29 .x6 .x8)) := by rw [root_getElem?_eq 3138 (by unfold codeLen; omega)]; rfl
theorem dec_3139 : (image.code[3139]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x5)) := by rw [root_getElem?_eq 3139 (by unfold codeLen; omega)]; rfl
theorem dec_3140 : (image.code[3140]?).bind decodeInstruction = some (.base (.LD .x30 .x21 (96 : BitVec 12))) := by rw [root_getElem?_eq 3140 (by unfold codeLen; omega)]; rfl
theorem dec_3141 : (image.code[3141]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x30)) := by rw [root_getElem?_eq 3141 (by unfold codeLen; omega)]; rfl
theorem dec_3142 : (image.code[3142]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 3142 (by unfold codeLen; omega)]; rfl
theorem dec_3143 : (image.code[3143]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x29)) := by rw [root_getElem?_eq 3143 (by unfold codeLen; omega)]; rfl
theorem dec_3144 : (image.code[3144]?).bind decodeInstruction = some (.base (.ADDI .x12 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 3144 (by unfold codeLen; omega)]; rfl
theorem dec_3145 : (image.code[3145]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 3145 (by unfold codeLen; omega)]; rfl
theorem dec_3146 : (image.code[3146]?).bind decodeInstruction = some (.base (.JAL .x1 (2087660 : BitVec 21))) := by rw [root_getElem?_eq 3146 (by unfold codeLen; omega)]; rfl
theorem dec_3147 : (image.code[3147]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 3147 (by unfold codeLen; omega)]; rfl
theorem dec_3148 : (image.code[3148]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 3148 (by unfold codeLen; omega)]; rfl
theorem dec_3149 : (image.code[3149]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 3149 (by unfold codeLen; omega)]; rfl
theorem dec_3150 : (image.code[3150]?).bind decodeInstruction = some (.base (.JAL .x0 (2097072 : BitVec 21))) := by rw [root_getElem?_eq 3150 (by unfold codeLen; omega)]; rfl
theorem dec_3151 : (image.code[3151]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 3151 (by unfold codeLen; omega)]; rfl
theorem dec_3152 : (image.code[3152]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 3152 (by unfold codeLen; omega)]; rfl
theorem dec_3153 : (image.code[3153]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 3153 (by unfold codeLen; omega)]; rfl
theorem dec_3154 : (image.code[3154]?).bind decodeInstruction = some (.base (.JAL .x0 (2097044 : BitVec 21))) := by rw [root_getElem?_eq 3154 (by unfold codeLen; omega)]; rfl
theorem dec_3155 : (image.code[3155]?).bind decodeInstruction = some (.base (.JAL .x3 (2092160 : BitVec 21))) := by rw [root_getElem?_eq 3155 (by unfold codeLen; omega)]; rfl
theorem dec_3156 : (image.code[3156]?).bind decodeInstruction = some (.base (.SD .x5 .x8 (112 : BitVec 12))) := by rw [root_getElem?_eq 3156 (by unfold codeLen; omega)]; rfl
theorem dec_3157 : (image.code[3157]?).bind decodeInstruction = some (.base (.SD .x5 .x19 (120 : BitVec 12))) := by rw [root_getElem?_eq 3157 (by unfold codeLen; omega)]; rfl
theorem dec_3158 : (image.code[3158]?).bind decodeInstruction = some (.base (.SD .x5 .x20 (128 : BitVec 12))) := by rw [root_getElem?_eq 3158 (by unfold codeLen; omega)]; rfl
theorem dec_3159 : (image.code[3159]?).bind decodeInstruction = some (.base (.SD .x5 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 3159 (by unfold codeLen; omega)]; rfl
theorem dec_3160 : (image.code[3160]?).bind decodeInstruction = some (.base (.SD .x5 .x22 (144 : BitVec 12))) := by rw [root_getElem?_eq 3160 (by unfold codeLen; omega)]; rfl
theorem dec_3161 : (image.code[3161]?).bind decodeInstruction = some (.base (.SD .x5 .x23 (152 : BitVec 12))) := by rw [root_getElem?_eq 3161 (by unfold codeLen; omega)]; rfl
theorem dec_3162 : (image.code[3162]?).bind decodeInstruction = some (.base (.SD .x5 .x24 (160 : BitVec 12))) := by rw [root_getElem?_eq 3162 (by unfold codeLen; omega)]; rfl
theorem dec_3163 : (image.code[3163]?).bind decodeInstruction = some (.base (.SD .x5 .x25 (168 : BitVec 12))) := by rw [root_getElem?_eq 3163 (by unfold codeLen; omega)]; rfl
theorem dec_3164 : (image.code[3164]?).bind decodeInstruction = some (.base (.SD .x5 .x26 (176 : BitVec 12))) := by rw [root_getElem?_eq 3164 (by unfold codeLen; omega)]; rfl
theorem dec_3165 : (image.code[3165]?).bind decodeInstruction = some (.base (.SD .x5 .x27 (184 : BitVec 12))) := by rw [root_getElem?_eq 3165 (by unfold codeLen; omega)]; rfl
theorem dec_3166 : (image.code[3166]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (192 : BitVec 12))) := by rw [root_getElem?_eq 3166 (by unfold codeLen; omega)]; rfl
theorem dec_3167 : (image.code[3167]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3167 (by unfold codeLen; omega)]; rfl
theorem dec_3168 : (image.code[3168]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 3168 (by unfold codeLen; omega)]; rfl
theorem dec_3169 : (image.code[3169]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 3169 (by unfold codeLen; omega)]; rfl
theorem dec_3170 : (image.code[3170]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 3170 (by unfold codeLen; omega)]; rfl
theorem dec_3171 : (image.code[3171]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x7)) := by rw [root_getElem?_eq 3171 (by unfold codeLen; omega)]; rfl
theorem dec_3172 : (image.code[3172]?).bind decodeInstruction = some (.base (.ADD .x6 .x26 .x6)) := by rw [root_getElem?_eq 3172 (by unfold codeLen; omega)]; rfl
theorem dec_3173 : (image.code[3173]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (104 : BitVec 12))) := by rw [root_getElem?_eq 3173 (by unfold codeLen; omega)]; rfl
theorem dec_3174 : (image.code[3174]?).bind decodeInstruction = some (.base (.ADDI .x7 .x5 (416 : BitVec 12))) := by rw [root_getElem?_eq 3174 (by unfold codeLen; omega)]; rfl
theorem dec_3175 : (image.code[3175]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (64 : BitVec 12))) := by rw [root_getElem?_eq 3175 (by unfold codeLen; omega)]; rfl
theorem dec_3176 : (image.code[3176]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (576 : BitVec 12))) := by rw [root_getElem?_eq 3176 (by unfold codeLen; omega)]; rfl
theorem dec_3177 : (image.code[3177]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (72 : BitVec 12))) := by rw [root_getElem?_eq 3177 (by unfold codeLen; omega)]; rfl
theorem dec_3178 : (image.code[3178]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (256 : BitVec 12))) := by rw [root_getElem?_eq 3178 (by unfold codeLen; omega)]; rfl
theorem dec_3179 : (image.code[3179]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 3179 (by unfold codeLen; omega)]; rfl
theorem dec_3180 : (image.code[3180]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 3180 (by unfold codeLen; omega)]; rfl
theorem dec_3181 : (image.code[3181]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 3181 (by unfold codeLen; omega)]; rfl
theorem dec_3182 : (image.code[3182]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (36 : BitVec 12))) := by rw [root_getElem?_eq 3182 (by unfold codeLen; omega)]; rfl
theorem dec_3183 : (image.code[3183]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3183 (by unfold codeLen; omega)]; rfl
theorem dec_3184 : (image.code[3184]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x29)) := by rw [root_getElem?_eq 3184 (by unfold codeLen; omega)]; rfl
theorem dec_3185 : (image.code[3185]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x29)) := by rw [root_getElem?_eq 3185 (by unfold codeLen; omega)]; rfl
theorem dec_3186 : (image.code[3186]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3186 (by unfold codeLen; omega)]; rfl
theorem dec_3187 : (image.code[3187]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (48 : BitVec 12))) := by rw [root_getElem?_eq 3187 (by unfold codeLen; omega)]; rfl
theorem dec_3188 : (image.code[3188]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x29)) := by rw [root_getElem?_eq 3188 (by unfold codeLen; omega)]; rfl
theorem dec_3189 : (image.code[3189]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3189 (by unfold codeLen; omega)]; rfl
theorem dec_3190 : (image.code[3190]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (80 : BitVec 12))) := by rw [root_getElem?_eq 3190 (by unfold codeLen; omega)]; rfl
theorem dec_3191 : (image.code[3191]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x18)) := by rw [root_getElem?_eq 3191 (by unfold codeLen; omega)]; rfl
theorem dec_3192 : (image.code[3192]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3192 (by unfold codeLen; omega)]; rfl
theorem dec_3193 : (image.code[3193]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3193 (by unfold codeLen; omega)]; rfl
theorem dec_3194 : (image.code[3194]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3194 (by unfold codeLen; omega)]; rfl
theorem dec_3195 : (image.code[3195]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (88 : BitVec 12))) := by rw [root_getElem?_eq 3195 (by unfold codeLen; omega)]; rfl
theorem dec_3196 : (image.code[3196]?).bind decodeInstruction = some (.base (.ADDI .x29 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3196 (by unfold codeLen; omega)]; rfl
theorem dec_3197 : (image.code[3197]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x29)) := by rw [root_getElem?_eq 3197 (by unfold codeLen; omega)]; rfl
theorem dec_3198 : (image.code[3198]?).bind decodeInstruction = some (.base (.SRLI .x29 .x29 (1 : BitVec 6))) := by rw [root_getElem?_eq 3198 (by unfold codeLen; omega)]; rfl
theorem dec_3199 : (image.code[3199]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 3199 (by unfold codeLen; omega)]; rfl
theorem dec_3200 : (image.code[3200]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x30)) := by rw [root_getElem?_eq 3200 (by unfold codeLen; omega)]; rfl
theorem dec_3201 : (image.code[3201]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3201 (by unfold codeLen; omega)]; rfl
theorem dec_3202 : (image.code[3202]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (96 : BitVec 12))) := by rw [root_getElem?_eq 3202 (by unfold codeLen; omega)]; rfl
theorem dec_3203 : (image.code[3203]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 3203 (by unfold codeLen; omega)]; rfl
theorem dec_3204 : (image.code[3204]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (256 : BitVec 12))) := by rw [root_getElem?_eq 3204 (by unfold codeLen; omega)]; rfl
theorem dec_3205 : (image.code[3205]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 3205 (by unfold codeLen; omega)]; rfl
theorem dec_3206 : (image.code[3206]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 3206 (by unfold codeLen; omega)]; rfl
theorem dec_3207 : (image.code[3207]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x28)) := by rw [root_getElem?_eq 3207 (by unfold codeLen; omega)]; rfl
theorem dec_3208 : (image.code[3208]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3208 (by unfold codeLen; omega)]; rfl
theorem dec_3209 : (image.code[3209]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3209 (by unfold codeLen; omega)]; rfl
theorem dec_3210 : (image.code[3210]?).bind decodeInstruction = some (.base (.JAL .x1 (2084748 : BitVec 21))) := by rw [root_getElem?_eq 3210 (by unfold codeLen; omega)]; rfl
theorem dec_3211 : (image.code[3211]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3211 (by unfold codeLen; omega)]; rfl
theorem dec_3212 : (image.code[3212]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (472 : BitVec 13))) := by rw [root_getElem?_eq 3212 (by unfold codeLen; omega)]; rfl
theorem dec_3213 : (image.code[3213]?).bind decodeInstruction = some (.base (.JAL .x1 (2088168 : BitVec 21))) := by rw [root_getElem?_eq 3213 (by unfold codeLen; omega)]; rfl
theorem dec_3214 : (image.code[3214]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (66 : BitVec 12))) := by rw [root_getElem?_eq 3214 (by unfold codeLen; omega)]; rfl
theorem dec_3215 : (image.code[3215]?).bind decodeInstruction = some (.base (.BGE .x8 .x5 (32 : BitVec 13))) := by rw [root_getElem?_eq 3215 (by unfold codeLen; omega)]; rfl
theorem dec_3216 : (image.code[3216]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3216 (by unfold codeLen; omega)]; rfl
theorem dec_3217 : (image.code[3217]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3217 (by unfold codeLen; omega)]; rfl
theorem dec_3218 : (image.code[3218]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (36 : BitVec 12))) := by rw [root_getElem?_eq 3218 (by unfold codeLen; omega)]; rfl
theorem dec_3219 : (image.code[3219]?).bind decodeInstruction = some (.base (.BGE .x8 .x12 (8 : BitVec 13))) := by rw [root_getElem?_eq 3219 (by unfold codeLen; omega)]; rfl
theorem dec_3220 : (image.code[3220]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (0 : BitVec 12))) := by rw [root_getElem?_eq 3220 (by unfold codeLen; omega)]; rfl
theorem dec_3221 : (image.code[3221]?).bind decodeInstruction = some (.base (.JAL .x1 (2096056 : BitVec 21))) := by rw [root_getElem?_eq 3221 (by unfold codeLen; omega)]; rfl
theorem dec_3222 : (image.code[3222]?).bind decodeInstruction = some (.base (.JAL .x0 (432 : BitVec 21))) := by rw [root_getElem?_eq 3222 (by unfold codeLen; omega)]; rfl
theorem dec_3223 : (image.code[3223]?).bind decodeInstruction = some (.base (.JAL .x3 (2091888 : BitVec 21))) := by rw [root_getElem?_eq 3223 (by unfold codeLen; omega)]; rfl
theorem dec_3224 : (image.code[3224]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 3224 (by unfold codeLen; omega)]; rfl
theorem dec_3225 : (image.code[3225]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1543 : BitVec 12))) := by rw [root_getElem?_eq 3225 (by unfold codeLen; omega)]; rfl
theorem dec_3226 : (image.code[3226]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 3226 (by unfold codeLen; omega)]; rfl
theorem dec_3227 : (image.code[3227]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 3227 (by unfold codeLen; omega)]; rfl
theorem dec_3228 : (image.code[3228]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (232 : BitVec 12))) := by rw [root_getElem?_eq 3228 (by unfold codeLen; omega)]; rfl
theorem dec_3229 : (image.code[3229]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (3606 : BitVec 12))) := by rw [root_getElem?_eq 3229 (by unfold codeLen; omega)]; rfl
theorem dec_3230 : (image.code[3230]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (6 : BitVec 6))) := by rw [root_getElem?_eq 3230 (by unfold codeLen; omega)]; rfl
theorem dec_3231 : (image.code[3231]?).bind decodeInstruction = some (.base (.ADDI .x29 .x6 (504 : BitVec 12))) := by rw [root_getElem?_eq 3231 (by unfold codeLen; omega)]; rfl
theorem dec_3232 : (image.code[3232]?).bind decodeInstruction = some (.base (.SD .x5 .x29 (248 : BitVec 12))) := by rw [root_getElem?_eq 3232 (by unfold codeLen; omega)]; rfl
theorem dec_3233 : (image.code[3233]?).bind decodeInstruction = some (.base (.ADDI .x7 .x8 (4030 : BitVec 12))) := by rw [root_getElem?_eq 3233 (by unfold codeLen; omega)]; rfl
theorem dec_3234 : (image.code[3234]?).bind decodeInstruction = some (.base (.SLLI .x7 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 3234 (by unfold codeLen; omega)]; rfl
theorem dec_3235 : (image.code[3235]?).bind decodeInstruction = some (.base (.ADD .x7 .x6 .x7)) := by rw [root_getElem?_eq 3235 (by unfold codeLen; omega)]; rfl
theorem dec_3236 : (image.code[3236]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3236 (by unfold codeLen; omega)]; rfl
theorem dec_3237 : (image.code[3237]?).bind decodeInstruction = some (.base (.SLLI .x7 .x7 (17 : BitVec 6))) := by rw [root_getElem?_eq 3237 (by unfold codeLen; omega)]; rfl
theorem dec_3238 : (image.code[3238]?).bind decodeInstruction = some (.base (.ADDI .x29 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3238 (by unfold codeLen; omega)]; rfl
theorem dec_3239 : (image.code[3239]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 3239 (by unfold codeLen; omega)]; rfl
theorem dec_3240 : (image.code[3240]?).bind decodeInstruction = some (.base (.SD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3240 (by unfold codeLen; omega)]; rfl
theorem dec_3241 : (image.code[3241]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3241 (by unfold codeLen; omega)]; rfl
theorem dec_3242 : (image.code[3242]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (240 : BitVec 12))) := by rw [root_getElem?_eq 3242 (by unfold codeLen; omega)]; rfl
theorem dec_3243 : (image.code[3243]?).bind decodeInstruction = some (.base (.JAL .x3 (2091808 : BitVec 21))) := by rw [root_getElem?_eq 3243 (by unfold codeLen; omega)]; rfl
theorem dec_3244 : (image.code[3244]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (240 : BitVec 12))) := by rw [root_getElem?_eq 3244 (by unfold codeLen; omega)]; rfl
theorem dec_3245 : (image.code[3245]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (340 : BitVec 13))) := by rw [root_getElem?_eq 3245 (by unfold codeLen; omega)]; rfl
theorem dec_3246 : (image.code[3246]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3246 (by unfold codeLen; omega)]; rfl
theorem dec_3247 : (image.code[3247]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (240 : BitVec 12))) := by rw [root_getElem?_eq 3247 (by unfold codeLen; omega)]; rfl
theorem dec_3248 : (image.code[3248]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 3248 (by unfold codeLen; omega)]; rfl
theorem dec_3249 : (image.code[3249]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 3249 (by unfold codeLen; omega)]; rfl
theorem dec_3250 : (image.code[3250]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 3250 (by unfold codeLen; omega)]; rfl
theorem dec_3251 : (image.code[3251]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 3251 (by unfold codeLen; omega)]; rfl
theorem dec_3252 : (image.code[3252]?).bind decodeInstruction = some (.base (.SLLI .x12 .x7 (56 : BitVec 6))) := by rw [root_getElem?_eq 3252 (by unfold codeLen; omega)]; rfl
theorem dec_3253 : (image.code[3253]?).bind decodeInstruction = some (.base (.SRLI .x12 .x12 (56 : BitVec 6))) := by rw [root_getElem?_eq 3253 (by unfold codeLen; omega)]; rfl
theorem dec_3254 : (image.code[3254]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (1 : BitVec 12))) := by rw [root_getElem?_eq 3254 (by unfold codeLen; omega)]; rfl
theorem dec_3255 : (image.code[3255]?).bind decodeInstruction = some (.base (.SRLI .x11 .x7 (8 : BitVec 6))) := by rw [root_getElem?_eq 3255 (by unfold codeLen; omega)]; rfl
theorem dec_3256 : (image.code[3256]?).bind decodeInstruction = some (.base (.SLLI .x11 .x11 (56 : BitVec 6))) := by rw [root_getElem?_eq 3256 (by unfold codeLen; omega)]; rfl
theorem dec_3257 : (image.code[3257]?).bind decodeInstruction = some (.base (.SRLI .x11 .x11 (56 : BitVec 6))) := by rw [root_getElem?_eq 3257 (by unfold codeLen; omega)]; rfl
theorem dec_3258 : (image.code[3258]?).bind decodeInstruction = some (.base (.SRLI .x10 .x7 (16 : BitVec 6))) := by rw [root_getElem?_eq 3258 (by unfold codeLen; omega)]; rfl
theorem dec_3259 : (image.code[3259]?).bind decodeInstruction = some (.base (.SLLI .x10 .x10 (63 : BitVec 6))) := by rw [root_getElem?_eq 3259 (by unfold codeLen; omega)]; rfl
theorem dec_3260 : (image.code[3260]?).bind decodeInstruction = some (.base (.SRLI .x10 .x10 (63 : BitVec 6))) := by rw [root_getElem?_eq 3260 (by unfold codeLen; omega)]; rfl
theorem dec_3261 : (image.code[3261]?).bind decodeInstruction = some (.base (.SRLI .x29 .x7 (17 : BitVec 6))) := by rw [root_getElem?_eq 3261 (by unfold codeLen; omega)]; rfl
theorem dec_3262 : (image.code[3262]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (248 : BitVec 12))) := by rw [root_getElem?_eq 3262 (by unfold codeLen; omega)]; rfl
theorem dec_3263 : (image.code[3263]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 3263 (by unfold codeLen; omega)]; rfl
theorem dec_3264 : (image.code[3264]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 3264 (by unfold codeLen; omega)]; rfl
theorem dec_3265 : (image.code[3265]?).bind decodeInstruction = some (.base (.LD .x30 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 3265 (by unfold codeLen; omega)]; rfl
theorem dec_3266 : (image.code[3266]?).bind decodeInstruction = some (.base (.SLLI .x31 .x30 (61 : BitVec 6))) := by rw [root_getElem?_eq 3266 (by unfold codeLen; omega)]; rfl
theorem dec_3267 : (image.code[3267]?).bind decodeInstruction = some (.base (.SRLI .x31 .x31 (61 : BitVec 6))) := by rw [root_getElem?_eq 3267 (by unfold codeLen; omega)]; rfl
theorem dec_3268 : (image.code[3268]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (8092 : BitVec 13))) := by rw [root_getElem?_eq 3268 (by unfold codeLen; omega)]; rfl
theorem dec_3269 : (image.code[3269]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3269 (by unfold codeLen; omega)]; rfl
theorem dec_3270 : (image.code[3270]?).bind decodeInstruction = some (.base (.BNE .x31 .x29 (12 : BitVec 13))) := by rw [root_getElem?_eq 3270 (by unfold codeLen; omega)]; rfl
theorem dec_3271 : (image.code[3271]?).bind decodeInstruction = some (.base (.JAL .x1 (2095856 : BitVec 21))) := by rw [root_getElem?_eq 3271 (by unfold codeLen; omega)]; rfl
theorem dec_3272 : (image.code[3272]?).bind decodeInstruction = some (.base (.JAL .x0 (2097036 : BitVec 21))) := by rw [root_getElem?_eq 3272 (by unfold codeLen; omega)]; rfl
theorem dec_3273 : (image.code[3273]?).bind decodeInstruction = some (.base (.SRLI .x13 .x30 (12 : BitVec 6))) := by rw [root_getElem?_eq 3273 (by unfold codeLen; omega)]; rfl
theorem dec_3274 : (image.code[3274]?).bind decodeInstruction = some (.base (.SLLI .x13 .x13 (48 : BitVec 6))) := by rw [root_getElem?_eq 3274 (by unfold codeLen; omega)]; rfl
theorem dec_3275 : (image.code[3275]?).bind decodeInstruction = some (.base (.SRLI .x13 .x13 (48 : BitVec 6))) := by rw [root_getElem?_eq 3275 (by unfold codeLen; omega)]; rfl
theorem dec_3276 : (image.code[3276]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 3276 (by unfold codeLen; omega)]; rfl
theorem dec_3277 : (image.code[3277]?).bind decodeInstruction = some (.base (.BNE .x31 .x29 (56 : BitVec 13))) := by rw [root_getElem?_eq 3277 (by unfold codeLen; omega)]; rfl
theorem dec_3278 : (image.code[3278]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3278 (by unfold codeLen; omega)]; rfl
theorem dec_3279 : (image.code[3279]?).bind decodeInstruction = some (.base (.SUB .x14 .x14 .x10)) := by rw [root_getElem?_eq 3279 (by unfold codeLen; omega)]; rfl
theorem dec_3280 : (image.code[3280]?).bind decodeInstruction = some (.base (.SLLI .x13 .x13 (17 : BitVec 6))) := by rw [root_getElem?_eq 3280 (by unfold codeLen; omega)]; rfl
theorem dec_3281 : (image.code[3281]?).bind decodeInstruction = some (.base (.SLLI .x14 .x14 (16 : BitVec 6))) := by rw [root_getElem?_eq 3281 (by unfold codeLen; omega)]; rfl
theorem dec_3282 : (image.code[3282]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x14)) := by rw [root_getElem?_eq 3282 (by unfold codeLen; omega)]; rfl
theorem dec_3283 : (image.code[3283]?).bind decodeInstruction = some (.base (.SLLI .x14 .x11 (8 : BitVec 6))) := by rw [root_getElem?_eq 3283 (by unfold codeLen; omega)]; rfl
theorem dec_3284 : (image.code[3284]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x14)) := by rw [root_getElem?_eq 3284 (by unfold codeLen; omega)]; rfl
theorem dec_3285 : (image.code[3285]?).bind decodeInstruction = some (.base (.ADDI .x14 .x12 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3285 (by unfold codeLen; omega)]; rfl
theorem dec_3286 : (image.code[3286]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x14)) := by rw [root_getElem?_eq 3286 (by unfold codeLen; omega)]; rfl
theorem dec_3287 : (image.code[3287]?).bind decodeInstruction = some (.base (.SD .x28 .x13 (0 : BitVec 12))) := by rw [root_getElem?_eq 3287 (by unfold codeLen; omega)]; rfl
theorem dec_3288 : (image.code[3288]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 3288 (by unfold codeLen; omega)]; rfl
theorem dec_3289 : (image.code[3289]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (240 : BitVec 12))) := by rw [root_getElem?_eq 3289 (by unfold codeLen; omega)]; rfl
theorem dec_3290 : (image.code[3290]?).bind decodeInstruction = some (.base (.JAL .x0 (2096964 : BitVec 21))) := by rw [root_getElem?_eq 3290 (by unfold codeLen; omega)]; rfl
theorem dec_3291 : (image.code[3291]?).bind decodeInstruction = some (.base (.SRLI .x14 .x30 (3 : BitVec 6))) := by rw [root_getElem?_eq 3291 (by unfold codeLen; omega)]; rfl
theorem dec_3292 : (image.code[3292]?).bind decodeInstruction = some (.base (.SLLI .x14 .x14 (55 : BitVec 6))) := by rw [root_getElem?_eq 3292 (by unfold codeLen; omega)]; rfl
theorem dec_3293 : (image.code[3293]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (55 : BitVec 6))) := by rw [root_getElem?_eq 3293 (by unfold codeLen; omega)]; rfl
theorem dec_3294 : (image.code[3294]?).bind decodeInstruction = some (.base (.SRLI .x15 .x30 (28 : BitVec 6))) := by rw [root_getElem?_eq 3294 (by unfold codeLen; omega)]; rfl
theorem dec_3295 : (image.code[3295]?).bind decodeInstruction = some (.base (.SLLI .x15 .x15 (48 : BitVec 6))) := by rw [root_getElem?_eq 3295 (by unfold codeLen; omega)]; rfl
theorem dec_3296 : (image.code[3296]?).bind decodeInstruction = some (.base (.SRLI .x15 .x15 (48 : BitVec 6))) := by rw [root_getElem?_eq 3296 (by unfold codeLen; omega)]; rfl
theorem dec_3297 : (image.code[3297]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 3297 (by unfold codeLen; omega)]; rfl
theorem dec_3298 : (image.code[3298]?).bind decodeInstruction = some (.base (.BNE .x31 .x29 (32 : BitVec 13))) := by rw [root_getElem?_eq 3298 (by unfold codeLen; omega)]; rfl
theorem dec_3299 : (image.code[3299]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 3299 (by unfold codeLen; omega)]; rfl
theorem dec_3300 : (image.code[3300]?).bind decodeInstruction = some (.base (.ADDI .x16 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 3300 (by unfold codeLen; omega)]; rfl
theorem dec_3301 : (image.code[3301]?).bind decodeInstruction = some (.base (.ADD .x17 .x11 .x14)) := by rw [root_getElem?_eq 3301 (by unfold codeLen; omega)]; rfl
theorem dec_3302 : (image.code[3302]?).bind decodeInstruction = some (.base (.JAL .x0 (40 : BitVec 21))) := by rw [root_getElem?_eq 3302 (by unfold codeLen; omega)]; rfl
theorem dec_3303 : (image.code[3303]?).bind decodeInstruction = some (.base (.SUB .x16 .x12 .x14)) := by rw [root_getElem?_eq 3303 (by unfold codeLen; omega)]; rfl
theorem dec_3304 : (image.code[3304]?).bind decodeInstruction = some (.base (.ADDI .x17 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 3304 (by unfold codeLen; omega)]; rfl
theorem dec_3305 : (image.code[3305]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 3305 (by unfold codeLen; omega)]; rfl
theorem dec_3306 : (image.code[3306]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 3306 (by unfold codeLen; omega)]; rfl
theorem dec_3307 : (image.code[3307]?).bind decodeInstruction = some (.base (.ADD .x16 .x11 .x14)) := by rw [root_getElem?_eq 3307 (by unfold codeLen; omega)]; rfl
theorem dec_3308 : (image.code[3308]?).bind decodeInstruction = some (.base (.ADDI .x17 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 3308 (by unfold codeLen; omega)]; rfl
theorem dec_3309 : (image.code[3309]?).bind decodeInstruction = some (.base (.JAL .x0 (12 : BitVec 21))) := by rw [root_getElem?_eq 3309 (by unfold codeLen; omega)]; rfl
theorem dec_3310 : (image.code[3310]?).bind decodeInstruction = some (.base (.ADDI .x16 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 3310 (by unfold codeLen; omega)]; rfl
theorem dec_3311 : (image.code[3311]?).bind decodeInstruction = some (.base (.SUB .x17 .x12 .x14)) := by rw [root_getElem?_eq 3311 (by unfold codeLen; omega)]; rfl
theorem dec_3312 : (image.code[3312]?).bind decodeInstruction = some (.base (.SLLI .x15 .x15 (17 : BitVec 6))) := by rw [root_getElem?_eq 3312 (by unfold codeLen; omega)]; rfl
theorem dec_3313 : (image.code[3313]?).bind decodeInstruction = some (.base (.SLLI .x14 .x10 (16 : BitVec 6))) := by rw [root_getElem?_eq 3313 (by unfold codeLen; omega)]; rfl
theorem dec_3314 : (image.code[3314]?).bind decodeInstruction = some (.base (.ADD .x15 .x15 .x14)) := by rw [root_getElem?_eq 3314 (by unfold codeLen; omega)]; rfl
theorem dec_3315 : (image.code[3315]?).bind decodeInstruction = some (.base (.SLLI .x16 .x16 (8 : BitVec 6))) := by rw [root_getElem?_eq 3315 (by unfold codeLen; omega)]; rfl
theorem dec_3316 : (image.code[3316]?).bind decodeInstruction = some (.base (.ADD .x15 .x15 .x16)) := by rw [root_getElem?_eq 3316 (by unfold codeLen; omega)]; rfl
theorem dec_3317 : (image.code[3317]?).bind decodeInstruction = some (.base (.ADDI .x17 .x17 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3317 (by unfold codeLen; omega)]; rfl
theorem dec_3318 : (image.code[3318]?).bind decodeInstruction = some (.base (.ADD .x15 .x15 .x17)) := by rw [root_getElem?_eq 3318 (by unfold codeLen; omega)]; rfl
theorem dec_3319 : (image.code[3319]?).bind decodeInstruction = some (.base (.SD .x28 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 3319 (by unfold codeLen; omega)]; rfl
theorem dec_3320 : (image.code[3320]?).bind decodeInstruction = some (.base (.SLLI .x13 .x13 (17 : BitVec 6))) := by rw [root_getElem?_eq 3320 (by unfold codeLen; omega)]; rfl
theorem dec_3321 : (image.code[3321]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x14)) := by rw [root_getElem?_eq 3321 (by unfold codeLen; omega)]; rfl
theorem dec_3322 : (image.code[3322]?).bind decodeInstruction = some (.base (.SLLI .x11 .x11 (8 : BitVec 6))) := by rw [root_getElem?_eq 3322 (by unfold codeLen; omega)]; rfl
theorem dec_3323 : (image.code[3323]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x11)) := by rw [root_getElem?_eq 3323 (by unfold codeLen; omega)]; rfl
theorem dec_3324 : (image.code[3324]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3324 (by unfold codeLen; omega)]; rfl
theorem dec_3325 : (image.code[3325]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x12)) := by rw [root_getElem?_eq 3325 (by unfold codeLen; omega)]; rfl
theorem dec_3326 : (image.code[3326]?).bind decodeInstruction = some (.base (.SD .x28 .x13 (8 : BitVec 12))) := by rw [root_getElem?_eq 3326 (by unfold codeLen; omega)]; rfl
theorem dec_3327 : (image.code[3327]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (2 : BitVec 12))) := by rw [root_getElem?_eq 3327 (by unfold codeLen; omega)]; rfl
theorem dec_3328 : (image.code[3328]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (240 : BitVec 12))) := by rw [root_getElem?_eq 3328 (by unfold codeLen; omega)]; rfl
theorem dec_3329 : (image.code[3329]?).bind decodeInstruction = some (.base (.JAL .x0 (2096808 : BitVec 21))) := by rw [root_getElem?_eq 3329 (by unfold codeLen; omega)]; rfl
theorem dec_3330 : (image.code[3330]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3330 (by unfold codeLen; omega)]; rfl
theorem dec_3331 : (image.code[3331]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 3331 (by unfold codeLen; omega)]; rfl
theorem dec_3332 : (image.code[3332]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3332 (by unfold codeLen; omega)]; rfl
theorem dec_3333 : (image.code[3333]?).bind decodeInstruction = some (.base (.BGE .x6 .x5 (28 : BitVec 13))) := by rw [root_getElem?_eq 3333 (by unfold codeLen; omega)]; rfl
theorem dec_3334 : (image.code[3334]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x6)) := by rw [root_getElem?_eq 3334 (by unfold codeLen; omega)]; rfl
theorem dec_3335 : (image.code[3335]?).bind decodeInstruction = some (.base (.LD .x29 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3335 (by unfold codeLen; omega)]; rfl
theorem dec_3336 : (image.code[3336]?).bind decodeInstruction = some (.base (.ADD .x28 .x20 .x6)) := by rw [root_getElem?_eq 3336 (by unfold codeLen; omega)]; rfl
theorem dec_3337 : (image.code[3337]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 3337 (by unfold codeLen; omega)]; rfl
theorem dec_3338 : (image.code[3338]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 3338 (by unfold codeLen; omega)]; rfl
theorem dec_3339 : (image.code[3339]?).bind decodeInstruction = some (.base (.JAL .x0 (2097128 : BitVec 21))) := by rw [root_getElem?_eq 3339 (by unfold codeLen; omega)]; rfl
theorem dec_3340 : (image.code[3340]?).bind decodeInstruction = some (.base (.LD .x24 .x21 (104 : BitVec 12))) := by rw [root_getElem?_eq 3340 (by unfold codeLen; omega)]; rfl
theorem dec_3341 : (image.code[3341]?).bind decodeInstruction = some (.base (.LD .x25 .x21 (120 : BitVec 12))) := by rw [root_getElem?_eq 3341 (by unfold codeLen; omega)]; rfl
theorem dec_3342 : (image.code[3342]?).bind decodeInstruction = some (.base (.ADDI .x23 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3342 (by unfold codeLen; omega)]; rfl
theorem dec_3343 : (image.code[3343]?).bind decodeInstruction = some (.base (.BGE .x23 .x8 (48 : BitVec 13))) := by rw [root_getElem?_eq 3343 (by unfold codeLen; omega)]; rfl
theorem dec_3344 : (image.code[3344]?).bind decodeInstruction = some (.base (.MUL .x7 .x23 .x24)) := by rw [root_getElem?_eq 3344 (by unfold codeLen; omega)]; rfl
theorem dec_3345 : (image.code[3345]?).bind decodeInstruction = some (.base (.SLLI .x7 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 3345 (by unfold codeLen; omega)]; rfl
theorem dec_3346 : (image.code[3346]?).bind decodeInstruction = some (.base (.ADD .x10 .x25 .x7)) := by rw [root_getElem?_eq 3346 (by unfold codeLen; omega)]; rfl
theorem dec_3347 : (image.code[3347]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 3347 (by unfold codeLen; omega)]; rfl
theorem dec_3348 : (image.code[3348]?).bind decodeInstruction = some (.base (.MUL .x29 .x23 .x29)) := by rw [root_getElem?_eq 3348 (by unfold codeLen; omega)]; rfl
theorem dec_3349 : (image.code[3349]?).bind decodeInstruction = some (.base (.ADD .x11 .x20 .x29)) := by rw [root_getElem?_eq 3349 (by unfold codeLen; omega)]; rfl
theorem dec_3350 : (image.code[3350]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 3350 (by unfold codeLen; omega)]; rfl
theorem dec_3351 : (image.code[3351]?).bind decodeInstruction = some (.base (.ADDI .x13 .x24 (0 : BitVec 12))) := by rw [root_getElem?_eq 3351 (by unfold codeLen; omega)]; rfl
theorem dec_3352 : (image.code[3352]?).bind decodeInstruction = some (.base (.JAL .x1 (2086836 : BitVec 21))) := by rw [root_getElem?_eq 3352 (by unfold codeLen; omega)]; rfl
theorem dec_3353 : (image.code[3353]?).bind decodeInstruction = some (.base (.ADDI .x23 .x23 (1 : BitVec 12))) := by rw [root_getElem?_eq 3353 (by unfold codeLen; omega)]; rfl
theorem dec_3354 : (image.code[3354]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 3354 (by unfold codeLen; omega)]; rfl
theorem dec_3355 : (image.code[3355]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3355 (by unfold codeLen; omega)]; rfl
theorem dec_3356 : (image.code[3356]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3356 (by unfold codeLen; omega)]; rfl
theorem dec_3357 : (image.code[3357]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 3357 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
