import Submission.DataTable

/-! Data word evaluation shard 3 (chunks 96..122). -/
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen
open Riscv

private theorem dataWord_3072 : image.dataWord 24576 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3073 : image.dataWord 24584 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3074 : image.dataWord 24592 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3075 : image.dataWord 24600 = BitVec.ofNat 64 2075346117418622028 := by rw [dataWord_of_bytes 24600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3076 : image.dataWord 24608 = BitVec.ofNat 64 2220589420716694862 := by rw [dataWord_of_bytes 24608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3077 : image.dataWord 24616 = BitVec.ofNat 64 2365832724936335186 := by rw [dataWord_of_bytes 24616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3078 : image.dataWord 24624 = BitVec.ofNat 64 2511076029155975510 := by rw [dataWord_of_bytes 24624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3079 : image.dataWord 24632 = BitVec.ofNat 64 2656319333375615834 := by rw [dataWord_of_bytes 24632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3080 : image.dataWord 24640 = BitVec.ofNat 64 2729001381332460894 := by rw [dataWord_of_bytes 24640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3081 : image.dataWord 24648 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3082 : image.dataWord 24656 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3083 : image.dataWord 24664 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3084 : image.dataWord 24672 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3085 : image.dataWord 24680 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3086 : image.dataWord 24688 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3087 : image.dataWord 24696 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3088 : image.dataWord 24704 = BitVec.ofNat 64 2729001381332474956 := by rw [dataWord_of_bytes 24704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3089 : image.dataWord 24712 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 24712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3090 : image.dataWord 24720 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 24720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3091 : image.dataWord 24728 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 24728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3092 : image.dataWord 24736 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 24736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3093 : image.dataWord 24744 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 24744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3094 : image.dataWord 24752 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3095 : image.dataWord 24760 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3096 : image.dataWord 24768 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3097 : image.dataWord 24776 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3098 : image.dataWord 24784 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3099 : image.dataWord 24792 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3100 : image.dataWord 24800 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3101 : image.dataWord 24808 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3102 : image.dataWord 24816 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3103 : image.dataWord 24824 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 24824 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_96 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3072 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3072 + r) 0) := by
  match r with
  | 0 => exact dataWord_3072
  | 1 => exact dataWord_3073
  | 2 => exact dataWord_3074
  | 3 => exact dataWord_3075
  | 4 => exact dataWord_3076
  | 5 => exact dataWord_3077
  | 6 => exact dataWord_3078
  | 7 => exact dataWord_3079
  | 8 => exact dataWord_3080
  | 9 => exact dataWord_3081
  | 10 => exact dataWord_3082
  | 11 => exact dataWord_3083
  | 12 => exact dataWord_3084
  | 13 => exact dataWord_3085
  | 14 => exact dataWord_3086
  | 15 => exact dataWord_3087
  | 16 => exact dataWord_3088
  | 17 => exact dataWord_3089
  | 18 => exact dataWord_3090
  | 19 => exact dataWord_3091
  | 20 => exact dataWord_3092
  | 21 => exact dataWord_3093
  | 22 => exact dataWord_3094
  | 23 => exact dataWord_3095
  | 24 => exact dataWord_3096
  | 25 => exact dataWord_3097
  | 26 => exact dataWord_3098
  | 27 => exact dataWord_3099
  | 28 => exact dataWord_3100
  | 29 => exact dataWord_3101
  | 30 => exact dataWord_3102
  | 31 => exact dataWord_3103
  | _ + 32 => omega

private theorem dataWord_3104 : image.dataWord 24832 = BitVec.ofNat 64 5960887090857909324 := by rw [dataWord_of_bytes 24832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3105 : image.dataWord 24840 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 24840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3106 : image.dataWord 24848 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 24848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3107 : image.dataWord 24856 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 24856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3108 : image.dataWord 24864 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 24864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3109 : image.dataWord 24872 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 24872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3110 : image.dataWord 24880 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 24880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3111 : image.dataWord 24888 = BitVec.ofNat 64 1203886291179226656 := by rw [dataWord_of_bytes 24888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3112 : image.dataWord 24896 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 24896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3113 : image.dataWord 24904 = BitVec.ofNat 64 5234670570681340730 := by rw [dataWord_of_bytes 24904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3114 : image.dataWord 24912 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 24912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3115 : image.dataWord 24920 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 24920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3116 : image.dataWord 24928 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 24928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3117 : image.dataWord 24936 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 24936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3118 : image.dataWord 24944 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 24944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3119 : image.dataWord 24952 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 24952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3120 : image.dataWord 24960 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 24960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3121 : image.dataWord 24968 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 24968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3122 : image.dataWord 24976 = BitVec.ofNat 64 5997176308602716180 := by rw [dataWord_of_bytes 24976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3123 : image.dataWord 24984 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 24984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3124 : image.dataWord 24992 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 24992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3125 : image.dataWord 25000 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 25000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3126 : image.dataWord 25008 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 25008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3127 : image.dataWord 25016 = BitVec.ofNat 64 1385500818222369449 := by rw [dataWord_of_bytes 25016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3128 : image.dataWord 25024 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3129 : image.dataWord 25032 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3130 : image.dataWord 25040 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3131 : image.dataWord 25048 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3132 : image.dataWord 25056 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3133 : image.dataWord 25064 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3134 : image.dataWord 25072 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 25072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3135 : image.dataWord 25080 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 25080 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_97 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3104 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3104 + r) 0) := by
  match r with
  | 0 => exact dataWord_3104
  | 1 => exact dataWord_3105
  | 2 => exact dataWord_3106
  | 3 => exact dataWord_3107
  | 4 => exact dataWord_3108
  | 5 => exact dataWord_3109
  | 6 => exact dataWord_3110
  | 7 => exact dataWord_3111
  | 8 => exact dataWord_3112
  | 9 => exact dataWord_3113
  | 10 => exact dataWord_3114
  | 11 => exact dataWord_3115
  | 12 => exact dataWord_3116
  | 13 => exact dataWord_3117
  | 14 => exact dataWord_3118
  | 15 => exact dataWord_3119
  | 16 => exact dataWord_3120
  | 17 => exact dataWord_3121
  | 18 => exact dataWord_3122
  | 19 => exact dataWord_3123
  | 20 => exact dataWord_3124
  | 21 => exact dataWord_3125
  | 22 => exact dataWord_3126
  | 23 => exact dataWord_3127
  | 24 => exact dataWord_3128
  | 25 => exact dataWord_3129
  | 26 => exact dataWord_3130
  | 27 => exact dataWord_3131
  | 28 => exact dataWord_3132
  | 29 => exact dataWord_3133
  | 30 => exact dataWord_3134
  | 31 => exact dataWord_3135
  | _ + 32 => omega

private theorem dataWord_3136 : image.dataWord 25088 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 25088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3137 : image.dataWord 25096 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 25096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3138 : image.dataWord 25104 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 25104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3139 : image.dataWord 25112 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 25112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3140 : image.dataWord 25120 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3141 : image.dataWord 25128 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3142 : image.dataWord 25136 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3143 : image.dataWord 25144 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3144 : image.dataWord 25152 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3145 : image.dataWord 25160 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3146 : image.dataWord 25168 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3147 : image.dataWord 25176 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3148 : image.dataWord 25184 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3149 : image.dataWord 25192 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 25192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3150 : image.dataWord 25200 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 25200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3151 : image.dataWord 25208 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 25208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3152 : image.dataWord 25216 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 25216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3153 : image.dataWord 25224 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 25224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3154 : image.dataWord 25232 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 25232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3155 : image.dataWord 25240 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3156 : image.dataWord 25248 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3157 : image.dataWord 25256 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3158 : image.dataWord 25264 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3159 : image.dataWord 25272 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3160 : image.dataWord 25280 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3161 : image.dataWord 25288 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3162 : image.dataWord 25296 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3163 : image.dataWord 25304 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3164 : image.dataWord 25312 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3165 : image.dataWord 25320 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 25320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3166 : image.dataWord 25328 = BitVec.ofNat 64 7268076829756311974 := by rw [dataWord_of_bytes 25328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3167 : image.dataWord 25336 = BitVec.ofNat 64 7122833525536679004 := by rw [dataWord_of_bytes 25336 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_98 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3136 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3136 + r) 0) := by
  match r with
  | 0 => exact dataWord_3136
  | 1 => exact dataWord_3137
  | 2 => exact dataWord_3138
  | 3 => exact dataWord_3139
  | 4 => exact dataWord_3140
  | 5 => exact dataWord_3141
  | 6 => exact dataWord_3142
  | 7 => exact dataWord_3143
  | 8 => exact dataWord_3144
  | 9 => exact dataWord_3145
  | 10 => exact dataWord_3146
  | 11 => exact dataWord_3147
  | 12 => exact dataWord_3148
  | 13 => exact dataWord_3149
  | 14 => exact dataWord_3150
  | 15 => exact dataWord_3151
  | 16 => exact dataWord_3152
  | 17 => exact dataWord_3153
  | 18 => exact dataWord_3154
  | 19 => exact dataWord_3155
  | 20 => exact dataWord_3156
  | 21 => exact dataWord_3157
  | 22 => exact dataWord_3158
  | 23 => exact dataWord_3159
  | 24 => exact dataWord_3160
  | 25 => exact dataWord_3161
  | 26 => exact dataWord_3162
  | 27 => exact dataWord_3163
  | 28 => exact dataWord_3164
  | 29 => exact dataWord_3165
  | 30 => exact dataWord_3166
  | 31 => exact dataWord_3167
  | _ + 32 => omega

private theorem dataWord_3168 : image.dataWord 25344 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 25344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3169 : image.dataWord 25352 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 25352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3170 : image.dataWord 25360 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 25360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3171 : image.dataWord 25368 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 25368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3172 : image.dataWord 25376 = BitVec.ofNat 64 2728940985485435996 := by rw [dataWord_of_bytes 25376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3173 : image.dataWord 25384 = BitVec.ofNat 64 1458062073563583161 := by rw [dataWord_of_bytes 25384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3174 : image.dataWord 25392 = BitVec.ofNat 64 1603305377783223485 := by rw [dataWord_of_bytes 25392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3175 : image.dataWord 25400 = BitVec.ofNat 64 1748548682002863809 := by rw [dataWord_of_bytes 25400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3176 : image.dataWord 25408 = BitVec.ofNat 64 1893791986222504133 := by rw [dataWord_of_bytes 25408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3177 : image.dataWord 25416 = BitVec.ofNat 64 2039035290442144457 := by rw [dataWord_of_bytes 25416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3178 : image.dataWord 25424 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3179 : image.dataWord 25432 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3180 : image.dataWord 25440 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3181 : image.dataWord 25448 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3182 : image.dataWord 25456 = BitVec.ofNat 64 2184278594661784781 := by rw [dataWord_of_bytes 25456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3183 : image.dataWord 25464 = BitVec.ofNat 64 2329521898881425105 := by rw [dataWord_of_bytes 25464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3184 : image.dataWord 25472 = BitVec.ofNat 64 2474765203101065429 := by rw [dataWord_of_bytes 25472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3185 : image.dataWord 25480 = BitVec.ofNat 64 2620008507320705753 := by rw [dataWord_of_bytes 25480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3186 : image.dataWord 25488 = BitVec.ofNat 64 6650732390054241501 := by rw [dataWord_of_bytes 25488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3187 : image.dataWord 25496 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3188 : image.dataWord 25504 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3189 : image.dataWord 25512 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3190 : image.dataWord 25520 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3191 : image.dataWord 25528 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3192 : image.dataWord 25536 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3193 : image.dataWord 25544 = BitVec.ofNat 64 6578171134713013727 := by rw [dataWord_of_bytes 25544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3194 : image.dataWord 25552 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 25552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3195 : image.dataWord 25560 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 25560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3196 : image.dataWord 25568 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 25568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3197 : image.dataWord 25576 = BitVec.ofNat 64 5997197917834466493 := by rw [dataWord_of_bytes 25576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3198 : image.dataWord 25584 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3199 : image.dataWord 25592 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25592 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_99 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3168 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3168 + r) 0) := by
  match r with
  | 0 => exact dataWord_3168
  | 1 => exact dataWord_3169
  | 2 => exact dataWord_3170
  | 3 => exact dataWord_3171
  | 4 => exact dataWord_3172
  | 5 => exact dataWord_3173
  | 6 => exact dataWord_3174
  | 7 => exact dataWord_3175
  | 8 => exact dataWord_3176
  | 9 => exact dataWord_3177
  | 10 => exact dataWord_3178
  | 11 => exact dataWord_3179
  | 12 => exact dataWord_3180
  | 13 => exact dataWord_3181
  | 14 => exact dataWord_3182
  | 15 => exact dataWord_3183
  | 16 => exact dataWord_3184
  | 17 => exact dataWord_3185
  | 18 => exact dataWord_3186
  | 19 => exact dataWord_3187
  | 20 => exact dataWord_3188
  | 21 => exact dataWord_3189
  | 22 => exact dataWord_3190
  | 23 => exact dataWord_3191
  | 24 => exact dataWord_3192
  | 25 => exact dataWord_3193
  | 26 => exact dataWord_3194
  | 27 => exact dataWord_3195
  | 28 => exact dataWord_3196
  | 29 => exact dataWord_3197
  | 30 => exact dataWord_3198
  | 31 => exact dataWord_3199
  | _ + 32 => omega

private theorem dataWord_3200 : image.dataWord 25600 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3201 : image.dataWord 25608 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3202 : image.dataWord 25616 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3203 : image.dataWord 25624 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3204 : image.dataWord 25632 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3205 : image.dataWord 25640 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3206 : image.dataWord 25648 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3207 : image.dataWord 25656 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 25656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3208 : image.dataWord 25664 = BitVec.ofNat 64 2184278594661784781 := by rw [dataWord_of_bytes 25664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3209 : image.dataWord 25672 = BitVec.ofNat 64 2329521898881425105 := by rw [dataWord_of_bytes 25672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3210 : image.dataWord 25680 = BitVec.ofNat 64 2474765203101065429 := by rw [dataWord_of_bytes 25680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3211 : image.dataWord 25688 = BitVec.ofNat 64 2620008507320705753 := by rw [dataWord_of_bytes 25688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3212 : image.dataWord 25696 = BitVec.ofNat 64 6650732390054241501 := by rw [dataWord_of_bytes 25696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3213 : image.dataWord 25704 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3214 : image.dataWord 25712 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3215 : image.dataWord 25720 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3216 : image.dataWord 25728 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3217 : image.dataWord 25736 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3218 : image.dataWord 25744 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3219 : image.dataWord 25752 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3220 : image.dataWord 25760 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3221 : image.dataWord 25768 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3222 : image.dataWord 25776 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3223 : image.dataWord 25784 = BitVec.ofNat 64 6650732390975808991 := by rw [dataWord_of_bytes 25784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3224 : image.dataWord 25792 = BitVec.ofNat 64 6687021608137074143 := by rw [dataWord_of_bytes 25792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3225 : image.dataWord 25800 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 25800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3226 : image.dataWord 25808 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 25808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3227 : image.dataWord 25816 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 25816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3228 : image.dataWord 25824 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 25824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3229 : image.dataWord 25832 = BitVec.ofNat 64 2075406513265660988 := by rw [dataWord_of_bytes 25832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3230 : image.dataWord 25840 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 25840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3231 : image.dataWord 25848 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 25848 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_100 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3200 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3200 + r) 0) := by
  match r with
  | 0 => exact dataWord_3200
  | 1 => exact dataWord_3201
  | 2 => exact dataWord_3202
  | 3 => exact dataWord_3203
  | 4 => exact dataWord_3204
  | 5 => exact dataWord_3205
  | 6 => exact dataWord_3206
  | 7 => exact dataWord_3207
  | 8 => exact dataWord_3208
  | 9 => exact dataWord_3209
  | 10 => exact dataWord_3210
  | 11 => exact dataWord_3211
  | 12 => exact dataWord_3212
  | 13 => exact dataWord_3213
  | 14 => exact dataWord_3214
  | 15 => exact dataWord_3215
  | 16 => exact dataWord_3216
  | 17 => exact dataWord_3217
  | 18 => exact dataWord_3218
  | 19 => exact dataWord_3219
  | 20 => exact dataWord_3220
  | 21 => exact dataWord_3221
  | 22 => exact dataWord_3222
  | 23 => exact dataWord_3223
  | 24 => exact dataWord_3224
  | 25 => exact dataWord_3225
  | 26 => exact dataWord_3226
  | 27 => exact dataWord_3227
  | 28 => exact dataWord_3228
  | 29 => exact dataWord_3229
  | 30 => exact dataWord_3230
  | 31 => exact dataWord_3231
  | _ + 32 => omega

private theorem dataWord_3232 : image.dataWord 25856 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 25856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3233 : image.dataWord 25864 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 25864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3234 : image.dataWord 25872 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 25872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3235 : image.dataWord 25880 = BitVec.ofNat 64 2075346117418636090 := by rw [dataWord_of_bytes 25880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3236 : image.dataWord 25888 = BitVec.ofNat 64 2075346117418636090 := by rw [dataWord_of_bytes 25888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3237 : image.dataWord 25896 = BitVec.ofNat 64 2075346117418636090 := by rw [dataWord_of_bytes 25896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3238 : image.dataWord 25904 = BitVec.ofNat 64 2075346117418636090 := by rw [dataWord_of_bytes 25904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3239 : image.dataWord 25912 = BitVec.ofNat 64 1349141231564362425 := by rw [dataWord_of_bytes 25912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3240 : image.dataWord 25920 = BitVec.ofNat 64 2039106768217920314 := by rw [dataWord_of_bytes 25920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3241 : image.dataWord 25928 = BitVec.ofNat 64 5960887090688892109 := by rw [dataWord_of_bytes 25928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3242 : image.dataWord 25936 = BitVec.ofNat 64 1349141230642814157 := by rw [dataWord_of_bytes 25936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3243 : image.dataWord 25944 = BitVec.ofNat 64 2039106768217920314 := by rw [dataWord_of_bytes 25944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3244 : image.dataWord 25952 = BitVec.ofNat 64 5960887090688892109 := by rw [dataWord_of_bytes 25952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3245 : image.dataWord 25960 = BitVec.ofNat 64 1349141230642814157 := by rw [dataWord_of_bytes 25960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3246 : image.dataWord 25968 = BitVec.ofNat 64 2039106768217920314 := by rw [dataWord_of_bytes 25968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3247 : image.dataWord 25976 = BitVec.ofNat 64 5960826696101614265 := by rw [dataWord_of_bytes 25976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3248 : image.dataWord 25984 = BitVec.ofNat 64 2111375467575270605 := by rw [dataWord_of_bytes 25984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3249 : image.dataWord 25992 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 25992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3250 : image.dataWord 26000 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 26000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3251 : image.dataWord 26008 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 26008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3252 : image.dataWord 26016 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 26016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3253 : image.dataWord 26024 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 26024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3254 : image.dataWord 26032 = BitVec.ofNat 64 5198359744626444711 := by rw [dataWord_of_bytes 26032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3255 : image.dataWord 26040 = BitVec.ofNat 64 5053116440406804387 := by rw [dataWord_of_bytes 26040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3256 : image.dataWord 26048 = BitVec.ofNat 64 4907873136187164063 := by rw [dataWord_of_bytes 26048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3257 : image.dataWord 26056 = BitVec.ofNat 64 4762629831967523739 := by rw [dataWord_of_bytes 26056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3258 : image.dataWord 26064 = BitVec.ofNat 64 4617386527747883415 := by rw [dataWord_of_bytes 26064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3259 : image.dataWord 26072 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 26072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3260 : image.dataWord 26080 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 26080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3261 : image.dataWord 26088 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 26088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3262 : image.dataWord 26096 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 26096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3263 : image.dataWord 26104 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 26104 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_101 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3232 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3232 + r) 0) := by
  match r with
  | 0 => exact dataWord_3232
  | 1 => exact dataWord_3233
  | 2 => exact dataWord_3234
  | 3 => exact dataWord_3235
  | 4 => exact dataWord_3236
  | 5 => exact dataWord_3237
  | 6 => exact dataWord_3238
  | 7 => exact dataWord_3239
  | 8 => exact dataWord_3240
  | 9 => exact dataWord_3241
  | 10 => exact dataWord_3242
  | 11 => exact dataWord_3243
  | 12 => exact dataWord_3244
  | 13 => exact dataWord_3245
  | 14 => exact dataWord_3246
  | 15 => exact dataWord_3247
  | 16 => exact dataWord_3248
  | 17 => exact dataWord_3249
  | 18 => exact dataWord_3250
  | 19 => exact dataWord_3251
  | 20 => exact dataWord_3252
  | 21 => exact dataWord_3253
  | 22 => exact dataWord_3254
  | 23 => exact dataWord_3255
  | 24 => exact dataWord_3256
  | 25 => exact dataWord_3257
  | 26 => exact dataWord_3258
  | 27 => exact dataWord_3259
  | 28 => exact dataWord_3260
  | 29 => exact dataWord_3261
  | 30 => exact dataWord_3262
  | 31 => exact dataWord_3263
  | _ + 32 => omega

private theorem dataWord_3264 : image.dataWord 26112 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 26112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3265 : image.dataWord 26120 = BitVec.ofNat 64 5343542652077478585 := by rw [dataWord_of_bytes 26120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3266 : image.dataWord 26128 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3267 : image.dataWord 26136 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3268 : image.dataWord 26144 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3269 : image.dataWord 26152 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3270 : image.dataWord 26160 = BitVec.ofNat 64 41939858673374139 := by rw [dataWord_of_bytes 26160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3271 : image.dataWord 26168 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 26168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3272 : image.dataWord 26176 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 26176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3273 : image.dataWord 26184 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 26184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3274 : image.dataWord 26192 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 26192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3275 : image.dataWord 26200 = BitVec.ofNat 64 695595122257496358 := by rw [dataWord_of_bytes 26200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3276 : image.dataWord 26208 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3277 : image.dataWord 26216 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3278 : image.dataWord 26224 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3279 : image.dataWord 26232 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3280 : image.dataWord 26240 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3281 : image.dataWord 26248 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3282 : image.dataWord 26256 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 26256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3283 : image.dataWord 26264 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 26264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3284 : image.dataWord 26272 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 26272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3285 : image.dataWord 26280 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 26280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3286 : image.dataWord 26288 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 26288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3287 : image.dataWord 26296 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 26296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3288 : image.dataWord 26304 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3289 : image.dataWord 26312 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3290 : image.dataWord 26320 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3291 : image.dataWord 26328 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3292 : image.dataWord 26336 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3293 : image.dataWord 26344 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3294 : image.dataWord 26352 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3295 : image.dataWord 26360 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26360 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_102 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3264 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3264 + r) 0) := by
  match r with
  | 0 => exact dataWord_3264
  | 1 => exact dataWord_3265
  | 2 => exact dataWord_3266
  | 3 => exact dataWord_3267
  | 4 => exact dataWord_3268
  | 5 => exact dataWord_3269
  | 6 => exact dataWord_3270
  | 7 => exact dataWord_3271
  | 8 => exact dataWord_3272
  | 9 => exact dataWord_3273
  | 10 => exact dataWord_3274
  | 11 => exact dataWord_3275
  | 12 => exact dataWord_3276
  | 13 => exact dataWord_3277
  | 14 => exact dataWord_3278
  | 15 => exact dataWord_3279
  | 16 => exact dataWord_3280
  | 17 => exact dataWord_3281
  | 18 => exact dataWord_3282
  | 19 => exact dataWord_3283
  | 20 => exact dataWord_3284
  | 21 => exact dataWord_3285
  | 22 => exact dataWord_3286
  | 23 => exact dataWord_3287
  | 24 => exact dataWord_3288
  | 25 => exact dataWord_3289
  | 26 => exact dataWord_3290
  | 27 => exact dataWord_3291
  | 28 => exact dataWord_3292
  | 29 => exact dataWord_3293
  | 30 => exact dataWord_3294
  | 31 => exact dataWord_3295
  | _ + 32 => omega

private theorem dataWord_3296 : image.dataWord 26368 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3297 : image.dataWord 26376 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3298 : image.dataWord 26384 = BitVec.ofNat 64 5307292221539881915 := by rw [dataWord_of_bytes 26384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3299 : image.dataWord 26392 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 26392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3300 : image.dataWord 26400 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 26400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3301 : image.dataWord 26408 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 26408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3302 : image.dataWord 26416 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 26416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3303 : image.dataWord 26424 = BitVec.ofNat 64 4653636957955768598 := by rw [dataWord_of_bytes 26424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3304 : image.dataWord 26432 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 26432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3305 : image.dataWord 26440 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 26440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3306 : image.dataWord 26448 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 26448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3307 : image.dataWord 26456 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 26456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3308 : image.dataWord 26464 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 26464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3309 : image.dataWord 26472 = BitVec.ofNat 64 4653636957034201108 := by rw [dataWord_of_bytes 26472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3310 : image.dataWord 26480 = BitVec.ofNat 64 4653636957034201108 := by rw [dataWord_of_bytes 26480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3311 : image.dataWord 26488 = BitVec.ofNat 64 4653636957034201108 := by rw [dataWord_of_bytes 26488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3312 : image.dataWord 26496 = BitVec.ofNat 64 5640666611138580 := by rw [dataWord_of_bytes 26496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3313 : image.dataWord 26504 = BitVec.ofNat 64 4653625876027031701 := by rw [dataWord_of_bytes 26504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3314 : image.dataWord 26512 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 26512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3315 : image.dataWord 26520 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 26520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3316 : image.dataWord 26528 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 26528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3317 : image.dataWord 26536 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 26536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3318 : image.dataWord 26544 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 26544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3319 : image.dataWord 26552 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 26552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3320 : image.dataWord 26560 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 26560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3321 : image.dataWord 26568 = BitVec.ofNat 64 695595123179061268 := by rw [dataWord_of_bytes 26568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3322 : image.dataWord 26576 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 26576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3323 : image.dataWord 26584 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 26584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3324 : image.dataWord 26592 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 26592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3325 : image.dataWord 26600 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 26600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3326 : image.dataWord 26608 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 26608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3327 : image.dataWord 26616 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26616 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_103 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3296 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3296 + r) 0) := by
  match r with
  | 0 => exact dataWord_3296
  | 1 => exact dataWord_3297
  | 2 => exact dataWord_3298
  | 3 => exact dataWord_3299
  | 4 => exact dataWord_3300
  | 5 => exact dataWord_3301
  | 6 => exact dataWord_3302
  | 7 => exact dataWord_3303
  | 8 => exact dataWord_3304
  | 9 => exact dataWord_3305
  | 10 => exact dataWord_3306
  | 11 => exact dataWord_3307
  | 12 => exact dataWord_3308
  | 13 => exact dataWord_3309
  | 14 => exact dataWord_3310
  | 15 => exact dataWord_3311
  | 16 => exact dataWord_3312
  | 17 => exact dataWord_3313
  | 18 => exact dataWord_3314
  | 19 => exact dataWord_3315
  | 20 => exact dataWord_3316
  | 21 => exact dataWord_3317
  | 22 => exact dataWord_3318
  | 23 => exact dataWord_3319
  | 24 => exact dataWord_3320
  | 25 => exact dataWord_3321
  | 26 => exact dataWord_3322
  | 27 => exact dataWord_3323
  | 28 => exact dataWord_3324
  | 29 => exact dataWord_3325
  | 30 => exact dataWord_3326
  | 31 => exact dataWord_3327
  | _ + 32 => omega

private theorem dataWord_3328 : image.dataWord 26624 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3329 : image.dataWord 26632 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3330 : image.dataWord 26640 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3331 : image.dataWord 26648 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 26648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3332 : image.dataWord 26656 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 26656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3333 : image.dataWord 26664 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 26664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3334 : image.dataWord 26672 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 26672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3335 : image.dataWord 26680 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 26680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3336 : image.dataWord 26688 = BitVec.ofNat 64 1421811643186615227 := by rw [dataWord_of_bytes 26688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3337 : image.dataWord 26696 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 26696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3338 : image.dataWord 26704 = BitVec.ofNat 64 5343531571070309178 := by rw [dataWord_of_bytes 26704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3339 : image.dataWord 26712 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 26712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3340 : image.dataWord 26720 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 26720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3341 : image.dataWord 26728 = BitVec.ofNat 64 5343531571070309178 := by rw [dataWord_of_bytes 26728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3342 : image.dataWord 26736 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 26736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3343 : image.dataWord 26744 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 26744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3344 : image.dataWord 26752 = BitVec.ofNat 64 1385511899229524794 := by rw [dataWord_of_bytes 26752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3345 : image.dataWord 26760 = BitVec.ofNat 64 1385511898316425639 := by rw [dataWord_of_bytes 26760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3346 : image.dataWord 26768 = BitVec.ofNat 64 1385511898316425639 := by rw [dataWord_of_bytes 26768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3347 : image.dataWord 26776 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 26776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3348 : image.dataWord 26784 = BitVec.ofNat 64 78250683477019176 := by rw [dataWord_of_bytes 26784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3349 : image.dataWord 26792 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 26792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3350 : image.dataWord 26800 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 26800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3351 : image.dataWord 26808 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 26808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3352 : image.dataWord 26816 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 26816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3353 : image.dataWord 26824 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 26824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3354 : image.dataWord 26832 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 26832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3355 : image.dataWord 26840 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 26840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3356 : image.dataWord 26848 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 26848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3357 : image.dataWord 26856 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 26856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3358 : image.dataWord 26864 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 26864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3359 : image.dataWord 26872 = BitVec.ofNat 64 731845553386963093 := by rw [dataWord_of_bytes 26872 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_104 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3328 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3328 + r) 0) := by
  match r with
  | 0 => exact dataWord_3328
  | 1 => exact dataWord_3329
  | 2 => exact dataWord_3330
  | 3 => exact dataWord_3331
  | 4 => exact dataWord_3332
  | 5 => exact dataWord_3333
  | 6 => exact dataWord_3334
  | 7 => exact dataWord_3335
  | 8 => exact dataWord_3336
  | 9 => exact dataWord_3337
  | 10 => exact dataWord_3338
  | 11 => exact dataWord_3339
  | 12 => exact dataWord_3340
  | 13 => exact dataWord_3341
  | 14 => exact dataWord_3342
  | 15 => exact dataWord_3343
  | 16 => exact dataWord_3344
  | 17 => exact dataWord_3345
  | 18 => exact dataWord_3346
  | 19 => exact dataWord_3347
  | 20 => exact dataWord_3348
  | 21 => exact dataWord_3349
  | 22 => exact dataWord_3350
  | 23 => exact dataWord_3351
  | 24 => exact dataWord_3352
  | 25 => exact dataWord_3353
  | 26 => exact dataWord_3354
  | 27 => exact dataWord_3355
  | 28 => exact dataWord_3356
  | 29 => exact dataWord_3357
  | 30 => exact dataWord_3358
  | 31 => exact dataWord_3359
  | _ + 32 => omega

private theorem dataWord_3360 : image.dataWord 26880 = BitVec.ofNat 64 731845553386963093 := by rw [dataWord_of_bytes 26880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3361 : image.dataWord 26888 = BitVec.ofNat 64 731845553386963093 := by rw [dataWord_of_bytes 26888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3362 : image.dataWord 26896 = BitVec.ofNat 64 695606204186247317 := by rw [dataWord_of_bytes 26896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3363 : image.dataWord 26904 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 26904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3364 : image.dataWord 26912 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 26912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3365 : image.dataWord 26920 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 26920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3366 : image.dataWord 26928 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 26928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3367 : image.dataWord 26936 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 26936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3368 : image.dataWord 26944 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 26944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3369 : image.dataWord 26952 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 26952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3370 : image.dataWord 26960 = BitVec.ofNat 64 5640667532689428 := by rw [dataWord_of_bytes 26960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3371 : image.dataWord 26968 = BitVec.ofNat 64 5700508398928021 := by rw [dataWord_of_bytes 26968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3372 : image.dataWord 26976 = BitVec.ofNat 64 5700508398928021 := by rw [dataWord_of_bytes 26976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3373 : image.dataWord 26984 = BitVec.ofNat 64 4653625876027031701 := by rw [dataWord_of_bytes 26984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3374 : image.dataWord 26992 = BitVec.ofNat 64 5640113642553364 := by rw [dataWord_of_bytes 26992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3375 : image.dataWord 27000 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 27000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3376 : image.dataWord 27008 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 27008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3377 : image.dataWord 27016 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 27016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3378 : image.dataWord 27024 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 27024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3379 : image.dataWord 27032 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 27032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3380 : image.dataWord 27040 = BitVec.ofNat 64 768257221613062696 := by rw [dataWord_of_bytes 27040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3381 : image.dataWord 27048 = BitVec.ofNat 64 840876657485941546 := by rw [dataWord_of_bytes 27048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3382 : image.dataWord 27056 = BitVec.ofNat 64 913496093358820396 := by rw [dataWord_of_bytes 27056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3383 : image.dataWord 27064 = BitVec.ofNat 64 986115529231699246 := by rw [dataWord_of_bytes 27064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3384 : image.dataWord 27072 = BitVec.ofNat 64 1058734965104578096 := by rw [dataWord_of_bytes 27072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3385 : image.dataWord 27080 = BitVec.ofNat 64 1131354400977456946 := by rw [dataWord_of_bytes 27080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3386 : image.dataWord 27088 = BitVec.ofNat 64 1203973836850335796 := by rw [dataWord_of_bytes 27088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3387 : image.dataWord 27096 = BitVec.ofNat 64 1276593272723214646 := by rw [dataWord_of_bytes 27096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3388 : image.dataWord 27104 = BitVec.ofNat 64 1349212708596093496 := by rw [dataWord_of_bytes 27104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3389 : image.dataWord 27112 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 27112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3390 : image.dataWord 27120 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 27120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3391 : image.dataWord 27128 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 27128 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_105 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3360 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3360 + r) 0) := by
  match r with
  | 0 => exact dataWord_3360
  | 1 => exact dataWord_3361
  | 2 => exact dataWord_3362
  | 3 => exact dataWord_3363
  | 4 => exact dataWord_3364
  | 5 => exact dataWord_3365
  | 6 => exact dataWord_3366
  | 7 => exact dataWord_3367
  | 8 => exact dataWord_3368
  | 9 => exact dataWord_3369
  | 10 => exact dataWord_3370
  | 11 => exact dataWord_3371
  | 12 => exact dataWord_3372
  | 13 => exact dataWord_3373
  | 14 => exact dataWord_3374
  | 15 => exact dataWord_3375
  | 16 => exact dataWord_3376
  | 17 => exact dataWord_3377
  | 18 => exact dataWord_3378
  | 19 => exact dataWord_3379
  | 20 => exact dataWord_3380
  | 21 => exact dataWord_3381
  | 22 => exact dataWord_3382
  | 23 => exact dataWord_3383
  | 24 => exact dataWord_3384
  | 25 => exact dataWord_3385
  | 26 => exact dataWord_3386
  | 27 => exact dataWord_3387
  | 28 => exact dataWord_3388
  | 29 => exact dataWord_3389
  | 30 => exact dataWord_3390
  | 31 => exact dataWord_3391
  | _ + 32 => omega

private theorem dataWord_3392 : image.dataWord 27136 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 27136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3393 : image.dataWord 27144 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 27144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3394 : image.dataWord 27152 = BitVec.ofNat 64 6033448348042337614 := by rw [dataWord_of_bytes 27152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3395 : image.dataWord 27160 = BitVec.ofNat 64 41939858834005326 := by rw [dataWord_of_bytes 27160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3396 : image.dataWord 27168 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 27168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3397 : image.dataWord 27176 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 27176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3398 : image.dataWord 27184 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 27184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3399 : image.dataWord 27192 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 27192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3400 : image.dataWord 27200 = BitVec.ofNat 64 768156378520291622 := by rw [dataWord_of_bytes 27200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3401 : image.dataWord 27208 = BitVec.ofNat 64 4726319004991032106 := by rw [dataWord_of_bytes 27208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3402 : image.dataWord 27216 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 27216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3403 : image.dataWord 27224 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 27224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3404 : image.dataWord 27232 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 27232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3405 : image.dataWord 27240 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 27240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3406 : image.dataWord 27248 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 27248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3407 : image.dataWord 27256 = BitVec.ofNat 64 5307231826022568504 := by rw [dataWord_of_bytes 27256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3408 : image.dataWord 27264 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 27264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3409 : image.dataWord 27272 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 27272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3410 : image.dataWord 27280 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 27280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3411 : image.dataWord 27288 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 27288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3412 : image.dataWord 27296 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 27296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3413 : image.dataWord 27304 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 27304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3414 : image.dataWord 27312 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 27312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3415 : image.dataWord 27320 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 27320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3416 : image.dataWord 27328 = BitVec.ofNat 64 2147967768606888762 := by rw [dataWord_of_bytes 27328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3417 : image.dataWord 27336 = BitVec.ofNat 64 2293211072826515024 := by rw [dataWord_of_bytes 27336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3418 : image.dataWord 27344 = BitVec.ofNat 64 2438454377046155348 := by rw [dataWord_of_bytes 27344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3419 : image.dataWord 27352 = BitVec.ofNat 64 2583697681265795672 := by rw [dataWord_of_bytes 27352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3420 : image.dataWord 27360 = BitVec.ofNat 64 2728940985485435996 := by rw [dataWord_of_bytes 27360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3421 : image.dataWord 27368 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3422 : image.dataWord 27376 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3423 : image.dataWord 27384 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27384 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_106 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3392 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3392 + r) 0) := by
  match r with
  | 0 => exact dataWord_3392
  | 1 => exact dataWord_3393
  | 2 => exact dataWord_3394
  | 3 => exact dataWord_3395
  | 4 => exact dataWord_3396
  | 5 => exact dataWord_3397
  | 6 => exact dataWord_3398
  | 7 => exact dataWord_3399
  | 8 => exact dataWord_3400
  | 9 => exact dataWord_3401
  | 10 => exact dataWord_3402
  | 11 => exact dataWord_3403
  | 12 => exact dataWord_3404
  | 13 => exact dataWord_3405
  | 14 => exact dataWord_3406
  | 15 => exact dataWord_3407
  | 16 => exact dataWord_3408
  | 17 => exact dataWord_3409
  | 18 => exact dataWord_3410
  | 19 => exact dataWord_3411
  | 20 => exact dataWord_3412
  | 21 => exact dataWord_3413
  | 22 => exact dataWord_3414
  | 23 => exact dataWord_3415
  | 24 => exact dataWord_3416
  | 25 => exact dataWord_3417
  | 26 => exact dataWord_3418
  | 27 => exact dataWord_3419
  | 28 => exact dataWord_3420
  | 29 => exact dataWord_3421
  | 30 => exact dataWord_3422
  | 31 => exact dataWord_3423
  | _ + 32 => omega

private theorem dataWord_3424 : image.dataWord 27392 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 27392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3425 : image.dataWord 27400 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 27400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3426 : image.dataWord 27408 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 27408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3427 : image.dataWord 27416 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 27416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3428 : image.dataWord 27424 = BitVec.ofNat 64 2075406513265660988 := by rw [dataWord_of_bytes 27424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3429 : image.dataWord 27432 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3430 : image.dataWord 27440 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3431 : image.dataWord 27448 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3432 : image.dataWord 27456 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3433 : image.dataWord 27464 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3434 : image.dataWord 27472 = BitVec.ofNat 64 78250683477007693 := by rw [dataWord_of_bytes 27472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3435 : image.dataWord 27480 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 27480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3436 : image.dataWord 27488 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 27488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3437 : image.dataWord 27496 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 27496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3438 : image.dataWord 27504 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 27504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3439 : image.dataWord 27512 = BitVec.ofNat 64 5960887091779537319 := by rw [dataWord_of_bytes 27512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3440 : image.dataWord 27520 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 27520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3441 : image.dataWord 27528 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 27528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3442 : image.dataWord 27536 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 27536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3443 : image.dataWord 27544 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 27544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3444 : image.dataWord 27552 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 27552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3445 : image.dataWord 27560 = BitVec.ofNat 64 5711035524401704 := by rw [dataWord_of_bytes 27560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3446 : image.dataWord 27568 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 27568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3447 : image.dataWord 27576 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 27576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3448 : image.dataWord 27584 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 27584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3449 : image.dataWord 27592 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 27592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3450 : image.dataWord 27600 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 27600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3451 : image.dataWord 27608 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 27608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3452 : image.dataWord 27616 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 27616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3453 : image.dataWord 27624 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 27624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3454 : image.dataWord 27632 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 27632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3455 : image.dataWord 27640 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 27640 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_107 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3424 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3424 + r) 0) := by
  match r with
  | 0 => exact dataWord_3424
  | 1 => exact dataWord_3425
  | 2 => exact dataWord_3426
  | 3 => exact dataWord_3427
  | 4 => exact dataWord_3428
  | 5 => exact dataWord_3429
  | 6 => exact dataWord_3430
  | 7 => exact dataWord_3431
  | 8 => exact dataWord_3432
  | 9 => exact dataWord_3433
  | 10 => exact dataWord_3434
  | 11 => exact dataWord_3435
  | 12 => exact dataWord_3436
  | 13 => exact dataWord_3437
  | 14 => exact dataWord_3438
  | 15 => exact dataWord_3439
  | 16 => exact dataWord_3440
  | 17 => exact dataWord_3441
  | 18 => exact dataWord_3442
  | 19 => exact dataWord_3443
  | 20 => exact dataWord_3444
  | 21 => exact dataWord_3445
  | 22 => exact dataWord_3446
  | 23 => exact dataWord_3447
  | 24 => exact dataWord_3448
  | 25 => exact dataWord_3449
  | 26 => exact dataWord_3450
  | 27 => exact dataWord_3451
  | 28 => exact dataWord_3452
  | 29 => exact dataWord_3453
  | 30 => exact dataWord_3454
  | 31 => exact dataWord_3455
  | _ + 32 => omega

private theorem dataWord_3456 : image.dataWord 27648 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 27648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3457 : image.dataWord 27656 = BitVec.ofNat 64 1094953813014482351 := by rw [dataWord_of_bytes 27656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3458 : image.dataWord 27664 = BitVec.ofNat 64 1240197117234122675 := by rw [dataWord_of_bytes 27664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3459 : image.dataWord 27672 = BitVec.ofNat 64 1385440421453762999 := by rw [dataWord_of_bytes 27672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3460 : image.dataWord 27680 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3461 : image.dataWord 27688 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3462 : image.dataWord 27696 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3463 : image.dataWord 27704 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3464 : image.dataWord 27712 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3465 : image.dataWord 27720 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3466 : image.dataWord 27728 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 27728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3467 : image.dataWord 27736 = BitVec.ofNat 64 7304387655811222055 := by rw [dataWord_of_bytes 27736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3468 : image.dataWord 27744 = BitVec.ofNat 64 7159144351591589085 := by rw [dataWord_of_bytes 27744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3469 : image.dataWord 27752 = BitVec.ofNat 64 7013901047371948761 := by rw [dataWord_of_bytes 27752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3470 : image.dataWord 27760 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 27760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3471 : image.dataWord 27768 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 27768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3472 : image.dataWord 27776 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 27776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3473 : image.dataWord 27784 = BitVec.ofNat 64 2765251811540346077 := by rw [dataWord_of_bytes 27784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3474 : image.dataWord 27792 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 27792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3475 : image.dataWord 27800 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 27800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3476 : image.dataWord 27808 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 27808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3477 : image.dataWord 27816 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 27816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3478 : image.dataWord 27824 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 27824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3479 : image.dataWord 27832 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3480 : image.dataWord 27840 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3481 : image.dataWord 27848 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3482 : image.dataWord 27856 = BitVec.ofNat 64 2147967768606888762 := by rw [dataWord_of_bytes 27856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3483 : image.dataWord 27864 = BitVec.ofNat 64 2293211072826515024 := by rw [dataWord_of_bytes 27864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3484 : image.dataWord 27872 = BitVec.ofNat 64 2438454377046155348 := by rw [dataWord_of_bytes 27872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3485 : image.dataWord 27880 = BitVec.ofNat 64 2583697681265795672 := by rw [dataWord_of_bytes 27880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3486 : image.dataWord 27888 = BitVec.ofNat 64 2728940985485435996 := by rw [dataWord_of_bytes 27888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3487 : image.dataWord 27896 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27896 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_108 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3456 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3456 + r) 0) := by
  match r with
  | 0 => exact dataWord_3456
  | 1 => exact dataWord_3457
  | 2 => exact dataWord_3458
  | 3 => exact dataWord_3459
  | 4 => exact dataWord_3460
  | 5 => exact dataWord_3461
  | 6 => exact dataWord_3462
  | 7 => exact dataWord_3463
  | 8 => exact dataWord_3464
  | 9 => exact dataWord_3465
  | 10 => exact dataWord_3466
  | 11 => exact dataWord_3467
  | 12 => exact dataWord_3468
  | 13 => exact dataWord_3469
  | 14 => exact dataWord_3470
  | 15 => exact dataWord_3471
  | 16 => exact dataWord_3472
  | 17 => exact dataWord_3473
  | 18 => exact dataWord_3474
  | 19 => exact dataWord_3475
  | 20 => exact dataWord_3476
  | 21 => exact dataWord_3477
  | 22 => exact dataWord_3478
  | 23 => exact dataWord_3479
  | 24 => exact dataWord_3480
  | 25 => exact dataWord_3481
  | 26 => exact dataWord_3482
  | 27 => exact dataWord_3483
  | 28 => exact dataWord_3484
  | 29 => exact dataWord_3485
  | 30 => exact dataWord_3486
  | 31 => exact dataWord_3487
  | _ + 32 => omega

private theorem dataWord_3488 : image.dataWord 27904 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3489 : image.dataWord 27912 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3490 : image.dataWord 27920 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3491 : image.dataWord 27928 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3492 : image.dataWord 27936 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3493 : image.dataWord 27944 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 27944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3494 : image.dataWord 27952 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 27952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3495 : image.dataWord 27960 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 27960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3496 : image.dataWord 27968 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 27968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3497 : image.dataWord 27976 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 27976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3498 : image.dataWord 27984 = BitVec.ofNat 64 2075406513265660988 := by rw [dataWord_of_bytes 27984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3499 : image.dataWord 27992 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 27992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3500 : image.dataWord 28000 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3501 : image.dataWord 28008 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3502 : image.dataWord 28016 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3503 : image.dataWord 28024 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3504 : image.dataWord 28032 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3505 : image.dataWord 28040 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3506 : image.dataWord 28048 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 28048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3507 : image.dataWord 28056 = BitVec.ofNat 64 6033448342825816890 := by rw [dataWord_of_bytes 28056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3508 : image.dataWord 28064 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 28064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3509 : image.dataWord 28072 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 28072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3510 : image.dataWord 28080 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 28080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3511 : image.dataWord 28088 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 28088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3512 : image.dataWord 28096 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 28096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3513 : image.dataWord 28104 = BitVec.ofNat 64 5650639677376806 := by rw [dataWord_of_bytes 28104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3514 : image.dataWord 28112 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 28112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3515 : image.dataWord 28120 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 28120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3516 : image.dataWord 28128 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 28128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3517 : image.dataWord 28136 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 28136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3518 : image.dataWord 28144 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 28144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3519 : image.dataWord 28152 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 28152 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_109 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3488 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3488 + r) 0) := by
  match r with
  | 0 => exact dataWord_3488
  | 1 => exact dataWord_3489
  | 2 => exact dataWord_3490
  | 3 => exact dataWord_3491
  | 4 => exact dataWord_3492
  | 5 => exact dataWord_3493
  | 6 => exact dataWord_3494
  | 7 => exact dataWord_3495
  | 8 => exact dataWord_3496
  | 9 => exact dataWord_3497
  | 10 => exact dataWord_3498
  | 11 => exact dataWord_3499
  | 12 => exact dataWord_3500
  | 13 => exact dataWord_3501
  | 14 => exact dataWord_3502
  | 15 => exact dataWord_3503
  | 16 => exact dataWord_3504
  | 17 => exact dataWord_3505
  | 18 => exact dataWord_3506
  | 19 => exact dataWord_3507
  | 20 => exact dataWord_3508
  | 21 => exact dataWord_3509
  | 22 => exact dataWord_3510
  | 23 => exact dataWord_3511
  | 24 => exact dataWord_3512
  | 25 => exact dataWord_3513
  | 26 => exact dataWord_3514
  | 27 => exact dataWord_3515
  | 28 => exact dataWord_3516
  | 29 => exact dataWord_3517
  | 30 => exact dataWord_3518
  | 31 => exact dataWord_3519
  | _ + 32 => omega

private theorem dataWord_3520 : image.dataWord 28160 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 28160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3521 : image.dataWord 28168 = BitVec.ofNat 64 5960887091779537319 := by rw [dataWord_of_bytes 28168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3522 : image.dataWord 28176 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 28176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3523 : image.dataWord 28184 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 28184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3524 : image.dataWord 28192 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 28192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3525 : image.dataWord 28200 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 28200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3526 : image.dataWord 28208 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3527 : image.dataWord 28216 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3528 : image.dataWord 28224 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3529 : image.dataWord 28232 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3530 : image.dataWord 28240 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3531 : image.dataWord 28248 = BitVec.ofNat 64 5307292221869607464 := by rw [dataWord_of_bytes 28248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3532 : image.dataWord 28256 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 28256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3533 : image.dataWord 28264 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 28264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3534 : image.dataWord 28272 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 28272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3535 : image.dataWord 28280 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 28280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3536 : image.dataWord 28288 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 28288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3537 : image.dataWord 28296 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3538 : image.dataWord 28304 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3539 : image.dataWord 28312 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3540 : image.dataWord 28320 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3541 : image.dataWord 28328 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3542 : image.dataWord 28336 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3543 : image.dataWord 28344 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3544 : image.dataWord 28352 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 28352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3545 : image.dataWord 28360 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 28360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3546 : image.dataWord 28368 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 28368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3547 : image.dataWord 28376 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 28376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3548 : image.dataWord 28384 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 28384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3549 : image.dataWord 28392 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 28392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3550 : image.dataWord 28400 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3551 : image.dataWord 28408 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28408 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_110 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3520 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3520 + r) 0) := by
  match r with
  | 0 => exact dataWord_3520
  | 1 => exact dataWord_3521
  | 2 => exact dataWord_3522
  | 3 => exact dataWord_3523
  | 4 => exact dataWord_3524
  | 5 => exact dataWord_3525
  | 6 => exact dataWord_3526
  | 7 => exact dataWord_3527
  | 8 => exact dataWord_3528
  | 9 => exact dataWord_3529
  | 10 => exact dataWord_3530
  | 11 => exact dataWord_3531
  | 12 => exact dataWord_3532
  | 13 => exact dataWord_3533
  | 14 => exact dataWord_3534
  | 15 => exact dataWord_3535
  | 16 => exact dataWord_3536
  | 17 => exact dataWord_3537
  | 18 => exact dataWord_3538
  | 19 => exact dataWord_3539
  | 20 => exact dataWord_3540
  | 21 => exact dataWord_3541
  | 22 => exact dataWord_3542
  | 23 => exact dataWord_3543
  | 24 => exact dataWord_3544
  | 25 => exact dataWord_3545
  | 26 => exact dataWord_3546
  | 27 => exact dataWord_3547
  | 28 => exact dataWord_3548
  | 29 => exact dataWord_3549
  | 30 => exact dataWord_3550
  | 31 => exact dataWord_3551
  | _ + 32 => omega

private theorem dataWord_3552 : image.dataWord 28416 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3553 : image.dataWord 28424 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3554 : image.dataWord 28432 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3555 : image.dataWord 28440 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3556 : image.dataWord 28448 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3557 : image.dataWord 28456 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3558 : image.dataWord 28464 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3559 : image.dataWord 28472 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 28472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3560 : image.dataWord 28480 = BitVec.ofNat 64 5343321018888571432 := by rw [dataWord_of_bytes 28480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3561 : image.dataWord 28488 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 28488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3562 : image.dataWord 28496 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 28496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3563 : image.dataWord 28504 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 28504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3564 : image.dataWord 28512 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 28512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3565 : image.dataWord 28520 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 28520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3566 : image.dataWord 28528 = BitVec.ofNat 64 2220589420716694862 := by rw [dataWord_of_bytes 28528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3567 : image.dataWord 28536 = BitVec.ofNat 64 6178752047187435346 := by rw [dataWord_of_bytes 28536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3568 : image.dataWord 28544 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 28544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3569 : image.dataWord 28552 = BitVec.ofNat 64 2147967768606888762 := by rw [dataWord_of_bytes 28552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3570 : image.dataWord 28560 = BitVec.ofNat 64 2293211072826515024 := by rw [dataWord_of_bytes 28560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3571 : image.dataWord 28568 = BitVec.ofNat 64 2438454377046155348 := by rw [dataWord_of_bytes 28568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3572 : image.dataWord 28576 = BitVec.ofNat 64 2583697681265795672 := by rw [dataWord_of_bytes 28576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3573 : image.dataWord 28584 = BitVec.ofNat 64 2728940985485435996 := by rw [dataWord_of_bytes 28584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3574 : image.dataWord 28592 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 28592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3575 : image.dataWord 28600 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 28600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3576 : image.dataWord 28608 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 28608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3577 : image.dataWord 28616 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 28616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3578 : image.dataWord 28624 = BitVec.ofNat 64 1458062073563588192 := by rw [dataWord_of_bytes 28624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3579 : image.dataWord 28632 = BitVec.ofNat 64 1603305377783223485 := by rw [dataWord_of_bytes 28632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3580 : image.dataWord 28640 = BitVec.ofNat 64 1748548682002863809 := by rw [dataWord_of_bytes 28640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3581 : image.dataWord 28648 = BitVec.ofNat 64 1893791986222504133 := by rw [dataWord_of_bytes 28648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3582 : image.dataWord 28656 = BitVec.ofNat 64 2039035290442144457 := by rw [dataWord_of_bytes 28656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3583 : image.dataWord 28664 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28664 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_111 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3552 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3552 + r) 0) := by
  match r with
  | 0 => exact dataWord_3552
  | 1 => exact dataWord_3553
  | 2 => exact dataWord_3554
  | 3 => exact dataWord_3555
  | 4 => exact dataWord_3556
  | 5 => exact dataWord_3557
  | 6 => exact dataWord_3558
  | 7 => exact dataWord_3559
  | 8 => exact dataWord_3560
  | 9 => exact dataWord_3561
  | 10 => exact dataWord_3562
  | 11 => exact dataWord_3563
  | 12 => exact dataWord_3564
  | 13 => exact dataWord_3565
  | 14 => exact dataWord_3566
  | 15 => exact dataWord_3567
  | 16 => exact dataWord_3568
  | 17 => exact dataWord_3569
  | 18 => exact dataWord_3570
  | 19 => exact dataWord_3571
  | 20 => exact dataWord_3572
  | 21 => exact dataWord_3573
  | 22 => exact dataWord_3574
  | 23 => exact dataWord_3575
  | 24 => exact dataWord_3576
  | 25 => exact dataWord_3577
  | 26 => exact dataWord_3578
  | 27 => exact dataWord_3579
  | 28 => exact dataWord_3580
  | 29 => exact dataWord_3581
  | 30 => exact dataWord_3582
  | 31 => exact dataWord_3583
  | _ + 32 => omega

private theorem dataWord_3584 : image.dataWord 28672 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3585 : image.dataWord 28680 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3586 : image.dataWord 28688 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3587 : image.dataWord 28696 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3588 : image.dataWord 28704 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3589 : image.dataWord 28712 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3590 : image.dataWord 28720 = BitVec.ofNat 64 2184278594661784781 := by rw [dataWord_of_bytes 28720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3591 : image.dataWord 28728 = BitVec.ofNat 64 2329521898881425105 := by rw [dataWord_of_bytes 28728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3592 : image.dataWord 28736 = BitVec.ofNat 64 2474765203101065429 := by rw [dataWord_of_bytes 28736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3593 : image.dataWord 28744 = BitVec.ofNat 64 2620008507320705753 := by rw [dataWord_of_bytes 28744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3594 : image.dataWord 28752 = BitVec.ofNat 64 2765251811540346077 := by rw [dataWord_of_bytes 28752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3595 : image.dataWord 28760 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3596 : image.dataWord 28768 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3597 : image.dataWord 28776 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3598 : image.dataWord 28784 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3599 : image.dataWord 28792 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3600 : image.dataWord 28800 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3601 : image.dataWord 28808 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3602 : image.dataWord 28816 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3603 : image.dataWord 28824 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 28824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3604 : image.dataWord 28832 = BitVec.ofNat 64 6650792785901280461 := by rw [dataWord_of_bytes 28832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3605 : image.dataWord 28840 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 28840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3606 : image.dataWord 28848 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 28848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3607 : image.dataWord 28856 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 28856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3608 : image.dataWord 28864 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 28864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3609 : image.dataWord 28872 = BitVec.ofNat 64 5997137521987441595 := by rw [dataWord_of_bytes 28872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3610 : image.dataWord 28880 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3611 : image.dataWord 28888 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3612 : image.dataWord 28896 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3613 : image.dataWord 28904 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3614 : image.dataWord 28912 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3615 : image.dataWord 28920 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28920 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_112 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3584 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3584 + r) 0) := by
  match r with
  | 0 => exact dataWord_3584
  | 1 => exact dataWord_3585
  | 2 => exact dataWord_3586
  | 3 => exact dataWord_3587
  | 4 => exact dataWord_3588
  | 5 => exact dataWord_3589
  | 6 => exact dataWord_3590
  | 7 => exact dataWord_3591
  | 8 => exact dataWord_3592
  | 9 => exact dataWord_3593
  | 10 => exact dataWord_3594
  | 11 => exact dataWord_3595
  | 12 => exact dataWord_3596
  | 13 => exact dataWord_3597
  | 14 => exact dataWord_3598
  | 15 => exact dataWord_3599
  | 16 => exact dataWord_3600
  | 17 => exact dataWord_3601
  | 18 => exact dataWord_3602
  | 19 => exact dataWord_3603
  | 20 => exact dataWord_3604
  | 21 => exact dataWord_3605
  | 22 => exact dataWord_3606
  | 23 => exact dataWord_3607
  | 24 => exact dataWord_3608
  | 25 => exact dataWord_3609
  | 26 => exact dataWord_3610
  | 27 => exact dataWord_3611
  | 28 => exact dataWord_3612
  | 29 => exact dataWord_3613
  | 30 => exact dataWord_3614
  | 31 => exact dataWord_3615
  | _ + 32 => omega

private theorem dataWord_3616 : image.dataWord 28928 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3617 : image.dataWord 28936 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3618 : image.dataWord 28944 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3619 : image.dataWord 28952 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 28952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3620 : image.dataWord 28960 = BitVec.ofNat 64 41939857920826573 := by rw [dataWord_of_bytes 28960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3621 : image.dataWord 28968 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 28968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3622 : image.dataWord 28976 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 28976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3623 : image.dataWord 28984 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 28984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3624 : image.dataWord 28992 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 28992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3625 : image.dataWord 29000 = BitVec.ofNat 64 768156378520291622 := by rw [dataWord_of_bytes 29000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3626 : image.dataWord 29008 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 29008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3627 : image.dataWord 29016 = BitVec.ofNat 64 4798940658022419758 := by rw [dataWord_of_bytes 29016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3628 : image.dataWord 29024 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 29024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3629 : image.dataWord 29032 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 29032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3630 : image.dataWord 29040 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 29040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3631 : image.dataWord 29048 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 29048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3632 : image.dataWord 29056 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 29056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3633 : image.dataWord 29064 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 29064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3634 : image.dataWord 29072 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3635 : image.dataWord 29080 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3636 : image.dataWord 29088 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3637 : image.dataWord 29096 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3638 : image.dataWord 29104 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 29104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3639 : image.dataWord 29112 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 29112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3640 : image.dataWord 29120 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 29120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3641 : image.dataWord 29128 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 29128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3642 : image.dataWord 29136 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 29136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3643 : image.dataWord 29144 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3644 : image.dataWord 29152 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3645 : image.dataWord 29160 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3646 : image.dataWord 29168 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3647 : image.dataWord 29176 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29176 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_113 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3616 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3616 + r) 0) := by
  match r with
  | 0 => exact dataWord_3616
  | 1 => exact dataWord_3617
  | 2 => exact dataWord_3618
  | 3 => exact dataWord_3619
  | 4 => exact dataWord_3620
  | 5 => exact dataWord_3621
  | 6 => exact dataWord_3622
  | 7 => exact dataWord_3623
  | 8 => exact dataWord_3624
  | 9 => exact dataWord_3625
  | 10 => exact dataWord_3626
  | 11 => exact dataWord_3627
  | 12 => exact dataWord_3628
  | 13 => exact dataWord_3629
  | 14 => exact dataWord_3630
  | 15 => exact dataWord_3631
  | 16 => exact dataWord_3632
  | 17 => exact dataWord_3633
  | 18 => exact dataWord_3634
  | 19 => exact dataWord_3635
  | 20 => exact dataWord_3636
  | 21 => exact dataWord_3637
  | 22 => exact dataWord_3638
  | 23 => exact dataWord_3639
  | 24 => exact dataWord_3640
  | 25 => exact dataWord_3641
  | 26 => exact dataWord_3642
  | 27 => exact dataWord_3643
  | 28 => exact dataWord_3644
  | 29 => exact dataWord_3645
  | 30 => exact dataWord_3646
  | 31 => exact dataWord_3647
  | _ + 32 => omega

private theorem dataWord_3648 : image.dataWord 29184 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3649 : image.dataWord 29192 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 29192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3650 : image.dataWord 29200 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 29200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3651 : image.dataWord 29208 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 29208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3652 : image.dataWord 29216 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 29216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3653 : image.dataWord 29224 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 29224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3654 : image.dataWord 29232 = BitVec.ofNat 64 1421811643355697978 := by rw [dataWord_of_bytes 29232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3655 : image.dataWord 29240 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3656 : image.dataWord 29248 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3657 : image.dataWord 29256 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3658 : image.dataWord 29264 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3659 : image.dataWord 29272 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3660 : image.dataWord 29280 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3661 : image.dataWord 29288 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3662 : image.dataWord 29296 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 29296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3663 : image.dataWord 29304 = BitVec.ofNat 64 5307292221869607464 := by rw [dataWord_of_bytes 29304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3664 : image.dataWord 29312 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 29312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3665 : image.dataWord 29320 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 29320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3666 : image.dataWord 29328 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 29328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3667 : image.dataWord 29336 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 29336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3668 : image.dataWord 29344 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 29344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3669 : image.dataWord 29352 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3670 : image.dataWord 29360 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3671 : image.dataWord 29368 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3672 : image.dataWord 29376 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3673 : image.dataWord 29384 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3674 : image.dataWord 29392 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3675 : image.dataWord 29400 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3676 : image.dataWord 29408 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3677 : image.dataWord 29416 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3678 : image.dataWord 29424 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3679 : image.dataWord 29432 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 29432 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_114 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3648 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3648 + r) 0) := by
  match r with
  | 0 => exact dataWord_3648
  | 1 => exact dataWord_3649
  | 2 => exact dataWord_3650
  | 3 => exact dataWord_3651
  | 4 => exact dataWord_3652
  | 5 => exact dataWord_3653
  | 6 => exact dataWord_3654
  | 7 => exact dataWord_3655
  | 8 => exact dataWord_3656
  | 9 => exact dataWord_3657
  | 10 => exact dataWord_3658
  | 11 => exact dataWord_3659
  | 12 => exact dataWord_3660
  | 13 => exact dataWord_3661
  | 14 => exact dataWord_3662
  | 15 => exact dataWord_3663
  | 16 => exact dataWord_3664
  | 17 => exact dataWord_3665
  | 18 => exact dataWord_3666
  | 19 => exact dataWord_3667
  | 20 => exact dataWord_3668
  | 21 => exact dataWord_3669
  | 22 => exact dataWord_3670
  | 23 => exact dataWord_3671
  | 24 => exact dataWord_3672
  | 25 => exact dataWord_3673
  | 26 => exact dataWord_3674
  | 27 => exact dataWord_3675
  | 28 => exact dataWord_3676
  | 29 => exact dataWord_3677
  | 30 => exact dataWord_3678
  | 31 => exact dataWord_3679
  | _ + 32 => omega

private theorem dataWord_3680 : image.dataWord 29440 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 29440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3681 : image.dataWord 29448 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 29448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3682 : image.dataWord 29456 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 29456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3683 : image.dataWord 29464 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 29464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3684 : image.dataWord 29472 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 29472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3685 : image.dataWord 29480 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3686 : image.dataWord 29488 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3687 : image.dataWord 29496 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3688 : image.dataWord 29504 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3689 : image.dataWord 29512 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 29512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3690 : image.dataWord 29520 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 29520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3691 : image.dataWord 29528 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 29528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3692 : image.dataWord 29536 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 29536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3693 : image.dataWord 29544 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 29544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3694 : image.dataWord 29552 = BitVec.ofNat 64 1421811643186615227 := by rw [dataWord_of_bytes 29552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3695 : image.dataWord 29560 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 29560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3696 : image.dataWord 29568 = BitVec.ofNat 64 5343531571070309178 := by rw [dataWord_of_bytes 29568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3697 : image.dataWord 29576 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 29576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3698 : image.dataWord 29584 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 29584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3699 : image.dataWord 29592 = BitVec.ofNat 64 5343531571070309178 := by rw [dataWord_of_bytes 29592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3700 : image.dataWord 29600 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 29600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3701 : image.dataWord 29608 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 29608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3702 : image.dataWord 29616 = BitVec.ofNat 64 1385511899229524794 := by rw [dataWord_of_bytes 29616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3703 : image.dataWord 29624 = BitVec.ofNat 64 1385440422383733159 := by rw [dataWord_of_bytes 29624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3704 : image.dataWord 29632 = BitVec.ofNat 64 1530683725673403323 := by rw [dataWord_of_bytes 29632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3705 : image.dataWord 29640 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 29640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3706 : image.dataWord 29648 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 29648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3707 : image.dataWord 29656 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 29656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3708 : image.dataWord 29664 = BitVec.ofNat 64 7340698480614841291 := by rw [dataWord_of_bytes 29664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3709 : image.dataWord 29672 = BitVec.ofNat 64 7195455177646499166 := by rw [dataWord_of_bytes 29672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3710 : image.dataWord 29680 = BitVec.ofNat 64 7050211873426858842 := by rw [dataWord_of_bytes 29680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3711 : image.dataWord 29688 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 29688 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_115 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3680 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3680 + r) 0) := by
  match r with
  | 0 => exact dataWord_3680
  | 1 => exact dataWord_3681
  | 2 => exact dataWord_3682
  | 3 => exact dataWord_3683
  | 4 => exact dataWord_3684
  | 5 => exact dataWord_3685
  | 6 => exact dataWord_3686
  | 7 => exact dataWord_3687
  | 8 => exact dataWord_3688
  | 9 => exact dataWord_3689
  | 10 => exact dataWord_3690
  | 11 => exact dataWord_3691
  | 12 => exact dataWord_3692
  | 13 => exact dataWord_3693
  | 14 => exact dataWord_3694
  | 15 => exact dataWord_3695
  | 16 => exact dataWord_3696
  | 17 => exact dataWord_3697
  | 18 => exact dataWord_3698
  | 19 => exact dataWord_3699
  | 20 => exact dataWord_3700
  | 21 => exact dataWord_3701
  | 22 => exact dataWord_3702
  | 23 => exact dataWord_3703
  | 24 => exact dataWord_3704
  | 25 => exact dataWord_3705
  | 26 => exact dataWord_3706
  | 27 => exact dataWord_3707
  | 28 => exact dataWord_3708
  | 29 => exact dataWord_3709
  | 30 => exact dataWord_3710
  | 31 => exact dataWord_3711
  | _ + 32 => omega

private theorem dataWord_3712 : image.dataWord 29696 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 29696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3713 : image.dataWord 29704 = BitVec.ofNat 64 6687043217030733134 := by rw [dataWord_of_bytes 29704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3714 : image.dataWord 29712 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3715 : image.dataWord 29720 = BitVec.ofNat 64 6614481960767923808 := by rw [dataWord_of_bytes 29720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3716 : image.dataWord 29728 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 29728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3717 : image.dataWord 29736 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 29736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3718 : image.dataWord 29744 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 29744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3719 : image.dataWord 29752 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 29752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3720 : image.dataWord 29760 = BitVec.ofNat 64 5960826695932531514 := by rw [dataWord_of_bytes 29760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3721 : image.dataWord 29768 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3722 : image.dataWord 29776 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3723 : image.dataWord 29784 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3724 : image.dataWord 29792 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3725 : image.dataWord 29800 = BitVec.ofNat 64 2075346117418622028 := by rw [dataWord_of_bytes 29800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3726 : image.dataWord 29808 = BitVec.ofNat 64 2220589420716694862 := by rw [dataWord_of_bytes 29808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3727 : image.dataWord 29816 = BitVec.ofNat 64 2365832724936335186 := by rw [dataWord_of_bytes 29816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3728 : image.dataWord 29824 = BitVec.ofNat 64 2511076029155975510 := by rw [dataWord_of_bytes 29824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3729 : image.dataWord 29832 = BitVec.ofNat 64 2656319333375615834 := by rw [dataWord_of_bytes 29832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3730 : image.dataWord 29840 = BitVec.ofNat 64 6687043216109151582 := by rw [dataWord_of_bytes 29840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3731 : image.dataWord 29848 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3732 : image.dataWord 29856 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3733 : image.dataWord 29864 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3734 : image.dataWord 29872 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3735 : image.dataWord 29880 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3736 : image.dataWord 29888 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3737 : image.dataWord 29896 = BitVec.ofNat 64 6687043217030719072 := by rw [dataWord_of_bytes 29896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3738 : image.dataWord 29904 = BitVec.ofNat 64 6614481960767923808 := by rw [dataWord_of_bytes 29904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3739 : image.dataWord 29912 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 29912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3740 : image.dataWord 29920 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 29920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3741 : image.dataWord 29928 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 29928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3742 : image.dataWord 29936 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 29936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3743 : image.dataWord 29944 = BitVec.ofNat 64 5960826695932531514 := by rw [dataWord_of_bytes 29944 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_116 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3712 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3712 + r) 0) := by
  match r with
  | 0 => exact dataWord_3712
  | 1 => exact dataWord_3713
  | 2 => exact dataWord_3714
  | 3 => exact dataWord_3715
  | 4 => exact dataWord_3716
  | 5 => exact dataWord_3717
  | 6 => exact dataWord_3718
  | 7 => exact dataWord_3719
  | 8 => exact dataWord_3720
  | 9 => exact dataWord_3721
  | 10 => exact dataWord_3722
  | 11 => exact dataWord_3723
  | 12 => exact dataWord_3724
  | 13 => exact dataWord_3725
  | 14 => exact dataWord_3726
  | 15 => exact dataWord_3727
  | 16 => exact dataWord_3728
  | 17 => exact dataWord_3729
  | 18 => exact dataWord_3730
  | 19 => exact dataWord_3731
  | 20 => exact dataWord_3732
  | 21 => exact dataWord_3733
  | 22 => exact dataWord_3734
  | 23 => exact dataWord_3735
  | 24 => exact dataWord_3736
  | 25 => exact dataWord_3737
  | 26 => exact dataWord_3738
  | 27 => exact dataWord_3739
  | 28 => exact dataWord_3740
  | 29 => exact dataWord_3741
  | 30 => exact dataWord_3742
  | 31 => exact dataWord_3743
  | _ + 32 => omega

private theorem dataWord_3744 : image.dataWord 29952 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3745 : image.dataWord 29960 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3746 : image.dataWord 29968 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3747 : image.dataWord 29976 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3748 : image.dataWord 29984 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3749 : image.dataWord 29992 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 29992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3750 : image.dataWord 30000 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 30000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3751 : image.dataWord 30008 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 30008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3752 : image.dataWord 30016 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 30016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3753 : image.dataWord 30024 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 30024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3754 : image.dataWord 30032 = BitVec.ofNat 64 7304387655811210316 := by rw [dataWord_of_bytes 30032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3755 : image.dataWord 30040 = BitVec.ofNat 64 7159144351591589085 := by rw [dataWord_of_bytes 30040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3756 : image.dataWord 30048 = BitVec.ofNat 64 7013901047371948761 := by rw [dataWord_of_bytes 30048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3757 : image.dataWord 30056 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 30056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3758 : image.dataWord 30064 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 30064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3759 : image.dataWord 30072 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 30072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3760 : image.dataWord 30080 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 30080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3761 : image.dataWord 30088 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 30088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3762 : image.dataWord 30096 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 30096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3763 : image.dataWord 30104 = BitVec.ofNat 64 2765312207387385037 := by rw [dataWord_of_bytes 30104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3764 : image.dataWord 30112 = BitVec.ofNat 64 6650792785901280461 := by rw [dataWord_of_bytes 30112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3765 : image.dataWord 30120 = BitVec.ofNat 64 6650792785901266399 := by rw [dataWord_of_bytes 30120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3766 : image.dataWord 30128 = BitVec.ofNat 64 6650792785901266399 := by rw [dataWord_of_bytes 30128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3767 : image.dataWord 30136 = BitVec.ofNat 64 6650792785901266399 := by rw [dataWord_of_bytes 30136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3768 : image.dataWord 30144 = BitVec.ofNat 64 6687032135101982175 := by rw [dataWord_of_bytes 30144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3769 : image.dataWord 30152 = BitVec.ofNat 64 6650792785732183648 := by rw [dataWord_of_bytes 30152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3770 : image.dataWord 30160 = BitVec.ofNat 64 2039046925686105696 := by rw [dataWord_of_bytes 30160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3771 : image.dataWord 30168 = BitVec.ofNat 64 2729012463261211853 := by rw [dataWord_of_bytes 30168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3772 : image.dataWord 30176 = BitVec.ofNat 64 6650792785732183648 := by rw [dataWord_of_bytes 30176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3773 : image.dataWord 30184 = BitVec.ofNat 64 2039046925686105696 := by rw [dataWord_of_bytes 30184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3774 : image.dataWord 30192 = BitVec.ofNat 64 2729012463261211853 := by rw [dataWord_of_bytes 30192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3775 : image.dataWord 30200 = BitVec.ofNat 64 6650792785732183648 := by rw [dataWord_of_bytes 30200 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_117 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3744 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3744 + r) 0) := by
  match r with
  | 0 => exact dataWord_3744
  | 1 => exact dataWord_3745
  | 2 => exact dataWord_3746
  | 3 => exact dataWord_3747
  | 4 => exact dataWord_3748
  | 5 => exact dataWord_3749
  | 6 => exact dataWord_3750
  | 7 => exact dataWord_3751
  | 8 => exact dataWord_3752
  | 9 => exact dataWord_3753
  | 10 => exact dataWord_3754
  | 11 => exact dataWord_3755
  | 12 => exact dataWord_3756
  | 13 => exact dataWord_3757
  | 14 => exact dataWord_3758
  | 15 => exact dataWord_3759
  | 16 => exact dataWord_3760
  | 17 => exact dataWord_3761
  | 18 => exact dataWord_3762
  | 19 => exact dataWord_3763
  | 20 => exact dataWord_3764
  | 21 => exact dataWord_3765
  | 22 => exact dataWord_3766
  | 23 => exact dataWord_3767
  | 24 => exact dataWord_3768
  | 25 => exact dataWord_3769
  | 26 => exact dataWord_3770
  | 27 => exact dataWord_3771
  | 28 => exact dataWord_3772
  | 29 => exact dataWord_3773
  | 30 => exact dataWord_3774
  | 31 => exact dataWord_3775
  | _ + 32 => omega

private theorem dataWord_3776 : image.dataWord 30208 = BitVec.ofNat 64 1349151757768287840 := by rw [dataWord_of_bytes 30208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3777 : image.dataWord 30216 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 30216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3778 : image.dataWord 30224 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 30224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3779 : image.dataWord 30232 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 30232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3780 : image.dataWord 30240 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 30240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3781 : image.dataWord 30248 = BitVec.ofNat 64 5997197917834466493 := by rw [dataWord_of_bytes 30248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3782 : image.dataWord 30256 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 30256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3783 : image.dataWord 30264 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 30264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3784 : image.dataWord 30272 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 30272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3785 : image.dataWord 30280 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 30280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3786 : image.dataWord 30288 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 30288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3787 : image.dataWord 30296 = BitVec.ofNat 64 2039095687210736845 := by rw [dataWord_of_bytes 30296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3788 : image.dataWord 30304 = BitVec.ofNat 64 2039095687210736845 := by rw [dataWord_of_bytes 30304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3789 : image.dataWord 30312 = BitVec.ofNat 64 2039095687210736845 := by rw [dataWord_of_bytes 30312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3790 : image.dataWord 30320 = BitVec.ofNat 64 2039095687210736845 := by rw [dataWord_of_bytes 30320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3791 : image.dataWord 30328 = BitVec.ofNat 64 2075406512174996685 := by rw [dataWord_of_bytes 30328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3792 : image.dataWord 30336 = BitVec.ofNat 64 6687091977633796793 := by rw [dataWord_of_bytes 30336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3793 : image.dataWord 30344 = BitVec.ofNat 64 5997126440058690636 := by rw [dataWord_of_bytes 30344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3794 : image.dataWord 30352 = BitVec.ofNat 64 2075346117587718841 := by rw [dataWord_of_bytes 30352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3795 : image.dataWord 30360 = BitVec.ofNat 64 6687091977633796793 := by rw [dataWord_of_bytes 30360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3796 : image.dataWord 30368 = BitVec.ofNat 64 5997126440058690636 := by rw [dataWord_of_bytes 30368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3797 : image.dataWord 30376 = BitVec.ofNat 64 2075346117587718841 := by rw [dataWord_of_bytes 30376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3798 : image.dataWord 30384 = BitVec.ofNat 64 6687091977633796793 := by rw [dataWord_of_bytes 30384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3799 : image.dataWord 30392 = BitVec.ofNat 64 2039106768217906252 := by rw [dataWord_of_bytes 30392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3800 : image.dataWord 30400 = BitVec.ofNat 64 2039106767304807097 := by rw [dataWord_of_bytes 30400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3801 : image.dataWord 30408 = BitVec.ofNat 64 2075346117587718841 := by rw [dataWord_of_bytes 30408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3802 : image.dataWord 30416 = BitVec.ofNat 64 5960887091779542349 := by rw [dataWord_of_bytes 30416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3803 : image.dataWord 30424 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 30424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3804 : image.dataWord 30432 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 30432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3805 : image.dataWord 30440 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 30440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3806 : image.dataWord 30448 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 30448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3807 : image.dataWord 30456 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 30456 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_118 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3776 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3776 + r) 0) := by
  match r with
  | 0 => exact dataWord_3776
  | 1 => exact dataWord_3777
  | 2 => exact dataWord_3778
  | 3 => exact dataWord_3779
  | 4 => exact dataWord_3780
  | 5 => exact dataWord_3781
  | 6 => exact dataWord_3782
  | 7 => exact dataWord_3783
  | 8 => exact dataWord_3784
  | 9 => exact dataWord_3785
  | 10 => exact dataWord_3786
  | 11 => exact dataWord_3787
  | 12 => exact dataWord_3788
  | 13 => exact dataWord_3789
  | 14 => exact dataWord_3790
  | 15 => exact dataWord_3791
  | 16 => exact dataWord_3792
  | 17 => exact dataWord_3793
  | 18 => exact dataWord_3794
  | 19 => exact dataWord_3795
  | 20 => exact dataWord_3796
  | 21 => exact dataWord_3797
  | 22 => exact dataWord_3798
  | 23 => exact dataWord_3799
  | 24 => exact dataWord_3800
  | 25 => exact dataWord_3801
  | 26 => exact dataWord_3802
  | 27 => exact dataWord_3803
  | 28 => exact dataWord_3804
  | 29 => exact dataWord_3805
  | 30 => exact dataWord_3806
  | 31 => exact dataWord_3807
  | _ + 32 => omega

private theorem dataWord_3808 : image.dataWord 30464 = BitVec.ofNat 64 1276507944210614308 := by rw [dataWord_of_bytes 30464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3809 : image.dataWord 30472 = BitVec.ofNat 64 5307231826022568504 := by rw [dataWord_of_bytes 30472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3810 : image.dataWord 30480 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 30480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3811 : image.dataWord 30488 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 30488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3812 : image.dataWord 30496 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 30496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3813 : image.dataWord 30504 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 30504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3814 : image.dataWord 30512 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 30512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3815 : image.dataWord 30520 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 30520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3816 : image.dataWord 30528 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 30528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3817 : image.dataWord 30536 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 30536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3818 : image.dataWord 30544 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 30544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3819 : image.dataWord 30552 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 30552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3820 : image.dataWord 30560 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 30560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3821 : image.dataWord 30568 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 30568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3822 : image.dataWord 30576 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 30576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3823 : image.dataWord 30584 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 30584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3824 : image.dataWord 30592 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 30592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3825 : image.dataWord 30600 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 30600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3826 : image.dataWord 30608 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 30608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3827 : image.dataWord 30616 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 30616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3828 : image.dataWord 30624 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 30624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3829 : image.dataWord 30632 = BitVec.ofNat 64 78250683477019176 := by rw [dataWord_of_bytes 30632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3830 : image.dataWord 30640 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 30640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3831 : image.dataWord 30648 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 30648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3832 : image.dataWord 30656 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 30656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3833 : image.dataWord 30664 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 30664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3834 : image.dataWord 30672 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3835 : image.dataWord 30680 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3836 : image.dataWord 30688 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3837 : image.dataWord 30696 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3838 : image.dataWord 30704 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3839 : image.dataWord 30712 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30712 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_119 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3808 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3808 + r) 0) := by
  match r with
  | 0 => exact dataWord_3808
  | 1 => exact dataWord_3809
  | 2 => exact dataWord_3810
  | 3 => exact dataWord_3811
  | 4 => exact dataWord_3812
  | 5 => exact dataWord_3813
  | 6 => exact dataWord_3814
  | 7 => exact dataWord_3815
  | 8 => exact dataWord_3816
  | 9 => exact dataWord_3817
  | 10 => exact dataWord_3818
  | 11 => exact dataWord_3819
  | 12 => exact dataWord_3820
  | 13 => exact dataWord_3821
  | 14 => exact dataWord_3822
  | 15 => exact dataWord_3823
  | 16 => exact dataWord_3824
  | 17 => exact dataWord_3825
  | 18 => exact dataWord_3826
  | 19 => exact dataWord_3827
  | 20 => exact dataWord_3828
  | 21 => exact dataWord_3829
  | 22 => exact dataWord_3830
  | 23 => exact dataWord_3831
  | 24 => exact dataWord_3832
  | 25 => exact dataWord_3833
  | 26 => exact dataWord_3834
  | 27 => exact dataWord_3835
  | 28 => exact dataWord_3836
  | 29 => exact dataWord_3837
  | 30 => exact dataWord_3838
  | 31 => exact dataWord_3839
  | _ + 32 => omega

private theorem dataWord_3840 : image.dataWord 30720 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3841 : image.dataWord 30728 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3842 : image.dataWord 30736 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 30736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3843 : image.dataWord 30744 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 30744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3844 : image.dataWord 30752 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 30752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3845 : image.dataWord 30760 = BitVec.ofNat 64 1094953813014482351 := by rw [dataWord_of_bytes 30760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3846 : image.dataWord 30768 = BitVec.ofNat 64 1240197117234122675 := by rw [dataWord_of_bytes 30768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3847 : image.dataWord 30776 = BitVec.ofNat 64 1385440421453762999 := by rw [dataWord_of_bytes 30776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3848 : image.dataWord 30784 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3849 : image.dataWord 30792 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3850 : image.dataWord 30800 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3851 : image.dataWord 30808 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3852 : image.dataWord 30816 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3853 : image.dataWord 30824 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3854 : image.dataWord 30832 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3855 : image.dataWord 30840 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3856 : image.dataWord 30848 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3857 : image.dataWord 30856 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3858 : image.dataWord 30864 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 30864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3859 : image.dataWord 30872 = BitVec.ofNat 64 5307292221539881915 := by rw [dataWord_of_bytes 30872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3860 : image.dataWord 30880 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 30880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3861 : image.dataWord 30888 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 30888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3862 : image.dataWord 30896 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 30896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3863 : image.dataWord 30904 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 30904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3864 : image.dataWord 30912 = BitVec.ofNat 64 4653636957955768598 := by rw [dataWord_of_bytes 30912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3865 : image.dataWord 30920 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 30920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3866 : image.dataWord 30928 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 30928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3867 : image.dataWord 30936 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 30936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3868 : image.dataWord 30944 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 30944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3869 : image.dataWord 30952 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 30952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3870 : image.dataWord 30960 = BitVec.ofNat 64 4653636957034201108 := by rw [dataWord_of_bytes 30960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3871 : image.dataWord 30968 = BitVec.ofNat 64 4653636957034201108 := by rw [dataWord_of_bytes 30968 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_120 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3840 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3840 + r) 0) := by
  match r with
  | 0 => exact dataWord_3840
  | 1 => exact dataWord_3841
  | 2 => exact dataWord_3842
  | 3 => exact dataWord_3843
  | 4 => exact dataWord_3844
  | 5 => exact dataWord_3845
  | 6 => exact dataWord_3846
  | 7 => exact dataWord_3847
  | 8 => exact dataWord_3848
  | 9 => exact dataWord_3849
  | 10 => exact dataWord_3850
  | 11 => exact dataWord_3851
  | 12 => exact dataWord_3852
  | 13 => exact dataWord_3853
  | 14 => exact dataWord_3854
  | 15 => exact dataWord_3855
  | 16 => exact dataWord_3856
  | 17 => exact dataWord_3857
  | 18 => exact dataWord_3858
  | 19 => exact dataWord_3859
  | 20 => exact dataWord_3860
  | 21 => exact dataWord_3861
  | 22 => exact dataWord_3862
  | 23 => exact dataWord_3863
  | 24 => exact dataWord_3864
  | 25 => exact dataWord_3865
  | 26 => exact dataWord_3866
  | 27 => exact dataWord_3867
  | 28 => exact dataWord_3868
  | 29 => exact dataWord_3869
  | 30 => exact dataWord_3870
  | 31 => exact dataWord_3871
  | _ + 32 => omega

private theorem dataWord_3872 : image.dataWord 30976 = BitVec.ofNat 64 4653636957034201108 := by rw [dataWord_of_bytes 30976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3873 : image.dataWord 30984 = BitVec.ofNat 64 5640666611138580 := by rw [dataWord_of_bytes 30984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3874 : image.dataWord 30992 = BitVec.ofNat 64 4653625876027031701 := by rw [dataWord_of_bytes 30992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3875 : image.dataWord 31000 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 31000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3876 : image.dataWord 31008 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 31008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3877 : image.dataWord 31016 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 31016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3878 : image.dataWord 31024 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 31024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3879 : image.dataWord 31032 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 31032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3880 : image.dataWord 31040 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 31040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3881 : image.dataWord 31048 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 31048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3882 : image.dataWord 31056 = BitVec.ofNat 64 695595123179061268 := by rw [dataWord_of_bytes 31056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3883 : image.dataWord 31064 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 31064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3884 : image.dataWord 31072 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 31072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3885 : image.dataWord 31080 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 31080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3886 : image.dataWord 31088 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 31088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3887 : image.dataWord 31096 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 31096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3888 : image.dataWord 31104 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 31104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3889 : image.dataWord 31112 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 31112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3890 : image.dataWord 31120 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 31120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3891 : image.dataWord 31128 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 31128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3892 : image.dataWord 31136 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 31136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3893 : image.dataWord 31144 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 31144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3894 : image.dataWord 31152 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 31152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3895 : image.dataWord 31160 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 31160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3896 : image.dataWord 31168 = BitVec.ofNat 64 1385500818222355387 := by rw [dataWord_of_bytes 31168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3897 : image.dataWord 31176 = BitVec.ofNat 64 1421811643186615227 := by rw [dataWord_of_bytes 31176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3898 : image.dataWord 31184 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 31184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3899 : image.dataWord 31192 = BitVec.ofNat 64 5343531571070309178 := by rw [dataWord_of_bytes 31192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3900 : image.dataWord 31200 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 31200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3901 : image.dataWord 31208 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 31208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3902 : image.dataWord 31216 = BitVec.ofNat 64 5343531571070309178 := by rw [dataWord_of_bytes 31216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3903 : image.dataWord 31224 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 31224 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_121 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3872 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3872 + r) 0) := by
  match r with
  | 0 => exact dataWord_3872
  | 1 => exact dataWord_3873
  | 2 => exact dataWord_3874
  | 3 => exact dataWord_3875
  | 4 => exact dataWord_3876
  | 5 => exact dataWord_3877
  | 6 => exact dataWord_3878
  | 7 => exact dataWord_3879
  | 8 => exact dataWord_3880
  | 9 => exact dataWord_3881
  | 10 => exact dataWord_3882
  | 11 => exact dataWord_3883
  | 12 => exact dataWord_3884
  | 13 => exact dataWord_3885
  | 14 => exact dataWord_3886
  | 15 => exact dataWord_3887
  | 16 => exact dataWord_3888
  | 17 => exact dataWord_3889
  | 18 => exact dataWord_3890
  | 19 => exact dataWord_3891
  | 20 => exact dataWord_3892
  | 21 => exact dataWord_3893
  | 22 => exact dataWord_3894
  | 23 => exact dataWord_3895
  | 24 => exact dataWord_3896
  | 25 => exact dataWord_3897
  | 26 => exact dataWord_3898
  | 27 => exact dataWord_3899
  | 28 => exact dataWord_3900
  | 29 => exact dataWord_3901
  | 30 => exact dataWord_3902
  | 31 => exact dataWord_3903
  | _ + 32 => omega

private theorem dataWord_3904 : image.dataWord 31232 = BitVec.ofNat 64 6033497108645415335 := by rw [dataWord_of_bytes 31232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3905 : image.dataWord 31240 = BitVec.ofNat 64 1385511899229524794 := by rw [dataWord_of_bytes 31240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3906 : image.dataWord 31248 = BitVec.ofNat 64 1385511898316425639 := by rw [dataWord_of_bytes 31248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3907 : image.dataWord 31256 = BitVec.ofNat 64 1385511898316425639 := by rw [dataWord_of_bytes 31256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3908 : image.dataWord 31264 = BitVec.ofNat 64 1421751248599337383 := by rw [dataWord_of_bytes 31264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3909 : image.dataWord 31272 = BitVec.ofNat 64 78250683477019176 := by rw [dataWord_of_bytes 31272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3910 : image.dataWord 31280 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 31280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3911 : image.dataWord 31288 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 31288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3912 : image.dataWord 31296 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 31296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3913 : image.dataWord 31304 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 31304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3914 : image.dataWord 31312 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 31312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3915 : image.dataWord 31320 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 31320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3916 : image.dataWord 31328 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 31328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3917 : image.dataWord 31336 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 31336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3918 : image.dataWord 31344 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 31344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3919 : image.dataWord 31352 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 31352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3920 : image.dataWord 31360 = BitVec.ofNat 64 731845553386963093 := by rw [dataWord_of_bytes 31360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3921 : image.dataWord 31368 = BitVec.ofNat 64 731845553386963093 := by rw [dataWord_of_bytes 31368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3922 : image.dataWord 31376 = BitVec.ofNat 64 731845553386963093 := by rw [dataWord_of_bytes 31376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3923 : image.dataWord 31384 = BitVec.ofNat 64 695606204186247317 := by rw [dataWord_of_bytes 31384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3924 : image.dataWord 31392 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 31392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3925 : image.dataWord 31400 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 31400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3926 : image.dataWord 31408 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 31408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3927 : image.dataWord 31416 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 31416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3928 : image.dataWord 31424 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 31424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3929 : image.dataWord 31432 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 31432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3930 : image.dataWord 31440 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 31440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3931 : image.dataWord 31448 = BitVec.ofNat 64 5640667532689428 := by rw [dataWord_of_bytes 31448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3932 : image.dataWord 31456 = BitVec.ofNat 64 5700508398928021 := by rw [dataWord_of_bytes 31456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3933 : image.dataWord 31464 = BitVec.ofNat 64 5700508398928021 := by rw [dataWord_of_bytes 31464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3934 : image.dataWord 31472 = BitVec.ofNat 64 4653625876027031701 := by rw [dataWord_of_bytes 31472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3935 : image.dataWord 31480 = BitVec.ofNat 64 5640113642553364 := by rw [dataWord_of_bytes 31480 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_122 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (3904 + r)) = BitVec.ofNat 64 (dataTableWords.getD (3904 + r) 0) := by
  match r with
  | 0 => exact dataWord_3904
  | 1 => exact dataWord_3905
  | 2 => exact dataWord_3906
  | 3 => exact dataWord_3907
  | 4 => exact dataWord_3908
  | 5 => exact dataWord_3909
  | 6 => exact dataWord_3910
  | 7 => exact dataWord_3911
  | 8 => exact dataWord_3912
  | 9 => exact dataWord_3913
  | 10 => exact dataWord_3914
  | 11 => exact dataWord_3915
  | 12 => exact dataWord_3916
  | 13 => exact dataWord_3917
  | 14 => exact dataWord_3918
  | 15 => exact dataWord_3919
  | 16 => exact dataWord_3920
  | 17 => exact dataWord_3921
  | 18 => exact dataWord_3922
  | 19 => exact dataWord_3923
  | 20 => exact dataWord_3924
  | 21 => exact dataWord_3925
  | 22 => exact dataWord_3926
  | 23 => exact dataWord_3927
  | 24 => exact dataWord_3928
  | 25 => exact dataWord_3929
  | 26 => exact dataWord_3930
  | 27 => exact dataWord_3931
  | 28 => exact dataWord_3932
  | 29 => exact dataWord_3933
  | 30 => exact dataWord_3934
  | 31 => exact dataWord_3935
  | _ + 32 => omega

end HermiteSVP.Gen
