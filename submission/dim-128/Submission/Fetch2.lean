import Submission.Code

/-! Decoded RV64IM instruction lemmas [1200..1786]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1200 : (image.code[1200]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1200 (by unfold codeLen; omega)]; rfl
theorem dec_1201 : (image.code[1201]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1201 (by unfold codeLen; omega)]; rfl
theorem dec_1202 : (image.code[1202]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 1202 (by unfold codeLen; omega)]; rfl
theorem dec_1203 : (image.code[1203]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1203 (by unfold codeLen; omega)]; rfl
theorem dec_1204 : (image.code[1204]?).bind decodeInstruction = some (.base (.ADD .x12 .x6 .x7)) := by rw [root_getElem?_eq 1204 (by unfold codeLen; omega)]; rfl
theorem dec_1205 : (image.code[1205]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1205 (by unfold codeLen; omega)]; rfl
theorem dec_1206 : (image.code[1206]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1206 (by unfold codeLen; omega)]; rfl
theorem dec_1207 : (image.code[1207]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1207 (by unfold codeLen; omega)]; rfl
theorem dec_1208 : (image.code[1208]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1208 (by unfold codeLen; omega)]; rfl
theorem dec_1209 : (image.code[1209]?).bind decodeInstruction = some (.base (.JAL .x1 (2092848 : BitVec 21))) := by rw [root_getElem?_eq 1209 (by unfold codeLen; omega)]; rfl
theorem dec_1210 : (image.code[1210]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1210 (by unfold codeLen; omega)]; rfl
theorem dec_1211 : (image.code[1211]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1211 (by unfold codeLen; omega)]; rfl
theorem dec_1212 : (image.code[1212]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1212 (by unfold codeLen; omega)]; rfl
theorem dec_1213 : (image.code[1213]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1000 : BitVec 12))) := by rw [root_getElem?_eq 1213 (by unfold codeLen; omega)]; rfl
theorem dec_1214 : (image.code[1214]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1214 (by unfold codeLen; omega)]; rfl
theorem dec_1215 : (image.code[1215]?).bind decodeInstruction = some (.base (.JAL .x1 (2092728 : BitVec 21))) := by rw [root_getElem?_eq 1215 (by unfold codeLen; omega)]; rfl
theorem dec_1216 : (image.code[1216]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1216 (by unfold codeLen; omega)]; rfl
theorem dec_1217 : (image.code[1217]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1217 (by unfold codeLen; omega)]; rfl
theorem dec_1218 : (image.code[1218]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1218 (by unfold codeLen; omega)]; rfl
theorem dec_1219 : (image.code[1219]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1219 (by unfold codeLen; omega)]; rfl
theorem dec_1220 : (image.code[1220]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1220 (by unfold codeLen; omega)]; rfl
theorem dec_1221 : (image.code[1221]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1221 (by unfold codeLen; omega)]; rfl
theorem dec_1222 : (image.code[1222]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1222 (by unfold codeLen; omega)]; rfl
theorem dec_1223 : (image.code[1223]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1223 (by unfold codeLen; omega)]; rfl
theorem dec_1224 : (image.code[1224]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1224 (by unfold codeLen; omega)]; rfl
theorem dec_1225 : (image.code[1225]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1225 (by unfold codeLen; omega)]; rfl
theorem dec_1226 : (image.code[1226]?).bind decodeInstruction = some (.base (.JAL .x1 (2093324 : BitVec 21))) := by rw [root_getElem?_eq 1226 (by unfold codeLen; omega)]; rfl
theorem dec_1227 : (image.code[1227]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1227 (by unfold codeLen; omega)]; rfl
theorem dec_1228 : (image.code[1228]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1228 (by unfold codeLen; omega)]; rfl
theorem dec_1229 : (image.code[1229]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1229 (by unfold codeLen; omega)]; rfl
theorem dec_1230 : (image.code[1230]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1230 (by unfold codeLen; omega)]; rfl
theorem dec_1231 : (image.code[1231]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1231 (by unfold codeLen; omega)]; rfl
theorem dec_1232 : (image.code[1232]?).bind decodeInstruction = some (.base (.JAL .x1 (2092660 : BitVec 21))) := by rw [root_getElem?_eq 1232 (by unfold codeLen; omega)]; rfl
theorem dec_1233 : (image.code[1233]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1233 (by unfold codeLen; omega)]; rfl
theorem dec_1234 : (image.code[1234]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1234 (by unfold codeLen; omega)]; rfl
theorem dec_1235 : (image.code[1235]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1235 (by unfold codeLen; omega)]; rfl
theorem dec_1236 : (image.code[1236]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x5)) := by rw [root_getElem?_eq 1236 (by unfold codeLen; omega)]; rfl
theorem dec_1237 : (image.code[1237]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1237 (by unfold codeLen; omega)]; rfl
theorem dec_1238 : (image.code[1238]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1238 (by unfold codeLen; omega)]; rfl
theorem dec_1239 : (image.code[1239]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1239 (by unfold codeLen; omega)]; rfl
theorem dec_1240 : (image.code[1240]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1240 (by unfold codeLen; omega)]; rfl
theorem dec_1241 : (image.code[1241]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1241 (by unfold codeLen; omega)]; rfl
theorem dec_1242 : (image.code[1242]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1242 (by unfold codeLen; omega)]; rfl
theorem dec_1243 : (image.code[1243]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1243 (by unfold codeLen; omega)]; rfl
theorem dec_1244 : (image.code[1244]?).bind decodeInstruction = some (.base (.JAL .x1 (2093252 : BitVec 21))) := by rw [root_getElem?_eq 1244 (by unfold codeLen; omega)]; rfl
theorem dec_1245 : (image.code[1245]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1245 (by unfold codeLen; omega)]; rfl
theorem dec_1246 : (image.code[1246]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1246 (by unfold codeLen; omega)]; rfl
theorem dec_1247 : (image.code[1247]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1247 (by unfold codeLen; omega)]; rfl
theorem dec_1248 : (image.code[1248]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1248 (by unfold codeLen; omega)]; rfl
theorem dec_1249 : (image.code[1249]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1249 (by unfold codeLen; omega)]; rfl
theorem dec_1250 : (image.code[1250]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1250 (by unfold codeLen; omega)]; rfl
theorem dec_1251 : (image.code[1251]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1251 (by unfold codeLen; omega)]; rfl
theorem dec_1252 : (image.code[1252]?).bind decodeInstruction = some (.base (.JAL .x1 (2092868 : BitVec 21))) := by rw [root_getElem?_eq 1252 (by unfold codeLen; omega)]; rfl
theorem dec_1253 : (image.code[1253]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (140 : BitVec 13))) := by rw [root_getElem?_eq 1253 (by unfold codeLen; omega)]; rfl
theorem dec_1254 : (image.code[1254]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1254 (by unfold codeLen; omega)]; rfl
theorem dec_1255 : (image.code[1255]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x27)) := by rw [root_getElem?_eq 1255 (by unfold codeLen; omega)]; rfl
theorem dec_1256 : (image.code[1256]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1256 (by unfold codeLen; omega)]; rfl
theorem dec_1257 : (image.code[1257]?).bind decodeInstruction = some (.base (.SUB .x7 .x6 .x27)) := by rw [root_getElem?_eq 1257 (by unfold codeLen; omega)]; rfl
theorem dec_1258 : (image.code[1258]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1258 (by unfold codeLen; omega)]; rfl
theorem dec_1259 : (image.code[1259]?).bind decodeInstruction = some (.base (.BGE .x28 .x27 (36 : BitVec 13))) := by rw [root_getElem?_eq 1259 (by unfold codeLen; omega)]; rfl
theorem dec_1260 : (image.code[1260]?).bind decodeInstruction = some (.base (.ADD .x29 .x6 .x28)) := by rw [root_getElem?_eq 1260 (by unfold codeLen; omega)]; rfl
theorem dec_1261 : (image.code[1261]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1261 (by unfold codeLen; omega)]; rfl
theorem dec_1262 : (image.code[1262]?).bind decodeInstruction = some (.base (.ADD .x31 .x7 .x28)) := by rw [root_getElem?_eq 1262 (by unfold codeLen; omega)]; rfl
theorem dec_1263 : (image.code[1263]?).bind decodeInstruction = some (.base (.LD .x10 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1263 (by unfold codeLen; omega)]; rfl
theorem dec_1264 : (image.code[1264]?).bind decodeInstruction = some (.base (.SD .x29 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1264 (by unfold codeLen; omega)]; rfl
theorem dec_1265 : (image.code[1265]?).bind decodeInstruction = some (.base (.SD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1265 (by unfold codeLen; omega)]; rfl
theorem dec_1266 : (image.code[1266]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (8 : BitVec 12))) := by rw [root_getElem?_eq 1266 (by unfold codeLen; omega)]; rfl
theorem dec_1267 : (image.code[1267]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 1267 (by unfold codeLen; omega)]; rfl
theorem dec_1268 : (image.code[1268]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1268 (by unfold codeLen; omega)]; rfl
theorem dec_1269 : (image.code[1269]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1269 (by unfold codeLen; omega)]; rfl
theorem dec_1270 : (image.code[1270]?).bind decodeInstruction = some (.base (.BEQ .x5 .x6 (16 : BitVec 13))) := by rw [root_getElem?_eq 1270 (by unfold codeLen; omega)]; rfl
theorem dec_1271 : (image.code[1271]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1271 (by unfold codeLen; omega)]; rfl
theorem dec_1272 : (image.code[1272]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1272 (by unfold codeLen; omega)]; rfl
theorem dec_1273 : (image.code[1273]?).bind decodeInstruction = some (.base (.JAL .x0 (740 : BitVec 21))) := by rw [root_getElem?_eq 1273 (by unfold codeLen; omega)]; rfl
theorem dec_1274 : (image.code[1274]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1274 (by unfold codeLen; omega)]; rfl
theorem dec_1275 : (image.code[1275]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1275 (by unfold codeLen; omega)]; rfl
theorem dec_1276 : (image.code[1276]?).bind decodeInstruction = some (.base (.JAL .x1 (2095216 : BitVec 21))) := by rw [root_getElem?_eq 1276 (by unfold codeLen; omega)]; rfl
theorem dec_1277 : (image.code[1277]?).bind decodeInstruction = some (.base (.ADDI .x10 .x23 (0 : BitVec 12))) := by rw [root_getElem?_eq 1277 (by unfold codeLen; omega)]; rfl
theorem dec_1278 : (image.code[1278]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 1278 (by unfold codeLen; omega)]; rfl
theorem dec_1279 : (image.code[1279]?).bind decodeInstruction = some (.base (.JAL .x1 (2092400 : BitVec 21))) := by rw [root_getElem?_eq 1279 (by unfold codeLen; omega)]; rfl
theorem dec_1280 : (image.code[1280]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1280 (by unfold codeLen; omega)]; rfl
theorem dec_1281 : (image.code[1281]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1281 (by unfold codeLen; omega)]; rfl
theorem dec_1282 : (image.code[1282]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1282 (by unfold codeLen; omega)]; rfl
theorem dec_1283 : (image.code[1283]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1283 (by unfold codeLen; omega)]; rfl
theorem dec_1284 : (image.code[1284]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1284 (by unfold codeLen; omega)]; rfl
theorem dec_1285 : (image.code[1285]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1285 (by unfold codeLen; omega)]; rfl
theorem dec_1286 : (image.code[1286]?).bind decodeInstruction = some (.base (.JAL .x1 (2092404 : BitVec 21))) := by rw [root_getElem?_eq 1286 (by unfold codeLen; omega)]; rfl
theorem dec_1287 : (image.code[1287]?).bind decodeInstruction = some (.base (.JAL .x0 (648 : BitVec 21))) := by rw [root_getElem?_eq 1287 (by unfold codeLen; omega)]; rfl
theorem dec_1288 : (image.code[1288]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1288 (by unfold codeLen; omega)]; rfl
theorem dec_1289 : (image.code[1289]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1289 (by unfold codeLen; omega)]; rfl
theorem dec_1290 : (image.code[1290]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1290 (by unfold codeLen; omega)]; rfl
theorem dec_1291 : (image.code[1291]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1291 (by unfold codeLen; omega)]; rfl
theorem dec_1292 : (image.code[1292]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (68 : BitVec 13))) := by rw [root_getElem?_eq 1292 (by unfold codeLen; omega)]; rfl
theorem dec_1293 : (image.code[1293]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1293 (by unfold codeLen; omega)]; rfl
theorem dec_1294 : (image.code[1294]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x7)) := by rw [root_getElem?_eq 1294 (by unfold codeLen; omega)]; rfl
theorem dec_1295 : (image.code[1295]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (1 : BitVec 6))) := by rw [root_getElem?_eq 1295 (by unfold codeLen; omega)]; rfl
theorem dec_1296 : (image.code[1296]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 1296 (by unfold codeLen; omega)]; rfl
theorem dec_1297 : (image.code[1297]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1297 (by unfold codeLen; omega)]; rfl
theorem dec_1298 : (image.code[1298]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x10)) := by rw [root_getElem?_eq 1298 (by unfold codeLen; omega)]; rfl
theorem dec_1299 : (image.code[1299]?).bind decodeInstruction = some (.base (.ADD .x10 .x26 .x7)) := by rw [root_getElem?_eq 1299 (by unfold codeLen; omega)]; rfl
theorem dec_1300 : (image.code[1300]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 1300 (by unfold codeLen; omega)]; rfl
theorem dec_1301 : (image.code[1301]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 1301 (by unfold codeLen; omega)]; rfl
theorem dec_1302 : (image.code[1302]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 1302 (by unfold codeLen; omega)]; rfl
theorem dec_1303 : (image.code[1303]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 1303 (by unfold codeLen; omega)]; rfl
theorem dec_1304 : (image.code[1304]?).bind decodeInstruction = some (.base (.JAL .x1 (1768 : BitVec 21))) := by rw [root_getElem?_eq 1304 (by unfold codeLen; omega)]; rfl
theorem dec_1305 : (image.code[1305]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1305 (by unfold codeLen; omega)]; rfl
theorem dec_1306 : (image.code[1306]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1306 (by unfold codeLen; omega)]; rfl
theorem dec_1307 : (image.code[1307]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1307 (by unfold codeLen; omega)]; rfl
theorem dec_1308 : (image.code[1308]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 1308 (by unfold codeLen; omega)]; rfl
theorem dec_1309 : (image.code[1309]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1309 (by unfold codeLen; omega)]; rfl
theorem dec_1310 : (image.code[1310]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1310 (by unfold codeLen; omega)]; rfl
theorem dec_1311 : (image.code[1311]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1311 (by unfold codeLen; omega)]; rfl
theorem dec_1312 : (image.code[1312]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 1312 (by unfold codeLen; omega)]; rfl
theorem dec_1313 : (image.code[1313]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1313 (by unfold codeLen; omega)]; rfl
theorem dec_1314 : (image.code[1314]?).bind decodeInstruction = some (.base (.JAL .x1 (2092292 : BitVec 21))) := by rw [root_getElem?_eq 1314 (by unfold codeLen; omega)]; rfl
theorem dec_1315 : (image.code[1315]?).bind decodeInstruction = some (.base (.JAL .x0 (548 : BitVec 21))) := by rw [root_getElem?_eq 1315 (by unfold codeLen; omega)]; rfl
theorem dec_1316 : (image.code[1316]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1316 (by unfold codeLen; omega)]; rfl
theorem dec_1317 : (image.code[1317]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1317 (by unfold codeLen; omega)]; rfl
theorem dec_1318 : (image.code[1318]?).bind decodeInstruction = some (.base (.JAL .x0 (2095812 : BitVec 21))) := by rw [root_getElem?_eq 1318 (by unfold codeLen; omega)]; rfl
theorem dec_1319 : (image.code[1319]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (0 : BitVec 12))) := by rw [root_getElem?_eq 1319 (by unfold codeLen; omega)]; rfl
theorem dec_1320 : (image.code[1320]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1320 (by unfold codeLen; omega)]; rfl
theorem dec_1321 : (image.code[1321]?).bind decodeInstruction = some (.base (.SD .x15 .x10 (112 : BitVec 12))) := by rw [root_getElem?_eq 1321 (by unfold codeLen; omega)]; rfl
theorem dec_1322 : (image.code[1322]?).bind decodeInstruction = some (.base (.SD .x15 .x11 (120 : BitVec 12))) := by rw [root_getElem?_eq 1322 (by unfold codeLen; omega)]; rfl
theorem dec_1323 : (image.code[1323]?).bind decodeInstruction = some (.base (.SD .x15 .x13 (96 : BitVec 12))) := by rw [root_getElem?_eq 1323 (by unfold codeLen; omega)]; rfl
theorem dec_1324 : (image.code[1324]?).bind decodeInstruction = some (.base (.SD .x15 .x14 (104 : BitVec 12))) := by rw [root_getElem?_eq 1324 (by unfold codeLen; omega)]; rfl
theorem dec_1325 : (image.code[1325]?).bind decodeInstruction = some (.base (.ADDI .x8 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 1325 (by unfold codeLen; omega)]; rfl
theorem dec_1326 : (image.code[1326]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 1326 (by unfold codeLen; omega)]; rfl
theorem dec_1327 : (image.code[1327]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 1327 (by unfold codeLen; omega)]; rfl
theorem dec_1328 : (image.code[1328]?).bind decodeInstruction = some (.base (.ADDI .x21 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 1328 (by unfold codeLen; omega)]; rfl
theorem dec_1329 : (image.code[1329]?).bind decodeInstruction = some (.base (.ADDI .x22 .x21 (256 : BitVec 12))) := by rw [root_getElem?_eq 1329 (by unfold codeLen; omega)]; rfl
theorem dec_1330 : (image.code[1330]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 1330 (by unfold codeLen; omega)]; rfl
theorem dec_1331 : (image.code[1331]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1331 (by unfold codeLen; omega)]; rfl
theorem dec_1332 : (image.code[1332]?).bind decodeInstruction = some (.base (.ADD .x20 .x22 .x5)) := by rw [root_getElem?_eq 1332 (by unfold codeLen; omega)]; rfl
theorem dec_1333 : (image.code[1333]?).bind decodeInstruction = some (.base (.ADDI .x19 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 1333 (by unfold codeLen; omega)]; rfl
theorem dec_1334 : (image.code[1334]?).bind decodeInstruction = some (.base (.SLLI .x27 .x8 (3 : BitVec 6))) := by rw [root_getElem?_eq 1334 (by unfold codeLen; omega)]; rfl
theorem dec_1335 : (image.code[1335]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1335 (by unfold codeLen; omega)]; rfl
theorem dec_1336 : (image.code[1336]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1336 (by unfold codeLen; omega)]; rfl
theorem dec_1337 : (image.code[1337]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (32 : BitVec 12))) := by rw [root_getElem?_eq 1337 (by unfold codeLen; omega)]; rfl
theorem dec_1338 : (image.code[1338]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 1338 (by unfold codeLen; omega)]; rfl
theorem dec_1339 : (image.code[1339]?).bind decodeInstruction = some (.base (.ADD .x23 .x20 .x5)) := by rw [root_getElem?_eq 1339 (by unfold codeLen; omega)]; rfl
theorem dec_1340 : (image.code[1340]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x18)) := by rw [root_getElem?_eq 1340 (by unfold codeLen; omega)]; rfl
theorem dec_1341 : (image.code[1341]?).bind decodeInstruction = some (.base (.ADD .x24 .x23 .x5)) := by rw [root_getElem?_eq 1341 (by unfold codeLen; omega)]; rfl
theorem dec_1342 : (image.code[1342]?).bind decodeInstruction = some (.base (.ADD .x25 .x24 .x5)) := by rw [root_getElem?_eq 1342 (by unfold codeLen; omega)]; rfl
theorem dec_1343 : (image.code[1343]?).bind decodeInstruction = some (.base (.ADD .x26 .x25 .x5)) := by rw [root_getElem?_eq 1343 (by unfold codeLen; omega)]; rfl
theorem dec_1344 : (image.code[1344]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1344 (by unfold codeLen; omega)]; rfl
theorem dec_1345 : (image.code[1345]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1345 (by unfold codeLen; omega)]; rfl
theorem dec_1346 : (image.code[1346]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1346 (by unfold codeLen; omega)]; rfl
theorem dec_1347 : (image.code[1347]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1347 (by unfold codeLen; omega)]; rfl
theorem dec_1348 : (image.code[1348]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1348 (by unfold codeLen; omega)]; rfl
theorem dec_1349 : (image.code[1349]?).bind decodeInstruction = some (.base (.JAL .x1 (2092192 : BitVec 21))) := by rw [root_getElem?_eq 1349 (by unfold codeLen; omega)]; rfl
theorem dec_1350 : (image.code[1350]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1350 (by unfold codeLen; omega)]; rfl
theorem dec_1351 : (image.code[1351]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (124 : BitVec 13))) := by rw [root_getElem?_eq 1351 (by unfold codeLen; omega)]; rfl
theorem dec_1352 : (image.code[1352]?).bind decodeInstruction = some (.base (.ADDI .x6 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1352 (by unfold codeLen; omega)]; rfl
theorem dec_1353 : (image.code[1353]?).bind decodeInstruction = some (.base (.BGE .x6 .x8 (60 : BitVec 13))) := by rw [root_getElem?_eq 1353 (by unfold codeLen; omega)]; rfl
theorem dec_1354 : (image.code[1354]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x8)) := by rw [root_getElem?_eq 1354 (by unfold codeLen; omega)]; rfl
theorem dec_1355 : (image.code[1355]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x6)) := by rw [root_getElem?_eq 1355 (by unfold codeLen; omega)]; rfl
theorem dec_1356 : (image.code[1356]?).bind decodeInstruction = some (.base (.SLLI .x7 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 1356 (by unfold codeLen; omega)]; rfl
theorem dec_1357 : (image.code[1357]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 1357 (by unfold codeLen; omega)]; rfl
theorem dec_1358 : (image.code[1358]?).bind decodeInstruction = some (.base (.MUL .x10 .x6 .x8)) := by rw [root_getElem?_eq 1358 (by unfold codeLen; omega)]; rfl
theorem dec_1359 : (image.code[1359]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x5)) := by rw [root_getElem?_eq 1359 (by unfold codeLen; omega)]; rfl
theorem dec_1360 : (image.code[1360]?).bind decodeInstruction = some (.base (.SLLI .x10 .x10 (3 : BitVec 6))) := by rw [root_getElem?_eq 1360 (by unfold codeLen; omega)]; rfl
theorem dec_1361 : (image.code[1361]?).bind decodeInstruction = some (.base (.ADD .x10 .x19 .x10)) := by rw [root_getElem?_eq 1361 (by unfold codeLen; omega)]; rfl
theorem dec_1362 : (image.code[1362]?).bind decodeInstruction = some (.base (.LD .x11 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1362 (by unfold codeLen; omega)]; rfl
theorem dec_1363 : (image.code[1363]?).bind decodeInstruction = some (.base (.LD .x12 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1363 (by unfold codeLen; omega)]; rfl
theorem dec_1364 : (image.code[1364]?).bind decodeInstruction = some (.base (.SD .x7 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 1364 (by unfold codeLen; omega)]; rfl
theorem dec_1365 : (image.code[1365]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1365 (by unfold codeLen; omega)]; rfl
theorem dec_1366 : (image.code[1366]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1366 (by unfold codeLen; omega)]; rfl
theorem dec_1367 : (image.code[1367]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 1367 (by unfold codeLen; omega)]; rfl
theorem dec_1368 : (image.code[1368]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1368 (by unfold codeLen; omega)]; rfl
theorem dec_1369 : (image.code[1369]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 1369 (by unfold codeLen; omega)]; rfl
theorem dec_1370 : (image.code[1370]?).bind decodeInstruction = some (.base (.MUL .x28 .x6 .x28)) := by rw [root_getElem?_eq 1370 (by unfold codeLen; omega)]; rfl
theorem dec_1371 : (image.code[1371]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x28)) := by rw [root_getElem?_eq 1371 (by unfold codeLen; omega)]; rfl
theorem dec_1372 : (image.code[1372]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1372 (by unfold codeLen; omega)]; rfl
theorem dec_1373 : (image.code[1373]?).bind decodeInstruction = some (.base (.JAL .x1 (2094752 : BitVec 21))) := by rw [root_getElem?_eq 1373 (by unfold codeLen; omega)]; rfl
theorem dec_1374 : (image.code[1374]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1374 (by unfold codeLen; omega)]; rfl
theorem dec_1375 : (image.code[1375]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1375 (by unfold codeLen; omega)]; rfl
theorem dec_1376 : (image.code[1376]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (232 : BitVec 12))) := by rw [root_getElem?_eq 1376 (by unfold codeLen; omega)]; rfl
theorem dec_1377 : (image.code[1377]?).bind decodeInstruction = some (.base (.JAL .x0 (2097068 : BitVec 21))) := by rw [root_getElem?_eq 1377 (by unfold codeLen; omega)]; rfl
theorem dec_1378 : (image.code[1378]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1378 (by unfold codeLen; omega)]; rfl
theorem dec_1379 : (image.code[1379]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1379 (by unfold codeLen; omega)]; rfl
theorem dec_1380 : (image.code[1380]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1380 (by unfold codeLen; omega)]; rfl
theorem dec_1381 : (image.code[1381]?).bind decodeInstruction = some (.base (.JAL .x0 (2097036 : BitVec 21))) := by rw [root_getElem?_eq 1381 (by unfold codeLen; omega)]; rfl
theorem dec_1382 : (image.code[1382]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1382 (by unfold codeLen; omega)]; rfl
theorem dec_1383 : (image.code[1383]?).bind decodeInstruction = some (.base (.BLT .x8 .x5 (8 : BitVec 13))) := by rw [root_getElem?_eq 1383 (by unfold codeLen; omega)]; rfl
theorem dec_1384 : (image.code[1384]?).bind decodeInstruction = some (.base (.JAL .x0 (1556 : BitVec 21))) := by rw [root_getElem?_eq 1384 (by unfold codeLen; omega)]; rfl
theorem dec_1385 : (image.code[1385]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1385 (by unfold codeLen; omega)]; rfl
theorem dec_1386 : (image.code[1386]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1386 (by unfold codeLen; omega)]; rfl
theorem dec_1387 : (image.code[1387]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1387 (by unfold codeLen; omega)]; rfl
theorem dec_1388 : (image.code[1388]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (60 : BitVec 13))) := by rw [root_getElem?_eq 1388 (by unfold codeLen; omega)]; rfl
theorem dec_1389 : (image.code[1389]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (104 : BitVec 12))) := by rw [root_getElem?_eq 1389 (by unfold codeLen; omega)]; rfl
theorem dec_1390 : (image.code[1390]?).bind decodeInstruction = some (.base (.SLLI .x6 .x13 (3 : BitVec 6))) := by rw [root_getElem?_eq 1390 (by unfold codeLen; omega)]; rfl
theorem dec_1391 : (image.code[1391]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1391 (by unfold codeLen; omega)]; rfl
theorem dec_1392 : (image.code[1392]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (120 : BitVec 12))) := by rw [root_getElem?_eq 1392 (by unfold codeLen; omega)]; rfl
theorem dec_1393 : (image.code[1393]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x6)) := by rw [root_getElem?_eq 1393 (by unfold codeLen; omega)]; rfl
theorem dec_1394 : (image.code[1394]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 1394 (by unfold codeLen; omega)]; rfl
theorem dec_1395 : (image.code[1395]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1395 (by unfold codeLen; omega)]; rfl
theorem dec_1396 : (image.code[1396]?).bind decodeInstruction = some (.base (.ADD .x11 .x19 .x6)) := by rw [root_getElem?_eq 1396 (by unfold codeLen; omega)]; rfl
theorem dec_1397 : (image.code[1397]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1397 (by unfold codeLen; omega)]; rfl
theorem dec_1398 : (image.code[1398]?).bind decodeInstruction = some (.base (.JAL .x1 (2094652 : BitVec 21))) := by rw [root_getElem?_eq 1398 (by unfold codeLen; omega)]; rfl
theorem dec_1399 : (image.code[1399]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1399 (by unfold codeLen; omega)]; rfl
theorem dec_1400 : (image.code[1400]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1400 (by unfold codeLen; omega)]; rfl
theorem dec_1401 : (image.code[1401]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1401 (by unfold codeLen; omega)]; rfl
theorem dec_1402 : (image.code[1402]?).bind decodeInstruction = some (.base (.JAL .x0 (2097092 : BitVec 21))) := by rw [root_getElem?_eq 1402 (by unfold codeLen; omega)]; rfl
theorem dec_1403 : (image.code[1403]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1403 (by unfold codeLen; omega)]; rfl
theorem dec_1404 : (image.code[1404]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1404 (by unfold codeLen; omega)]; rfl
theorem dec_1405 : (image.code[1405]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 1405 (by unfold codeLen; omega)]; rfl
theorem dec_1406 : (image.code[1406]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1406 (by unfold codeLen; omega)]; rfl
theorem dec_1407 : (image.code[1407]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 1407 (by unfold codeLen; omega)]; rfl
theorem dec_1408 : (image.code[1408]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (176 : BitVec 12))) := by rw [root_getElem?_eq 1408 (by unfold codeLen; omega)]; rfl
theorem dec_1409 : (image.code[1409]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 1409 (by unfold codeLen; omega)]; rfl
theorem dec_1410 : (image.code[1410]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 1410 (by unfold codeLen; omega)]; rfl
theorem dec_1411 : (image.code[1411]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (64 : BitVec 12))) := by rw [root_getElem?_eq 1411 (by unfold codeLen; omega)]; rfl
theorem dec_1412 : (image.code[1412]?).bind decodeInstruction = some (.base (.ADDI .x16 .x0 (511 : BitVec 12))) := by rw [root_getElem?_eq 1412 (by unfold codeLen; omega)]; rfl
theorem dec_1413 : (image.code[1413]?).bind decodeInstruction = some (.base (.JAL .x0 (12 : BitVec 21))) := by rw [root_getElem?_eq 1413 (by unfold codeLen; omega)]; rfl
theorem dec_1414 : (image.code[1414]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (24 : BitVec 12))) := by rw [root_getElem?_eq 1414 (by unfold codeLen; omega)]; rfl
theorem dec_1415 : (image.code[1415]?).bind decodeInstruction = some (.base (.ADDI .x16 .x0 (191 : BitVec 12))) := by rw [root_getElem?_eq 1415 (by unfold codeLen; omega)]; rfl
theorem dec_1416 : (image.code[1416]?).bind decodeInstruction = some (.base (.JAL .x1 (2091884 : BitVec 21))) := by rw [root_getElem?_eq 1416 (by unfold codeLen; omega)]; rfl
theorem dec_1417 : (image.code[1417]?).bind decodeInstruction = some (.base (.JAL .x0 (2092896 : BitVec 21))) := by rw [root_getElem?_eq 1417 (by unfold codeLen; omega)]; rfl
theorem dec_1418 : (image.code[1418]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (16 : BitVec 12))) := by rw [root_getElem?_eq 1418 (by unfold codeLen; omega)]; rfl
theorem dec_1419 : (image.code[1419]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (56 : BitVec 12))) := by rw [root_getElem?_eq 1419 (by unfold codeLen; omega)]; rfl
theorem dec_1420 : (image.code[1420]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1420 (by unfold codeLen; omega)]; rfl
theorem dec_1421 : (image.code[1421]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1421 (by unfold codeLen; omega)]; rfl
theorem dec_1422 : (image.code[1422]?).bind decodeInstruction = some (.base (.JAL .x1 (2091828 : BitVec 21))) := by rw [root_getElem?_eq 1422 (by unfold codeLen; omega)]; rfl
theorem dec_1423 : (image.code[1423]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1423 (by unfold codeLen; omega)]; rfl
theorem dec_1424 : (image.code[1424]?).bind decodeInstruction = some (.base (.SD .x22 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1424 (by unfold codeLen; omega)]; rfl
theorem dec_1425 : (image.code[1425]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (88 : BitVec 12))) := by rw [root_getElem?_eq 1425 (by unfold codeLen; omega)]; rfl
theorem dec_1426 : (image.code[1426]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (256 : BitVec 12))) := by rw [root_getElem?_eq 1426 (by unfold codeLen; omega)]; rfl
theorem dec_1427 : (image.code[1427]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (640 : BitVec 12))) := by rw [root_getElem?_eq 1427 (by unfold codeLen; omega)]; rfl
theorem dec_1428 : (image.code[1428]?).bind decodeInstruction = some (.base (.ADDI .x12 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1428 (by unfold codeLen; omega)]; rfl
theorem dec_1429 : (image.code[1429]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 1429 (by unfold codeLen; omega)]; rfl
theorem dec_1430 : (image.code[1430]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1430 (by unfold codeLen; omega)]; rfl
theorem dec_1431 : (image.code[1431]?).bind decodeInstruction = some (.base (.ADD .x13 .x23 .x5)) := by rw [root_getElem?_eq 1431 (by unfold codeLen; omega)]; rfl
theorem dec_1432 : (image.code[1432]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1432 (by unfold codeLen; omega)]; rfl
theorem dec_1433 : (image.code[1433]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 1433 (by unfold codeLen; omega)]; rfl
theorem dec_1434 : (image.code[1434]?).bind decodeInstruction = some (.base (.JAL .x1 (2092764 : BitVec 21))) := by rw [root_getElem?_eq 1434 (by unfold codeLen; omega)]; rfl
theorem dec_1435 : (image.code[1435]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 1435 (by unfold codeLen; omega)]; rfl
theorem dec_1436 : (image.code[1436]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1436 (by unfold codeLen; omega)]; rfl
theorem dec_1437 : (image.code[1437]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (48 : BitVec 12))) := by rw [root_getElem?_eq 1437 (by unfold codeLen; omega)]; rfl
theorem dec_1438 : (image.code[1438]?).bind decodeInstruction = some (.base (.ADD .x10 .x6 .x5)) := by rw [root_getElem?_eq 1438 (by unfold codeLen; omega)]; rfl
theorem dec_1439 : (image.code[1439]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (256 : BitVec 12))) := by rw [root_getElem?_eq 1439 (by unfold codeLen; omega)]; rfl
theorem dec_1440 : (image.code[1440]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 1440 (by unfold codeLen; omega)]; rfl
theorem dec_1441 : (image.code[1441]?).bind decodeInstruction = some (.base (.JAL .x1 (2091784 : BitVec 21))) := by rw [root_getElem?_eq 1441 (by unfold codeLen; omega)]; rfl
theorem dec_1442 : (image.code[1442]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (16 : BitVec 12))) := by rw [root_getElem?_eq 1442 (by unfold codeLen; omega)]; rfl
theorem dec_1443 : (image.code[1443]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1443 (by unfold codeLen; omega)]; rfl
theorem dec_1444 : (image.code[1444]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1444 (by unfold codeLen; omega)]; rfl
theorem dec_1445 : (image.code[1445]?).bind decodeInstruction = some (.base (.JAL .x1 (2097044 : BitVec 21))) := by rw [root_getElem?_eq 1445 (by unfold codeLen; omega)]; rfl
theorem dec_1446 : (image.code[1446]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1446 (by unfold codeLen; omega)]; rfl
theorem dec_1447 : (image.code[1447]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1447 (by unfold codeLen; omega)]; rfl
theorem dec_1448 : (image.code[1448]?).bind decodeInstruction = some (.base (.JAL .x0 (2095292 : BitVec 21))) := by rw [root_getElem?_eq 1448 (by unfold codeLen; omega)]; rfl
theorem dec_1449 : (image.code[1449]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1449 (by unfold codeLen; omega)]; rfl
theorem dec_1450 : (image.code[1450]?).bind decodeInstruction = some (.base (.JAL .x1 (2097024 : BitVec 21))) := by rw [root_getElem?_eq 1450 (by unfold codeLen; omega)]; rfl
theorem dec_1451 : (image.code[1451]?).bind decodeInstruction = some (.base (.JAL .x0 (2095280 : BitVec 21))) := by rw [root_getElem?_eq 1451 (by unfold codeLen; omega)]; rfl
theorem dec_1452 : (image.code[1452]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1452 (by unfold codeLen; omega)]; rfl
theorem dec_1453 : (image.code[1453]?).bind decodeInstruction = some (.base (.JAL .x1 (2097012 : BitVec 21))) := by rw [root_getElem?_eq 1453 (by unfold codeLen; omega)]; rfl
theorem dec_1454 : (image.code[1454]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1454 (by unfold codeLen; omega)]; rfl
theorem dec_1455 : (image.code[1455]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1455 (by unfold codeLen; omega)]; rfl
theorem dec_1456 : (image.code[1456]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1456 (by unfold codeLen; omega)]; rfl
theorem dec_1457 : (image.code[1457]?).bind decodeInstruction = some (.base (.JAL .x0 (2095256 : BitVec 21))) := by rw [root_getElem?_eq 1457 (by unfold codeLen; omega)]; rfl
theorem dec_1458 : (image.code[1458]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1458 (by unfold codeLen; omega)]; rfl
theorem dec_1459 : (image.code[1459]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1459 (by unfold codeLen; omega)]; rfl
theorem dec_1460 : (image.code[1460]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x5)) := by rw [root_getElem?_eq 1460 (by unfold codeLen; omega)]; rfl
theorem dec_1461 : (image.code[1461]?).bind decodeInstruction = some (.base (.ADD .x12 .x24 .x5)) := by rw [root_getElem?_eq 1461 (by unfold codeLen; omega)]; rfl
theorem dec_1462 : (image.code[1462]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (1024 : BitVec 12))) := by rw [root_getElem?_eq 1462 (by unfold codeLen; omega)]; rfl
theorem dec_1463 : (image.code[1463]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1463 (by unfold codeLen; omega)]; rfl
theorem dec_1464 : (image.code[1464]?).bind decodeInstruction = some (.base (.JAL .x1 (2092372 : BitVec 21))) := by rw [root_getElem?_eq 1464 (by unfold codeLen; omega)]; rfl
theorem dec_1465 : (image.code[1465]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1465 (by unfold codeLen; omega)]; rfl
theorem dec_1466 : (image.code[1466]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1466 (by unfold codeLen; omega)]; rfl
theorem dec_1467 : (image.code[1467]?).bind decodeInstruction = some (.base (.ADD .x10 .x24 .x5)) := by rw [root_getElem?_eq 1467 (by unfold codeLen; omega)]; rfl
theorem dec_1468 : (image.code[1468]?).bind decodeInstruction = some (.base (.ADD .x11 .x10 .x18)) := by rw [root_getElem?_eq 1468 (by unfold codeLen; omega)]; rfl
theorem dec_1469 : (image.code[1469]?).bind decodeInstruction = some (.base (.ADDI .x12 .x22 (1064 : BitVec 12))) := by rw [root_getElem?_eq 1469 (by unfold codeLen; omega)]; rfl
theorem dec_1470 : (image.code[1470]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1470 (by unfold codeLen; omega)]; rfl
theorem dec_1471 : (image.code[1471]?).bind decodeInstruction = some (.base (.JAL .x1 (2091800 : BitVec 21))) := by rw [root_getElem?_eq 1471 (by unfold codeLen; omega)]; rfl
theorem dec_1472 : (image.code[1472]?).bind decodeInstruction = some (.base (.JAL .x0 (2095924 : BitVec 21))) := by rw [root_getElem?_eq 1472 (by unfold codeLen; omega)]; rfl
theorem dec_1473 : (image.code[1473]?).bind decodeInstruction = some (.base (.ADDI .x2 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1473 (by unfold codeLen; omega)]; rfl
theorem dec_1474 : (image.code[1474]?).bind decodeInstruction = some (.base (.ADDI .x3 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1474 (by unfold codeLen; omega)]; rfl
theorem dec_1475 : (image.code[1475]?).bind decodeInstruction = some (.base (.ADDI .x4 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1475 (by unfold codeLen; omega)]; rfl
theorem dec_1476 : (image.code[1476]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1476 (by unfold codeLen; omega)]; rfl
theorem dec_1477 : (image.code[1477]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1477 (by unfold codeLen; omega)]; rfl
theorem dec_1478 : (image.code[1478]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1478 (by unfold codeLen; omega)]; rfl
theorem dec_1479 : (image.code[1479]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1479 (by unfold codeLen; omega)]; rfl
theorem dec_1480 : (image.code[1480]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1480 (by unfold codeLen; omega)]; rfl
theorem dec_1481 : (image.code[1481]?).bind decodeInstruction = some (.base (.ADDI .x13 .x11 (64 : BitVec 12))) := by rw [root_getElem?_eq 1481 (by unfold codeLen; omega)]; rfl
theorem dec_1482 : (image.code[1482]?).bind decodeInstruction = some (.base (.BGEU .x11 .x13 (300 : BitVec 13))) := by rw [root_getElem?_eq 1482 (by unfold codeLen; omega)]; rfl
theorem dec_1483 : (image.code[1483]?).bind decodeInstruction = some (.base (.LD .x28 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1483 (by unfold codeLen; omega)]; rfl
theorem dec_1484 : (image.code[1484]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 1484 (by unfold codeLen; omega)]; rfl
theorem dec_1485 : (image.code[1485]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1485 (by unfold codeLen; omega)]; rfl
theorem dec_1486 : (image.code[1486]?).bind decodeInstruction = some (.base (.MULHU .x31 .x28 .x29)) := by rw [root_getElem?_eq 1486 (by unfold codeLen; omega)]; rfl
theorem dec_1487 : (image.code[1487]?).bind decodeInstruction = some (.base (.ADD .x2 .x2 .x30)) := by rw [root_getElem?_eq 1487 (by unfold codeLen; omega)]; rfl
theorem dec_1488 : (image.code[1488]?).bind decodeInstruction = some (.base (.SLTU .x30 .x2 .x30)) := by rw [root_getElem?_eq 1488 (by unfold codeLen; omega)]; rfl
theorem dec_1489 : (image.code[1489]?).bind decodeInstruction = some (.base (.ADD .x31 .x31 .x30)) := by rw [root_getElem?_eq 1489 (by unfold codeLen; omega)]; rfl
theorem dec_1490 : (image.code[1490]?).bind decodeInstruction = some (.base (.SD .x10 .x2 (0 : BitVec 12))) := by rw [root_getElem?_eq 1490 (by unfold codeLen; omega)]; rfl
theorem dec_1491 : (image.code[1491]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (8 : BitVec 12))) := by rw [root_getElem?_eq 1491 (by unfold codeLen; omega)]; rfl
theorem dec_1492 : (image.code[1492]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1492 (by unfold codeLen; omega)]; rfl
theorem dec_1493 : (image.code[1493]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1493 (by unfold codeLen; omega)]; rfl
theorem dec_1494 : (image.code[1494]?).bind decodeInstruction = some (.base (.ADD .x2 .x3 .x30)) := by rw [root_getElem?_eq 1494 (by unfold codeLen; omega)]; rfl
theorem dec_1495 : (image.code[1495]?).bind decodeInstruction = some (.base (.SLTU .x3 .x2 .x30)) := by rw [root_getElem?_eq 1495 (by unfold codeLen; omega)]; rfl
theorem dec_1496 : (image.code[1496]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x3)) := by rw [root_getElem?_eq 1496 (by unfold codeLen; omega)]; rfl
theorem dec_1497 : (image.code[1497]?).bind decodeInstruction = some (.base (.ADD .x2 .x2 .x31)) := by rw [root_getElem?_eq 1497 (by unfold codeLen; omega)]; rfl
theorem dec_1498 : (image.code[1498]?).bind decodeInstruction = some (.base (.SLTU .x3 .x2 .x31)) := by rw [root_getElem?_eq 1498 (by unfold codeLen; omega)]; rfl
theorem dec_1499 : (image.code[1499]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x3)) := by rw [root_getElem?_eq 1499 (by unfold codeLen; omega)]; rfl
theorem dec_1500 : (image.code[1500]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (16 : BitVec 12))) := by rw [root_getElem?_eq 1500 (by unfold codeLen; omega)]; rfl
theorem dec_1501 : (image.code[1501]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1501 (by unfold codeLen; omega)]; rfl
theorem dec_1502 : (image.code[1502]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1502 (by unfold codeLen; omega)]; rfl
theorem dec_1503 : (image.code[1503]?).bind decodeInstruction = some (.base (.ADD .x3 .x4 .x30)) := by rw [root_getElem?_eq 1503 (by unfold codeLen; omega)]; rfl
theorem dec_1504 : (image.code[1504]?).bind decodeInstruction = some (.base (.SLTU .x4 .x3 .x30)) := by rw [root_getElem?_eq 1504 (by unfold codeLen; omega)]; rfl
theorem dec_1505 : (image.code[1505]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x4)) := by rw [root_getElem?_eq 1505 (by unfold codeLen; omega)]; rfl
theorem dec_1506 : (image.code[1506]?).bind decodeInstruction = some (.base (.ADD .x3 .x3 .x31)) := by rw [root_getElem?_eq 1506 (by unfold codeLen; omega)]; rfl
theorem dec_1507 : (image.code[1507]?).bind decodeInstruction = some (.base (.SLTU .x4 .x3 .x31)) := by rw [root_getElem?_eq 1507 (by unfold codeLen; omega)]; rfl
theorem dec_1508 : (image.code[1508]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x4)) := by rw [root_getElem?_eq 1508 (by unfold codeLen; omega)]; rfl
theorem dec_1509 : (image.code[1509]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (24 : BitVec 12))) := by rw [root_getElem?_eq 1509 (by unfold codeLen; omega)]; rfl
theorem dec_1510 : (image.code[1510]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1510 (by unfold codeLen; omega)]; rfl
theorem dec_1511 : (image.code[1511]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1511 (by unfold codeLen; omega)]; rfl
theorem dec_1512 : (image.code[1512]?).bind decodeInstruction = some (.base (.ADD .x4 .x5 .x30)) := by rw [root_getElem?_eq 1512 (by unfold codeLen; omega)]; rfl
theorem dec_1513 : (image.code[1513]?).bind decodeInstruction = some (.base (.SLTU .x5 .x4 .x30)) := by rw [root_getElem?_eq 1513 (by unfold codeLen; omega)]; rfl
theorem dec_1514 : (image.code[1514]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x5)) := by rw [root_getElem?_eq 1514 (by unfold codeLen; omega)]; rfl
theorem dec_1515 : (image.code[1515]?).bind decodeInstruction = some (.base (.ADD .x4 .x4 .x31)) := by rw [root_getElem?_eq 1515 (by unfold codeLen; omega)]; rfl
theorem dec_1516 : (image.code[1516]?).bind decodeInstruction = some (.base (.SLTU .x5 .x4 .x31)) := by rw [root_getElem?_eq 1516 (by unfold codeLen; omega)]; rfl
theorem dec_1517 : (image.code[1517]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x5)) := by rw [root_getElem?_eq 1517 (by unfold codeLen; omega)]; rfl
theorem dec_1518 : (image.code[1518]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (32 : BitVec 12))) := by rw [root_getElem?_eq 1518 (by unfold codeLen; omega)]; rfl
theorem dec_1519 : (image.code[1519]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1519 (by unfold codeLen; omega)]; rfl
theorem dec_1520 : (image.code[1520]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1520 (by unfold codeLen; omega)]; rfl
theorem dec_1521 : (image.code[1521]?).bind decodeInstruction = some (.base (.ADD .x5 .x6 .x30)) := by rw [root_getElem?_eq 1521 (by unfold codeLen; omega)]; rfl
theorem dec_1522 : (image.code[1522]?).bind decodeInstruction = some (.base (.SLTU .x6 .x5 .x30)) := by rw [root_getElem?_eq 1522 (by unfold codeLen; omega)]; rfl
theorem dec_1523 : (image.code[1523]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x6)) := by rw [root_getElem?_eq 1523 (by unfold codeLen; omega)]; rfl
theorem dec_1524 : (image.code[1524]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x31)) := by rw [root_getElem?_eq 1524 (by unfold codeLen; omega)]; rfl
theorem dec_1525 : (image.code[1525]?).bind decodeInstruction = some (.base (.SLTU .x6 .x5 .x31)) := by rw [root_getElem?_eq 1525 (by unfold codeLen; omega)]; rfl
theorem dec_1526 : (image.code[1526]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x6)) := by rw [root_getElem?_eq 1526 (by unfold codeLen; omega)]; rfl
theorem dec_1527 : (image.code[1527]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (40 : BitVec 12))) := by rw [root_getElem?_eq 1527 (by unfold codeLen; omega)]; rfl
theorem dec_1528 : (image.code[1528]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1528 (by unfold codeLen; omega)]; rfl
theorem dec_1529 : (image.code[1529]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1529 (by unfold codeLen; omega)]; rfl
theorem dec_1530 : (image.code[1530]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x30)) := by rw [root_getElem?_eq 1530 (by unfold codeLen; omega)]; rfl
theorem dec_1531 : (image.code[1531]?).bind decodeInstruction = some (.base (.SLTU .x7 .x6 .x30)) := by rw [root_getElem?_eq 1531 (by unfold codeLen; omega)]; rfl
theorem dec_1532 : (image.code[1532]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x7)) := by rw [root_getElem?_eq 1532 (by unfold codeLen; omega)]; rfl
theorem dec_1533 : (image.code[1533]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x31)) := by rw [root_getElem?_eq 1533 (by unfold codeLen; omega)]; rfl
theorem dec_1534 : (image.code[1534]?).bind decodeInstruction = some (.base (.SLTU .x7 .x6 .x31)) := by rw [root_getElem?_eq 1534 (by unfold codeLen; omega)]; rfl
theorem dec_1535 : (image.code[1535]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x7)) := by rw [root_getElem?_eq 1535 (by unfold codeLen; omega)]; rfl
theorem dec_1536 : (image.code[1536]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (48 : BitVec 12))) := by rw [root_getElem?_eq 1536 (by unfold codeLen; omega)]; rfl
theorem dec_1537 : (image.code[1537]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1537 (by unfold codeLen; omega)]; rfl
theorem dec_1538 : (image.code[1538]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1538 (by unfold codeLen; omega)]; rfl
theorem dec_1539 : (image.code[1539]?).bind decodeInstruction = some (.base (.ADD .x7 .x14 .x30)) := by rw [root_getElem?_eq 1539 (by unfold codeLen; omega)]; rfl
theorem dec_1540 : (image.code[1540]?).bind decodeInstruction = some (.base (.SLTU .x14 .x7 .x30)) := by rw [root_getElem?_eq 1540 (by unfold codeLen; omega)]; rfl
theorem dec_1541 : (image.code[1541]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x14)) := by rw [root_getElem?_eq 1541 (by unfold codeLen; omega)]; rfl
theorem dec_1542 : (image.code[1542]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x31)) := by rw [root_getElem?_eq 1542 (by unfold codeLen; omega)]; rfl
theorem dec_1543 : (image.code[1543]?).bind decodeInstruction = some (.base (.SLTU .x14 .x7 .x31)) := by rw [root_getElem?_eq 1543 (by unfold codeLen; omega)]; rfl
theorem dec_1544 : (image.code[1544]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x14)) := by rw [root_getElem?_eq 1544 (by unfold codeLen; omega)]; rfl
theorem dec_1545 : (image.code[1545]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (56 : BitVec 12))) := by rw [root_getElem?_eq 1545 (by unfold codeLen; omega)]; rfl
theorem dec_1546 : (image.code[1546]?).bind decodeInstruction = some (.base (.MUL .x30 .x28 .x29)) := by rw [root_getElem?_eq 1546 (by unfold codeLen; omega)]; rfl
theorem dec_1547 : (image.code[1547]?).bind decodeInstruction = some (.base (.MULHU .x29 .x28 .x29)) := by rw [root_getElem?_eq 1547 (by unfold codeLen; omega)]; rfl
theorem dec_1548 : (image.code[1548]?).bind decodeInstruction = some (.base (.ADD .x14 .x15 .x30)) := by rw [root_getElem?_eq 1548 (by unfold codeLen; omega)]; rfl
theorem dec_1549 : (image.code[1549]?).bind decodeInstruction = some (.base (.SLTU .x15 .x14 .x30)) := by rw [root_getElem?_eq 1549 (by unfold codeLen; omega)]; rfl
theorem dec_1550 : (image.code[1550]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x15)) := by rw [root_getElem?_eq 1550 (by unfold codeLen; omega)]; rfl
theorem dec_1551 : (image.code[1551]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x31)) := by rw [root_getElem?_eq 1551 (by unfold codeLen; omega)]; rfl
theorem dec_1552 : (image.code[1552]?).bind decodeInstruction = some (.base (.SLTU .x15 .x14 .x31)) := by rw [root_getElem?_eq 1552 (by unfold codeLen; omega)]; rfl
theorem dec_1553 : (image.code[1553]?).bind decodeInstruction = some (.base (.ADD .x15 .x29 .x15)) := by rw [root_getElem?_eq 1553 (by unfold codeLen; omega)]; rfl
theorem dec_1554 : (image.code[1554]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 1554 (by unfold codeLen; omega)]; rfl
theorem dec_1555 : (image.code[1555]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (8 : BitVec 12))) := by rw [root_getElem?_eq 1555 (by unfold codeLen; omega)]; rfl
theorem dec_1556 : (image.code[1556]?).bind decodeInstruction = some (.base (.JAL .x0 (2096856 : BitVec 21))) := by rw [root_getElem?_eq 1556 (by unfold codeLen; omega)]; rfl
theorem dec_1557 : (image.code[1557]?).bind decodeInstruction = some (.base (.BGE .x28 .x0 (172 : BitVec 13))) := by rw [root_getElem?_eq 1557 (by unfold codeLen; omega)]; rfl
theorem dec_1558 : (image.code[1558]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 1558 (by unfold codeLen; omega)]; rfl
theorem dec_1559 : (image.code[1559]?).bind decodeInstruction = some (.base (.SLTU .x31 .x2 .x29)) := by rw [root_getElem?_eq 1559 (by unfold codeLen; omega)]; rfl
theorem dec_1560 : (image.code[1560]?).bind decodeInstruction = some (.base (.SUB .x2 .x2 .x29)) := by rw [root_getElem?_eq 1560 (by unfold codeLen; omega)]; rfl
theorem dec_1561 : (image.code[1561]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (8 : BitVec 12))) := by rw [root_getElem?_eq 1561 (by unfold codeLen; omega)]; rfl
theorem dec_1562 : (image.code[1562]?).bind decodeInstruction = some (.base (.SLTU .x30 .x3 .x29)) := by rw [root_getElem?_eq 1562 (by unfold codeLen; omega)]; rfl
theorem dec_1563 : (image.code[1563]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x29)) := by rw [root_getElem?_eq 1563 (by unfold codeLen; omega)]; rfl
theorem dec_1564 : (image.code[1564]?).bind decodeInstruction = some (.base (.SLTU .x29 .x3 .x31)) := by rw [root_getElem?_eq 1564 (by unfold codeLen; omega)]; rfl
theorem dec_1565 : (image.code[1565]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x31)) := by rw [root_getElem?_eq 1565 (by unfold codeLen; omega)]; rfl
theorem dec_1566 : (image.code[1566]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1566 (by unfold codeLen; omega)]; rfl
theorem dec_1567 : (image.code[1567]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (16 : BitVec 12))) := by rw [root_getElem?_eq 1567 (by unfold codeLen; omega)]; rfl
theorem dec_1568 : (image.code[1568]?).bind decodeInstruction = some (.base (.SLTU .x30 .x4 .x29)) := by rw [root_getElem?_eq 1568 (by unfold codeLen; omega)]; rfl
theorem dec_1569 : (image.code[1569]?).bind decodeInstruction = some (.base (.SUB .x4 .x4 .x29)) := by rw [root_getElem?_eq 1569 (by unfold codeLen; omega)]; rfl
theorem dec_1570 : (image.code[1570]?).bind decodeInstruction = some (.base (.SLTU .x29 .x4 .x31)) := by rw [root_getElem?_eq 1570 (by unfold codeLen; omega)]; rfl
theorem dec_1571 : (image.code[1571]?).bind decodeInstruction = some (.base (.SUB .x4 .x4 .x31)) := by rw [root_getElem?_eq 1571 (by unfold codeLen; omega)]; rfl
theorem dec_1572 : (image.code[1572]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1572 (by unfold codeLen; omega)]; rfl
theorem dec_1573 : (image.code[1573]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (24 : BitVec 12))) := by rw [root_getElem?_eq 1573 (by unfold codeLen; omega)]; rfl
theorem dec_1574 : (image.code[1574]?).bind decodeInstruction = some (.base (.SLTU .x30 .x5 .x29)) := by rw [root_getElem?_eq 1574 (by unfold codeLen; omega)]; rfl
theorem dec_1575 : (image.code[1575]?).bind decodeInstruction = some (.base (.SUB .x5 .x5 .x29)) := by rw [root_getElem?_eq 1575 (by unfold codeLen; omega)]; rfl
theorem dec_1576 : (image.code[1576]?).bind decodeInstruction = some (.base (.SLTU .x29 .x5 .x31)) := by rw [root_getElem?_eq 1576 (by unfold codeLen; omega)]; rfl
theorem dec_1577 : (image.code[1577]?).bind decodeInstruction = some (.base (.SUB .x5 .x5 .x31)) := by rw [root_getElem?_eq 1577 (by unfold codeLen; omega)]; rfl
theorem dec_1578 : (image.code[1578]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1578 (by unfold codeLen; omega)]; rfl
theorem dec_1579 : (image.code[1579]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (32 : BitVec 12))) := by rw [root_getElem?_eq 1579 (by unfold codeLen; omega)]; rfl
theorem dec_1580 : (image.code[1580]?).bind decodeInstruction = some (.base (.SLTU .x30 .x6 .x29)) := by rw [root_getElem?_eq 1580 (by unfold codeLen; omega)]; rfl
theorem dec_1581 : (image.code[1581]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x29)) := by rw [root_getElem?_eq 1581 (by unfold codeLen; omega)]; rfl
theorem dec_1582 : (image.code[1582]?).bind decodeInstruction = some (.base (.SLTU .x29 .x6 .x31)) := by rw [root_getElem?_eq 1582 (by unfold codeLen; omega)]; rfl
theorem dec_1583 : (image.code[1583]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x31)) := by rw [root_getElem?_eq 1583 (by unfold codeLen; omega)]; rfl
theorem dec_1584 : (image.code[1584]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1584 (by unfold codeLen; omega)]; rfl
theorem dec_1585 : (image.code[1585]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (40 : BitVec 12))) := by rw [root_getElem?_eq 1585 (by unfold codeLen; omega)]; rfl
theorem dec_1586 : (image.code[1586]?).bind decodeInstruction = some (.base (.SLTU .x30 .x7 .x29)) := by rw [root_getElem?_eq 1586 (by unfold codeLen; omega)]; rfl
theorem dec_1587 : (image.code[1587]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x29)) := by rw [root_getElem?_eq 1587 (by unfold codeLen; omega)]; rfl
theorem dec_1588 : (image.code[1588]?).bind decodeInstruction = some (.base (.SLTU .x29 .x7 .x31)) := by rw [root_getElem?_eq 1588 (by unfold codeLen; omega)]; rfl
theorem dec_1589 : (image.code[1589]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x31)) := by rw [root_getElem?_eq 1589 (by unfold codeLen; omega)]; rfl
theorem dec_1590 : (image.code[1590]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1590 (by unfold codeLen; omega)]; rfl
theorem dec_1591 : (image.code[1591]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (48 : BitVec 12))) := by rw [root_getElem?_eq 1591 (by unfold codeLen; omega)]; rfl
theorem dec_1592 : (image.code[1592]?).bind decodeInstruction = some (.base (.SLTU .x30 .x14 .x29)) := by rw [root_getElem?_eq 1592 (by unfold codeLen; omega)]; rfl
theorem dec_1593 : (image.code[1593]?).bind decodeInstruction = some (.base (.SUB .x14 .x14 .x29)) := by rw [root_getElem?_eq 1593 (by unfold codeLen; omega)]; rfl
theorem dec_1594 : (image.code[1594]?).bind decodeInstruction = some (.base (.SLTU .x29 .x14 .x31)) := by rw [root_getElem?_eq 1594 (by unfold codeLen; omega)]; rfl
theorem dec_1595 : (image.code[1595]?).bind decodeInstruction = some (.base (.SUB .x14 .x14 .x31)) := by rw [root_getElem?_eq 1595 (by unfold codeLen; omega)]; rfl
theorem dec_1596 : (image.code[1596]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1596 (by unfold codeLen; omega)]; rfl
theorem dec_1597 : (image.code[1597]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (56 : BitVec 12))) := by rw [root_getElem?_eq 1597 (by unfold codeLen; omega)]; rfl
theorem dec_1598 : (image.code[1598]?).bind decodeInstruction = some (.base (.SUB .x15 .x15 .x29)) := by rw [root_getElem?_eq 1598 (by unfold codeLen; omega)]; rfl
theorem dec_1599 : (image.code[1599]?).bind decodeInstruction = some (.base (.SUB .x15 .x15 .x31)) := by rw [root_getElem?_eq 1599 (by unfold codeLen; omega)]; rfl
theorem dec_1600 : (image.code[1600]?).bind decodeInstruction = some (.base (.LD .x29 .x12 (56 : BitVec 12))) := by rw [root_getElem?_eq 1600 (by unfold codeLen; omega)]; rfl
theorem dec_1601 : (image.code[1601]?).bind decodeInstruction = some (.base (.BGE .x29 .x0 (172 : BitVec 13))) := by rw [root_getElem?_eq 1601 (by unfold codeLen; omega)]; rfl
theorem dec_1602 : (image.code[1602]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4032 : BitVec 12))) := by rw [root_getElem?_eq 1602 (by unfold codeLen; omega)]; rfl
theorem dec_1603 : (image.code[1603]?).bind decodeInstruction = some (.base (.SLTU .x31 .x2 .x29)) := by rw [root_getElem?_eq 1603 (by unfold codeLen; omega)]; rfl
theorem dec_1604 : (image.code[1604]?).bind decodeInstruction = some (.base (.SUB .x2 .x2 .x29)) := by rw [root_getElem?_eq 1604 (by unfold codeLen; omega)]; rfl
theorem dec_1605 : (image.code[1605]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4040 : BitVec 12))) := by rw [root_getElem?_eq 1605 (by unfold codeLen; omega)]; rfl
theorem dec_1606 : (image.code[1606]?).bind decodeInstruction = some (.base (.SLTU .x30 .x3 .x29)) := by rw [root_getElem?_eq 1606 (by unfold codeLen; omega)]; rfl
theorem dec_1607 : (image.code[1607]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x29)) := by rw [root_getElem?_eq 1607 (by unfold codeLen; omega)]; rfl
theorem dec_1608 : (image.code[1608]?).bind decodeInstruction = some (.base (.SLTU .x29 .x3 .x31)) := by rw [root_getElem?_eq 1608 (by unfold codeLen; omega)]; rfl
theorem dec_1609 : (image.code[1609]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x31)) := by rw [root_getElem?_eq 1609 (by unfold codeLen; omega)]; rfl
theorem dec_1610 : (image.code[1610]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1610 (by unfold codeLen; omega)]; rfl
theorem dec_1611 : (image.code[1611]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4048 : BitVec 12))) := by rw [root_getElem?_eq 1611 (by unfold codeLen; omega)]; rfl
theorem dec_1612 : (image.code[1612]?).bind decodeInstruction = some (.base (.SLTU .x30 .x4 .x29)) := by rw [root_getElem?_eq 1612 (by unfold codeLen; omega)]; rfl
theorem dec_1613 : (image.code[1613]?).bind decodeInstruction = some (.base (.SUB .x4 .x4 .x29)) := by rw [root_getElem?_eq 1613 (by unfold codeLen; omega)]; rfl
theorem dec_1614 : (image.code[1614]?).bind decodeInstruction = some (.base (.SLTU .x29 .x4 .x31)) := by rw [root_getElem?_eq 1614 (by unfold codeLen; omega)]; rfl
theorem dec_1615 : (image.code[1615]?).bind decodeInstruction = some (.base (.SUB .x4 .x4 .x31)) := by rw [root_getElem?_eq 1615 (by unfold codeLen; omega)]; rfl
theorem dec_1616 : (image.code[1616]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1616 (by unfold codeLen; omega)]; rfl
theorem dec_1617 : (image.code[1617]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4056 : BitVec 12))) := by rw [root_getElem?_eq 1617 (by unfold codeLen; omega)]; rfl
theorem dec_1618 : (image.code[1618]?).bind decodeInstruction = some (.base (.SLTU .x30 .x5 .x29)) := by rw [root_getElem?_eq 1618 (by unfold codeLen; omega)]; rfl
theorem dec_1619 : (image.code[1619]?).bind decodeInstruction = some (.base (.SUB .x5 .x5 .x29)) := by rw [root_getElem?_eq 1619 (by unfold codeLen; omega)]; rfl
theorem dec_1620 : (image.code[1620]?).bind decodeInstruction = some (.base (.SLTU .x29 .x5 .x31)) := by rw [root_getElem?_eq 1620 (by unfold codeLen; omega)]; rfl
theorem dec_1621 : (image.code[1621]?).bind decodeInstruction = some (.base (.SUB .x5 .x5 .x31)) := by rw [root_getElem?_eq 1621 (by unfold codeLen; omega)]; rfl
theorem dec_1622 : (image.code[1622]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1622 (by unfold codeLen; omega)]; rfl
theorem dec_1623 : (image.code[1623]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4064 : BitVec 12))) := by rw [root_getElem?_eq 1623 (by unfold codeLen; omega)]; rfl
theorem dec_1624 : (image.code[1624]?).bind decodeInstruction = some (.base (.SLTU .x30 .x6 .x29)) := by rw [root_getElem?_eq 1624 (by unfold codeLen; omega)]; rfl
theorem dec_1625 : (image.code[1625]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x29)) := by rw [root_getElem?_eq 1625 (by unfold codeLen; omega)]; rfl
theorem dec_1626 : (image.code[1626]?).bind decodeInstruction = some (.base (.SLTU .x29 .x6 .x31)) := by rw [root_getElem?_eq 1626 (by unfold codeLen; omega)]; rfl
theorem dec_1627 : (image.code[1627]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x31)) := by rw [root_getElem?_eq 1627 (by unfold codeLen; omega)]; rfl
theorem dec_1628 : (image.code[1628]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1628 (by unfold codeLen; omega)]; rfl
theorem dec_1629 : (image.code[1629]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4072 : BitVec 12))) := by rw [root_getElem?_eq 1629 (by unfold codeLen; omega)]; rfl
theorem dec_1630 : (image.code[1630]?).bind decodeInstruction = some (.base (.SLTU .x30 .x7 .x29)) := by rw [root_getElem?_eq 1630 (by unfold codeLen; omega)]; rfl
theorem dec_1631 : (image.code[1631]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x29)) := by rw [root_getElem?_eq 1631 (by unfold codeLen; omega)]; rfl
theorem dec_1632 : (image.code[1632]?).bind decodeInstruction = some (.base (.SLTU .x29 .x7 .x31)) := by rw [root_getElem?_eq 1632 (by unfold codeLen; omega)]; rfl
theorem dec_1633 : (image.code[1633]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x31)) := by rw [root_getElem?_eq 1633 (by unfold codeLen; omega)]; rfl
theorem dec_1634 : (image.code[1634]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1634 (by unfold codeLen; omega)]; rfl
theorem dec_1635 : (image.code[1635]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4080 : BitVec 12))) := by rw [root_getElem?_eq 1635 (by unfold codeLen; omega)]; rfl
theorem dec_1636 : (image.code[1636]?).bind decodeInstruction = some (.base (.SLTU .x30 .x14 .x29)) := by rw [root_getElem?_eq 1636 (by unfold codeLen; omega)]; rfl
theorem dec_1637 : (image.code[1637]?).bind decodeInstruction = some (.base (.SUB .x14 .x14 .x29)) := by rw [root_getElem?_eq 1637 (by unfold codeLen; omega)]; rfl
theorem dec_1638 : (image.code[1638]?).bind decodeInstruction = some (.base (.SLTU .x29 .x14 .x31)) := by rw [root_getElem?_eq 1638 (by unfold codeLen; omega)]; rfl
theorem dec_1639 : (image.code[1639]?).bind decodeInstruction = some (.base (.SUB .x14 .x14 .x31)) := by rw [root_getElem?_eq 1639 (by unfold codeLen; omega)]; rfl
theorem dec_1640 : (image.code[1640]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x29)) := by rw [root_getElem?_eq 1640 (by unfold codeLen; omega)]; rfl
theorem dec_1641 : (image.code[1641]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (4088 : BitVec 12))) := by rw [root_getElem?_eq 1641 (by unfold codeLen; omega)]; rfl
theorem dec_1642 : (image.code[1642]?).bind decodeInstruction = some (.base (.SUB .x15 .x15 .x29)) := by rw [root_getElem?_eq 1642 (by unfold codeLen; omega)]; rfl
theorem dec_1643 : (image.code[1643]?).bind decodeInstruction = some (.base (.SUB .x15 .x15 .x31)) := by rw [root_getElem?_eq 1643 (by unfold codeLen; omega)]; rfl
theorem dec_1644 : (image.code[1644]?).bind decodeInstruction = some (.base (.SD .x10 .x2 (0 : BitVec 12))) := by rw [root_getElem?_eq 1644 (by unfold codeLen; omega)]; rfl
theorem dec_1645 : (image.code[1645]?).bind decodeInstruction = some (.base (.SD .x10 .x3 (8 : BitVec 12))) := by rw [root_getElem?_eq 1645 (by unfold codeLen; omega)]; rfl
theorem dec_1646 : (image.code[1646]?).bind decodeInstruction = some (.base (.SD .x10 .x4 (16 : BitVec 12))) := by rw [root_getElem?_eq 1646 (by unfold codeLen; omega)]; rfl
theorem dec_1647 : (image.code[1647]?).bind decodeInstruction = some (.base (.SD .x10 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1647 (by unfold codeLen; omega)]; rfl
theorem dec_1648 : (image.code[1648]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1648 (by unfold codeLen; omega)]; rfl
theorem dec_1649 : (image.code[1649]?).bind decodeInstruction = some (.base (.SD .x10 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 1649 (by unfold codeLen; omega)]; rfl
theorem dec_1650 : (image.code[1650]?).bind decodeInstruction = some (.base (.SD .x10 .x14 (48 : BitVec 12))) := by rw [root_getElem?_eq 1650 (by unfold codeLen; omega)]; rfl
theorem dec_1651 : (image.code[1651]?).bind decodeInstruction = some (.base (.SD .x10 .x15 (56 : BitVec 12))) := by rw [root_getElem?_eq 1651 (by unfold codeLen; omega)]; rfl
theorem dec_1652 : (image.code[1652]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1652 (by unfold codeLen; omega)]; rfl
theorem dec_1653 : (image.code[1653]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1653 (by unfold codeLen; omega)]; rfl
theorem dec_1654 : (image.code[1654]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1654 (by unfold codeLen; omega)]; rfl
theorem dec_1655 : (image.code[1655]?).bind decodeInstruction = some (.base (.ADD .x11 .x19 .x6)) := by rw [root_getElem?_eq 1655 (by unfold codeLen; omega)]; rfl
theorem dec_1656 : (image.code[1656]?).bind decodeInstruction = some (.base (.ADD .x5 .x11 .x27)) := by rw [root_getElem?_eq 1656 (by unfold codeLen; omega)]; rfl
theorem dec_1657 : (image.code[1657]?).bind decodeInstruction = some (.base (.ADDI .x10 .x20 (0 : BitVec 12))) := by rw [root_getElem?_eq 1657 (by unfold codeLen; omega)]; rfl
theorem dec_1658 : (image.code[1658]?).bind decodeInstruction = some (.base (.LD .x12 .x22 (256 : BitVec 12))) := by rw [root_getElem?_eq 1658 (by unfold codeLen; omega)]; rfl
theorem dec_1659 : (image.code[1659]?).bind decodeInstruction = some (.base (.LD .x13 .x22 (264 : BitVec 12))) := by rw [root_getElem?_eq 1659 (by unfold codeLen; omega)]; rfl
theorem dec_1660 : (image.code[1660]?).bind decodeInstruction = some (.base (.LD .x14 .x22 (272 : BitVec 12))) := by rw [root_getElem?_eq 1660 (by unfold codeLen; omega)]; rfl
theorem dec_1661 : (image.code[1661]?).bind decodeInstruction = some (.base (.LD .x4 .x22 (280 : BitVec 12))) := by rw [root_getElem?_eq 1661 (by unfold codeLen; omega)]; rfl
theorem dec_1662 : (image.code[1662]?).bind decodeInstruction = some (.base (.BGEU .x11 .x5 (5928 : BitVec 13))) := by rw [root_getElem?_eq 1662 (by unfold codeLen; omega)]; rfl
theorem dec_1663 : (image.code[1663]?).bind decodeInstruction = some (.base (.LD .x15 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1663 (by unfold codeLen; omega)]; rfl
theorem dec_1664 : (image.code[1664]?).bind decodeInstruction = some (.base (.MUL .x16 .x12 .x15)) := by rw [root_getElem?_eq 1664 (by unfold codeLen; omega)]; rfl
theorem dec_1665 : (image.code[1665]?).bind decodeInstruction = some (.base (.MULHU .x17 .x12 .x15)) := by rw [root_getElem?_eq 1665 (by unfold codeLen; omega)]; rfl
theorem dec_1666 : (image.code[1666]?).bind decodeInstruction = some (.base (.MUL .x28 .x13 .x15)) := by rw [root_getElem?_eq 1666 (by unfold codeLen; omega)]; rfl
theorem dec_1667 : (image.code[1667]?).bind decodeInstruction = some (.base (.MULHU .x29 .x13 .x15)) := by rw [root_getElem?_eq 1667 (by unfold codeLen; omega)]; rfl
theorem dec_1668 : (image.code[1668]?).bind decodeInstruction = some (.base (.MUL .x30 .x14 .x15)) := by rw [root_getElem?_eq 1668 (by unfold codeLen; omega)]; rfl
theorem dec_1669 : (image.code[1669]?).bind decodeInstruction = some (.base (.MULHU .x2 .x14 .x15)) := by rw [root_getElem?_eq 1669 (by unfold codeLen; omega)]; rfl
theorem dec_1670 : (image.code[1670]?).bind decodeInstruction = some (.base (.MUL .x3 .x4 .x15)) := by rw [root_getElem?_eq 1670 (by unfold codeLen; omega)]; rfl
theorem dec_1671 : (image.code[1671]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x17)) := by rw [root_getElem?_eq 1671 (by unfold codeLen; omega)]; rfl
theorem dec_1672 : (image.code[1672]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x17)) := by rw [root_getElem?_eq 1672 (by unfold codeLen; omega)]; rfl
theorem dec_1673 : (image.code[1673]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 1673 (by unfold codeLen; omega)]; rfl
theorem dec_1674 : (image.code[1674]?).bind decodeInstruction = some (.base (.SLTU .x17 .x30 .x29)) := by rw [root_getElem?_eq 1674 (by unfold codeLen; omega)]; rfl
theorem dec_1675 : (image.code[1675]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x31)) := by rw [root_getElem?_eq 1675 (by unfold codeLen; omega)]; rfl
theorem dec_1676 : (image.code[1676]?).bind decodeInstruction = some (.base (.SLTU .x29 .x30 .x31)) := by rw [root_getElem?_eq 1676 (by unfold codeLen; omega)]; rfl
theorem dec_1677 : (image.code[1677]?).bind decodeInstruction = some (.base (.ADD .x3 .x3 .x2)) := by rw [root_getElem?_eq 1677 (by unfold codeLen; omega)]; rfl
theorem dec_1678 : (image.code[1678]?).bind decodeInstruction = some (.base (.ADD .x3 .x3 .x17)) := by rw [root_getElem?_eq 1678 (by unfold codeLen; omega)]; rfl
theorem dec_1679 : (image.code[1679]?).bind decodeInstruction = some (.base (.ADD .x3 .x3 .x29)) := by rw [root_getElem?_eq 1679 (by unfold codeLen; omega)]; rfl
theorem dec_1680 : (image.code[1680]?).bind decodeInstruction = some (.base (.SRAI .x15 .x15 (63 : BitVec 6))) := by rw [root_getElem?_eq 1680 (by unfold codeLen; omega)]; rfl
theorem dec_1681 : (image.code[1681]?).bind decodeInstruction = some (.base (.AND .x17 .x12 .x15)) := by rw [root_getElem?_eq 1681 (by unfold codeLen; omega)]; rfl
theorem dec_1682 : (image.code[1682]?).bind decodeInstruction = some (.base (.AND .x29 .x13 .x15)) := by rw [root_getElem?_eq 1682 (by unfold codeLen; omega)]; rfl
theorem dec_1683 : (image.code[1683]?).bind decodeInstruction = some (.base (.AND .x2 .x14 .x15)) := by rw [root_getElem?_eq 1683 (by unfold codeLen; omega)]; rfl
theorem dec_1684 : (image.code[1684]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x17)) := by rw [root_getElem?_eq 1684 (by unfold codeLen; omega)]; rfl
theorem dec_1685 : (image.code[1685]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x17)) := by rw [root_getElem?_eq 1685 (by unfold codeLen; omega)]; rfl
theorem dec_1686 : (image.code[1686]?).bind decodeInstruction = some (.base (.SLTU .x17 .x30 .x29)) := by rw [root_getElem?_eq 1686 (by unfold codeLen; omega)]; rfl
theorem dec_1687 : (image.code[1687]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x29)) := by rw [root_getElem?_eq 1687 (by unfold codeLen; omega)]; rfl
theorem dec_1688 : (image.code[1688]?).bind decodeInstruction = some (.base (.SLTU .x29 .x30 .x31)) := by rw [root_getElem?_eq 1688 (by unfold codeLen; omega)]; rfl
theorem dec_1689 : (image.code[1689]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x31)) := by rw [root_getElem?_eq 1689 (by unfold codeLen; omega)]; rfl
theorem dec_1690 : (image.code[1690]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x2)) := by rw [root_getElem?_eq 1690 (by unfold codeLen; omega)]; rfl
theorem dec_1691 : (image.code[1691]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x17)) := by rw [root_getElem?_eq 1691 (by unfold codeLen; omega)]; rfl
theorem dec_1692 : (image.code[1692]?).bind decodeInstruction = some (.base (.SUB .x3 .x3 .x29)) := by rw [root_getElem?_eq 1692 (by unfold codeLen; omega)]; rfl
theorem dec_1693 : (image.code[1693]?).bind decodeInstruction = some (.base (.LD .x6 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1693 (by unfold codeLen; omega)]; rfl
theorem dec_1694 : (image.code[1694]?).bind decodeInstruction = some (.base (.LD .x7 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 1694 (by unfold codeLen; omega)]; rfl
theorem dec_1695 : (image.code[1695]?).bind decodeInstruction = some (.base (.LD .x15 .x10 (16 : BitVec 12))) := by rw [root_getElem?_eq 1695 (by unfold codeLen; omega)]; rfl
theorem dec_1696 : (image.code[1696]?).bind decodeInstruction = some (.base (.LD .x2 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 1696 (by unfold codeLen; omega)]; rfl
theorem dec_1697 : (image.code[1697]?).bind decodeInstruction = some (.base (.SLTU .x31 .x6 .x16)) := by rw [root_getElem?_eq 1697 (by unfold codeLen; omega)]; rfl
theorem dec_1698 : (image.code[1698]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x16)) := by rw [root_getElem?_eq 1698 (by unfold codeLen; omega)]; rfl
theorem dec_1699 : (image.code[1699]?).bind decodeInstruction = some (.base (.SLTU .x17 .x7 .x28)) := by rw [root_getElem?_eq 1699 (by unfold codeLen; omega)]; rfl
theorem dec_1700 : (image.code[1700]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x28)) := by rw [root_getElem?_eq 1700 (by unfold codeLen; omega)]; rfl
theorem dec_1701 : (image.code[1701]?).bind decodeInstruction = some (.base (.SLTU .x29 .x7 .x31)) := by rw [root_getElem?_eq 1701 (by unfold codeLen; omega)]; rfl
theorem dec_1702 : (image.code[1702]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x31)) := by rw [root_getElem?_eq 1702 (by unfold codeLen; omega)]; rfl
theorem dec_1703 : (image.code[1703]?).bind decodeInstruction = some (.base (.ADD .x31 .x17 .x29)) := by rw [root_getElem?_eq 1703 (by unfold codeLen; omega)]; rfl
theorem dec_1704 : (image.code[1704]?).bind decodeInstruction = some (.base (.SLTU .x17 .x15 .x30)) := by rw [root_getElem?_eq 1704 (by unfold codeLen; omega)]; rfl
theorem dec_1705 : (image.code[1705]?).bind decodeInstruction = some (.base (.SUB .x15 .x15 .x30)) := by rw [root_getElem?_eq 1705 (by unfold codeLen; omega)]; rfl
theorem dec_1706 : (image.code[1706]?).bind decodeInstruction = some (.base (.SLTU .x29 .x15 .x31)) := by rw [root_getElem?_eq 1706 (by unfold codeLen; omega)]; rfl
theorem dec_1707 : (image.code[1707]?).bind decodeInstruction = some (.base (.SUB .x15 .x15 .x31)) := by rw [root_getElem?_eq 1707 (by unfold codeLen; omega)]; rfl
theorem dec_1708 : (image.code[1708]?).bind decodeInstruction = some (.base (.ADD .x31 .x17 .x29)) := by rw [root_getElem?_eq 1708 (by unfold codeLen; omega)]; rfl
theorem dec_1709 : (image.code[1709]?).bind decodeInstruction = some (.base (.SUB .x2 .x2 .x3)) := by rw [root_getElem?_eq 1709 (by unfold codeLen; omega)]; rfl
theorem dec_1710 : (image.code[1710]?).bind decodeInstruction = some (.base (.SUB .x2 .x2 .x31)) := by rw [root_getElem?_eq 1710 (by unfold codeLen; omega)]; rfl
theorem dec_1711 : (image.code[1711]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1711 (by unfold codeLen; omega)]; rfl
theorem dec_1712 : (image.code[1712]?).bind decodeInstruction = some (.base (.SD .x10 .x7 (8 : BitVec 12))) := by rw [root_getElem?_eq 1712 (by unfold codeLen; omega)]; rfl
theorem dec_1713 : (image.code[1713]?).bind decodeInstruction = some (.base (.SD .x10 .x15 (16 : BitVec 12))) := by rw [root_getElem?_eq 1713 (by unfold codeLen; omega)]; rfl
theorem dec_1714 : (image.code[1714]?).bind decodeInstruction = some (.base (.SD .x10 .x2 (24 : BitVec 12))) := by rw [root_getElem?_eq 1714 (by unfold codeLen; omega)]; rfl
theorem dec_1715 : (image.code[1715]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (8 : BitVec 12))) := by rw [root_getElem?_eq 1715 (by unfold codeLen; omega)]; rfl
theorem dec_1716 : (image.code[1716]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (32 : BitVec 12))) := by rw [root_getElem?_eq 1716 (by unfold codeLen; omega)]; rfl
theorem dec_1717 : (image.code[1717]?).bind decodeInstruction = some (.base (.JAL .x0 (2096932 : BitVec 21))) := by rw [root_getElem?_eq 1717 (by unfold codeLen; omega)]; rfl
theorem dec_1718 : (image.code[1718]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1718 (by unfold codeLen; omega)]; rfl
theorem dec_1719 : (image.code[1719]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1719 (by unfold codeLen; omega)]; rfl
theorem dec_1720 : (image.code[1720]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1720 (by unfold codeLen; omega)]; rfl
theorem dec_1721 : (image.code[1721]?).bind decodeInstruction = some (.base (.SRLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1721 (by unfold codeLen; omega)]; rfl
theorem dec_1722 : (image.code[1722]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (8 : BitVec 12))) := by rw [root_getElem?_eq 1722 (by unfold codeLen; omega)]; rfl
theorem dec_1723 : (image.code[1723]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1723 (by unfold codeLen; omega)]; rfl
theorem dec_1724 : (image.code[1724]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1724 (by unfold codeLen; omega)]; rfl
theorem dec_1725 : (image.code[1725]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 1725 (by unfold codeLen; omega)]; rfl
theorem dec_1726 : (image.code[1726]?).bind decodeInstruction = some (.base (.SRLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1726 (by unfold codeLen; omega)]; rfl
theorem dec_1727 : (image.code[1727]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (16 : BitVec 12))) := by rw [root_getElem?_eq 1727 (by unfold codeLen; omega)]; rfl
theorem dec_1728 : (image.code[1728]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1728 (by unfold codeLen; omega)]; rfl
theorem dec_1729 : (image.code[1729]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1729 (by unfold codeLen; omega)]; rfl
theorem dec_1730 : (image.code[1730]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 1730 (by unfold codeLen; omega)]; rfl
theorem dec_1731 : (image.code[1731]?).bind decodeInstruction = some (.base (.SRLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1731 (by unfold codeLen; omega)]; rfl
theorem dec_1732 : (image.code[1732]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (24 : BitVec 12))) := by rw [root_getElem?_eq 1732 (by unfold codeLen; omega)]; rfl
theorem dec_1733 : (image.code[1733]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1733 (by unfold codeLen; omega)]; rfl
theorem dec_1734 : (image.code[1734]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1734 (by unfold codeLen; omega)]; rfl
theorem dec_1735 : (image.code[1735]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1735 (by unfold codeLen; omega)]; rfl
theorem dec_1736 : (image.code[1736]?).bind decodeInstruction = some (.base (.SRLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1736 (by unfold codeLen; omega)]; rfl
theorem dec_1737 : (image.code[1737]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 1737 (by unfold codeLen; omega)]; rfl
theorem dec_1738 : (image.code[1738]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1738 (by unfold codeLen; omega)]; rfl
theorem dec_1739 : (image.code[1739]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1739 (by unfold codeLen; omega)]; rfl
theorem dec_1740 : (image.code[1740]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1740 (by unfold codeLen; omega)]; rfl
theorem dec_1741 : (image.code[1741]?).bind decodeInstruction = some (.base (.SRAI .x6 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1741 (by unfold codeLen; omega)]; rfl
theorem dec_1742 : (image.code[1742]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 1742 (by unfold codeLen; omega)]; rfl
theorem dec_1743 : (image.code[1743]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (48 : BitVec 12))) := by rw [root_getElem?_eq 1743 (by unfold codeLen; omega)]; rfl
theorem dec_1744 : (image.code[1744]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (56 : BitVec 12))) := by rw [root_getElem?_eq 1744 (by unfold codeLen; omega)]; rfl
theorem dec_1745 : (image.code[1745]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1745 (by unfold codeLen; omega)]; rfl
theorem dec_1746 : (image.code[1746]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1746 (by unfold codeLen; omega)]; rfl
theorem dec_1747 : (image.code[1747]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1747 (by unfold codeLen; omega)]; rfl
theorem dec_1748 : (image.code[1748]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (8 : BitVec 12))) := by rw [root_getElem?_eq 1748 (by unfold codeLen; omega)]; rfl
theorem dec_1749 : (image.code[1749]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1749 (by unfold codeLen; omega)]; rfl
theorem dec_1750 : (image.code[1750]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1750 (by unfold codeLen; omega)]; rfl
theorem dec_1751 : (image.code[1751]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1751 (by unfold codeLen; omega)]; rfl
theorem dec_1752 : (image.code[1752]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1752 (by unfold codeLen; omega)]; rfl
theorem dec_1753 : (image.code[1753]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (16 : BitVec 12))) := by rw [root_getElem?_eq 1753 (by unfold codeLen; omega)]; rfl
theorem dec_1754 : (image.code[1754]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1754 (by unfold codeLen; omega)]; rfl
theorem dec_1755 : (image.code[1755]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1755 (by unfold codeLen; omega)]; rfl
theorem dec_1756 : (image.code[1756]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 1756 (by unfold codeLen; omega)]; rfl
theorem dec_1757 : (image.code[1757]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1757 (by unfold codeLen; omega)]; rfl
theorem dec_1758 : (image.code[1758]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (24 : BitVec 12))) := by rw [root_getElem?_eq 1758 (by unfold codeLen; omega)]; rfl
theorem dec_1759 : (image.code[1759]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1759 (by unfold codeLen; omega)]; rfl
theorem dec_1760 : (image.code[1760]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1760 (by unfold codeLen; omega)]; rfl
theorem dec_1761 : (image.code[1761]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 1761 (by unfold codeLen; omega)]; rfl
theorem dec_1762 : (image.code[1762]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1762 (by unfold codeLen; omega)]; rfl
theorem dec_1763 : (image.code[1763]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 1763 (by unfold codeLen; omega)]; rfl
theorem dec_1764 : (image.code[1764]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1764 (by unfold codeLen; omega)]; rfl
theorem dec_1765 : (image.code[1765]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1765 (by unfold codeLen; omega)]; rfl
theorem dec_1766 : (image.code[1766]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1766 (by unfold codeLen; omega)]; rfl
theorem dec_1767 : (image.code[1767]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1767 (by unfold codeLen; omega)]; rfl
theorem dec_1768 : (image.code[1768]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (40 : BitVec 12))) := by rw [root_getElem?_eq 1768 (by unfold codeLen; omega)]; rfl
theorem dec_1769 : (image.code[1769]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (63 : BitVec 6))) := by rw [root_getElem?_eq 1769 (by unfold codeLen; omega)]; rfl
theorem dec_1770 : (image.code[1770]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1770 (by unfold codeLen; omega)]; rfl
theorem dec_1771 : (image.code[1771]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1771 (by unfold codeLen; omega)]; rfl
theorem dec_1772 : (image.code[1772]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1772 (by unfold codeLen; omega)]; rfl
theorem dec_1773 : (image.code[1773]?).bind decodeInstruction = some (.base (.ADDI .x5 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1773 (by unfold codeLen; omega)]; rfl
theorem dec_1774 : (image.code[1774]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 1774 (by unfold codeLen; omega)]; rfl
theorem dec_1775 : (image.code[1775]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1775 (by unfold codeLen; omega)]; rfl
theorem dec_1776 : (image.code[1776]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1776 (by unfold codeLen; omega)]; rfl
theorem dec_1777 : (image.code[1777]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 1777 (by unfold codeLen; omega)]; rfl
theorem dec_1778 : (image.code[1778]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x5)) := by rw [root_getElem?_eq 1778 (by unfold codeLen; omega)]; rfl
theorem dec_1779 : (image.code[1779]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1779 (by unfold codeLen; omega)]; rfl
theorem dec_1780 : (image.code[1780]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (976 : BitVec 12))) := by rw [root_getElem?_eq 1780 (by unfold codeLen; omega)]; rfl
theorem dec_1781 : (image.code[1781]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (240 : BitVec 12))) := by rw [root_getElem?_eq 1781 (by unfold codeLen; omega)]; rfl
theorem dec_1782 : (image.code[1782]?).bind decodeInstruction = some (.base (.JAL .x1 (2093892 : BitVec 21))) := by rw [root_getElem?_eq 1782 (by unfold codeLen; omega)]; rfl
theorem dec_1783 : (image.code[1783]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (997 : BitVec 12))) := by rw [root_getElem?_eq 1783 (by unfold codeLen; omega)]; rfl
theorem dec_1784 : (image.code[1784]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (240 : BitVec 12))) := by rw [root_getElem?_eq 1784 (by unfold codeLen; omega)]; rfl
theorem dec_1785 : (image.code[1785]?).bind decodeInstruction = some (.base (.JAL .x1 (2093880 : BitVec 21))) := by rw [root_getElem?_eq 1785 (by unfold codeLen; omega)]; rfl
theorem dec_1786 : (image.code[1786]?).bind decodeInstruction = some (.base (.JAL .x0 (2095548 : BitVec 21))) := by rw [root_getElem?_eq 1786 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
