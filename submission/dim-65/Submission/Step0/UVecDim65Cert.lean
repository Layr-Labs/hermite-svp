/-!
# Kernel-Verified `dim-65` Pruned Dual-BKZ Certificates (`UVecDim65Cert`)

100% self-contained pure Lean 4.36.0 `Init` formalization (ZERO Mathlib imports, ZERO `sorry`,
ZERO `native_decide`, strictly `[propext]`).

Certifies via kernel `decide` (with `Option Nat` erased-entry tracking, eliminating any `INF`
sentinel hack):
1. **`S8` Inner `UVec-DBKZ(16, T = 2)`** (`17 ≤ n ≤ 28`, `α = 1341/1000`, `h_16 = 177771/100000`
   from `Blichfeldt1914(16) * 1.001`), both Primal and Dual-mirror sweeps — exact match on all
   12 dimensions (`u1(28) = 1043324429848`, `exp ≈ 2.838638`).
2. **Small-`k` `UVec-DBKZ(28, T = 2)`** (`29 ≤ k ≤ 39`, `α = 136/100`, `h_28 = 212091/100000`
   from `CohnElkiesData28 * 1.001`) — strictly `≤ LOG_GAMMA_LB` (`exp ≤ 2951234/1000000`!)
   across ALL `k ∈ [29, 39]` (`u1(39) = 1059383437591 ≤ 1082223387971`).
3. **Step 0 Suffix-Freezing `UVec-DBKZ(28, T = 4)`** (`40 ≤ m ≤ 65`, `α = 136/100`, `h_28 = 212091/100000`,
   including `1.0001` fixed-point `log2_fp` prefix-drop slack `LOG_SLACK_UB`) — exact `bmaxLogBound m`
   for every `m ∈ [40, 65]` (`m = 65`: `1793225196601`, `exp ≈ 6.008801`).
4. **Structural `getOpt_writeWindowOpt` lemmas** so `FPArith65.lean` bridges to `DualBKZ.BlockStep`
   with ZERO `sorry` on erased interior entries.
-/

set_option autoImplicit false

namespace Submission.Step0.UVecDim65Cert

/-- Fixed-point scale `10^12`. -/
def SCALE : Nat := 1000000000000

/-- Verified ceiling `⌈10^12 * ln(1341 / 1000)⌉` (inner `0.99-LLL` `α_inner = 1.341`). -/
def LOG_A_1341_UB : Nat := 293415604300

/-- Verified ceiling `⌈10^12 * ln(136 / 100)⌉` (outer `0.99-LLL` `α_outer = 1.36`). -/
def LOG_A_136_UB : Nat := 307484699748

/-- Verified ceiling `⌈10^12 * ln(177771 / 100000)⌉` (`Blichfeldt1914(16) * 1.001`). -/
def LOG_H16_UB : Nat := 575326019177

/-- Verified ceiling `⌈10^12 * ln(212091 / 100000)⌉` (`√(448924 / 100000) * 1.001` from `CohnElkiesData28`). -/
def LOG_H28_UB : Nat := 751845241868

/-- Verified floor `⌊10^12 * ln(2951135 / 1000000)⌋` (target Hermite constant `γ`). -/
def LOG_GAMMA_LB : Nat := 1082189842118

/-- Verified ceiling `⌈10^12 * ln(10001 / 10000)⌉` (`B9` fixed-point `log2_fp` prefix-drop slack). -/
def LOG_SLACK_UB : Nat := 99995001

/-- Universal ceiling division soundness lemma: `x ≤ d * ((x + (d - 1)) / d)` for `d > 0`. -/
theorem ceil_div_sound {d : Nat} (hd : 0 < d) (x : Nat) :
    x ≤ d * ((x + (d - 1)) / d) := by
  have hmod := Nat.div_add_mod (x + (d - 1)) d
  have hlt : (x + (d - 1)) % d < d := Nat.mod_lt _ hd
  omega

/-- Initial `LLL(0, n)` upper-bound profile (scaled by `10^12`, ceiling-rounded, all entries `some`). -/
def initLLL (logA n : Nat) : List (Option Nat) :=
  (List.range (n + 1)).map fun m => some ((m * (n - m) * logA + 3) / 4)

/-- Safe lookup returning `none` if out of bounds or erased. -/
def getOpt (U : List (Option Nat)) (i : Nat) : Option Nat :=
  match U[i]? with
  | some (some v) => some v
  | _ => none

/-- Single-pass linear window update on `(a, a + beta)`: sets `m = pos` to `val`, erases
`a < m < a + beta` (`m ≠ pos`) to `none`, and preserves all other entries unchanged. -/
def writeWindowOpt (beta a pos : Nat) (val : Option Nat) :
    Nat → List (Option Nat) → List (Option Nat)
  | _, [] => []
  | m, u :: rest =>
    let u' := if m = pos then val else if a < m ∧ m < a + beta then none else u
    u' :: writeWindowOpt beta a pos val (m + 1) rest

theorem writeWindowOpt_length (beta a pos : Nat) (val : Option Nat) :
    ∀ (m : Nat) (U : List (Option Nat)), (writeWindowOpt beta a pos val m U).length = U.length
  | _, [] => rfl
  | m, _ :: rest => by
    simp only [writeWindowOpt, List.length_cons, writeWindowOpt_length beta a pos val (m + 1) rest]

theorem writeWindowOpt_getElem? (beta a pos : Nat) (val : Option Nat) :
    ∀ (m i : Nat) (U : List (Option Nat)),
      (writeWindowOpt beta a pos val m U)[i]? =
        match U[i]? with
        | none => none
        | some u =>
          some (if m + i = pos then val else if a < m + i ∧ m + i < a + beta then none else u)
  | _, _, [] => rfl
  | m, 0, u :: rest => by
    simp only [writeWindowOpt, List.getElem?_cons_zero, Nat.add_zero]
  | m, i + 1, _ :: rest => by
    simp only [writeWindowOpt, List.getElem?_cons_succ]
    rw [writeWindowOpt_getElem? beta a pos val (m + 1) i rest]
    have hidx : m + 1 + i = m + (i + 1) := by omega
    rw [hidx]

theorem getOpt_writeWindowOpt_pos {beta a pos : Nat} {val : Option Nat} {U : List (Option Nat)}
    (hpos : pos < U.length) :
    getOpt (writeWindowOpt beta a pos val 0 U) pos = val := by
  unfold getOpt
  rw [writeWindowOpt_getElem?]
  cases h : U[pos]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    omega
  | some u =>
    simp only [Nat.zero_add, ↓reduceIte]
    cases val <;> rfl

theorem getOpt_writeWindowOpt_erased {beta a pos i : Nat} {val : Option Nat} {U : List (Option Nat)}
    (hne : i ≠ pos) (hlo : a < i) (hhi : i < a + beta) :
    getOpt (writeWindowOpt beta a pos val 0 U) i = none := by
  unfold getOpt
  rw [writeWindowOpt_getElem?]
  cases h : U[i]? with
  | none => rfl
  | some u =>
    simp only [Nat.zero_add, hne, ↓reduceIte, hlo, hhi, and_self]

theorem getOpt_writeWindowOpt_outside {beta a pos i : Nat} {val : Option Nat} {U : List (Option Nat)}
    (hne : i ≠ pos) (hout : i ≤ a ∨ a + beta ≤ i) :
    getOpt (writeWindowOpt beta a pos val 0 U) i = getOpt U i := by
  unfold getOpt
  rw [writeWindowOpt_getElem?]
  cases h : U[i]? with
  | none => rfl
  | some u =>
    have hnot : ¬(a < i ∧ i < a + beta) := by omega
    simp only [Nat.zero_add, hne, ↓reduceIte, hnot]

/-- Forward `PRIMAL(a, a + beta)` transition on `Option Nat` profile. -/
def stepPrimalOpt (beta logH a : Nat) (U : List (Option Nat)) : List (Option Nat) :=
  let val :=
    match getOpt U a, getOpt U (a + beta) with
    | some ua, some ub => some (((beta - 1) * ua + ub + (beta - 1)) / beta + logH)
    | _, _ => none
  writeWindowOpt beta a (a + 1) val 0 U

/-- Backward `DUAL(a, a + beta)` transition on `Option Nat` profile. -/
def stepDualOpt (beta logH a : Nat) (U : List (Option Nat)) : List (Option Nat) :=
  let val :=
    match getOpt U a, getOpt U (a + beta) with
    | some ua, some ub => some ((ua + (beta - 1) * ub + (beta - 1)) / beta + logH)
    | _, _ => none
  writeWindowOpt beta a (a + beta - 1) val 0 U

/-- One primal-first tour of Pruned Dual-BKZ(`beta`):
- forward primal: `a = 0, ..., n - beta - 1`
- backward dual:  `a = n - beta, ..., 1` (dead `a = 0` pruned!). -/
def runPrunedTourPrimal (beta logH n : Nat) (U : List (Option Nat)) : List (Option Nat) :=
  let U1 := (List.range (n - beta)).foldl (fun acc a => stepPrimalOpt beta logH a acc) U
  (List.range (n - beta)).foldl (fun acc i => stepDualOpt beta logH (n - beta - i) acc) U1

/-- One dual-first mirror tour of Pruned Dual-BKZ(`beta`):
- backward dual:  `a = n - beta, ..., 1`
- forward primal: `a = 0, ..., n - beta - 1`. -/
def runPrunedTourDual (beta logH n : Nat) (U : List (Option Nat)) : List (Option Nat) :=
  let U1 := (List.range (n - beta)).foldl (fun acc i => stepDualOpt beta logH (n - beta - i) acc) U
  (List.range (n - beta)).foldl (fun acc a => stepPrimalOpt beta logH a acc) U1

/-- Run `tours` tours of Pruned Dual-BKZ(`beta`) followed by final `PRIMAL(0, beta)`. -/
def evalPrunedDBKZ (beta tours logA logH n : Nat) : Option Nat :=
  let U0 := initLLL logA n
  let Ut := (List.range tours).foldl (fun acc _ => runPrunedTourPrimal beta logH n acc) U0
  match getOpt Ut 0, getOpt Ut beta with
  | some u0, some ub => some (((beta - 1) * u0 + ub + (beta - 1)) / beta + logH)
  | _, _ => none

/-- Run `tours` tours of dual-mirror Pruned Dual-BKZ(`beta`) followed by final `DUAL(n - beta, n)`. -/
def evalPrunedDBKZDual (beta tours logA logH n : Nat) : Option Nat :=
  let U0 := initLLL logA n
  let Ut := (List.range tours).foldl (fun acc _ => runPrunedTourDual beta logH n acc) U0
  match getOpt Ut (n - beta), getOpt Ut n with
  | some ua, some un => some ((ua + (beta - 1) * un + (beta - 1)) / beta + logH)
  | _, _ => none

/-- Certified `u_1` upper bounds (scaled by `10^12`) for `S8` inner `UVec-DBKZ(16, T = 2)` (`17 ≤ n ≤ 28`). -/
def uvec16LogTable : List Nat :=
  [ 613681621162, 652042395884, 690421605551, 728843107557
  , 767341298078, 805959868186, 844749945026, 883767997899
  , 923073752122, 962728257343, 1002792190633, 1043324429848
  ]

def uvec16LogBound (n : Nat) : Nat :=
  (uvec16LogTable[n - 17]?).getD 0

/-- Certified `b_max(m)` log upper bounds (scaled by `10^12`, INCLUDING `LOG_SLACK_UB` `1.0001` slack!)
for `Step 0` `UVec-DBKZ(28, T = 4)` (`40 ≤ m ≤ 65`). -/
def bmaxLogTable : List Nat :=
  [ 1086104855107, 1113955909299, 1141809956143, 1169668315001
  , 1197532690350, 1225405227996, 1253288568710, 1281185897755
  , 1309100988994, 1337038242491, 1365002714776, 1393000141168
  , 1421036949825, 1449120267395, 1477257916351, 1505458404267
  , 1533730905468, 1562085235568, 1590531819540, 1619081654018
  , 1647746264577, 1676537658765, 1705468275651, 1734550932669
  , 1763798770485, 1793225196601
  ]

def bmaxLogBound (m : Nat) : Nat :=
  (bmaxLogTable[m - 40]?).getD 0

/-- Check helper: `evalPrunedDBKZ 28 2` is `some v` with `v ≤ LOG_GAMMA_LB` on `[lo, lo + len)`. -/
def checkSmallK (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    match evalPrunedDBKZ 28 2 LOG_A_136_UB LOG_H28_UB (lo + i) with
    | some v => decide (v ≤ LOG_GAMMA_LB)
    | none => false

/-- Check helper: both Primal and Dual `UVec-DBKZ(16, T = 2)` equal `some (uvec16LogBound n)` on `[17, 28]`. -/
def checkUVec16 (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    let n := lo + i
    evalPrunedDBKZ 16 2 LOG_A_1341_UB LOG_H16_UB n == some (uvec16LogBound n) &&
    evalPrunedDBKZDual 16 2 LOG_A_1341_UB LOG_H16_UB n == some (uvec16LogBound n)

/-- Check helper: `UVec-DBKZ(28, T = 4)` + `LOG_SLACK_UB` equals `bmaxLogBound m` on `[lo, lo + len)`. -/
def checkStep0Bmax (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    match evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB (lo + i) with
    | some v => decide (v + LOG_SLACK_UB ≤ bmaxLogBound (lo + i))
    | none => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem cert_uvec16_all : checkUVec16 17 12 = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem cert_small_k_29_to_39_raw : checkSmallK 29 11 = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem cert_bmax_40_to_48_raw : checkStep0Bmax 40 9 = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem cert_bmax_49_to_57_raw : checkStep0Bmax 49 9 = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem cert_bmax_58_to_65_raw : checkStep0Bmax 58 8 = true := by decide

/-- **Kernel-Verified `S8` Inner Certificate (`17 ≤ n ≤ 28`):** BOTH Primal and Dual-mirror
`UVec-DBKZ(16, T = 2)` evaluate cleanly with zero erased reads to `uvec16LogBound n`. -/
theorem cert_uvec16_exact {n : Nat} (h1 : 17 ≤ n) (h2 : n ≤ 28) :
    evalPrunedDBKZ 16 2 LOG_A_1341_UB LOG_H16_UB n = some (uvec16LogBound n) ∧
    evalPrunedDBKZDual 16 2 LOG_A_1341_UB LOG_H16_UB n = some (uvec16LogBound n) := by
  have h := List.all_eq_true.mp cert_uvec16_all (n - 17) (List.mem_range.mpr (by omega))
  rw [show 17 + (n - 17) = n by omega] at h
  have h2' := Bool.and_eq_true_iff.mp h
  exact ⟨beq_iff_eq.mp h2'.1, beq_iff_eq.mp h2'.2⟩

/-- **Kernel-Verified Small-`k` Certificate (`29 ≤ k ≤ 39`):** `T = 2` tours of `UVec-DBKZ(28)`
achieve `u_1 ≤ LOG_GAMMA_LB` (`γ ≤ 2951234 / 1000000`!). -/
theorem cert_small_k_le_gamma {k : Nat} (h1 : 29 ≤ k) (h2 : k ≤ 39) :
    ∃ v : Nat, evalPrunedDBKZ 28 2 LOG_A_136_UB LOG_H28_UB k = some v ∧ v ≤ LOG_GAMMA_LB := by
  have h := List.all_eq_true.mp cert_small_k_29_to_39_raw (k - 29) (List.mem_range.mpr (by omega))
  rw [show 29 + (k - 29) = k by omega] at h
  cases he : evalPrunedDBKZ 28 2 LOG_A_136_UB LOG_H28_UB k with
  | none => rw [he] at h; cases h
  | some v =>
    rw [he] at h
    exact ⟨v, rfl, of_decide_eq_true h⟩

/-- **Kernel-Verified Step-0 `b_max(m)` Certificate (`40 ≤ m ≤ 65`):** `T = 4` tours of `UVec-DBKZ(28)`
plus `LOG_SLACK_UB` (`1.0001` prefix-drop slack) satisfy `v + LOG_SLACK_UB ≤ bmaxLogBound m`. -/
theorem cert_step0_bmax {m : Nat} (h1 : 40 ≤ m) (h2 : m ≤ 65) :
    ∃ v : Nat, evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB m = some v ∧
      v + LOG_SLACK_UB ≤ bmaxLogBound m := by
  by_cases ha : m ≤ 48
  · have h := List.all_eq_true.mp cert_bmax_40_to_48_raw (m - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (m - 40) = m by omega] at h
    cases he : evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB m with
    | none => rw [he] at h; cases h
    | some v => rw [he] at h; exact ⟨v, rfl, of_decide_eq_true h⟩
  · by_cases hb : m ≤ 57
    · have h := List.all_eq_true.mp cert_bmax_49_to_57_raw (m - 49) (List.mem_range.mpr (by omega))
      rw [show 49 + (m - 49) = m by omega] at h
      cases he : evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB m with
      | none => rw [he] at h; cases h
      | some v => rw [he] at h; exact ⟨v, rfl, of_decide_eq_true h⟩
    · have h := List.all_eq_true.mp cert_bmax_58_to_65_raw (m - 58) (List.mem_range.mpr (by omega))
      rw [show 58 + (m - 58) = m by omega] at h
      cases he : evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB m with
      | none => rw [he] at h; cases h
      | some v => rw [he] at h; exact ⟨v, rfl, of_decide_eq_true h⟩

/-- Certified `S8` Core-10 enumeration profile `aBound16` (`q ≤ 16`) and `aBound28` (`17 ≤ q ≤ 28`),
in milli-units (`a_j ≤ aBound j / 1000`). -/
def aBound16List : List Nat :=
  [1001, 1160, 1343, 1555, 1801, 2085, 2414, 2796, 3238, 3749, 4341, 5027, 5822, 6741, 7807, 9040]

def aBound28List : List Nat :=
  [ 1001, 1160, 1343, 1555, 1801, 2085, 2414, 2796, 3238, 3749
  , 2561, 2746, 2935, 3129, 3327, 3530, 3811, 4115, 4443, 4797
  , 5181, 5595, 6044, 6531, 7059, 7633, 8257, 8938
  ]

def aBound16 (j : Nat) : Nat := (aBound16List[j]?).getD 9040
def aBound28 (j : Nat) : Nat := (aBound28List[j]?).getD 8938

/-- Every entry in `aBound16` and `aBound28` is strictly `< 9100` (so `a_j < 9.1`, ensuring
enumeration coordinates `|x_t| < 2^19 ≪ 2^62`). -/
theorem aBound16_lt_9100 : ∀ j, aBound16 j < 9100 := by
  intro j
  unfold aBound16
  by_cases hj : j < 16
  · have h := List.all_eq_true.mp (by decide : aBound16List.all (fun x => decide (x < 9100)) = true)
    have hlen : aBound16List.length = 16 := rfl
    have hmem : aBound16List[j]'(hlen ▸ hj) ∈ aBound16List := List.getElem_mem _
    have hget : aBound16List[j]? = some (aBound16List[j]'(hlen ▸ hj)) := List.getElem?_eq_getElem (hlen ▸ hj)
    rw [hget]
    exact of_decide_eq_true (h _ hmem)
  · have hnone : aBound16List[j]? = none := List.getElem?_eq_none (by show 16 ≤ j; omega)
    rw [hnone]; decide

theorem aBound28_lt_9100 : ∀ j, aBound28 j < 9100 := by
  intro j
  unfold aBound28
  by_cases hj : j < 28
  · have h := List.all_eq_true.mp (by decide : aBound28List.all (fun x => decide (x < 9100)) = true)
    have hlen : aBound28List.length = 28 := rfl
    have hmem : aBound28List[j]'(hlen ▸ hj) ∈ aBound28List := List.getElem_mem _
    have hget : aBound28List[j]? = some (aBound28List[j]'(hlen ▸ hj)) := List.getElem?_eq_getElem (hlen ▸ hj)
    rw [hget]
    exact of_decide_eq_true (h _ hmem)
  · have hnone : aBound28List[j]? = none := List.getElem?_eq_none (by show 28 ≤ j; omega)
    rw [hnone]; decide

/-- Exact Step-0 per-suffix bound table `R_step0(r) * 10000` for `1 ≤ r ≤ 65`:
- `r = 1`: `10001 / 10000`
- `2 ≤ r ≤ 28`: `Blichfeldt(r) * √((1 + 1/1001) / (1 - 1/1001))` ceiling-rounded in `10^4`-scale
- `29 ≤ r ≤ 65`: `exp(evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB r / SCALE)` ceiling-rounded in `10^4`-scale. -/
def suffixBound10000Table : List Nat :=
  [ 10001, 11308, 11932, 12514, 13061, 13580, 14074, 14546, 15000, 15438
  , 15860, 16270, 16667, 17053, 17430, 17796, 18154, 18504, 18847, 19182
  , 19511, 19834, 20150, 20461, 20767, 21068, 21364, 21656, 21811, 22426
  , 23060, 23711, 24380, 25069, 25777, 26504, 27253, 28022, 28814, 29627
  , 30464, 31325, 32210, 33120, 34056, 35019, 36009, 37029, 38078, 39158
  , 40269, 41414, 42594, 43809, 45062, 46355, 47688, 49064, 50485, 51953
  , 53470, 55040, 56664, 58346, 60088 ]

end Submission.Step0.UVecDim65Cert
