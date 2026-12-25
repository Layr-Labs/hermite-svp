import Submission.BkzMath.VoronoiExact6Forms

/-! # Local-to-Global Exact Certificate for Form `#4` (`E_6*`) -/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.VoronoiExact6E6Star

open scoped BigOperators Matrix
open HermiteSVP.Bkz.VoronoiExact6Engine
open HermiteSVP.Bkz.VoronoiExact6Forms

def E6Star_vs : List (Fin 6 → ℤ) := [
  ![0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0],
  ![0, 0, 1, 1, 0, 1],
  ![0, 0, 1, 1, 1, 0],
  ![0, 1, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 0],
  ![0, 1, 1, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0],
  ![0, 1, 1, 1, 0, 1],
  ![0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1],
  ![0, 1, 2, 1, 1, 1],
  ![1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0],
  ![1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 0, 1],
  ![1, 1, 1, 1, 1, 0],
  ![1, 1, 2, 1, 0, 1],
  ![1, 1, 2, 1, 1, 0],
  ![1, 1, 2, 1, 1, 1],
  ![1, 1, 2, 2, 1, 1],
  ![1, 2, 2, 1, 1, 1],
  ![1, 2, 3, 2, 1, 1]
]
def E6Star_rows : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 1, 0, 2, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 1],
  [0, 0, 0, 0, 0, 0, 1, 4, 2, 2, 2, 4, 4, 4, 4, 1, 2, 2, 1, 2, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0],
  [1, 2, 2, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 2, 2, 0, 0, 1, 2, 2, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0],
  [1, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 1],
  [1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 0, 1, 2, 2, 0, 1, 2, 0, 1, 0, 0],
  [1, 2, 4, 2, 0, 2, 1, 4, 2, 0, 2, 4, 4, 0, 4, 1, 0, 2, 0, 0, 1],
  [1, 2, 4, 2, 2, 0, 1, 4, 2, 2, 0, 4, 4, 4, 0, 1, 2, 0, 1, 0, 0],
  [1, 2, 4, 2, 2, 2, 1, 4, 2, 2, 2, 4, 4, 4, 4, 1, 2, 2, 1, 2, 1],
  [1, 2, 4, 4, 2, 2, 1, 4, 4, 2, 2, 4, 8, 4, 4, 4, 4, 4, 1, 2, 1],
  [1, 4, 4, 2, 2, 2, 4, 8, 4, 4, 4, 4, 4, 4, 4, 1, 2, 2, 1, 2, 1],
  [1, 4, 6, 4, 2, 2, 4, 12, 8, 4, 4, 9, 12, 6, 6, 4, 4, 4, 1, 2, 1]
]
def E6Star_uL : List Int := [12, 24, 36, 24, 12, 12, 24, 60, 36, 24, 24, 48, 60, 36, 36, 24, 24, 24, 12, 12, 12]
def E6Star_orbW : List (List Int) := [
  [0, -1, 1, -1, -1, 1, 4, -6, 5, 3, -1, 8, -6, -3, 1, 4, 3, -1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -1, 2, -2, 0, 1, 2, 0, -1, 0, 0, 0],
  [0, 1, -1, 1, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4]
]
def E6Star_orbU : List Nat := [36, 12, 12]
def E6Star_trans : List Trans6Data := [
  ⟨[0, -1, 1, -1, -1, 1, 4, -6, 5, 3, -1, 8, -6, -3, 1, 4, 3, -1, 0, -1, 0], 1, 2, [[-1, 1, -1, 2, 0, -1], [1, -1, 0, -1, 1, 1], [2, -3, 2, -3, 0, 2], [2, -2, 1, -2, 0, 1], [1, -1, 0, -1, 0, 1], [1, 0, -1, 0, 0, 1]], [[0, 0, 0, 1, -2, 1], [-1, 0, 0, 0, -2, 1], [0, 0, 1, 0, -3, 1], [1, 0, 1, 0, -2, 1], [0, 1, 0, 0, -1, 0], [0, 0, 1, -1, -1, 1]]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -1, 2, -2, 0, 1, 2, 0, -1, 0, 0, 0], 1, 5, [[-1, 1, -1, 1, 0, 0], [-1, 2, -1, 0, 0, 0], [0, 2, -2, 0, 0, 1], [0, 1, -1, -1, 1, 1], [0, 0, 0, -1, 0, 1], [0, 1, -1, 0, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 1, 0, -1, -2], [-1, 1, 1, 0, -1, -3], [0, 0, 1, 0, -1, -2], [0, 0, 0, 1, -1, -1], [0, 0, 1, 0, 0, -2]]⟩,
  ⟨[0, 1, -1, 1, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4], 1, 0, [[0, 0, 0, -1, 1, 1], [0, 1, -1, 0, 1, 1], [1, 1, -2, 0, 1, 3], [1, 0, -1, 0, 1, 2], [0, 0, 0, 0, 0, 1], [1, 1, -1, 0, 0, 1]], [[0, 0, -1, 1, 0, 1], [0, 1, -1, 0, 1, 1], [0, 1, -2, 1, 2, 1], [-1, 1, -1, 1, 1, 0], [0, 1, -1, 1, 0, 0], [0, 0, 0, 0, 1, 0]]⟩
]
def E6Star_null_ch : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
def E6Star_null_inv : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 0, -2, 0, 2, 0, 0],
  [1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -2, 2, 2, -2, 0, 0],
  [-1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 0, 0, -2, 2, 0, 0],
  [1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 0, 0, 0, -2, 0, 2],
  [1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 0, 0, 0, -2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -2, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0],
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def E6Star_d2_act : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26]
def E6Star_d2_actVs : List (Fin 6 → ℤ) := E6Star_d2_act.map fun idx => E6Star_vs.getD idx 0
def E6Star_d2_actRows : List (List Int) := E6Star_d2_act.map fun idx => E6Star_rows.getD idx zero21L
def E6Star_d2_u1L : List Int := [10, 20, 32, 20, 12, 10, 22, 56, 32, 24, 22, 46, 56, 36, 34, 22, 24, 22, 12, 12, 10]
def E6Star_d2_subD0 : List (List Int) := [
  [0, -1, 1, -1, 1, 0, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
  [0, -1, 1, -1, 1, -1, 0, 0, -1, 1, 2, 0, 0, -1, 1, 0, 1, 2, 0, -2, -6],
  [0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, -2],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]
]
def E6Star_d2_subU1 : List Nat := [10, 8, 12, 6, 4]
def E6Star_d2_d0Wits : List DirWitnessData := [
  ⟨1, [[0, 0, 1, -1, 0, -1], [0, 0, 1, 0, -1, -2], [0, 1, 1, 0, -1, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, -1, -1], [1, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 1], [0, -2, 2, -1, 0, 0], [0, -2, 3, -2, -1, 0], [-1, -1, 2, -1, -1, 0], [0, -1, 1, 0, -1, 0], [0, -1, 1, -1, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 1, -1, -1, 0], [0, -1, 2, -1, -1, -1], [0, -1, 3, -2, -1, -1], [0, -1, 2, -2, 0, 0], [0, 0, 1, -1, 0, -1], [1, -1, 1, -1, 0, 0]], [[0, -1, 1, -1, 0, 1], [0, -2, 2, -1, 0, 0], [-1, -2, 3, -1, -1, 0], [-1, -1, 2, -1, -1, 0], [-1, -1, 1, 0, 0, 0], [0, -1, 1, 0, -1, 0]], 12, 1⟩,
  ⟨0, [[0, 0, -1, 1, 1, 0], [0, -1, 0, 0, 2, 0], [0, -1, 0, 1, 2, -1], [0, -1, 0, 1, 1, -1], [0, 0, 0, 0, 1, -1], [1, -1, 0, 0, 1, 0]], [[0, -1, 1, -1, 0, 1], [0, -1, 2, -2, 0, 0], [-1, -1, 3, -2, -1, 0], [0, -1, 2, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, -1, -1, 0]], 24, 1⟩,
  ⟨2, [[0, 0, 0, 1, -1, -1], [0, 0, 0, 1, 0, -2], [0, 1, 0, 1, -1, -3], [0, 0, 1, 0, -1, -2], [1, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, -1]], [[0, 0, 0, 0, 1, -1], [-1, 0, 1, 0, 0, -2], [-1, 1, 0, 1, 0, -3], [0, 1, 0, 0, 0, -2], [-1, 1, 0, 0, 0, -1], [0, 0, 0, 0, 0, -1]], 24, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [0, 0, 1, 0, 0, -2], [0, 1, 0, 1, 0, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, 0, -1], [1, 0, 0, 0, 0, -1]], 24, 1⟩
]
def E6Star_d2_null_ch : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def E6Star_d2_null_inv : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
  [1, 0, -6, 6, 0, 0, 0, -6, -6, 0, 0, 0, 0, -6, 0, -6, 0, 6, 0, -6, -6],
  [-1, 0, 6, -6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 6],
  [1, 0, -6, 6, -6, 0, 0, -6, 0, 0, 0, 0, 0, -6, 0, -6, 6, 0, 0, -6, -6],
  [-1, 0, 6, -6, 6, 0, 0, 6, 6, 0, 0, 0, -6, 6, 0, 6, -6, -6, 6, 6, 6],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -6, 6, -6, -6, -6, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -6, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 6, 0, 6, -6, 0, -6, 0, -6, 0, -6, 0, 6, -6, 0, 0, 0, 0, -6, -6, 0],
  [-1, -6, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 6, 6, 0],
  [-1, -6, 0, 0, 6, -6, 6, 0, 0, 0, 6, 6, -6, 6, 0, 0, 0, 0, 6, 6, 0],
  [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -6, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, -6, 0, 0, 0, 0, -6, -6, 0],
  [-1, 0, 6, -6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 6, 0],
  [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -6, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 6, 0],
  [-1, -6, 0, 0, 0, 0, 6, 0, 6, -6, 6, 6, -6, 6, 0, 0, 0, 0, 6, 6, 0],
  [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 6, 0, 0, 0, 0, -6, 0, 0, 0, -6, -6, 0, 0, 0, 0, 0, 0, -6, -6, 0],
  [4, 12, -12, 12, -12, 12, -12, -12, -12, 12, -12, -12, 12, -12, -12, 0, 0, 0, -24, -24, 0]
]


def E6Star_quad4 (x : Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6, x i * (listToMat6Z (P6_4L 4) i j) * x j

def E6Star_inPM (x : Fin 6 → ℤ) : Bool :=
  E6Star_vs.any fun w => decide (x = w ∨ x = -w)

def E6Star_checkBox : Bool :=
  (List.range 3).all fun i0 =>
  let x0 : ℤ := (i0 : ℤ) - 1
  (List.range 5).all fun i1 =>
  let x1 : ℤ := (i1 : ℤ) - 2
  (List.range 7).all fun i2 =>
  let x2 : ℤ := (i2 : ℤ) - 3
  (List.range 5).all fun i3 =>
  let x3 : ℤ := (i3 : ℤ) - 2
  (List.range 3).all fun i4 =>
  let x4 : ℤ := (i4 : ℤ) - 1
  (List.range 3).all fun i5 =>
  let x5 : ℤ := (i5 : ℤ) - 1
  let x : Fin 6 → ℤ := ![x0, x1, x2, x3, x4, x5]
  if E6Star_quad4 x = 4 then E6Star_inPM x else true

theorem E6Star_box_ok : E6Star_checkBox = true := by
  decide +kernel

theorem E6Star_pinv_lt :
    (∑ k : Fin 6, (Linv6 4 0 k) ^ 2 / D6 4 k < (2 : ℚ) ^ 2) ∧
    (∑ k : Fin 6, (Linv6 4 1 k) ^ 2 / D6 4 k < (3 : ℚ) ^ 2) ∧
    (∑ k : Fin 6, (Linv6 4 2 k) ^ 2 / D6 4 k < (4 : ℚ) ^ 2) ∧
    (∑ k : Fin 6, (Linv6 4 3 k) ^ 2 / D6 4 k < (3 : ℚ) ^ 2) ∧
    (∑ k : Fin 6, (Linv6 4 4 k) ^ 2 / D6 4 k < (2 : ℚ) ^ 2) ∧
    (∑ k : Fin 6, (Linv6 4 5 k) ^ 2 / D6 4 k < (2 : ℚ) ^ 2) := by
  decide +kernel

theorem E6Star_min_complete (x : Fin 6 → ℤ) (hx : quadVal (P6R 4) (fun i => (x i : ℝ)) = 1) :
    ∃ w ∈ E6Star_vs, x = w ∨ x = -w := by
  have hbd : ∀ (i : Fin 6) (B : ℤ), 0 ≤ B → (∑ k : Fin 6, (Linv6 4 i k) ^ 2 / D6 4 k < ((B + 1 : ℤ) : ℚ) ^ 2) →
      -B ≤ x i ∧ x i ≤ B := by
    intro i B hB hlt
    have h1 := cholesky_coord_bound (check_P6_all.2.1 4) (check_P6_all.2.2.1 4) (check_P6_all.2.2.2.1 4) x hx i
    have h2 : ∑ k : Fin 6, ((Linv6 4 i k : ℝ)) ^ 2 / (D6 4 k : ℝ) < (((B + 1 : ℤ) : ℝ)) ^ 2 := by
      have hr := (Rat.cast_lt (K := ℝ)).mpr hlt
      simpa using hr
    have hsq_lt : ((x i : ℝ)) ^ 2 < (((B + 1 : ℤ) : ℝ)) ^ 2 := h1.trans_lt h2
    have hsq_z : (x i) ^ 2 < (B + 1) ^ 2 := by exact_mod_cast hsq_lt
    have hBnn : 0 ≤ B + 1 := by omega
    have hlt_abs : |x i| < B + 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    have hle_abs : |x i| ≤ B := by omega
    exact abs_le.mp hle_abs
  have hb0 := hbd 0 1 (by omega) (by simpa using E6Star_pinv_lt.1)
  have hb1 := hbd 1 2 (by omega) (by simpa using E6Star_pinv_lt.2.1)
  have hb2 := hbd 2 3 (by omega) (by simpa using E6Star_pinv_lt.2.2.1)
  have hb3 := hbd 3 2 (by omega) (by simpa using E6Star_pinv_lt.2.2.2.1)
  have hb4 := hbd 4 1 (by omega) (by simpa using E6Star_pinv_lt.2.2.2.2.1)
  have hb5 := hbd 5 1 (by omega) (by simpa using E6Star_pinv_lt.2.2.2.2.2)
  have hq4 : E6Star_quad4 x = 4 := by
    have hP4 : matZ2R (listToMat6Z (P6_4L 4)) = (4 : ℝ) • P6R 4 := by
      have h := congrArg matQ2R (check_P6_all.2.2.2.2.2.2 4)
      rw [matQ2R_matZ2Q] at h; rw [h]; ext i j; simp [P6R, matQ2R]
    have hR : (E6Star_quad4 x : ℝ) = 4 := by
      unfold E6Star_quad4; push_cast
      have h1 : ∑ i : Fin 6, ∑ j : Fin 6, (x i : ℝ) * (listToMat6Z (P6_4L 4) i j : ℝ) * (x j : ℝ) =
          quadVal (matZ2R (listToMat6Z (P6_4L 4))) (fun i => (x i : ℝ)) := by rfl
      rw [h1, hP4]
      have hsmul : quadVal ((4 : ℝ) • P6R 4) (fun i => (x i : ℝ)) = 4 * quadVal (P6R 4) (fun i => (x i : ℝ)) := by
        unfold quadVal; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [hsmul, hx, mul_one]
    exact_mod_cast hR
  have hbox := E6Star_box_ok
  unfold E6Star_checkBox at hbox
  simp only [List.all_eq_true, List.mem_range] at hbox
  let i0 : Nat := (x 0 + 1).toNat
  let i1 : Nat := (x 1 + 2).toNat
  let i2 : Nat := (x 2 + 3).toNat
  let i3 : Nat := (x 3 + 2).toNat
  let i4 : Nat := (x 4 + 1).toNat
  let i5 : Nat := (x 5 + 1).toNat
  have hhit := hbox i0 (by omega) i1 (by omega) i2 (by omega) i3 (by omega) i4 (by omega) i5 (by omega)
  have hxeq : ![((i0 : ℤ) - 1), ((i1 : ℤ) - 2), ((i2 : ℤ) - 3),
      ((i3 : ℤ) - 2), ((i4 : ℤ) - 1), ((i5 : ℤ) - 1)] = x := by
    funext k; fin_cases k <;> simp [i0, i1, i2, i3, i4, i5] <;> omega
  rw [hxeq, if_pos hq4] at hhit
  unfold E6Star_inPM at hhit
  rw [List.any_eq_true] at hhit
  obtain ⟨w, hw, hdec⟩ := hhit
  exact ⟨w, hw, of_decide_eq_true hdec⟩

theorem E6Star_aut_perm (U : Matrix (Fin 6) (Fin 6) ℤ) (hU : IsAut6 (P6 4) U)
    (v : Fin 6 → ℤ) (hv : v ∈ E6Star_vs)
    (hvP : quadVal (P6R 4) (fun i => (v i : ℝ)) = 1) :
    ∃ w ∈ E6Star_vs, U.mulVec v = w ∨ U.mulVec v = -w := by
  apply E6Star_min_complete (U.mulVec v)
  have hmv : (fun i => ((U.mulVec v i : ℤ) : ℝ)) = (matZ2R U).mulVec (fun i => (v i : ℝ)) := by
    funext i; simp [Matrix.mulVec, dotProduct, matZ2R]
  rw [hmv, ← quadVal_conj]
  have hP_r : (matZ2R U)ᵀ * P6R 4 * matZ2R U = P6R 4 := by
    have hq := congrArg matQ2R hU.2
    rwa [matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_matZ2Q] at hq
  rw [hP_r, hvP]


theorem E6Star_basic_ok :
    E6Star_vs.length = 27 ∧ E6Star_rows.length = 27 ∧
    E6Star_vs.Nodup ∧
    (∀ v ∈ E6Star_vs, ∀ w ∈ E6Star_vs, v ≠ -w) ∧
    (∀ v ∈ E6Star_vs, v ≠ 0) ∧
    (∀ v ∈ E6Star_vs, ∑ a : Fin 6, ∑ b : Fin 6, (v a : ℚ) * P6 4 a b * (v b : ℚ) = 1) ∧
    (∀ r ∈ E6Star_rows, r.length = 21) ∧
    (∀ p : Fin 27 × Fin 21, (E6Star_rows.getD p.1.val zero21L).getD p.2.val 0 = ray21Z (E6Star_vs.getD p.1.val 0) p.2) ∧
    (∀ k : Fin 21, E6Star_uL.getD k.val 0 = E6Star_vs.foldl (fun acc v => acc + ray21Z v k) 0) ∧
    E6Star_orbW.length = 3 ∧ E6Star_orbU.length = 3 ∧
    (∀ w ∈ E6Star_orbW, w.length = 21) ∧ (∀ u ∈ E6Star_orbU, 0 < u) ∧
    (∀ j : Fin 3, dot21L E6Star_uL (E6Star_orbW.getD j.val zero21L) = (E6Star_orbU.getD j.val 0 : Int)) ∧
    (∀ j : Fin 3, ∀ r ∈ E6Star_rows, 0 ≤ dot21L (E6Star_orbW.getD j.val zero21L) r) ∧
    E6Star_trans.map (·.w) = E6Star_orbW ∧
    E6Star_trans.all (checkTrans6 4) = true ∧
    (E6Star_null_ch.all (fun idx => Nat.blt idx 27) = true) ∧
    checkA0Inv (E6Star_null_ch.map fun idx => E6Star_rows.getD idx zero21L) E6Star_null_inv 4 = true := by
  decide +kernel

theorem E6Star_d2_basic_ok :
    E6Star_d2_actVs.length = 24 ∧ E6Star_d2_actRows.length = 24 ∧
    E6Star_d2_actVs.Nodup ∧
    (∀ v ∈ E6Star_d2_actVs, v ∈ E6Star_vs) ∧
    (∀ r ∈ E6Star_d2_actRows, r.length = 21) ∧
    (∀ p : Fin 24 × Fin 21,
      (E6Star_d2_actRows.getD p.1.val zero21L).getD p.2.val 0 = ray21Z (E6Star_d2_actVs.getD p.1.val 0) p.2) ∧
    (∀ idx : Fin 24, dot21L (E6Star_orbW.getD 2 zero21L) (E6Star_d2_actRows.getD idx.val zero21L) = 0) ∧
    (∀ idx : Fin 27, dot21L (E6Star_orbW.getD 2 zero21L) (E6Star_rows.getD idx.val zero21L) = 0 →
      E6Star_vs.getD idx.val 0 ∈ E6Star_d2_actVs) ∧
    (∀ k : Fin 21, E6Star_d2_u1L.getD k.val 0 = E6Star_d2_actVs.foldl (fun acc v => acc + ray21Z v k) 0) ∧
    E6Star_d2_subD0.length = 5 ∧ E6Star_d2_subU1.length = 5 ∧
    (∀ w ∈ E6Star_d2_subD0, w.length = 21) ∧ (∀ u ∈ E6Star_d2_subU1, 0 < u) ∧
    (∀ m : Fin 5, dot21L E6Star_uL (E6Star_d2_subD0.getD m.val zero21L) = 0) ∧
    (∀ m : Fin 5, dot21L E6Star_d2_u1L (E6Star_d2_subD0.getD m.val zero21L) = (E6Star_d2_subU1.getD m.val 0 : Int)) ∧
    (∀ m : Fin 5, ∀ r ∈ E6Star_d2_actRows, 0 ≤ dot21L (E6Star_d2_subD0.getD m.val zero21L) r) ∧
    checkDirWitnessList (P6_4L 4) E6Star_orbW E6Star_orbU
      (E6Star_orbW.getD 2 zero21L) (E6Star_orbU.getD 2 0)
      E6Star_d2_subD0 E6Star_d2_d0Wits = true ∧
    (E6Star_d2_null_ch.all (fun idx => Nat.blt idx 24) = true) ∧
    checkA0Inv (E6Star_uL :: E6Star_d2_null_ch.map fun idx => E6Star_d2_actRows.getD idx zero21L)
      E6Star_d2_null_inv 12 = true := by
  decide +kernel

theorem E6Star_rows_eq (idx : Nat) (h : idx < E6Star_vs.length) :
    vecOfL (E6Star_rows.getD idx zero21L) = vecZ2R (ray21Z (E6Star_vs.getD idx 0)) := by
  have hlen := E6Star_basic_ok.1
  funext k; unfold vecOfL vecZ2R
  exact congrArg (Int.cast : Int → ℝ) (E6Star_basic_ok.2.2.2.2.2.2.2.1 (⟨idx, by omega⟩, k))

theorem E6Star_u_eq : vecOfL E6Star_uL = sumRays E6Star_vs := by
  funext k; unfold vecOfL sumRays
  exact congrArg (Int.cast : Int → ℝ) (E6Star_basic_ok.2.2.2.2.2.2.2.2.1 k)

theorem E6Star_actRows_eq (idx : Nat) (h : idx < E6Star_d2_actVs.length) :
    vecOfL (E6Star_d2_actRows.getD idx zero21L) = vecZ2R (ray21Z (E6Star_d2_actVs.getD idx 0)) := by
  have hlen := E6Star_d2_basic_ok.1
  funext k; unfold vecOfL vecZ2R
  exact congrArg (Int.cast : Int → ℝ) (E6Star_d2_basic_ok.2.2.2.2.2.1 (⟨idx, by omega⟩, k))

theorem E6Star_u1_eq : vecOfL E6Star_d2_u1L = sumRays E6Star_d2_actVs := by
  funext k; unfold vecOfL sumRays
  exact congrArg (Int.cast : Int → ℝ) (E6Star_d2_basic_ok.2.2.2.2.2.2.2.2.1 k)


/-- Generic glue: converts `checkDDMCert` + `checkDirWitnessList` on orbit `j` into the exact `horb_loc` hypothesis! -/
theorem d1_loc_of_checks {k0 : Fin 7} {M : Nat}
    (vs : List (Fin 6 → ℤ)) (rows : List (List Int)) (uL : List Int)
    (orbW : List (List Int)) (orbU : List Nat)
    (hOrbLen : orbW.length = M ∧ orbU.length = M)
    (hW21 : ∀ w ∈ orbW, w.length = 21) (hUpos : ∀ u ∈ orbU, 0 < u)
    (hRowsLen : rows.length = vs.length ∧ ∀ r ∈ rows, r.length = 21)
    (hRowsEq : ∀ idx < vs.length, vecOfL (rows.getD idx zero21L) = vecZ2R (ray21Z (vs.getD idx 0)))
    (huEq : vecOfL uL = sumRays vs)
    (j : Fin M) (act : List Nat) (cert : DDMCertData) (wits : List DirWitnessData)
    (hddm : checkDDMCert [uL] (act.map fun idx => rows.getD idx zero21L) cert = true)
    (hwits : checkDirWitnessList (P6_4L k0) orbW orbU (orbW.getD j.val zero21L) (orbU.getD j.val 0) (finalRays cert) wits = true)
    (hact : (act.all fun idx => Nat.blt idx vs.length &&
      decide (dot21L (orbW.getD j.val zero21L) (rows.getD idx zero21L) = 0)) = true) :
    ∀ d : Fin 21 → ℝ, vdot (sumRays vs) d = 0 →
      (∀ v ∈ vs, vdot (vecOfL (orbW.getD j.val zero21L)) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ j' : Fin M, ∃ U, IsAut6 (P6 k0) U ∧
          x = ((orbU.getD j'.val 0 : ℝ))⁻¹ • matAction21 U (vecOfL (orbW.getD j'.val zero21L))) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d k = ∑ x ∈ S, c x * (x k - (((orbU.getD j.val 0 : ℝ))⁻¹ • vecOfL (orbW.getD j.val zero21L)) k) := by
  classical
  intro d hdu hd_act
  let actRows := act.map fun idx => rows.getD idx zero21L
  have hact_all := List.all_eq_true.mp hact
  have hActR21 : ∀ r ∈ actRows, r.length = 21 := by
    intro r hr; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr
    have hlt := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp (hact_all idx hidx)).1)
    have hmem : rows.getD idx zero21L ∈ rows := by
      have : idx < rows.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.getElem_mem this
    exact hRowsLen.2 _ hmem
  have hw_j21 : (orbW.getD j.val zero21L).length = 21 := by
    have hlt : j.val < orbW.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hW21 _ (List.getElem_mem hlt)
  have hu_jpos : 0 < orbU.getD j.val 0 := by
    have hlt : j.val < orbU.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hUpos _ (List.getElem_mem hlt)
  have hd_rows : ∀ r ∈ actRows, 0 ≤ vdot (vecOfL r) d := by
    intro r hr; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr
    have hb := Bool.and_eq_true _ _ |>.mp (hact_all idx hidx)
    have hlt : idx < vs.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb.1)
    have hdot0 : dot21L (orbW.getD j.val zero21L) (rows.getD idx zero21L) = 0 := of_decide_eq_true hb.2
    have hr21 : (rows.getD idx zero21L).length = 21 := hActR21 _ (List.mem_map_of_mem hidx)
    have hvmem : vs.getD idx 0 ∈ vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    have hvdot0 : vdot (vecOfL (orbW.getD j.val zero21L)) (vecZ2R (ray21Z (vs.getD idx 0))) = 0 := by
      rw [← hRowsEq idx hlt, ← dot21L_eq_vdot hw_j21 hr21, hdot0, Int.cast_zero]
    rw [hRowsEq idx hlt, vdot_comm]
    exact hd_act _ hvmem hvdot0
  obtain ⟨hFR21, hInCone⟩ := checkDDMCert_sound [uL] actRows hActR21 cert hddm
    (fun e he => by rcases List.mem_singleton.mp he with rfl; rw [huEq]; exact hdu) hd_rows
  have hdw := checkDirWitnessList_sound (check_P6_all.2.2.2.2.2.2 k0) orbW orbU hW21 hUpos
    (orbW.getD j.val zero21L) hw_j21 (orbU.getD j.val 0) hu_jpos (finalRays cert) hFR21 wits hwits
  -- Collect the finitely many witness endpoints into `S`!
  choose jOf UOf cOf hAutOf hcPosOf hEqOf using hdw
  let eOf : Fin (finalRays cert).length → (Fin 21 → ℝ) := fun i =>
    ((orbU.getD (jOf i).val 0 : ℝ))⁻¹ • matAction21 (UOf i) (vecOfL (orbW.getD (jOf i).val zero21L))
  let S : Finset (Fin 21 → ℝ) := Finset.univ.image eOf
  obtain ⟨w, hw_nn, hw_eq⟩ := tangent_of_inCone_diffs S (((orbU.getD j.val 0 : ℝ))⁻¹ • vecOfL (orbW.getD j.val zero21L))
    (fun i : Fin (finalRays cert).length => vecOfL ((finalRays cert).getD i.val zero21L))
    (fun i => ⟨eOf i, Finset.mem_image_of_mem eOf (Finset.mem_univ i), cOf i, (hcPosOf i).le, hEqOf i⟩) hInCone
  refine ⟨fun x => if x ∈ S then w x else 0, ?_, fun x => by dsimp only; split_ifs with hx; exact hw_nn x hx; exact le_rfl,
    S, fun k => ?_⟩
  · intro x hx
    have hxS : x ∈ S := by by_contra hn; simp [hn] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    exact ⟨⟨(jOf i).val, by omega⟩, UOf i, hAutOf i, rfl⟩
  · rw [hw_eq k]; refine Finset.sum_congr rfl fun x hx => by simp [hx]

/-- Generic glue for a depth-2 sub-orbit `m`: converts `checkDDMCert` + `checkStabWitnessList` into `hsub_loc`! -/
theorem d2_sub_loc_of_checks {k0 : Fin 7} {M2 : Nat}
    (vs actVs : List (Fin 6 → ℤ)) (actRows : List (List Int)) (uL u1L w_src : List Int)
    (hw_src21 : w_src.length = 21)
    (subD0 : List (List Int)) (subU1 : List Nat)
    (hSubLen : subD0.length = M2 ∧ subU1.length = M2)
    (hD21 : ∀ w ∈ subD0, w.length = 21) (hU1pos : ∀ u ∈ subU1, 0 < u)
    (hActRLen : actRows.length = actVs.length ∧ ∀ r ∈ actRows, r.length = 21)
    (hActREq : ∀ idx < actVs.length, vecOfL (actRows.getD idx zero21L) = vecZ2R (ray21Z (actVs.getD idx 0)))
    (huEq : vecOfL uL = sumRays vs) (hu1Eq : vecOfL u1L = sumRays actVs)
    (m : Fin M2) (subAct : List Nat) (cert : DDMCertData) (wits : List DirWitnessData)
    (hddm : checkDDMCert [uL, u1L] (subAct.map fun idx => actRows.getD idx zero21L) cert = true)
    (hwits : checkStabWitnessList (P6_4L k0) w_src subD0 subU1
      (subD0.getD m.val zero21L) (subU1.getD m.val 0) (finalRays cert) wits = true)
    (hact : (subAct.all fun idx => Nat.blt idx actRows.length &&
      decide (dot21L (subD0.getD m.val zero21L) (actRows.getD idx zero21L) = 0)) = true) :
    ∀ d' : Fin 21 → ℝ, vdot (sumRays vs) d' = 0 → vdot (sumRays actVs) d' = 0 →
      (∀ v ∈ actVs, vdot (vecOfL (subD0.getD m.val zero21L)) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d' (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ m' : Fin M2, ∃ H, IsStab6 (P6 k0) (listToSym6Z w_src) H ∧
          x = ((subU1.getD m'.val 0 : ℝ))⁻¹ • matAction21 H (vecOfL (subD0.getD m'.val zero21L))) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d' k = ∑ x ∈ S, c x * (x k - (((subU1.getD m.val 0 : ℝ))⁻¹ • vecOfL (subD0.getD m.val zero21L)) k) := by
  classical
  intro d' hd'u hd'u1 hd'_act
  let subRows := subAct.map fun idx => actRows.getD idx zero21L
  have hact_all := List.all_eq_true.mp hact
  have hSubR21 : ∀ r ∈ subRows, r.length = 21 := by
    intro r hr; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr
    have hlt := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp (hact_all idx hidx)).1)
    have hmem : actRows.getD idx zero21L ∈ actRows := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    exact hActRLen.2 _ hmem
  have hd0_21 : (subD0.getD m.val zero21L).length = 21 := by
    have hlt : m.val < subD0.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hD21 _ (List.getElem_mem hlt)
  have hu1_pos : 0 < subU1.getD m.val 0 := by
    have hlt : m.val < subU1.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hU1pos _ (List.getElem_mem hlt)
  have hd'_rows : ∀ r ∈ subRows, 0 ≤ vdot (vecOfL r) d' := by
    intro r hr; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr
    have hb := Bool.and_eq_true _ _ |>.mp (hact_all idx hidx)
    have hlt : idx < actRows.length := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb.1)
    have hltV : idx < actVs.length := by omega
    have hdot0 : dot21L (subD0.getD m.val zero21L) (actRows.getD idx zero21L) = 0 := of_decide_eq_true hb.2
    have hr21 : (actRows.getD idx zero21L).length = 21 := hSubR21 _ (List.mem_map_of_mem hidx)
    have hvmem : actVs.getD idx 0 ∈ actVs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltV]; exact List.getElem_mem hltV
    have hvdot0 : vdot (vecOfL (subD0.getD m.val zero21L)) (vecZ2R (ray21Z (actVs.getD idx 0))) = 0 := by
      rw [← hActREq idx hltV, ← dot21L_eq_vdot hd0_21 hr21, hdot0, Int.cast_zero]
    rw [hActREq idx hltV, vdot_comm]
    exact hd'_act _ hvmem hvdot0
  obtain ⟨hFR21, hInCone⟩ := checkDDMCert_sound [uL, u1L] subRows hSubR21 cert hddm
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · rw [huEq]; exact hd'u
      · rcases List.mem_singleton.mp he' with rfl; rw [hu1Eq]; exact hd'u1) hd'_rows
  have hsw := checkStabWitnessList_sound (check_P6_all.2.2.2.2.2.2 k0) w_src hw_src21 subD0 subU1 hD21 hU1pos
    (subD0.getD m.val zero21L) hd0_21 (subU1.getD m.val 0) hu1_pos (finalRays cert) hFR21 wits hwits
  choose mOf HOf cOf hStabOf hcPosOf hEqOf using hsw
  let eOf : Fin (finalRays cert).length → (Fin 21 → ℝ) := fun i =>
    ((subU1.getD (mOf i).val 0 : ℝ))⁻¹ • matAction21 (HOf i) (vecOfL (subD0.getD (mOf i).val zero21L))
  let S : Finset (Fin 21 → ℝ) := Finset.univ.image eOf
  obtain ⟨w, hw_nn, hw_eq⟩ := tangent_of_inCone_diffs S (((subU1.getD m.val 0 : ℝ))⁻¹ • vecOfL (subD0.getD m.val zero21L))
    (fun i : Fin (finalRays cert).length => vecOfL ((finalRays cert).getD i.val zero21L))
    (fun i => ⟨eOf i, Finset.mem_image_of_mem eOf (Finset.mem_univ i), cOf i, (hcPosOf i).le, hEqOf i⟩) hInCone
  refine ⟨fun x => if x ∈ S then w x else 0, ?_, fun x => by dsimp only; split_ifs with hx; exact hw_nn x hx; exact le_rfl,
    S, fun k => ?_⟩
  · intro x hx
    have hxS : x ∈ S := by by_contra hn; simp [hn] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    exact ⟨⟨(mOf i).val, by omega⟩, HOf i, hStabOf i, rfl⟩
  · rw [hw_eq k]; refine Finset.sum_congr rfl fun x hx => by simp [hx]


def E6Star_orb0_act : List Nat := [0, 1, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26]
def E6Star_orb0_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
  A0_inv_lcm := 36,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -6, 6, 12, 6, -6, -6, 6, -6, -12, 12, -6, -12, 6, 6, 12, 12, -12, 6, 6, -6],
    [1, 6, -6, -12, -6, 6, -12, -6, 6, 12, -12, -12, 12, 12, -6, -12, -12, 12, -6, -6, 6],
    [-1, -6, 6, -6, 6, -6, 12, 6, -6, -12, 12, -6, 6, -12, 6, 12, 12, -12, 6, 6, -6],
    [-1, -6, 6, 12, 6, -6, 12, 6, -6, 6, -6, 12, -12, -12, 6, -6, 12, 6, 6, 6, -6],
    [1, 6, -6, 6, -6, 6, 6, -6, 6, -6, -12, 6, -6, -6, -6, 6, -12, 12, -6, -6, 6],
    [4, -12, -24, -12, 12, 24, 24, -24, -12, 12, -12, -12, 12, -24, 12, -12, -12, 12, -24, 12, -12],
    [-6, 18, 18, 0, 0, 0, 0, 18, 18, 0, 0, 18, 0, 18, 0, 0, 0, 0, 18, 0, 18],
    [5, -6, -12, -6, -12, -6, -6, -12, -6, 6, -6, -6, -12, -12, 6, -6, -6, 6, -12, -12, -6],
    [3, 0, 0, 0, 0, -18, -18, 0, 0, -18, 0, 0, 0, 0, -18, 0, 0, -18, 0, 0, 0],
    [-1, -6, 6, 12, -12, -6, -6, 6, -6, 6, 12, -6, 6, 6, -12, 12, 12, -12, 6, 6, -6],
    [8, -24, -12, 12, -12, -24, 12, -12, -24, -12, 12, -24, -12, -12, -12, 12, 12, -12, -12, -12, -24],
    [-6, 18, 18, 0, 18, 18, 0, 0, 0, 0, 0, 18, 18, 0, 0, 0, 0, 0, 0, 18, 18],
    [-3, 0, -18, 0, 0, 18, 0, 0, 18, 18, 0, 0, 0, 0, 18, 0, 0, 18, 0, 0, 0],
    [1, -12, -6, -12, 12, 6, -12, 12, 6, -6, -12, 6, -6, -6, 12, -12, -12, 12, -6, -6, 6],
    [4, -12, -24, 24, -24, -12, -12, 12, 24, 12, -12, -12, -24, 12, 12, -12, -12, 12, 12, -24, -12],
    [3, 0, 0, -18, 0, 0, 0, 0, -18, -18, 0, 0, 0, 0, -18, 0, 0, -18, 0, 0, 0],
    [-1, -6, 6, -6, 6, -6, 12, -12, -6, 6, 12, -6, 6, 6, -12, 12, 12, -12, 6, 6, -6],
    [0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 12, 6, 12, -12, -6, 12, -12, -6, 6, 12, -6, 6, 6, 6, -6, -6, 6, 6, 6, -6],
    [0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
],
  E0 := [
    [0, -1, 1, -1, -1, 1, -2, 3, -1, 0, -1, -4, 3, 0, -2, -2, 0, -1, 0, 2, 6],
    [0, 1, -1, 1, 1, -1, -4, 3, -2, 0, 1, -2, 3, -3, -1, -4, 0, 1, 6, 1, 0],
    [0, 2, -2, -1, 2, 1, -2, 0, -1, 0, 2, 2, 0, 0, -2, 4, -3, -1, 0, 2, 0],
    [0, 1, -1, 1, 1, -1, 2, 0, -2, 0, -2, -2, 3, 0, 2, -4, 0, 1, 0, -2, 0],
    [0, -1, 1, -1, -1, 1, 4, 0, -1, -3, -1, -4, 3, 3, 1, -2, 0, -1, 0, -1, 0],
    [0, -1, -2, 2, 2, 1, 4, 0, -1, -3, -1, 2, 0, 0, -2, -2, 0, 2, 0, 2, 0],
    [0, 1, -1, 1, 1, -1, -4, 3, -2, 0, 1, -2, 0, 0, 2, 2, 0, -2, 0, -2, 0],
    [0, -1, 1, -1, -1, 1, -2, 3, -1, 0, -1, -4, 0, 3, 1, 4, -3, -1, 0, -1, 0],
    [0, -2, 2, -2, 1, -1, 2, 0, 1, -3, 1, -2, 0, 3, -1, 2, -3, 1, 0, 1, 0],
    [0, 2, -2, 2, -1, -2, -2, 0, -1, 0, 2, 2, 0, 0, -2, -2, 0, 2, 0, 2, 0],
    [6, -1, -2, -1, 2, 1, -2, 3, -1, 0, -1, -4, 3, 0, 1, -2, 0, -1, 0, -1, 0],
    [0, -2, 2, 1, -2, -1, 2, 0, -2, 0, 1, -2, 3, 0, -1, -4, 0, 1, 0, 1, 0],
    [0, 1, 2, -2, -2, -1, -4, 3, -2, 0, 1, -2, 0, 0, -1, 2, 0, 1, 0, 1, 0],
    [0, 1, -1, 1, 1, -1, 2, 0, 1, -3, -2, -2, 0, 3, 2, 2, -3, -2, 0, 1, 0],
    [0, 2, -2, 2, -1, 1, -2, 0, -1, 0, 2, 2, 0, 0, -2, -2, 0, 2, 0, -1, 0],
    [0, 2, -2, 2, 2, -2, -2, 0, -1, 0, 2, 2, 0, 0, -2, -2, 0, 2, 0, -1, 0],
    [0, -2, 2, -2, 1, 2, 2, 0, 1, -3, -2, -2, 0, 3, 2, 2, -3, -2, 0, 1, 0],
    [0, 1, -1, 1, 1, -1, -4, 3, -2, 0, 1, -2, 0, 0, -1, 2, 0, 1, 0, 1, 0],
    [0, 1, -1, 1, 1, -1, 2, 0, -2, 0, 1, -2, 3, 0, -1, -4, 0, 1, 0, 1, 0],
    [0, -1, 1, -1, -1, 1, -2, 3, -1, 0, -1, -4, 3, 0, 1, -2, 0, -1, 0, -1, 0]
],
  E0_mults := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  steps := []
}
def E6Star_orb0_wits : List DirWitnessData := [
  ⟨2, [[0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[1, -1, 0, 0, 1, 0], [1, -1, 0, 1, 0, 0], [2, -2, 1, 0, 0, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1]], 24, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 0, 1, -2, 0, 1], [0, 1, 0, -2, 0, 2], [0, 1, 0, -1, -1, 1], [1, 0, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 1, 0, 0, -1], [-2, 0, 1, 0, 0, -1], [-1, 0, 1, -1, 0, 0], [-1, 0, 1, 0, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 1, 0, -1, -1], [0, 0, 1, 0, 0, -1], [0, 1, 1, 0, -1, -1], [0, 0, 1, 0, -1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0]], [[0, 0, 0, 0, 1, 0], [-1, 0, 1, 0, 0, 0], [-1, 1, 0, 1, 0, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 1, 0, 0]], 24, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[1, -1, 0, 0, 1, 0], [1, -1, 0, 1, 0, 0], [2, -2, 1, 0, 0, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1]], 12, 1⟩,
  ⟨2, [[0, 1, 0, 0, 0, -1], [0, 1, 0, -1, 1, 0], [0, 1, 1, -2, 1, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 1, 0, -1, 0, 0]], [[1, 0, 0, -1, 1, 0], [1, 1, 0, -1, 0, 0], [1, 1, 1, -2, 0, -1], [1, 1, 0, -1, 0, -1], [0, 1, 0, 0, 0, -1], [0, 1, 0, -1, 0, 0]], 24, 1⟩,
  ⟨2, [[0, 1, 0, 0, 0, -1], [0, 1, 0, 1, -1, -1], [0, 1, 0, 1, 0, -1], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, -1, 1, 0, 0]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [-1, 0, 1, 1, 0, -1], [-1, 0, 1, 0, 0, 0], [0, -1, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0]], 24, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 0], [0, 0, 1, 0, -2, -1], [0, 1, 0, 1, -3, -1], [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 1, 0, 1, 0, -1], [-2, 0, 1, 0, 0, -1], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, 1, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 1, 0, -1], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, -1, -1], [0, 1, 0, 1, -1, -1], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, -1, 0]], [[0, 0, 0, 0, 1, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, 0]], 24, 1⟩,
  ⟨1, [[0, 0, 0, 1, 0, -1], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, -1, -1], [0, 1, 0, 1, -1, -1], [0, 0, 0, 1, -1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [-1, 1, 0, 1, -1, 0], [-1, 1, 1, 0, -1, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, -1, 0], [-1, 1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 1, -1, 0, 0], [0, 0, 1, 0, 0, -1], [0, 1, 1, 0, -1, -1], [0, 0, 1, 0, -1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, -1], [0, 1, 0, 1, 0, -1], [-1, 1, 0, 1, 0, -1], [0, 1, 0, 0, 0, -1], [0, 0, 0, 1, 0, -1]], 24, 1⟩,
  ⟨2, [[0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1], [1, 0, 0, -1, 1, 0]], [[1, -1, 0, 0, 0, 1], [1, -1, 0, 1, 0, 0], [2, -2, 1, 0, 0, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0]], 24, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [0, 0, 0, 0, 1, -1], [1, 0, 0, -1, 1, 0]], [[-1, 0, 0, 0, 0, 1], [-2, 1, 0, 1, -1, 0], [-3, 1, 1, 0, -1, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, -1, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 2, 0], [0, -2, 1, 0, 2, 0], [0, -1, 0, 1, 1, 0], [0, -1, 0, 0, 1, 1], [1, -1, 0, 0, 1, 0]], [[1, -1, 0, 0, 0, 1], [2, -1, 0, 0, 0, 0], [2, -2, 1, 0, 0, 0], [1, -1, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]], 12, 1⟩,
  ⟨2, [[0, 0, 1, -1, 0, -1], [0, 0, 1, 0, 0, -2], [0, 1, 1, 0, -1, -3], [0, 0, 1, 0, -1, -2], [1, 0, 0, 0, 0, -1], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [0, 1, 0, -2, 0, 2], [-1, 1, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 24, 1⟩,
  ⟨2, [[0, 0, 1, -1, -1, 0], [0, 0, 1, 0, -2, 0], [0, 1, 1, 0, -3, -1], [0, 0, 1, 0, -2, -1], [1, 0, 0, 0, -1, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [0, 1, 0, -2, 0, 2], [-1, 1, 0, -1, 0, 1], [0, 0, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0]], 24, 1⟩,
  ⟨1, [[0, 0, 0, 1, 0, -1], [0, 0, 0, 1, 0, -2], [0, 0, 1, 1, -1, -3], [0, 1, 0, 1, -1, -2], [0, 0, 0, 1, -1, -1], [1, 0, 0, 0, 0, -1]], [[1, -1, 0, 0, 0, 1], [1, -1, 0, 1, -1, 0], [2, -2, 1, 0, -1, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0], [1, -1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 1], [0, 0, 1, 0, -2, 0], [0, 1, 0, 1, -3, 0], [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, 0]], [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [0, 1, 0, -2, 0, 2], [0, 0, 1, -2, 0, 1], [0, 0, 0, -1, 0, 1], [1, 0, 0, -1, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, -1], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [-1, 1, 0, 1, 0, -2], [-1, 1, 1, 0, 0, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 0, 1, -1], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [-1, 1, 0, 1, 0, -2], [-1, 1, 1, 0, 0, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, -1]], 24, 1⟩
]

theorem E6Star_orb0_ddm_ok :
    checkDDMCert [E6Star_uL] (E6Star_orb0_act.map fun idx => E6Star_rows.getD idx zero21L) E6Star_orb0_cert = true := by
  decide +kernel

theorem E6Star_orb0_wits_ok :
    checkDirWitnessList (P6_4L 4) E6Star_orbW E6Star_orbU
      (E6Star_orbW.getD 0 zero21L) (E6Star_orbU.getD 0 0)
      (finalRays E6Star_orb0_cert) E6Star_orb0_wits = true := by
  decide +kernel

theorem E6Star_orb0_act_ok :
    (E6Star_orb0_act.all fun idx => Nat.blt idx E6Star_vs.length &&
      decide (dot21L (E6Star_orbW.getD 0 zero21L) (E6Star_rows.getD idx zero21L) = 0)) = true := by
  decide +kernel


def E6Star_orb1_act : List Nat := [0, 1, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26]
private def E6Star_orb1_cert_st0 : DDMStepData := {
  h_idx := 20,
  E_next := [
      [0, -1, 1, -1, -1, 1, -2, 4, -1, -1, -2, -6, 4, 1, 0, -2, -1, -2, 0, 1, 4],
      [0, -1, 1, -1, 0, 0, 0, 1, 0, -1, 0, -2, 1, 1, 0, 0, -1, 0, 0, 0, 0],
      [0, 1, -1, 1, -1, -1, -2, 2, -1, -1, 0, -2, 2, 1, 0, -2, -1, 0, 0, 1, 0],
      [0, -1, 1, -1, -1, 1, -2, 2, -1, 1, 0, -2, 2, -1, 0, -2, 1, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, -2, 2, -1, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -2, 2, 0, 0, -2, 0, 0, 0, 0, 0],
      [0, 1, -1, 1, 1, -1, -2, 2, -1, -1, 0, -2, 2, -1, 0, -2, -1, 0, 4, 1, 0],
      [0, 1, -1, -1, 1, 1, -2, 0, -1, 1, 2, 2, 0, -1, -2, 2, -1, 0, 0, 1, 0],
      [0, -1, 1, -1, -1, 1, 2, 0, -1, -1, 0, -2, 2, 1, 0, -2, 1, 0, 0, -1, 0],
      [0, -1, -1, 1, 1, 1, 2, 0, -1, -1, 0, 2, 0, -1, -2, -2, 1, 2, 0, 1, 0],
      [0, -1, 1, -1, -1, 1, -2, 2, -1, 1, 0, -2, 0, 1, 0, 2, -1, 0, 0, -1, 0],
      [4, -1, -1, -1, 1, 1, -2, 2, -1, 1, 0, -2, 2, -1, 0, -2, 1, 0, 0, -1, 0],
      [0, -1, 1, 1, -1, -1, 2, 0, -1, -1, 0, -2, 2, 1, 0, -2, -1, 0, 0, 1, 0],
      [0, 1, 1, -1, -1, -1, -2, 2, -1, -1, 0, -2, 0, 1, 0, 2, -1, 0, 0, 1, 0],
      [0, 1, -1, 1, 1, -1, -2, 0, -1, 1, 2, 2, 0, -1, -2, -2, 1, 2, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, -2, 2, 0, 0, -2, 0, 0, 0, 0, 2],
      [0, 0, 0, 0, 0, 0, -2, 2, -1, 0, 0, -2, 1, 0, 0, 0, 0, -1, 0, 0, 2],
      [0, -1, 1, -1, -1, 1, -2, 2, -1, 1, 0, -2, 2, -1, -2, -2, 1, 0, 0, 1, 4],
      [0, 1, -1, 1, -1, 1, -2, 2, -1, -1, 0, -2, 2, 1, -2, -2, -1, 0, 0, 1, 4],
      [0, -1, 1, -1, 0, 1, 0, 1, 0, -1, -1, -2, 1, 1, 0, 0, -1, -1, 0, 1, 2],
      [0, -1, 1, -1, 1, -1, 2, 0, -1, -1, 0, -2, 2, 1, 0, -2, -1, 2, 0, -1, 0],
      [0, -1, 1, -1, 1, -1, -2, 2, -1, -1, 2, -2, 0, 1, 0, 2, -1, 0, 0, -1, 0],
      [0, -1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
      [0, -3, 3, -3, 1, 1, 2, 0, 1, -3, 0, -2, 0, 3, 0, 2, -3, 0, 0, 1, 0],
      [0, 1, -1, 1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, -2, 0, 1, 0, 0, 0],
      [0, 1, -1, 1, 0, -1, -2, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, -1, 1, -1, -1, -2, 0, -1, 1, 2, 2, 0, -1, -2, -2, 1, 2, 0, 1, 0],
      [0, 3, -3, 3, -1, -1, -2, 0, -1, -1, 2, 2, 0, 1, -2, -2, -1, 2, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, -2, 1, 1, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, -2, 1, -1, 1, 1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0],
      [0, -1, 1, -1, -1, 1, -2, 0, -1, 3, 2, 2, 0, -3, -2, -2, 3, 2, 0, -1, 0],
      [0, 1, -1, 1, -1, 1, -2, 0, -1, 1, 2, 2, 0, -1, -2, -2, 1, 2, 0, -1, 0],
      [0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, -1, 1, 1, -1, -2, 2, -3, 1, 0, -2, 2, -1, 0, -2, 1, 2, 0, -1, 0],
      [0, 1, -1, 1, 1, -1, -6, 4, -3, 1, 2, -2, 0, -1, 0, 2, 1, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, -2, 1, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, 0, 0],
      [0, 1, -1, 1, 0, 0, -2, 1, -1, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0],
      [0, -1, 1, -1, 1, 1, -2, 2, -1, -1, 0, -2, 0, 1, 0, 2, -1, 0, 0, 1, 0],
      [0, 1, -1, 1, 1, -1, 2, 0, -3, 1, 0, -2, 4, -1, 0, -6, 1, 2, 0, -1, 0],
      [0, 1, -1, 1, 1, -1, -2, 2, -3, 1, 2, -2, 2, -1, 0, -2, 1, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 1, -1, -1, -2, 1, 1, 0, 0, 0],
      [0, 1, -1, 1, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, -2, 0, 1, 0, 0, 0],
      [0, -1, 1, -1, 1, 1, 2, 0, -1, -1, 0, -2, 2, 1, 0, -2, -1, 0, 0, 1, 0]
],
  keep_map := [(0, 0), (1, 6), (2, 7), (4, 8), (5, 9), (7, 10), (8, 1), (10, 2), (11, 11), (12, 12), (13, 13), (15, 3), (16, 14), (18, 4), (19, 5)],
  pair_decomps := [
    (0, 3, 1, [(15, 8)]),
    (0, 6, 1, [(16, 8)]),
    (0, 9, 1, [(17, 2)]),
    (0, 14, 1, [(18, 2)]),
    (0, 17, 1, [(19, 8)]),
    (8, 3, 1, [(20, 2)]),
    (8, 6, 1, [(21, 2)]),
    (8, 9, 1, [(22, 2)]),
    (8, 14, 1, [(23, 2)]),
    (8, 17, 1, [(24, 2)]),
    (10, 3, 1, [(25, 8)]),
    (10, 6, 1, [(26, 8)]),
    (10, 9, 1, [(27, 2)]),
    (10, 14, 1, [(28, 2)]),
    (10, 17, 1, [(29, 8)]),
    (15, 3, 1, [(30, 8)]),
    (15, 6, 1, [(31, 8)]),
    (15, 9, 1, [(32, 2)]),
    (15, 14, 1, [(33, 2)]),
    (15, 17, 1, [(34, 8)]),
    (18, 3, 1, [(35, 2)]),
    (18, 6, 1, [(36, 2)]),
    (18, 9, 1, [(37, 2)]),
    (18, 14, 1, [(38, 2)]),
    (18, 17, 1, [(39, 2)]),
    (19, 3, 1, [(40, 2)]),
    (19, 6, 1, [(41, 2)]),
    (19, 9, 1, [(42, 2)]),
    (19, 14, 1, [(43, 2)]),
    (19, 17, 1, [(44, 2)])
  ]
}
def E6Star_orb1_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
  A0_inv_lcm := 12,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -3, 3, 3, 3, -3, -3, 3, -3, -6, 0, 3, -3, -3, 3, 6, -3, 3, -3, 0, 0],
    [0, 3, -3, -3, -3, 3, -3, -3, 3, 6, 0, -3, -3, 3, 3, -6, 3, -3, 3, 0, 0],
    [0, -3, 3, -3, 3, -3, 3, 3, -3, -6, 0, 3, -3, 3, -3, 6, -3, 3, -3, 0, 0],
    [0, -3, 3, 3, 3, -3, 3, 3, -3, 0, 0, -3, 3, -3, -3, 0, -3, 3, 3, 0, 0],
    [0, 3, -3, 3, -3, 3, 3, -3, 3, 0, 0, -3, 3, -3, -3, 0, 3, -3, 3, 0, 0],
    [2, -6, -6, -6, 6, 6, 6, -6, -6, 0, 0, -6, -6, 6, -6, 0, -6, -6, 6, -12, 0],
    [-2, 12, 6, 0, -6, 0, 0, 0, 6, 6, -6, 6, 6, 0, 6, -6, 6, 0, -6, 12, 6],
    [2, -3, -3, -3, -3, -3, -3, -3, -3, 0, 0, -3, -3, -3, -3, 0, -3, -3, 3, -6, -6],
    [0, -3, -3, 3, 3, -3, -3, 3, 3, -6, 6, -3, 3, -3, -3, 0, 3, 3, -3, 0, 0],
    [-1, -6, 0, 6, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0],
    [2, -18, -6, 6, 6, -6, 6, 6, -6, -12, 12, -6, -6, -6, -6, 12, -6, 6, 6, -12, -12],
    [-2, 12, 6, 0, 0, 6, 0, -6, 0, 6, -6, 6, 6, 6, 0, -6, 6, 0, -6, 6, 12],
    [0, 3, -3, -3, -3, 3, -3, -3, 3, 6, -6, 3, -3, 3, 3, 0, -3, -3, 3, 0, 0],
    [1, 0, 0, -6, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, -6, 0, -6, 0, 0, 0],
    [2, -6, -6, 6, -6, -6, -6, 6, 6, 0, 0, -6, -6, -6, 6, 0, -6, -6, 6, 0, -12],
    [0, -3, -3, -3, 3, 3, 3, 3, -3, -6, 6, -3, 3, -3, -3, 0, 3, 3, -3, 0, 0],
    [-1, -6, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0],
    [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 3, 3, -3, -3, 3, -3, -3, 0, 0, 3, -3, 3, 3, 0, -3, -3, 3, 0, 0],
    [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
],
  E0 := [
    [0, -1, 1, -1, -1, 1, -2, 4, -1, -1, -2, -6, 4, 1, 0, -2, -1, -2, 0, 1, 4],
    [0, 1, -1, 1, 1, -1, -2, 2, -1, -1, 0, -2, 2, -1, 0, -2, -1, 0, 4, 1, 0],
    [0, 1, -1, -1, 1, 1, -2, 0, -1, 1, 2, 2, 0, -1, -2, 2, -1, 0, 0, 1, 0],
    [0, 1, -1, 1, 1, -1, 2, -2, -1, 1, 0, 2, 0, -1, 0, -2, 1, 2, 0, -1, 0],
    [0, -1, 1, -1, -1, 1, 2, 0, -1, -1, 0, -2, 2, 1, 0, -2, 1, 0, 0, -1, 0],
    [0, -1, -1, 1, 1, 1, 2, 0, -1, -1, 0, 2, 0, -1, -2, -2, 1, 2, 0, 1, 0],
    [0, 1, -1, 1, 1, -1, -2, 0, -1, 1, 2, 2, -2, -1, 0, 2, 1, 0, 0, -1, 0],
    [0, -1, 1, -1, -1, 1, -2, 2, -1, 1, 0, -2, 0, 1, 0, 2, -1, 0, 0, -1, 0],
    [0, -1, 1, -1, 0, 0, 0, 1, 0, -1, 0, -2, 1, 1, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, 0, 0],
    [0, 1, -1, 1, -1, -1, -2, 2, -1, -1, 0, -2, 2, 1, 0, -2, -1, 0, 0, 1, 0],
    [4, -1, -1, -1, 1, 1, -2, 2, -1, 1, 0, -2, 2, -1, 0, -2, 1, 0, 0, -1, 0],
    [0, -1, 1, 1, -1, -1, 2, 0, -1, -1, 0, -2, 2, 1, 0, -2, -1, 0, 0, 1, 0],
    [0, 1, 1, -1, -1, -1, -2, 2, -1, -1, 0, -2, 0, 1, 0, 2, -1, 0, 0, 1, 0],
    [0, 1, -1, 1, 0, 0, 0, -1, 0, 0, 1, 2, -1, 0, -1, 0, 0, 1, 0, 0, 0],
    [0, -1, 1, -1, -1, 1, -2, 2, -1, 1, 0, -2, 2, -1, 0, -2, 1, 0, 0, -1, 0],
    [0, 1, -1, 1, 1, -1, -2, 0, -1, 1, 2, 2, 0, -1, -2, -2, 1, 2, 0, -1, 0],
    [0, -1, 1, -1, 1, 1, 2, -2, 1, -1, 0, 2, -2, 1, 0, 2, -1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, -2, 2, -1, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -2, 2, 0, 0, -2, 0, 0, 0, 0, 0]
],
  E0_mults := [3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 3, 3, 3, 3, 6, 3, 3, 3, 6, 6],
  steps := [E6Star_orb1_cert_st0]
}
def E6Star_orb1_wits : List DirWitnessData := [
  ⟨0, [[0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, 1], [0, 0, -1, 0, 2, 2], [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[1, 0, -1, 0, 1, 1], [1, 0, -1, 1, 1, 0], [2, 0, -1, 0, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, 0], [0, 0, -1, 1, 1, 1], [0, 0, -1, 0, 2, 2], [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 0, 1], [1, 0, -1, 0, 1, 1]], [[1, 0, -1, 0, 1, 1], [1, 0, -1, 1, 1, 0], [2, 0, -1, 0, 2, 0], [1, 1, -1, 0, 1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [0, 0, 1, 0, 0, -2], [0, 1, 0, 1, 0, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, 0, -1], [1, 0, 0, 0, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 0, 1, -1], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [-1, 1, 0, 1, 0, -2], [-1, 1, 1, 0, 0, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 1], [0, 0, -1, 0, 0, 2], [0, 1, -2, 1, -1, 2], [0, 1, -1, 0, -1, 1], [1, 0, -1, 0, 0, 1], [0, 1, -1, 0, 0, 1]], [[1, -1, 0, -1, 1, 1], [1, -1, 0, -1, 0, 2], [2, -1, 0, -2, 0, 2], [1, -1, 1, -2, 0, 1], [0, 0, 0, -1, 0, 1], [1, 0, 0, -1, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 0, 1, -1, 0, -1]], [[0, 1, -1, 0, 1, 0], [-1, 2, -1, 1, 0, -1], [-1, 3, -1, 0, 0, -1], [0, 2, -1, 0, 0, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, -1, 0, 1], [0, 0, 0, -1, 0, 2], [0, 1, 0, -2, 0, 2], [0, 0, 1, -2, 0, 1], [1, 0, 0, -1, 0, 1], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1], [-1, 1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 1, 0, -1, -1], [0, 0, 1, 0, 0, -1], [0, 1, 1, 0, -1, -1], [0, 0, 1, 0, -1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0]], [[0, 0, 0, 0, 1, 0], [-1, 0, 1, 0, 0, 0], [-1, 1, 0, 1, 0, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 1, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 1, 0, 0, 0, -1], [0, 1, 0, -1, 1, 0], [0, 1, 1, -2, 1, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 1, 0, -1, 0, 0]], [[1, 0, 0, -1, 1, 0], [1, 1, 0, -1, 0, 0], [1, 1, 1, -2, 0, -1], [1, 1, 0, -1, 0, -1], [0, 1, 0, 0, 0, -1], [0, 1, 0, -1, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 1, 0, 0, 0, -1], [0, 1, 0, 1, -1, -1], [0, 1, 0, 1, 0, -1], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, -1, 1, 0, 0]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [-1, 0, 1, 1, 0, -1], [-1, 0, 1, 0, 0, 0], [0, -1, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 1, 0, -1], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, -1, -1], [0, 1, 0, 1, -1, -1], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, -1, 0]], [[0, 0, 0, 0, 1, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1], [1, 0, 0, -1, 1, 0]], [[1, -1, 0, 0, 0, 1], [1, -1, 0, 1, 0, 0], [2, -2, 1, 0, 0, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0]], 12, 1⟩,
  ⟨2, [[0, 1, 0, -1, 0, 0], [0, 1, 0, -1, 0, -1], [0, 1, 1, -2, -1, -1], [0, 1, 0, -1, -1, 0], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[1, -1, 0, -1, 1, 1], [2, -1, 0, -1, 0, 1], [2, -2, 1, -2, 0, 1], [1, -1, 0, -1, 0, 1], [1, 0, 0, -1, 0, 0], [1, -1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 1, 2], [0, 1, -2, 0, 2, 2], [0, 0, -1, 0, 2, 1], [1, 0, -1, 0, 1, 1], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 1, 0, -1], [-1, 0, 0, 1, 0, 0], [-1, 1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 1, -1, -1, 0], [0, 0, 1, 0, -2, 0], [0, 1, 1, 0, -3, -1], [0, 0, 1, 0, -2, -1], [1, 0, 0, 0, -1, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [0, 1, 0, -2, 0, 2], [-1, 1, 0, -1, 0, 1], [0, 0, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, 0], [0, 0, 1, -1, 1, -1], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 1, -1, 0, 0]], [[1, 0, -1, 0, 1, 1], [1, 0, -1, 1, 0, 1], [2, 0, -1, 0, 0, 2], [2, 0, -1, 0, 0, 1], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 0], [0, 0, -1, 0, 0, 1], [0, 1, -2, 1, -1, 1], [0, 1, -1, 0, -1, 1], [1, 0, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0]], [[0, -1, 0, 0, 1, 0], [-1, -1, 0, 1, 0, 0], [-1, -1, 0, 1, 0, -1], [-1, -1, 1, 0, 0, -1], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, 1, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[1, -1, 0, 0, 1, 0], [1, -1, 0, 1, 0, 0], [2, -2, 1, 0, 0, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, -1], [0, 0, -1, 1, 1, -1], [0, 0, -1, 0, 2, -1], [0, 1, -1, 0, 1, -1], [0, 0, 0, 0, 0, -1], [1, 0, -1, 0, 1, 0]], [[1, 0, -1, 0, 0, 1], [1, 0, -1, 1, -1, 0], [2, 0, -1, 0, -1, 0], [1, 1, -1, 0, -1, 0], [1, 0, 0, 0, -1, 0], [0, 0, 0, 0, -1, 0]], 12, 1⟩,
  ⟨2, [[0, 1, 0, 0, -1, 0], [0, 1, 0, -1, 0, 1], [0, 1, 1, -2, -1, 1], [0, 1, 0, -1, -1, 1], [1, 0, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0]], [[1, 0, 0, -1, 1, 0], [1, 1, 0, -1, 0, 0], [1, 1, 1, -2, 0, -1], [1, 1, 0, -1, 0, -1], [0, 1, 0, -1, 0, 0], [0, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, -1, -1], [0, 1, 0, 1, -1, -1], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, -1]], [[0, 0, 0, 0, 1, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 1, 0, -1], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, -1, -1], [0, 1, 0, 1, -1, -1], [0, 0, 0, 1, -1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [-1, 1, 0, 1, -1, 0], [-1, 1, 1, 0, -1, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, -1, 0], [-1, 1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, 1], [0, 0, 0, -1, 0, 2], [0, 1, 0, -1, -1, 2], [0, 0, 1, -1, -1, 1], [1, 0, 0, -1, 0, 1], [0, 0, 0, 0, -1, 1]], [[1, -1, 0, 0, 1, 0], [1, -1, 1, 0, 0, -1], [2, -1, 0, 1, 0, -1], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 0, 0, -1, 0, 2], [0, 1, 0, -2, 0, 2], [0, 0, 1, -2, 0, 1], [0, 0, 0, -1, 1, 1], [1, 0, 0, -1, 0, 1]], [[-1, 0, 0, 0, 0, 1], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 1, 0], [-1, 1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 2], [0, -1, 0, 1, -1, 2], [0, -1, 1, 0, -1, 1], [0, 0, 0, 0, -1, 1], [1, -1, 0, 0, 0, 1]], [[1, -1, 0, 0, 0, 1], [2, -1, 0, 0, 0, 0], [2, -1, 0, 1, -1, 0], [1, -1, 1, 0, -1, 0], [1, 0, 0, 0, -1, 0], [1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 1, -1, 0, 0], [0, 0, 1, 0, 0, -1], [0, 1, 1, 0, -1, -1], [0, 0, 1, 0, -1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, -1], [0, 1, 0, 1, 0, -1], [-1, 1, 0, 1, 0, -1], [0, 1, 0, 0, 0, -1], [0, 0, 0, 1, 0, -1]], 12, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, 0, 1, 0, -2], [0, 0, 1, 0, 0, -3], [0, 1, 0, 0, 0, -2], [1, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, -1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 0, 1, 0, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, -1], [0, 0, 0, 1, 0, -2], [0, 0, 1, 0, 0, -3], [0, 1, 0, 0, 0, -2], [1, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, -1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 0, 1, 0, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[1, -1, 0, 0, 1, 0], [1, -1, 0, 1, 0, 0], [2, -2, 1, 0, 0, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 0], [0, 0, 1, 0, -2, -1], [0, 1, 0, 1, -3, -1], [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 1, 0, 1, 0, -1], [-2, 0, 1, 0, 0, -1], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, 1, 0, -1]], 12, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [0, 0, 0, 0, 1, -1], [1, 0, 0, -1, 1, 0]], [[-1, 0, 0, 0, 0, 1], [-2, 1, 0, 1, -1, 0], [-3, 1, 1, 0, -1, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, -1, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 1, -1, 0, -1], [0, 0, 1, 0, 0, -2], [0, 1, 1, 0, -1, -3], [0, 0, 1, 0, -1, -2], [1, 0, 0, 0, 0, -1], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [0, 1, 0, -2, 0, 2], [-1, 1, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 1, 0, -1], [0, 0, 0, 1, 0, -2], [0, 0, 1, 1, -1, -3], [0, 1, 0, 1, -1, -2], [0, 0, 0, 1, -1, -1], [1, 0, 0, 0, 0, -1]], [[1, -1, 0, 0, 0, 1], [1, -1, 0, 1, -1, 0], [2, -2, 1, 0, -1, 0], [2, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0], [1, -1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 0, -1, 1], [0, 0, 0, 1, -2, 0], [0, 1, 0, 1, -3, 0], [0, 0, 1, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 0, 0, 1, -1, 0]], [[0, -1, 0, 0, 1, 1], [0, -2, 1, 0, 0, 1], [0, -2, 0, 1, 0, 2], [0, -1, 0, 0, 0, 2], [0, -1, 0, 0, 0, 1], [1, -1, 0, 0, 0, 1]], 12, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 2], [0, -1, 0, 1, -1, 2], [0, -1, 1, 0, -1, 1], [0, 0, 0, 0, -1, 1], [1, -1, 0, 0, 0, 1]], [[1, -1, 0, 0, 0, 1], [2, -1, 0, 0, 0, 0], [2, -1, 0, 1, -1, 0], [1, -1, 1, 0, -1, 0], [1, 0, 0, 0, -1, 0], [1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 1], [0, 0, 1, 0, -2, 0], [0, 1, 0, 1, -3, 0], [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, 0]], [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [0, 1, 0, -2, 0, 2], [0, 0, 1, -2, 0, 1], [0, 0, 0, -1, 0, 1], [1, 0, 0, -1, 0, 1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 0, 0, 0], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [1, -1, 0, 0, 0, 0]], [[0, -1, 0, 0, 0, 1], [0, -1, 0, 0, 0, 0], [-1, -1, 0, 1, -1, 0], [-1, -1, 1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 1, -1, -1], [0, 0, 0, 1, 0, -2], [0, 0, 1, 1, -1, -3], [0, 1, 0, 1, -1, -2], [1, 0, 0, 0, 0, -1], [0, 0, 0, 1, 0, -1]], [[0, -1, 0, 0, 1, 1], [-1, -1, 0, 1, 0, 1], [-1, -2, 1, 0, 0, 2], [0, -1, 0, 0, 0, 2], [-1, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 1]], 12, 1⟩,
  ⟨0, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, -2, 0], [0, 1, 0, 1, -3, 0], [0, 0, 1, 0, -2, 0], [0, 0, 0, 0, -1, 1], [1, 0, 0, 0, -1, 0]], [[1, -1, 0, 0, 0, 1], [1, -2, 1, 0, 0, 0], [2, -2, 0, 1, 0, 0], [2, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0]], 12, 1⟩,
  ⟨2, [[0, 0, 0, 0, -1, 0], [0, 0, 0, 1, -2, 0], [0, 1, 0, 1, -3, -1], [0, 0, 1, 0, -2, -1], [1, 0, 0, 0, -1, 0], [0, 0, 0, 1, -1, -1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, -1], [-3, 1, 0, 1, 0, -1], [-2, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, 0, 1, -1], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [-1, 1, 0, 1, 0, -2], [-1, 1, 1, 0, 0, -3], [0, 1, 0, 0, 0, -2], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 0, -1]], 12, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [0, 0, 0, -1, 1, 0], [1, 0, 0, -1, 0, 0]], [[0, -1, 0, 0, 0, 1], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0], [1, -1, 0, 0, 0, 0]], 12, 1⟩,
  ⟨2, [[0, 1, 0, 0, -1, -1], [0, 1, 0, -1, 0, -1], [0, 1, 1, -2, -1, -1], [0, 1, 0, -1, -1, 0], [1, 0, 0, -1, 0, 0], [0, 1, 0, -1, 0, 0]], [[1, -1, 0, -1, 1, 1], [1, -1, 0, -1, 0, 2], [1, -2, 1, -2, 0, 2], [1, -1, 0, -1, 0, 1], [0, 0, 0, -1, 0, 1], [0, -1, 0, 0, 0, 1]], 12, 1⟩
]

theorem E6Star_orb1_ddm_ok :
    checkDDMCert [E6Star_uL] (E6Star_orb1_act.map fun idx => E6Star_rows.getD idx zero21L) E6Star_orb1_cert = true := by
  decide +kernel

theorem E6Star_orb1_wits_ok :
    checkDirWitnessList (P6_4L 4) E6Star_orbW E6Star_orbU
      (E6Star_orbW.getD 1 zero21L) (E6Star_orbU.getD 1 0)
      (finalRays E6Star_orb1_cert) E6Star_orb1_wits = true := by
  decide +kernel

theorem E6Star_orb1_act_ok :
    (E6Star_orb1_act.all fun idx => Nat.blt idx E6Star_vs.length &&
      decide (dot21L (E6Star_orbW.getD 1 zero21L) (E6Star_rows.getD idx zero21L) = 0)) = true := by
  decide +kernel


def E6Star_orb2_sub0_act : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19]
def E6Star_orb2_sub0_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
  A0_inv_lcm := 60,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
    [5, -6, -12, -12, 12, 18, -6, 12, -12, -12, -6, 12, 6, -12, -6, 12, -24, -6, 24, 24, -18],
    [-5, 6, 12, 12, -12, -18, 6, -12, 12, -18, 6, -12, -6, 12, 6, -12, -6, 6, 6, -24, 18],
    [5, -6, -12, -12, 12, -12, -6, 12, -12, 18, -6, 12, 6, -12, -6, 12, -24, 24, -6, 24, -18],
    [-5, 6, 12, 12, -12, 12, 6, -12, 12, 12, 6, -12, -6, -18, 6, -12, 24, -24, -24, 6, 18],
    [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0, -30, 30, -30, -30, -30, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -30, 0, 0, 0, -30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, -6, 18, 18, 12, -12, -6, -18, 18, -12, -6, -18, 6, 18, -6, 12, 6, -6, -6, -6, 12],
    [-5, 6, -18, -18, 18, 12, 6, -12, -18, -18, 6, 18, -6, 12, 6, -12, -6, 6, 6, 6, -12],
    [-5, 6, -18, -18, 18, 12, -24, 18, -18, -18, 6, 18, 24, -18, 6, -12, -6, 6, 6, 6, -12],
    [0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -30, -30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, -6, -12, 18, -18, -12, -6, 12, 18, -12, -6, 12, 6, -12, -6, 12, 6, -6, -6, -6, 12],
    [-5, 6, 12, 12, -12, -18, 6, -12, 12, -18, 6, -12, -6, 12, -24, 18, -6, 6, 6, 6, -12],
    [0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-5, 6, -18, -18, 18, -18, 6, 18, -18, 12, 6, -12, -6, 12, 6, -12, -6, 6, 6, 6, -12],
    [-5, 6, -18, -18, 18, -18, 6, 18, -18, 12, -24, 18, 24, -18, 6, -12, -6, 6, 6, 6, -12],
    [0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, -6, 18, 18, -18, 18, -6, -18, 18, 18, -6, -18, -24, -12, 24, 12, 6, -6, -6, -6, 12],
    [20, -24, 12, 12, -12, 12, 36, -12, 12, 12, 36, -12, -36, 12, 36, -12, 24, -24, -24, -24, 48]
],
  E0 := [
    [0, -2, 2, -2, 2, 0, 0, 0, 3, -3, -3, 0, 0, -2, 2, 0, -3, -3, 10, 3, 2],
    [0, -2, 2, -2, 2, 0, 0, 0, 3, -3, -3, 0, -5, 3, 2, 10, -3, -3, 0, 3, 2],
    [0, 2, -2, 2, -2, 0, 0, -5, 2, 3, 3, 10, -5, -3, -2, 0, 3, 3, 0, -3, -2],
    [0, 3, -3, -2, 2, 0, 0, 0, -2, 2, 2, 0, 5, -2, -3, 0, -3, -3, 0, 3, 2],
    [0, -1, 1, -1, 1, 0, 0, 0, -1, 1, -4, 0, 0, -1, 1, 0, 1, 1, 0, -1, 6],
    [0, 2, -2, 2, -2, 0, 0, 0, -3, -2, 3, 0, 0, 2, -2, 0, 3, 3, 0, -3, -2],
    [0, -2, 2, -2, 2, 0, 10, -5, 3, -3, -3, 0, 0, 3, 2, 0, -3, -3, 0, 3, 2],
    [0, -2, -3, 3, 2, 0, 0, 5, -2, -3, -3, 0, 0, -2, -3, 0, 2, 2, 0, 3, 2],
    [0, -1, 1, -1, 1, 0, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, -4, 0, -1, 6],
    [0, 2, -2, 2, -2, 0, 0, 0, -3, 3, 3, 0, 0, 2, -2, 0, -2, 3, 0, -3, -2],
    [0, 1, -1, 1, -1, -5, 0, 0, 1, -1, 4, 0, 0, 1, -1, 0, -1, 4, 0, -4, -6],
    [0, -2, 2, -2, -3, 0, 0, 0, 3, 2, -3, 0, 0, -2, 2, 0, 2, -3, 0, -2, 2],
    [0, -1, 1, -1, 1, 0, 0, 0, -1, 1, 1, 0, 0, -1, -4, 0, 1, 1, 0, 4, 6],
    [0, 2, -2, 2, -2, -5, 0, 0, 2, -2, -2, 0, 0, 2, 3, 0, -2, -2, 0, 2, -2],
    [10, -4, -1, -4, 4, 5, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
    [0, -1, 1, 4, -4, -5, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
    [0, 4, 1, -1, -4, -5, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
    [0, 4, -4, 4, 1, -5, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
    [0, -3, 3, -3, 3, 0, 0, 0, 2, -2, -2, 0, 0, 2, -2, 0, -2, -2, 0, 2, 8]
],
  E0_mults := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  steps := []
}
def E6Star_orb2_sub0_wits : List DirWitnessData := [
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 2, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 1, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [-1, 1, 0, -1, 0, 0], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, -1, 0, 1, 0, 1], [0, -1, 0, 1, 1, 1], [1, -1, 0, 0, 1, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 0, 1, 1]], [[0, 0, 0, 1, 0, -1], [1, -1, 1, 0, 0, -1], [1, -1, 1, 0, 1, -1], [0, 0, 1, 0, 0, -1], [0, -1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, 1, -1, -1, 1], [0, -1, 2, -1, -1, 1], [1, -1, 1, -1, 0, 1], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [1, -1, 1, 0, 0, -1], [1, -1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, 1], [0, -1, 0, 1, 1, 1], [1, -1, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 0, 0], [0, -1, 0, 2, 0, 0], [1, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 2, -1, -2, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, -1, 2, 1, 0], [1, 0, -1, 1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1], [1, -1, 1, -1, 2, -1], [0, -1, 1, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [-1, 1, 0, 0, 1, -1], [-2, 1, 0, 1, 1, -1], [-1, 0, 0, 1, 1, -1], [0, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 1, 0]], 2, 1⟩
]

theorem E6Star_orb2_sub0_ddm_ok :
    checkDDMCert [E6Star_uL, E6Star_d2_u1L] (E6Star_orb2_sub0_act.map fun idx => E6Star_d2_actRows.getD idx zero21L)
      E6Star_orb2_sub0_cert = true := by
  decide +kernel

theorem E6Star_orb2_sub0_wits_ok :
    checkStabWitnessList (P6_4L 4) (E6Star_orbW.getD 2 zero21L) E6Star_d2_subD0 E6Star_d2_subU1
      (E6Star_d2_subD0.getD 0 zero21L) (E6Star_d2_subU1.getD 0 0)
      (finalRays E6Star_orb2_sub0_cert) E6Star_orb2_sub0_wits = true := by
  decide +kernel

theorem E6Star_orb2_sub0_act_ok :
    (E6Star_orb2_sub0_act.all fun idx => Nat.blt idx E6Star_d2_actRows.length &&
      decide (dot21L (E6Star_d2_subD0.getD 0 zero21L) (E6Star_d2_actRows.getD idx zero21L) = 0)) = true := by
  decide +kernel


def E6Star_orb2_sub1_act : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20]
private def E6Star_orb2_sub1_cert_st0 : DDMStepData := {
  h_idx := 19,
  E_next := [
      [0, -4, 4, -4, 1, 3, 0, 0, 3, -3, -3, 0, -4, 3, 1, 8, -3, -3, 0, 3, 4],
      [0, -4, 4, -4, 1, 3, 8, -4, 3, -3, -3, 0, 0, 3, 1, 0, -3, -3, 0, 3, 4],
      [0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 2],
      [8, -4, 0, -4, 3, 5, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
      [0, -4, 4, -4, -1, 5, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
      [0, -2, 2, -2, 1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
      [0, 0, 0, 0, 1, -1, 0, 0, 1, -1, -1, 0, 0, -1, 1, 0, -1, -1, 4, 1, 0],
      [0, 0, 0, -4, 1, 3, 0, 0, -1, 1, 1, 0, 4, -1, -3, 0, -3, -3, 0, 3, 4],
      [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, -3, 0, 0, -1, 1, 0, 1, 1, 0, -1, 4],
      [0, 0, 0, 0, -1, 1, 0, 0, -1, -1, 1, 0, 0, 1, -1, 0, 1, 1, 0, -1, 0],
      [0, -4, 0, 0, 1, 3, 0, 4, -1, -3, -3, 0, 0, -1, -3, 0, 1, 1, 0, 3, 4],
      [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, -3, 0, -1, 4],
      [0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 1, 0, 0, 1, -1, 0, -1, 1, 0, -1, 0],
      [0, 0, 0, 0, -1, -1, 0, 0, 1, -1, -1, 0, 0, 1, 1, 0, -1, -1, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0],
      [0, -1, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 2, -1, 0, 0, 0, 0],
      [0, -4, 4, -4, -1, 1, 0, 0, 5, -1, -5, 0, -4, 1, 3, 8, -1, -5, 0, 1, 4],
      [0, -2, 2, 0, -1, -1, 0, 0, 1, -1, -1, 0, -2, 1, 1, 4, -1, -1, 0, 1, 0],
      [0, 0, 2, -2, -1, -1, 0, 0, 1, -1, -1, 0, -2, 1, 1, 4, -1, -1, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 2, -2, 1, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, -1, 1, -1, 0, 0, 2, -1, 1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
      [0, -4, 4, -4, -1, 1, 8, -4, 5, -1, -5, 0, 0, 1, 3, 0, -1, -5, 0, 1, 4],
      [0, -2, 2, 0, -1, -1, 4, -2, 1, -1, -1, 0, 0, 1, 1, 0, -1, -1, 0, 1, 0],
      [0, 0, 2, -2, -1, -1, 4, -2, 1, -1, -1, 0, 0, 1, 1, 0, -1, -1, 0, 1, 0],
      [0, 0, 0, 0, -1, 1, 0, -4, 1, 3, 3, 8, -4, -3, -5, 0, 3, 3, 0, 1, 4],
      [0, -4, 4, -4, -1, 1, 0, 0, 1, -1, 3, 0, 0, 1, -5, 0, -1, 3, 0, 1, 4],
      [0, -2, 2, -2, -1, 1, 0, 0, 1, 1, -1, 0, 0, -1, -1, 0, 1, -1, 0, 1, 4],
      [0, -4, 4, 0, -3, -1, 0, 0, -1, 1, 1, 0, 0, -1, -3, 0, 1, 1, 0, 3, 4],
      [0, 0, 4, -4, -3, -1, 0, 0, -1, 1, 1, 0, 0, -1, -3, 0, 1, 1, 0, 3, 4],
      [4, 0, -2, 0, 1, 1, 0, -2, 1, 1, 1, 4, -2, -1, -1, 0, 1, 1, 0, -1, 0],
      [4, -2, 0, -2, 1, 1, 0, 0, 1, -1, 1, 0, 0, 1, -1, 0, -1, 1, 0, -1, 0],
      [8, -4, 0, -4, 1, 3, 0, 0, 3, 1, -3, 0, 0, -1, 1, 0, 1, -3, 0, -1, 4],
      [2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, -1, 1, 0, -2, 1, 1, 1, 4, -2, -1, -1, 0, 1, 1, 0, -1, 0],
      [0, -2, 2, -2, -1, 1, 0, 0, 1, -1, 1, 0, 0, 1, -1, 0, -1, 1, 0, -1, 0],
      [0, -4, 4, -4, -3, 3, 0, 0, 3, 1, -3, 0, 0, -1, 1, 0, 1, -3, 0, -1, 4],
      [0, -1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, -1, 0, -4, 3, 1, 1, 8, -4, -1, -3, 0, 1, 1, 0, -1, 4],
      [0, -4, 4, -4, 1, -1, 0, 0, 3, -3, 1, 0, 0, 3, -3, 0, -3, 1, 0, -1, 4],
      [0, -1, 1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2],
      [0, -4, 4, 0, -1, -3, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
      [0, 0, 4, -4, -1, -3, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4]
],
  keep_map := [(0, 6), (1, 0), (3, 7), (4, 8), (5, 9), (6, 1), (7, 10), (8, 11), (9, 12), (12, 2), (13, 13), (14, 3), (17, 4), (18, 5)],
  pair_decomps := [
    (1, 2, 1, [(14, 32)]),
    (1, 10, 1, [(15, 32)]),
    (1, 11, 1, [(16, 4)]),
    (1, 15, 1, [(17, 16)]),
    (1, 16, 1, [(18, 16)]),
    (6, 2, 1, [(19, 32)]),
    (6, 10, 1, [(20, 32)]),
    (6, 11, 1, [(21, 4)]),
    (6, 15, 1, [(22, 16)]),
    (6, 16, 1, [(23, 16)]),
    (12, 2, 1, [(24, 2)]),
    (12, 10, 1, [(25, 2)]),
    (12, 11, 1, [(26, 2)]),
    (12, 15, 1, [(27, 2)]),
    (12, 16, 1, [(28, 2)]),
    (14, 2, 1, [(29, 16)]),
    (14, 10, 1, [(30, 16)]),
    (14, 11, 1, [(31, 4)]),
    (14, 15, 1, [(32, 32)]),
    (14, 16, 1, [(33, 32)]),
    (17, 2, 1, [(34, 16)]),
    (17, 10, 1, [(35, 16)]),
    (17, 11, 1, [(36, 4)]),
    (17, 15, 1, [(37, 32)]),
    (17, 16, 1, [(38, 32)]),
    (18, 2, 1, [(39, 4)]),
    (18, 10, 1, [(40, 4)]),
    (18, 11, 1, [(41, 8)]),
    (18, 15, 1, [(42, 4)]),
    (18, 16, 1, [(43, 4)])
  ]
}
def E6Star_orb2_sub1_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
  A0_inv_lcm := 24,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0],
    [2, 0, 0, -12, 12, 0, 0, 0, -12, -12, 0, 0, 0, 0, -12, 0, -12, 0, 12, -12, -12],
    [-2, 0, 0, 12, -12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 12, 12],
    [2, 0, 0, -12, 12, -12, 0, 0, -12, 0, 0, 0, 0, 0, -12, 0, -12, 12, 0, -12, -12],
    [-2, 3, 6, 3, -3, 3, 3, -6, 3, 3, 3, -6, -3, -6, 0, -6, 9, -9, -9, -3, 6],
    [2, -3, -6, 9, -9, 9, -3, 6, 9, 9, -3, 6, -9, -6, 12, -6, 15, -15, -15, 15, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -12, 0, 0, 0, -12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -3, 6, 9, 3, -3, -3, -6, 9, -3, -3, -6, 3, 6, 0, 6, 3, -3, -3, 3, 6],
    [-2, 3, -6, -9, 9, 3, 3, -6, -9, -9, 3, 6, -3, 6, 0, -6, -3, 3, 3, -3, -6],
    [-2, 3, -6, -9, 9, 3, -9, 6, -9, -9, 3, 6, 9, -6, 0, -6, -3, 3, 3, -3, -6],
    [0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -12, -12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -3, -6, 9, -9, -3, -3, 6, 9, -3, -3, 6, 3, -6, 0, 6, 3, -3, -3, 3, 6],
    [-2, 3, 6, 3, -3, -9, 3, -6, 3, -9, 3, -6, -3, 6, -12, 6, -3, 3, 3, -3, -6],
    [0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 3, -6, -9, 9, -9, 3, 6, -9, 3, 3, -6, -3, 6, 0, -6, -3, 3, 3, -3, -6],
    [-2, 3, -6, -9, 9, -9, 3, 6, -9, 3, -9, 6, 9, -6, 0, -6, -3, 3, 3, -3, -6],
    [0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -3, 6, 9, -9, 9, -3, -6, 9, 9, -3, -6, -9, -6, 12, 6, 3, -3, -3, 3, 6],
    [8, -12, 0, 12, -12, 12, 12, 0, 12, 12, 12, 0, -12, 0, 24, 0, 12, -12, -12, 12, 24]
],
  E0 := [
    [0, 0, 0, 0, 1, -1, 0, 0, 1, -1, -1, 0, 0, -1, 1, 0, -1, -1, 4, 1, 0],
    [0, -4, 4, -4, 1, 3, 0, 0, 3, -3, -3, 0, -4, 3, 1, 8, -3, -3, 0, 3, 4],
    [0, 4, -4, 4, -1, -3, 0, -4, 1, 3, 3, 8, -4, -3, -1, 0, 3, 3, 0, -3, -4],
    [0, 0, 0, -4, 1, 3, 0, 0, -1, 1, 1, 0, 4, -1, -3, 0, -3, -3, 0, 3, 4],
    [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, -3, 0, 0, -1, 1, 0, 1, 1, 0, -1, 4],
    [0, 0, 0, 0, -1, 1, 0, 0, -1, -1, 1, 0, 0, 1, -1, 0, 1, 1, 0, -1, 0],
    [0, -4, 4, -4, 1, 3, 8, -4, 3, -3, -3, 0, 0, 3, 1, 0, -3, -3, 0, 3, 4],
    [0, -4, 0, 0, 1, 3, 0, 4, -1, -3, -3, 0, 0, -1, -3, 0, 1, 1, 0, 3, 4],
    [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, -3, 0, -1, 4],
    [0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 1, 0, 0, 1, -1, 0, -1, 1, 0, -1, 0],
    [0, 0, 0, 0, -1, -3, 0, 0, 1, -1, 3, 0, 0, 1, -1, 0, -1, 3, 0, -3, -4],
    [0, 0, 0, 0, -1, -1, 0, 0, 1, 1, -1, 0, 0, -1, 1, 0, 1, -1, 0, -1, 0],
    [0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 2],
    [0, 0, 0, 0, -1, -1, 0, 0, 1, -1, -1, 0, 0, 1, 1, 0, -1, -1, 0, 1, 0],
    [8, -4, 0, -4, 3, 5, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
    [0, 0, 0, 4, -3, -5, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
    [0, 4, 0, 0, -3, -5, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, 0, -1, -4],
    [0, -4, 4, -4, -1, 5, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4],
    [0, -2, 2, -2, 1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 4]
],
  E0_mults := [6, 3, 3, 3, 3, 6, 3, 3, 3, 6, 3, 6, 12, 6, 3, 3, 3, 3, 6],
  steps := [E6Star_orb2_sub1_cert_st0]
}
def E6Star_orb2_sub1_wits : List DirWitnessData := [
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, 1], [0, -1, 0, 1, 1, 1], [1, -1, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 8, 1⟩,
  ⟨0, [[1, 0, 0, 0, 0, 0], [1, 0, -1, 1, 1, 0], [2, 0, -1, 0, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[1, 0, 0, 0, 0, 0], [1, 0, -1, 1, 1, 0], [2, 0, -1, 0, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1], [1, -1, 1, -1, 2, -1], [0, -1, 1, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [-1, 1, 0, 0, 1, -1], [-2, 1, 0, 1, 1, -1], [-1, 0, 0, 1, 1, -1], [0, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 1, 0]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [1, 0, -1, -1, 3, 0], [0, 0, -1, 0, 2, 0], [0, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, -1]], [[-1, 0, 1, -1, 0, 0], [-1, 1, 0, -1, 1, 0], [-2, 2, 0, -1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 1, 0, -1, 0, -1], [0, 1, 0, -1, -1, -1], [0, 0, 1, -1, -1, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 0, -1, 2, 0, 0], [0, 0, -1, 2, 1, 0], [1, 0, -1, 1, 1, 0], [0, 0, -1, 1, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 0, 0, 1, -1, 0], [1, -1, 1, 0, -1, 0], [0, -1, 2, 0, -2, 0], [0, 0, 1, 0, -1, 0], [0, -1, 1, 0, 0, 0], [0, 0, 1, 0, -1, -1]], 8, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 8, 1⟩,
  ⟨0, [[0, -1, 1, -1, 0, 0], [0, 0, 0, -1, 0, 0], [0, 0, 1, -2, -1, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [-1, -1, 0, 1, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [1, 0, 1, -3, 1, 0], [0, 0, 1, -2, 1, 0], [0, 1, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 1, 0], [-2, -1, 0, 2, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [-1, 0, 0, 1, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [1, 1, -1, 0, 1, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], [[0, 0, 0, 1, -1, 0], [0, 0, 1, 0, -1, 0], [0, -1, 2, 0, -2, 0], [1, -1, 1, 0, -1, 0], [0, -1, 1, 0, 0, 0], [0, 0, 1, 0, -1, -1]], 8, 1⟩,
  ⟨1, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 8, 1⟩,
  ⟨0, [[0, -1, 1, -1, 0, 0], [0, -1, 0, 0, 0, 0], [0, -2, 1, 0, -1, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨4, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [1, -3, 1, 0, 1, 0], [0, -2, 1, 0, 1, 0], [0, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, -1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 0, 0], [-2, -1, 0, 2, 0, 0], [-1, -1, 0, 1, 1, 0], [0, -1, 0, 1, 0, 0], [-1, 0, 0, 1, 0, -1]], 4, 1⟩,
  ⟨2, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨0, [[0, 1, -1, 1, 0, 0], [1, 0, -1, 1, 1, 0], [1, 1, -2, 1, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[0, 1, -1, 1, 0, 0], [1, 0, -1, 1, 1, 0], [1, 1, -2, 1, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [0, 1, 0, -1, -1, -1], [0, 1, 0, -1, 0, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, -1, 1, 0, -1, -1], [0, -1, 0, 1, -1, -1], [0, -1, 0, 1, 0, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 0, -1, 1, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨2, [[0, 1, -1, 1, 0, 0], [1, 0, -1, 1, 1, 0], [1, 1, -2, 1, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[0, 1, -1, 1, 0, 0], [1, 0, -1, 1, 1, 0], [1, 1, -2, 1, 2, 0], [1, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 1, 1]], 4, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [1, -1, 1, -1, 0, -1], [2, -1, 0, -1, 1, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, -1]], [[-1, 0, 0, 0, 0, 1], [-1, 0, -1, 1, 0, 1], [-2, 1, -1, 1, -1, 1], [-1, 0, 0, 0, -1, 1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 2, 1⟩,
  ⟨1, [[1, 0, 0, 0, 0, 0], [1, 0, -1, 1, 1, 0], [1, -1, 0, 1, 1, 0], [1, -1, 0, 1, 0, 0], [1, -1, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[1, 0, 0, 0, 0, 0], [1, 0, 1, -1, -1, 0], [1, -1, 2, -1, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], 8, 1⟩,
  ⟨1, [[1, 0, 0, 0, 0, 0], [1, 1, -1, 0, 1, 0], [1, 1, 0, -1, 1, 0], [1, 1, 0, -1, 0, 0], [1, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, -1]], [[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0], [1, -1, 2, -1, -1, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], 8, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 0, 0], [0, -1, 0, 2, 0, 0], [1, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1]], 8, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 2, -1, -2, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 8, 1⟩,
  ⟨3, [[0, 0, 1, -1, 0, -1], [0, -1, 2, -1, 0, -1], [0, -1, 3, -2, -1, -1], [0, -1, 2, -1, -1, -1], [1, -1, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [-1, 1, 1, -2, 0, 1], [-1, 1, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0], [-1, 0, 1, -1, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 8, 1⟩,
  ⟨0, [[0, 0, 0, 1, 0, -1], [0, 0, 1, 0, 0, -1], [1, -1, 1, 0, 1, -1], [1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [0, 1, 0, -1, 0, 1], [0, 1, 0, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 1, -1, 0, 0], [0, 0, 0, -1, 1, 1]], 2, 1⟩,
  ⟨0, [[0, 1, 0, 0, 0, -1], [0, 0, 1, 0, 0, -1], [1, 0, 1, -1, 1, -1], [1, 0, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, 0, 0, -1, 1, 1], [0, 1, 0, -1, 1, 1], [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 1, 1]], 2, 1⟩
]

theorem E6Star_orb2_sub1_ddm_ok :
    checkDDMCert [E6Star_uL, E6Star_d2_u1L] (E6Star_orb2_sub1_act.map fun idx => E6Star_d2_actRows.getD idx zero21L)
      E6Star_orb2_sub1_cert = true := by
  decide +kernel

theorem E6Star_orb2_sub1_wits_ok :
    checkStabWitnessList (P6_4L 4) (E6Star_orbW.getD 2 zero21L) E6Star_d2_subD0 E6Star_d2_subU1
      (E6Star_d2_subD0.getD 1 zero21L) (E6Star_d2_subU1.getD 1 0)
      (finalRays E6Star_orb2_sub1_cert) E6Star_orb2_sub1_wits = true := by
  decide +kernel

theorem E6Star_orb2_sub1_act_ok :
    (E6Star_orb2_sub1_act.all fun idx => Nat.blt idx E6Star_d2_actRows.length &&
      decide (dot21L (E6Star_d2_subD0.getD 1 zero21L) (E6Star_d2_actRows.getD idx zero21L) = 0)) = true := by
  decide +kernel


def E6Star_orb2_sub2_act : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20]
def E6Star_orb2_sub2_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
  A0_inv_lcm := 12,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [1, -1, -2, -2, 2, 3, -1, 2, -2, -3, -1, 2, -3, -1, 2, -4, -2, 4, 4, -3, -1],
    [-1, 1, 2, 2, -2, -3, 1, -2, 2, -3, 1, -2, 3, 1, -2, -2, 2, 2, -4, 3, 1],
    [1, -1, -2, -2, 2, -3, -1, 2, -2, 3, -1, 2, -3, -1, 2, -4, 4, -2, 4, -3, -1],
    [-1, 1, 2, 2, -2, 3, 1, -2, 2, 3, 1, -2, -3, 1, -2, 4, -4, -4, 2, 3, 1],
    [1, -1, -2, -2, 2, 3, -1, 2, -2, 3, -1, 2, 3, -1, -4, 2, -2, -2, -2, -3, 5],
    [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -6, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 4, 4, 2, -3, -1, -4, 4, -3, -1, -4, 3, -1, 2, 2, -2, -2, -2, 3, -1],
    [-1, 1, -4, -4, 4, 3, 1, -2, -4, -3, 1, 4, 3, 1, -2, -2, 2, 2, 2, -3, 1],
    [-1, 2, -2, -2, 2, 0, -4, 2, -2, -6, 2, 2, -6, 2, -4, 2, -2, -2, -2, 0, -4],
    [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -6, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -2, 4, -4, -3, -1, 2, 4, -3, -1, 2, -3, -1, 2, 2, -2, -2, -2, 3, -1],
    [-1, 1, 2, 2, -2, -3, 1, -2, 2, -3, 1, -2, 3, -5, 4, -2, 2, 2, 2, -3, 1],
    [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -4, -4, 4, -3, 1, 4, -4, 3, 1, -2, 3, 1, -2, -2, 2, 2, 2, -3, 1],
    [-1, 2, -2, -2, 2, -6, 2, 2, -2, 0, -4, 2, -6, 2, -4, 2, -2, -2, -2, 0, -4],
    [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -2, 2, 2, -2, 6, -2, -2, 2, 6, -2, -2, 0, 4, 4, -2, 2, 2, 2, 0, 4],
    [4, -6, 0, 0, 0, 6, 6, 0, 0, 6, 6, 0, 6, 6, 0, 0, 0, 0, 0, 6, 6]
],
  E0 := [
    [0, -1, 1, -1, 1, -1, 0, 0, 2, -2, -1, 0, 0, -1, 1, 0, -2, -1, 6, 1, 0],
    [0, -1, 1, -1, 1, -1, 0, 0, 2, -2, -1, 0, -3, 2, 1, 6, -2, -1, 0, 1, 0],
    [0, 1, -1, 1, -1, 1, 0, -3, 1, 2, 1, 6, -3, -2, -1, 0, 2, 1, 0, -1, 0],
    [0, 1, -1, -1, 1, 1, 0, 0, -1, 1, 0, 0, 2, -1, -1, 0, -1, -2, 0, 2, 2],
    [0, -1, 1, -1, 1, -1, 0, 0, -1, 1, -4, 0, 0, -1, 1, 0, 1, 2, 0, -2, 6],
    [0, 1, -1, 1, -1, 1, 0, 0, -2, -1, 1, 0, 0, 1, -1, 0, 2, 1, 0, -1, 0],
    [0, -1, 1, -1, 1, -1, 6, -3, 2, -2, -1, 0, 0, 2, 1, 0, -2, -1, 0, 1, 0],
    [0, -1, -1, 1, 1, 1, 0, 2, -1, -1, -2, 0, 0, -1, -1, 0, 1, 0, 0, 2, 2],
    [0, -1, 1, -1, 1, -1, 0, 0, -1, 1, 2, 0, 0, -1, 1, 0, 1, -4, 0, -2, 6],
    [0, 1, -1, 1, -1, 1, 0, 0, -2, 2, 1, 0, 0, 1, -1, 0, -1, 1, 0, -1, 0],
    [0, -1, 1, -1, -1, 1, 0, 0, 1, 1, -2, 0, 0, -1, 1, 0, 1, -2, 0, 0, 2],
    [0, -1, 1, -1, 1, -1, 0, 0, -1, 1, 2, 0, 0, -1, -5, 0, 1, 2, 0, 4, 6],
    [0, 1, -1, 1, -1, -2, 0, 0, 1, -1, -2, 0, 0, 1, 2, 0, -1, -2, 0, 2, 0],
    [6, -2, -1, -2, 2, 1, 0, 0, 1, -1, 1, 0, 0, 1, -1, 0, -1, 1, 0, -1, 0],
    [0, -1, 1, 2, -2, -1, 0, 0, -1, 1, -1, 0, 0, -1, 1, 0, 1, -1, 0, 1, 0],
    [0, 2, 1, -1, -2, -1, 0, 0, -1, 1, -1, 0, 0, -1, 1, 0, 1, -1, 0, 1, 0],
    [0, 2, -2, 2, 1, -1, 0, 0, -1, 1, -1, 0, 0, -1, 1, 0, 1, -1, 0, 1, 0],
    [0, -1, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 2],
    [0, -1, 1, -1, 1, 5, 0, 0, -1, 1, -4, 0, 0, -1, 1, 0, 1, -4, 0, 4, 6]
],
  E0_mults := [2, 2, 2, 3, 1, 2, 2, 3, 1, 2, 3, 1, 2, 2, 2, 2, 2, 3, 1],
  steps := []
}
def E6Star_orb2_sub2_wits : List DirWitnessData := [
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 6, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨1, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 6, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [1, -1, -1, 1, 1, -1], [0, -1, 0, 1, 0, -1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-2, 1, 0, 1, -1, -1], [-1, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 6, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [1, -1, 1, -1, 0, -1], [2, -1, 0, -1, 1, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, -1]], [[-1, 0, 0, 0, 0, 1], [-1, 0, -1, 1, 0, 1], [-2, 1, -1, 1, -1, 1], [-1, 0, 0, 0, -1, 1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 0, 0], [0, -1, 0, 2, 0, 0], [1, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 2, -1, -2, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, -1, 2, 1, 0], [1, 0, -1, 1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 6, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩
]

theorem E6Star_orb2_sub2_ddm_ok :
    checkDDMCert [E6Star_uL, E6Star_d2_u1L] (E6Star_orb2_sub2_act.map fun idx => E6Star_d2_actRows.getD idx zero21L)
      E6Star_orb2_sub2_cert = true := by
  decide +kernel

theorem E6Star_orb2_sub2_wits_ok :
    checkStabWitnessList (P6_4L 4) (E6Star_orbW.getD 2 zero21L) E6Star_d2_subD0 E6Star_d2_subU1
      (E6Star_d2_subD0.getD 2 zero21L) (E6Star_d2_subU1.getD 2 0)
      (finalRays E6Star_orb2_sub2_cert) E6Star_orb2_sub2_wits = true := by
  decide +kernel

theorem E6Star_orb2_sub2_act_ok :
    (E6Star_orb2_sub2_act.all fun idx => Nat.blt idx E6Star_d2_actRows.length &&
      decide (dot21L (E6Star_d2_subD0.getD 2 zero21L) (E6Star_d2_actRows.getD idx zero21L) = 0)) = true := by
  decide +kernel


def E6Star_orb2_sub3_act : List Nat := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
private def E6Star_orb2_sub3_cert_st0 : DDMStepData := {
  h_idx := 19,
  E_next := [
      [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -2, 1, 1, 2, 0, 0, 0, 0, 0],
      [0, -1, 1, 0, 0, 0, 2, -1, 1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0],
      [0, -3, 3, 1, -1, 0, 0, 0, 1, -1, -1, 0, -4, 1, 0, 0, 3, 3, 0, 0, 2],
      [6, -3, 0, -2, 2, 3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2],
      [0, -3, 3, 2, -2, 0, 0, 0, 2, -2, -2, 0, -5, 2, 3, 0, 3, 3, 0, -3, -2],
      [0, -3, 3, -1, 1, 0, 0, 0, 2, -2, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 4],
      [0, 0, 0, -2, 2, 0, 0, 0, 1, -1, -1, 0, 2, -2, 0, 0, -3, -3, 6, 3, 2],
      [0, 0, 0, -1, 1, 0, 0, 0, -1, 1, -2, 0, 1, -1, 0, 0, 0, 0, 0, 0, 4],
      [0, 0, 0, 2, -2, 0, 0, 0, -1, -2, 1, 0, -2, 2, 0, 0, 3, 3, 0, -3, -2],
      [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
      [0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, -3, 0, 0, 4],
      [0, 0, 0, 2, -2, 0, 0, 0, -1, 1, 1, 0, -2, 2, 0, 0, 0, 3, 0, -3, -2],
      [0, 0, 0, 2, -2, -3, 0, 0, 2, -2, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, -2],
      [0, 0, 0, 4, -1, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
      [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0],
      [0, -3, 3, 1, -1, -3, 0, 0, 4, -4, -1, 0, -7, 4, 3, 6, 0, 3, 0, -3, -4],
      [0, -3, 3, -2, -1, 0, 0, 0, 4, -1, -4, 0, -4, 1, 3, 6, 0, -3, 0, 0, 2],
      [0, -3, 3, 2, -2, -3, 0, 0, 2, -2, -2, 0, -5, 2, 3, 6, 0, 0, 0, 0, -2],
      [0, 0, 3, -1, -2, -3, 0, 0, 2, -2, -2, 0, -5, 2, 3, 6, 0, 0, 0, 0, -2],
      [0, 0, 0, 0, 0, 0, 2, -2, 1, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, -3, 3, 1, -1, -3, 6, -3, 4, -4, -1, 0, -4, 4, 3, 0, 0, 3, 0, -3, -4],
      [0, -3, 3, -2, -1, 0, 6, -3, 4, -1, -4, 0, -1, 1, 3, 0, 0, -3, 0, 0, 2],
      [0, -3, 3, 2, -2, -3, 6, -3, 2, -2, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, -2],
      [0, 0, 3, -1, -2, -3, 6, -3, 2, -2, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, -2],
      [0, 0, 0, 1, -1, 0, 0, -3, 1, 2, 2, 6, -4, -2, -3, 0, 3, 3, 0, 0, 2],
      [0, -3, 3, 2, -2, -3, 0, 0, 2, -2, 1, 0, -5, 2, 0, 0, 3, 6, 0, -3, -2],
      [0, -3, 3, -1, -2, 0, 0, 0, 2, 1, -2, 0, -2, -1, 0, 0, 3, 0, 0, 0, 4],
      [0, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
      [0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
      [6, 0, -3, -2, 2, 3, 0, -3, 1, 2, 2, 6, -1, -2, -3, 0, 0, 0, 0, 0, 2],
      [6, -3, 0, -1, 1, 0, 0, 0, 2, -2, 1, 0, -2, 2, 0, 0, 0, 3, 0, -3, -2],
      [6, -3, 0, -4, 1, 3, 0, 0, 2, 1, -2, 0, 1, -1, 0, 0, 0, -3, 0, 0, 4],
      [2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 2, -2, 0, 0, -3, 2, 1, 1, 6, -5, -1, 0, 0, 3, 3, 0, -3, -2],
      [0, -1, 1, 1, -1, -1, 0, 0, 1, -1, 0, 0, -2, 1, 1, 0, 1, 2, 0, -2, -2],
      [0, -1, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0],
      [0, -3, 3, 4, -4, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
      [0, 0, 3, 1, -4, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
      [0, 0, 0, -1, 1, 0, 0, -3, 2, 1, 1, 6, -2, -1, -3, 0, 0, 0, 0, 0, 4],
      [0, -1, 1, 0, 0, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 1, 0, -1, 0],
      [0, -1, 1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2],
      [0, -3, 3, 1, -1, -3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2],
      [0, 0, 3, -2, -1, -3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2]
],
  keep_map := [(0, 6), (1, 0), (3, 7), (4, 8), (5, 1), (6, 9), (7, 10), (8, 11), (11, 2), (12, 12), (13, 3), (16, 13), (17, 4), (18, 5)],
  pair_decomps := [
    (1, 2, 1, [(14, 2)]),
    (1, 9, 1, [(15, 2)]),
    (1, 10, 1, [(16, 2)]),
    (1, 14, 1, [(17, 2)]),
    (1, 15, 1, [(18, 2)]),
    (5, 2, 1, [(19, 2)]),
    (5, 9, 1, [(20, 2)]),
    (5, 10, 1, [(21, 2)]),
    (5, 14, 1, [(22, 2)]),
    (5, 15, 1, [(23, 2)]),
    (11, 2, 1, [(24, 2)]),
    (11, 9, 1, [(25, 6)]),
    (11, 10, 1, [(26, 6)]),
    (11, 14, 1, [(27, 18)]),
    (11, 15, 1, [(28, 18)]),
    (13, 2, 1, [(29, 2)]),
    (13, 9, 1, [(30, 6)]),
    (13, 10, 1, [(31, 6)]),
    (13, 14, 1, [(32, 18)]),
    (13, 15, 1, [(33, 18)]),
    (17, 2, 1, [(34, 2)]),
    (17, 9, 1, [(35, 18)]),
    (17, 10, 1, [(36, 18)]),
    (17, 14, 1, [(37, 6)]),
    (17, 15, 1, [(38, 6)]),
    (18, 2, 1, [(39, 2)]),
    (18, 9, 1, [(40, 18)]),
    (18, 10, 1, [(41, 18)]),
    (18, 14, 1, [(42, 6)]),
    (18, 15, 1, [(43, 6)])
  ]
}
private def E6Star_orb2_sub3_cert_st1_E_0 : List (List Int) := [
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -2, 1, 1, 2, 0, 0, 0, 0, 0],
  [0, -3, 3, 1, -1, 0, 0, 0, 1, -1, -1, 0, -4, 1, 0, 0, 3, 3, 0, 0, 2],
  [0, -3, 3, 2, -2, 0, 0, 0, 2, -2, -2, 0, -5, 2, 3, 0, 3, 3, 0, -3, -2],
  [0, 0, 0, 2, -2, 0, 0, 0, -1, -2, 1, 0, -2, 2, 0, 0, 3, 3, 0, -3, -2],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 4, -1, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
  [0, -3, 3, 1, -1, -3, 0, 0, 4, -4, -1, 0, -7, 4, 3, 6, 0, 3, 0, -3, -4],
  [0, -3, 3, 2, -2, -3, 0, 0, 2, -2, -2, 0, -5, 2, 3, 6, 0, 0, 0, 0, -2],
  [0, -3, 3, 2, -2, -3, 0, 0, 2, -2, 1, 0, -5, 2, 0, 0, 3, 6, 0, -3, -2],
  [0, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, -1, 1, 1, -1, -1, 0, 0, 1, -1, 0, 0, -2, 1, 1, 0, 1, 2, 0, -2, -2],
  [0, -3, 3, 4, -4, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
  [0, -1, 1, 0, 0, 0, 2, -1, 1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0],
  [6, -3, 0, -2, 2, 3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2],
  [0, -3, 3, -1, 1, 0, 0, 0, 2, -2, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, -1, 1, 0, 0, 0, -1, 1, -2, 0, 1, -1, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 2, -2, 0, 0, 0, -1, 1, 1, 0, -2, 2, 0, 0, 0, 3, 0, -3, -2],
  [0, 0, 0, 2, -2, -3, 0, 0, 2, -2, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, -2],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0],
  [0, -3, 3, -2, -1, 0, 0, 0, 4, -1, -4, 0, -4, 1, 3, 6, 0, -3, 0, 0, 2],
  [0, 0, 3, -1, -2, -3, 0, 0, 2, -2, -2, 0, -5, 2, 3, 6, 0, 0, 0, 0, -2],
  [0, -3, 3, 1, -1, -3, 6, -3, 4, -4, -1, 0, -4, 4, 3, 0, 0, 3, 0, -3, -4],
  [0, -3, 3, 2, -2, -3, 6, -3, 2, -2, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, -2],
  [0, 0, 0, 1, -1, 0, 0, -3, 1, 2, 2, 6, -4, -2, -3, 0, 3, 3, 0, 0, 2],
  [0, -3, 3, -1, -2, 0, 0, 0, 2, 1, -2, 0, -2, -1, 0, 0, 3, 0, 0, 0, 4],
  [0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
  [6, -3, 0, -1, 1, 0, 0, 0, 2, -2, 1, 0, -2, 2, 0, 0, 0, 3, 0, -3, -2],
  [2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 2, -2, 0, 0, -3, 2, 1, 1, 6, -5, -1, 0, 0, 3, 3, 0, -3, -2],
  [0, -1, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, 0, 3, 1, -4, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
  [0, -1, 1, 0, 0, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -3, 3, 1, -1, -3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2],
  [0, -3, 3, -2, 2, 0, 0, 0, 4, -4, -4, 0, -4, 1, 3, 6, -3, -3, 6, 3, 2],
  [0, -3, 3, -1, 1, 0, 0, 0, 2, -2, -2, 0, -5, 2, 3, 6, 0, -3, 0, 0, 4],
  [0, -3, 3, -1, 1, 0, 0, 0, 2, -2, -2, 0, -2, -1, 0, 0, 0, 0, 6, 3, 4],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 2],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -1, 0, 1, 0, 0, 0, 2, 0, 0],
  [0, -3, 3, 1, -1, 0, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 0, 0, -3, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, -2, -1, 2, 0, -1, 1, 0, 0, 3, 0, 0, -3, 2],
  [0, 0, 0, 2, -2, 0, 6, -6, 2, -2, 1, 6, -5, 2, 0, 0, 3, 3, 0, -3, -2],
  [0, -1, 1, 0, -1, 0, 2, -1, 1, -1, -1, 0, -1, 1, 1, 0, 1, 0, 0, -1, 0],
  [0, 0, 3, 1, -4, -3, 6, -3, 1, -4, -1, 0, -4, 4, 3, 0, 3, 3, 0, -3, -4],
  [2, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 2, -1, 0, -1, 0, 1, 1, 0, -1, 0],
  [6, -3, 0, -2, -1, 3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 3, 0, 0, -3, 2],
  [6, 0, 0, -1, -2, 0, 0, 0, -1, -2, 1, 0, -2, 2, 0, 0, 3, 3, 0, -3, -2],
  [0, 0, 0, 1, -1, 0, 0, -3, 1, -1, 2, 6, -4, 1, -3, 0, 3, 3, 0, -3, 2],
  [0, -3, 3, -1, -2, 0, 0, 0, 2, -2, -2, 0, -2, 2, 0, 0, 3, 0, 0, -3, 4],
  [0, 0, 1, 0, -1, -1, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, -1, 0]
]
private def E6Star_orb2_sub3_cert_st1_E_1 : List (List Int) := [
  [0, -3, 0, 1, 2, 0, 0, 3, 1, -4, -4, 0, -1, -2, 0, 0, 0, 0, 6, 3, 2],
  [0, -3, 0, 2, 1, 0, 0, 3, -1, -2, -2, 0, -2, -1, 0, 0, 3, 0, 0, 0, 4],
  [0, -1, 0, 1, 0, 0, 2, -1, 1, -1, -1, 2, -2, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, -6, 3, 1, -1, 0, 6, 0, 4, -4, -7, 0, -4, 1, 3, 0, 3, 0, 0, 0, 2],
  [0, -3, 3, 2, -2, -3, 6, 0, 2, -5, -5, 0, -5, 2, 3, 0, 3, 3, 0, 0, -2],
  [6, -3, -3, 1, 2, 3, 0, 0, 1, -1, -1, 6, -4, -2, -3, 0, 3, 3, 0, 0, 2],
  [6, -6, 0, -1, 1, 3, 0, 3, 2, -2, -5, 0, -2, -1, 0, 0, 3, 0, 0, 0, 4],
  [2, -1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, -3, 0, 2, 1, 0, 0, 0, 2, -2, -2, 6, -5, -1, -3, 0, 3, 3, 0, 0, 4],
  [0, -2, 1, 0, 0, 0, 0, 1, 1, -1, -2, 0, -1, 0, 0, 0, 1, 0, 0, 0, 2],
  [0, -3, 3, 1, -1, -3, 0, 3, 1, -4, -4, 0, -4, 1, 0, 0, 3, 3, 0, 0, 2],
  [0, 0, 0, 2, 1, -3, 0, 0, 2, -2, -2, 0, -2, -1, 3, 0, 0, 0, 6, 0, -2],
  [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, 0, 0, 4, -1, -3, 6, -6, 4, -1, -1, 6, -7, 1, 3, 0, 3, 3, 0, -3, -4],
  [0, -3, 3, 2, -2, -3, 6, -3, 5, -2, -5, 0, -5, 2, 6, 0, 3, 0, 0, -3, -2],
  [0, 0, 1, 1, -1, -2, 2, -1, 1, -1, -1, 0, -2, 1, 2, 0, 1, 1, 0, -1, -2],
  [6, 0, -3, 2, 1, 0, 0, -3, 2, 1, 1, 6, -5, -1, 0, 0, 3, 3, 0, -3, -2],
  [2, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0],
  [6, 0, 0, 1, -1, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
  [0, 0, 0, 1, 0, -1, 0, -1, 1, 0, 0, 2, -2, 0, 0, 0, 1, 1, 0, -1, 0],
  [0, -3, 3, 1, -1, -3, 0, 0, 4, -1, -4, 0, -4, 1, 3, 0, 3, 0, 0, -3, 2],
  [0, 0, 3, 2, -2, -6, 0, 0, 2, -2, -2, 0, -5, 2, 3, 0, 3, 3, 0, -3, -2],
  [0, -3, 3, -1, 1, -3, 0, 0, 5, -5, -2, 0, -5, 2, 3, 6, -3, 0, 6, 0, -2],
  [0, -1, 1, 0, 0, -1, 0, 0, 1, -1, 0, 0, -2, 1, 1, 2, 0, 0, 0, -1, 0],
  [0, -1, 1, 0, 0, -1, 0, 0, 1, -1, -1, 0, -1, 0, 1, 2, -1, -1, 2, 1, 0],
  [0, -3, 3, 1, -1, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 6, 0, -3, 0, 0, 2],
  [0, -1, 1, 0, 0, -1, 0, 0, 1, -1, 0, 0, -1, 0, 0, 0, 0, 1, 2, 0, 0],
  [0, -3, 3, 1, -1, -3, 0, 0, 1, -1, 2, 0, -4, 1, 0, 0, 3, 3, 0, -3, 2],
  [0, -3, 3, 1, -1, -3, 0, 0, 1, -1, -1, 0, -1, -2, 0, 0, 0, 0, 6, 3, 2],
  [0, -3, 3, 2, -2, -3, 0, 0, -1, 1, 1, 0, -2, -1, 0, 0, 3, 0, 0, 0, 4],
  [0, -3, 3, 1, -1, -3, 0, 0, 4, -4, -1, 0, -4, 1, 3, 0, 0, 3, 6, -3, -4],
  [0, -3, 3, 2, -2, -3, 0, 0, 2, -2, 1, 0, -5, 2, 3, 0, 3, 3, 0, -6, -2],
  [0, -3, 3, 2, -2, -3, 0, 0, 2, -2, -2, 0, -2, -1, 3, 0, 0, 0, 6, 0, -2],
  [0, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0]
]
private def E6Star_orb2_sub3_cert_st1_pd_0 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (0, 6, 1, [(33, 2)]),
    (0, 10, 1, [(34, 2)]),
    (0, 19, 1, [(12, 2), (18, 2)]),
    (0, 21, 1, [(12, 6), (19, 2)]),
    (0, 23, 1, [(12, 6), (20, 2)]),
    (0, 29, 1, [(13, 2), (18, 6)]),
    (0, 31, 1, [(13, 2), (19, 2)]),
    (0, 33, 3, [(13, 2), (20, 2)]),
    (0, 39, 1, [(14, 2), (18, 6)]),
    (0, 41, 3, [(14, 2), (19, 2)]),
    (0, 43, 1, [(14, 2), (20, 2)]),
    (2, 6, 1, [(35, 6)]),
    (2, 10, 1, [(36, 18)]),
    (2, 19, 1, [(12, 6), (23, 2)]),
    (2, 21, 1, [(12, 18), (24, 6)]),
    (2, 23, 1, [(12, 18), (25, 18)]),
    (2, 29, 1, [(13, 6), (23, 6)]),
    (2, 31, 1, [(13, 6), (24, 6)]),
    (2, 33, 1, [(13, 2), (25, 6)]),
    (2, 39, 1, [(14, 6), (23, 6)]),
    (2, 41, 1, [(14, 2), (24, 2)]),
    (2, 43, 1, [(14, 6), (25, 18)]),
    (4, 6, 1, [(37, 18)]),
    (4, 10, 1, [(38, 6)]),
    (4, 19, 1, [(12, 6), (28, 2)]),
    (4, 21, 1, [(12, 18), (29, 18)]),
    (4, 23, 1, [(12, 18), (30, 6)]),
    (4, 29, 1, [(13, 6), (28, 6)]),
    (4, 31, 1, [(13, 6), (29, 18)]),
    (4, 33, 1, [(13, 2), (30, 2)]),
    (4, 39, 1, [(14, 6), (28, 6)]),
    (4, 41, 1, [(14, 2), (29, 6)]),
    (4, 43, 1, [(14, 6), (30, 6)]),
    (8, 6, 1, [(39, 18)]),
    (8, 10, 1, [(40, 6)]),
    (8, 19, 1, [(41, 2)]),
    (8, 21, 1, [(42, 18)]),
    (8, 23, 1, [(43, 6)]),
    (8, 29, 1, [(44, 18)]),
    (8, 31, 1, [(45, 6)]),
    (8, 33, 1, [(46, 2)]),
    (8, 39, 1, [(47, 6)]),
    (8, 41, 1, [(48, 2)]),
    (8, 43, 1, [(49, 18)]),
    (9, 6, 1, [(50, 2)]),
    (9, 10, 1, [(51, 2)]),
    (9, 19, 1, [(52, 2)]),
    (9, 21, 1, [(53, 2)]),
    (9, 23, 1, [(54, 2)]),
    (9, 29, 1, [(55, 2)])
  ]
private def E6Star_orb2_sub3_cert_st1_pd_1 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (9, 31, 1, [(56, 2)]),
    (9, 33, 1, [(57, 2)]),
    (9, 39, 1, [(58, 2)]),
    (9, 41, 1, [(59, 2)]),
    (9, 43, 1, [(60, 2)]),
    (13, 6, 1, [(61, 6)]),
    (13, 10, 1, [(62, 18)]),
    (13, 19, 1, [(63, 2)]),
    (13, 21, 1, [(64, 6)]),
    (13, 23, 1, [(65, 18)]),
    (13, 29, 1, [(66, 6)]),
    (13, 31, 1, [(67, 18)]),
    (13, 33, 1, [(68, 2)]),
    (13, 39, 1, [(69, 18)]),
    (13, 41, 1, [(70, 2)]),
    (13, 43, 1, [(71, 6)]),
    (15, 6, 1, [(72, 6)]),
    (15, 10, 1, [(73, 18)]),
    (15, 19, 1, [(18, 6), (21, 2)]),
    (15, 21, 1, [(19, 6), (21, 6)]),
    (15, 23, 1, [(20, 6), (21, 6)]),
    (15, 29, 1, [(18, 18), (26, 6)]),
    (15, 31, 1, [(19, 6), (26, 6)]),
    (15, 33, 1, [(20, 2), (26, 2)]),
    (15, 39, 1, [(18, 18), (31, 18)]),
    (15, 41, 1, [(19, 2), (31, 6)]),
    (15, 43, 1, [(20, 6), (31, 18)]),
    (17, 6, 1, [(74, 18)]),
    (17, 10, 1, [(75, 6)]),
    (17, 19, 1, [(18, 6), (22, 2)]),
    (17, 21, 1, [(19, 6), (22, 6)]),
    (17, 23, 1, [(20, 6), (22, 6)]),
    (17, 29, 1, [(18, 18), (27, 18)]),
    (17, 31, 1, [(19, 6), (27, 18)]),
    (17, 33, 1, [(20, 2), (27, 6)]),
    (17, 39, 1, [(18, 18), (32, 6)]),
    (17, 41, 1, [(19, 2), (32, 2)]),
    (17, 43, 1, [(20, 6), (32, 6)]),
    (25, 6, 1, [(76, 18)]),
    (25, 10, 1, [(77, 6)]),
    (25, 19, 1, [(21, 2), (23, 2)]),
    (25, 21, 1, [(21, 6), (24, 6)]),
    (25, 23, 1, [(21, 6), (25, 18)]),
    (25, 29, 1, [(23, 6), (26, 6)]),
    (25, 31, 1, [(24, 6), (26, 6)]),
    (25, 33, 1, [(25, 6), (26, 2)]),
    (25, 39, 1, [(23, 6), (31, 18)]),
    (25, 41, 1, [(24, 2), (31, 6)]),
    (25, 43, 1, [(25, 18), (31, 18)]),
    (27, 6, 1, [(78, 2)])
  ]
private def E6Star_orb2_sub3_cert_st1_pd_2 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (27, 10, 1, [(79, 2)]),
    (27, 19, 3, [(22, 2), (23, 2)]),
    (27, 21, 1, [(22, 2), (24, 2)]),
    (27, 23, 1, [(22, 2), (25, 6)]),
    (27, 29, 1, [(23, 2), (27, 6)]),
    (27, 31, 1, [(24, 2), (27, 6)]),
    (27, 33, 1, [(25, 2), (27, 2)]),
    (27, 39, 1, [(23, 2), (32, 2)]),
    (27, 41, 3, [(24, 2), (32, 2)]),
    (27, 43, 1, [(25, 6), (32, 2)]),
    (35, 6, 1, [(80, 2)]),
    (35, 10, 1, [(81, 2)]),
    (35, 19, 3, [(21, 2), (28, 2)]),
    (35, 21, 1, [(21, 2), (29, 6)]),
    (35, 23, 1, [(21, 2), (30, 2)]),
    (35, 29, 1, [(26, 2), (28, 2)]),
    (35, 31, 1, [(26, 2), (29, 6)]),
    (35, 33, 3, [(26, 2), (30, 2)]),
    (35, 39, 1, [(28, 2), (31, 6)]),
    (35, 41, 1, [(29, 2), (31, 2)]),
    (35, 43, 1, [(30, 2), (31, 6)]),
    (37, 6, 1, [(82, 6)]),
    (37, 10, 1, [(83, 18)]),
    (37, 19, 1, [(22, 2), (28, 2)]),
    (37, 21, 1, [(22, 6), (29, 18)]),
    (37, 23, 1, [(22, 6), (30, 6)]),
    (37, 29, 1, [(27, 18), (28, 6)]),
    (37, 31, 1, [(27, 18), (29, 18)]),
    (37, 33, 1, [(27, 6), (30, 2)]),
    (37, 39, 1, [(28, 6), (32, 6)]),
    (37, 41, 1, [(29, 6), (32, 2)]),
    (37, 43, 1, [(30, 6), (32, 6)])
  ]
private def E6Star_orb2_sub3_cert_st1 : DDMStepData := {
  h_idx := 20,
  E_next := [E6Star_orb2_sub3_cert_st1_E_0, E6Star_orb2_sub3_cert_st1_E_1].flatten,
  keep_map := [(0, 0), (1, 12), (2, 1), (3, 13), (4, 2), (5, 14), (7, 15), (8, 3), (9, 4), (11, 16), (12, 17), (13, 5), (14, 18), (15, 6), (16, 19), (17, 7), (18, 20), (20, 21), (22, 22), (24, 23), (25, 8), (26, 24), (27, 9), (28, 25), (30, 26), (32, 27), (34, 28), (35, 10), (36, 29), (37, 11), (38, 30), (40, 31), (42, 32)],
  pair_decomps := [E6Star_orb2_sub3_cert_st1_pd_0, E6Star_orb2_sub3_cert_st1_pd_1, E6Star_orb2_sub3_cert_st1_pd_2].flatten
}
def E6Star_orb2_sub3_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
  A0_inv_lcm := 12,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [1, 0, 0, -6, 6, 0, 0, -6, -6, 0, 0, 0, 0, -6, 0, -6, 0, 6, 0, -6, -6],
    [-1, 0, 0, 6, -6, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 6],
    [1, -2, -4, 0, 0, -2, 4, 0, 6, -2, 4, 2, -4, 2, 4, -4, 4, -2, 8, 4, -2],
    [-1, 2, 4, 0, 0, 2, -4, 0, 0, 2, -4, -2, -2, -2, -4, 4, -4, -4, -2, -4, 2],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -6, 6, -6, -6, -6, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -6, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -2, 2, 6, 0, -2, -2, 6, 0, -2, -2, 2, 2, 2, 4, 2, -2, -2, 2, 4, 4],
    [-1, 2, -2, -6, 6, 2, -4, -6, -6, 2, 2, -2, 4, -2, -4, -2, 2, 2, -2, -4, -4],
    [-1, 2, -2, -6, 6, -4, 2, -6, -6, 2, 2, 4, -2, -2, -4, -2, 2, 2, -2, -4, -4],
    [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 4, -12, 0, 2, -4, -6, -6, 2, -4, -2, 4, -8, -4, -2, 2, 2, -8, -10, -4],
    [1, -2, -4, 6, -6, -2, 4, 6, 0, -2, 4, 2, -4, 2, 4, 2, -2, -2, 2, 4, 4],
    [-1, 0, 0, 6, -6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 6, 0],
    [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, -6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 6, 0],
    [-1, 0, -6, 0, 0, 0, 6, 0, 6, -6, 6, 6, -6, 6, 0, 0, 0, 0, 6, 6, 0],
    [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 6, 0, 0, 0, -6, 0, 0, 0, -6, -6, 0, 0, 0, 0, 0, 0, -6, -6, 0],
    [4, -4, 4, 0, 0, 8, -4, 0, 0, 8, -4, -8, 4, 4, -4, 4, -4, -4, -8, -4, 8]
],
  E0 := [
    [0, 0, 0, -2, 2, 0, 0, 0, 1, -1, -1, 0, 2, -2, 0, 0, -3, -3, 6, 3, 2],
    [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -2, 1, 1, 2, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0, 0, -1, 0, 1, 1, 2, 0, -1, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 1, 0, 0, 0, -1, 1, -2, 0, 1, -1, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 2, -2, 0, 0, 0, -1, -2, 1, 0, -2, 2, 0, 0, 3, 3, 0, -3, -2],
    [0, -1, 1, 0, 0, 0, 2, -1, 1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, -3, 0, 0, 4],
    [0, 0, 0, 2, -2, 0, 0, 0, -1, 1, 1, 0, -2, 2, 0, 0, 0, 3, 0, -3, -2],
    [0, 0, 0, 1, -1, -3, 0, 0, 1, -1, 2, 0, -1, 1, 0, 0, 0, 3, 0, -3, -4],
    [0, 0, 0, -2, -1, 0, 0, 0, 1, 2, -1, 0, 2, -2, 0, 0, 0, -3, 0, 0, 2],
    [0, -3, 3, 1, -1, 0, 0, 0, 1, -1, -1, 0, -4, 1, 0, 0, 3, 3, 0, 0, 2],
    [0, 0, 0, 2, -2, -3, 0, 0, 2, -2, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, -2],
    [6, -3, 0, -2, 2, 3, 0, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 2, -2, -3, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, -2],
    [0, 3, 0, -1, -2, -3, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 4, -1, -3, 0, 0, 1, -1, -1, 0, -4, 1, 3, 0, 3, 3, 0, -3, -4],
    [0, -3, 3, 2, -2, 0, 0, 0, 2, -2, -2, 0, -5, 2, 3, 0, 3, 3, 0, -3, -2],
    [0, -3, 3, -1, 1, 0, 0, 0, 2, -2, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 4]
],
  E0_mults := [2, 6, 6, 2, 2, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  steps := [E6Star_orb2_sub3_cert_st0, E6Star_orb2_sub3_cert_st1]
}
def E6Star_orb2_sub3_wits : List DirWitnessData := [
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, 1], [0, -1, 0, 1, 1, 1], [1, -1, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, -1, 2, 1, 0], [1, 0, -1, 1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [0, 1, 0, -1, -1, -1], [0, 1, 0, -1, 0, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 6, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 0, 0], [0, -1, 0, 2, 0, 0], [1, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 6, 1⟩,
  ⟨1, [[1, 0, -1, 0, 1, 1], [1, 0, 0, -1, 1, 1], [1, 1, -1, -1, 2, 1], [1, 1, -1, -1, 1, 1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[0, 1, 0, 0, 0, -1], [-1, 1, 1, 0, -1, -1], [-1, 2, 1, -1, -1, -1], [0, 1, 1, -1, -1, -1], [0, 0, 1, -1, 0, 0], [0, 1, 0, 0, -1, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1], [1, -1, 1, -1, 2, -1], [0, -1, 1, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [-1, 1, 0, 0, 1, -1], [-2, 1, 0, 1, 1, -1], [-1, 0, 0, 1, 1, -1], [0, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 1, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 1, 0, -1, 0, -1], [1, 1, -1, -1, 1, -1], [0, 1, -1, 0, 1, -1], [0, 1, -1, 0, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-2, 1, 0, 1, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨3, [[0, -1, 1, -1, 0, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, -1, 0], [0, -2, 2, -1, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 0, 1, 0, 0], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [1, 0, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, -1, 1, 1, -1, -1], [-1, -1, 0, 2, -1, -1], [-1, 0, 0, 1, -1, -1], [-1, 0, 0, 1, -1, 0], [0, 0, 0, 1, -1, -1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [1, 0, 1, -3, 1, 0], [0, 0, 1, -2, 1, 0], [0, 1, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 1, 0], [-2, -1, 0, 2, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [-1, 0, 0, 1, 0, -1]], 2, 1⟩,
  ⟨1, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨4, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [1, -3, 1, 0, 1, 0], [0, -2, 1, 0, 1, 0], [0, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, -1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 0, 0], [-2, -1, 0, 2, 0, 0], [-1, -1, 0, 1, 1, 0], [0, -1, 0, 1, 0, 0], [-1, 0, 0, 1, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 0, 0, 1], [0, 1, -1, 0, 1, 1], [0, 2, -1, -1, 1, 1], [1, 1, -1, -1, 1, 1], [0, 1, -1, 0, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 1, 0, 1, -1, -1], [-1, 1, 1, 0, -1, -1], [-2, 2, 1, 0, -2, -1], [-1, 2, 0, 0, -1, -1], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, -1, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, -1, 1, 0, -1, -1], [0, -1, 0, 1, -1, -1], [0, -1, 0, 1, 0, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 0, -1, 1, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 6, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [1, -1, 1, -1, 0, -1], [2, -1, 0, -1, 1, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, -1]], [[-1, 0, 0, 0, 0, 1], [-1, 0, -1, 1, 0, 1], [-2, 1, -1, 1, -1, 1], [-1, 0, 0, 0, -1, 1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 1, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 6, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 2, -1, -2, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [-1, 1, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 1], [1, 0, -1, -1, 2, 1], [1, 1, -1, -2, 2, 1], [1, 0, 0, -2, 1, 1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [1, -1, 1, -1, 1, -1], [2, -1, 0, -1, 2, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [1, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [1, 0, 1, -3, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [1, 0, 0, -1, 0, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 2, -3, 0, 1], [1, -1, 1, -2, 0, 1], [1, -1, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 1], [0, 0, -1, 0, 2, 1], [1, 0, -1, -1, 3, 1], [1, 0, -1, -1, 2, 1], [0, 1, -1, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 2, -3, 0, 1], [0, 0, 1, -2, 0, 1], [0, 0, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 6, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 2, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 1, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [-1, 1, 0, -1, 0, 0], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, 1, -1, -1, 1], [0, -1, 2, -1, -1, 1], [1, -1, 1, -1, 0, 1], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [1, -1, 1, 0, 0, -1], [1, -1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 2, 0], [0, -2, 0, 1, 2, 0], [0, -2, 1, 0, 1, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 1, -1, 0, 0, 1], [0, 1, 0, -1, -1, 1], [0, 2, -1, -1, -1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 1, -1, 1, 0, -1], [1, 1, -1, 0, 1, -1], [1, 2, -2, 0, 1, -1], [1, 1, -1, 0, 0, -1], [1, 0, -1, 0, 1, 0], [1, 1, -1, 0, 0, 0]], 2, 1⟩,
  ⟨0, [[0, 1, -1, 0, 0, 1], [1, 1, -1, -1, 1, 1], [1, 2, -2, -1, 1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], [[0, 1, -1, 0, 0, 1], [1, 1, -1, -1, 1, 1], [1, 2, -2, -1, 1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 1, 0], [0, -2, 0, 1, 2, 0], [0, -1, 0, 0, 2, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 2, -1, 0, -1, 0], [0, 2, 0, -1, -2, 0], [1, 1, 0, -1, -1, 0], [0, 1, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[1, 0, -1, 1, 0, 0], [2, 0, -1, 0, 1, 0], [3, -1, -1, 0, 1, 0], [2, 0, -1, 0, 0, 0], [1, 0, -1, 0, 1, 0], [1, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨2, [[0, 1, -1, 0, 0, 1], [1, 1, -1, -1, 1, 1], [1, 2, -2, -1, 1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], [[0, 1, -1, 0, 0, 1], [1, 1, -1, -1, 1, 1], [1, 2, -2, -1, 1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], 6, 1⟩,
  ⟨1, [[1, 0, -1, 0, 0, 1], [1, 0, 0, -1, -1, 1], [1, 1, -1, -1, -1, 1], [1, 1, -1, -1, 0, 1], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 1, -1, 1, 0, -1], [-1, 1, -1, 2, -1, -1], [-1, 2, -2, 2, -1, -1], [0, 1, -1, 1, -1, -1], [0, 0, -1, 1, 0, 0], [0, 1, -1, 1, -1, 0]], 2, 1⟩,
  ⟨0, [[1, 0, 0, -1, 0, 1], [1, 1, -1, -1, 1, 1], [2, 1, -1, -2, 1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], [[1, 0, 0, -1, 0, 1], [1, 1, -1, -1, 1, 1], [2, 1, -1, -2, 1, 1], [1, 1, -1, -1, 0, 1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 0, 0, 1], [0, 1, -1, 0, -1, 1], [0, 2, -1, -1, -1, 1], [1, 1, -1, -1, 0, 1], [0, 1, -1, 0, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 0, 0, 1, -1, -1], [1, -1, 1, 0, -1, -1], [1, -1, 1, 0, -2, -1], [1, 0, 0, 0, -1, -1], [1, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0]], 2, 1⟩,
  ⟨0, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 1, -1], [0, -1, 1, 0, 1, -1], [0, -1, 0, 1, 2, -1], [0, -1, 0, 1, 1, -1], [1, -1, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [-1, 1, 1, -2, 0, 1], [-1, 0, 1, -1, 0, 1], [0, 0, 1, -1, 0, 0], [-1, 0, 1, -1, 0, 0]], 6, 1⟩,
  ⟨1, [[0, 0, -1, 0, 1, 1], [1, 0, -1, -1, 1, 1], [1, 1, -2, -1, 2, 1], [1, 0, -1, -1, 2, 1], [1, 0, -1, 0, 1, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, -1, 1, 1, -1, -1], [-1, -1, 0, 2, -1, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, 0, 0], [0, 0, 0, 1, -1, -1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [1, -1, -1, 1, 1, -1], [0, -1, 0, 1, 0, -1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-2, 1, 0, 1, -1, -1], [-1, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, -1, 1, -1, 0, 0], [0, -2, 2, -1, 0, 0], [0, -2, 3, -2, -1, 0], [0, -1, 2, -2, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -2, -1, 1, 1, 1], [1, -2, 0, 0, 1, 1], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 0, 0, 1, -1, -1], [-1, -1, 0, 2, -1, -1], [-1, -1, 1, 1, -1, -1], [-1, 0, 0, 1, -1, 0], [0, 0, 0, 1, -1, -1]], 2, 1⟩,
  ⟨0, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[1, 0, -1, 0, 0, 1], [1, 0, -2, 1, 1, 1], [1, 1, -3, 1, 1, 1], [1, 1, -2, 0, 1, 1], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, 1, -1, 1, 0, -1], [-1, 1, -1, 2, -1, -1], [-1, 2, -2, 2, -1, -1], [-1, 2, -1, 1, -1, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, -1, 0]], 2, 1⟩,
  ⟨0, [[1, -1, 0, -1, 1, 1], [1, 0, -1, -1, 1, 1], [2, -1, -1, -1, 1, 1], [1, -1, 0, -1, 0, 1], [1, 0, 0, -1, 0, 0], [1, 0, -1, 0, 0, 1]], [[1, -1, 0, -1, 1, 1], [1, 0, -1, -1, 1, 1], [2, -1, -1, -1, 1, 1], [1, -1, 0, -1, 0, 1], [1, 0, 0, -1, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, -1, 0, 1, 1], [0, -1, -1, 1, 1, 1], [1, -1, -2, 1, 2, 1], [1, -1, -1, 0, 2, 1], [0, 0, -1, 1, 1, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 0, 1, 0, -1], [0, 0, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 1, -1], [0, 0, -1, 1, 1, 0], [0, 1, -1, 1, 0, -1]], 6, 1⟩,
  ⟨0, [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [1, 0, -2, 0, 1, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [1, -1, 0, -1, 0, 1], [1, -1, 0, 0, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 0, -1, 0, 1, 1], [0, -1, -1, 1, 1, 1], [1, -1, -2, 1, 2, 1], [1, -1, -1, 0, 1, 1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 1, -1, -1, -1], [0, 0, 1, -1, -1, 0], [0, 1, 0, 0, -1, -1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [1, 0, -1, -1, 3, 0], [0, 0, -1, 0, 2, 0], [0, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, -1]], [[-1, 0, 1, -1, 0, 0], [-1, 1, 0, -1, 1, 0], [-2, 2, 0, -1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 6, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [1, 1, -1, 0, 1, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], [[0, 0, 0, 1, -1, 0], [0, 0, 1, 0, -1, 0], [0, -1, 2, 0, -2, 0], [1, -1, 1, 0, -1, 0], [0, -1, 1, 0, 0, 0], [0, 0, 1, 0, -1, -1]], 2, 1⟩,
  ⟨0, [[0, -1, 1, -1, 0, 0], [0, -1, 0, 0, 0, 0], [0, -2, 1, 0, -1, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 6, 1⟩,
  ⟨0, [[1, 0, -1, 0, 1, 1], [1, 1, -1, -1, 1, 1], [2, 1, -2, -1, 2, 1], [1, 1, -2, 0, 1, 1], [0, 1, -1, 0, 1, 0], [1, 1, -1, 0, 0, 0]], [[1, 0, 0, -1, 0, 1], [1, 1, -1, -1, 1, 1], [2, 1, -1, -2, 1, 1], [2, 0, -1, -1, 1, 1], [1, 0, 0, -1, 1, 0], [1, 1, -1, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 6, 1⟩,
  ⟨1, [[1, 0, 0, 0, 0, 0], [1, 1, -1, 0, 1, 0], [1, 1, 0, -1, 1, 0], [1, 1, 0, -1, 0, 0], [1, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, -1]], [[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0], [1, -1, 2, -1, -1, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], 2, 1⟩,
  ⟨3, [[0, 0, 1, -1, 0, -1], [0, -1, 2, -1, 0, -1], [0, -1, 3, -2, -1, -1], [0, -1, 2, -1, -1, -1], [1, -1, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [-1, 1, 1, -2, 0, 1], [-1, 1, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0], [-1, 0, 1, -1, 0, 0]], 6, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 2, 1⟩,
  ⟨0, [[0, 1, 0, 0, 0, -1], [0, 0, 1, 0, 0, -1], [1, 0, 1, -1, 1, -1], [1, 0, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, 0, 0, -1, 1, 1], [0, 1, 0, -1, 1, 1], [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 1, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [1, -1, 0, -1, 2, 0], [2, -1, 0, -2, 2, 0], [1, -1, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [1, -1, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [0, 0, -1, 0, 2, 0], [-1, 1, -2, 1, 2, 0], [-1, 1, -1, 0, 1, 0], [0, 1, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [1, 0, 1, -3, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [1, 0, 0, -1, 0, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 2, -3, 0, 1], [1, -1, 1, -2, 0, 1], [1, -1, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 6, 1⟩,
  ⟨2, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 1, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 1, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 1], [0, 0, -1, 0, 2, 1], [1, 0, -1, -1, 3, 1], [1, 0, -1, -1, 2, 1], [0, 1, -1, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 2, -3, 0, 1], [0, 0, 1, -2, 0, 1], [0, 0, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 6, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 2, 1], [1, 0, -1, -1, 2, 1], [0, 1, -1, 0, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, -1, 1, 0, 0, -1], [1, -1, 1, -1, 1, -1], [2, -2, 1, -1, 1, -1], [1, -1, 0, 0, 1, -1], [1, -1, 0, 0, 1, 0], [1, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨0, [[0, -1, 1, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -2, 1, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[1, -1, 0, -1, 1, 1], [1, -1, 0, -1, 0, 1], [2, -2, 1, -2, 0, 1], [1, -1, 1, -2, 0, 1], [1, 0, 0, -1, 0, 0], [0, -1, 1, -1, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [1, -1, -1, 1, 1, -1], [0, -1, 0, 1, 0, -1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-2, 1, 0, 1, -1, -1], [-1, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [0, 1, -2, 1, 1, -1], [0, 1, -1, 0, 1, -1], [1, 0, -1, 0, 1, 0], [0, 1, -1, 1, 0, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 6, 1⟩
]

theorem E6Star_orb2_sub3_ddm_ok :
    checkDDMCert [E6Star_uL, E6Star_d2_u1L] (E6Star_orb2_sub3_act.map fun idx => E6Star_d2_actRows.getD idx zero21L)
      E6Star_orb2_sub3_cert = true := by
  decide +kernel

theorem E6Star_orb2_sub3_wits_ok :
    checkStabWitnessList (P6_4L 4) (E6Star_orbW.getD 2 zero21L) E6Star_d2_subD0 E6Star_d2_subU1
      (E6Star_d2_subD0.getD 3 zero21L) (E6Star_d2_subU1.getD 3 0)
      (finalRays E6Star_orb2_sub3_cert) E6Star_orb2_sub3_wits = true := by
  decide +kernel

theorem E6Star_orb2_sub3_act_ok :
    (E6Star_orb2_sub3_act.all fun idx => Nat.blt idx E6Star_d2_actRows.length &&
      decide (dot21L (E6Star_d2_subD0.getD 3 zero21L) (E6Star_d2_actRows.getD idx zero21L) = 0)) = true := by
  decide +kernel


def E6Star_orb2_sub4_act : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]
private def E6Star_orb2_sub4_cert_st0 : DDMStepData := {
  h_idx := 19,
  E_next := [
      [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, -2, 0, -1, 4, 0, 0, 0, 0, 2],
      [0, -2, 2, -2, 2, 3, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
      [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
      [4, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
      [0, -2, 2, -2, 2, 5, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
      [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
      [0, 0, 0, 0, 0, -1, 0, 0, 1, -1, -1, 0, 0, 0, 1, 0, -1, -1, 2, 1, 0],
      [0, 0, 0, -2, 2, 3, 0, 0, -2, 2, 2, 0, 2, -2, -3, 0, 0, 0, 0, 0, 2],
      [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
      [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
      [0, -2, 0, 0, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
      [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, 2],
      [0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
      [0, 0, 0, 0, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0],
      [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 2, 0, 1, 0, -1, 0],
      [0, -2, 2, -2, 0, 1, 0, 0, 2, 0, -2, 0, -2, 0, 1, 4, 0, -2, 0, 0, 2],
      [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0],
      [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 2, -2, 1, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, -1, 1, -1, 1, 1, 2, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
      [0, -2, 2, -2, 0, 1, 4, -2, 2, 0, -2, 0, 0, 0, 1, 0, 0, -2, 0, 0, 2],
      [0, -1, 1, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 1, -1, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, -2, 0, 2, 2, 4, -2, -2, -3, 0, 2, 2, 0, 0, 2],
      [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 4, 0, 0, -2, -5, 0, 2, 4, 0, -2, 2],
      [0, -1, 1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
      [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
      [0, 0, 2, -2, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
      [2, 0, -1, 0, 0, 0, 0, -1, 1, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      [2, -1, 0, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
      [4, -2, 0, -2, 0, 1, 0, 0, 2, 0, -2, 0, 0, 0, 1, 0, 0, -2, 0, 0, 2],
      [2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
      [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 2, 0, 0, -1, -2, 0, 1, 2, 0, -2, 0],
      [0, -2, 2, -2, 0, 3, 0, 0, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
      [0, -1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
      [0, 0, 1, -1, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
      [0, 0, 0, 0, 0, -1, 0, -2, 2, 0, 0, 4, -2, 0, -1, 0, 0, 0, 0, 0, 2],
      [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, 0, 0, -3, 0, 0, 2, 0, -2, 2],
      [0, -1, 1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2],
      [0, -2, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
      [0, 0, 2, -2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2]
],
  keep_map := [(0, 6), (1, 0), (3, 7), (4, 8), (5, 9), (6, 1), (7, 10), (8, 11), (9, 12), (12, 2), (13, 3), (16, 13), (17, 4), (18, 5)],
  pair_decomps := [
    (1, 2, 1, [(14, 8)]),
    (1, 10, 1, [(15, 8)]),
    (1, 11, 1, [(16, 2)]),
    (1, 14, 1, [(17, 8)]),
    (1, 15, 1, [(18, 8)]),
    (6, 2, 1, [(19, 8)]),
    (6, 10, 1, [(20, 8)]),
    (6, 11, 1, [(21, 2)]),
    (6, 14, 1, [(22, 8)]),
    (6, 15, 1, [(23, 8)]),
    (12, 2, 1, [(24, 2)]),
    (12, 10, 1, [(25, 2)]),
    (12, 11, 1, [(26, 2)]),
    (12, 14, 1, [(27, 2)]),
    (12, 15, 1, [(28, 2)]),
    (13, 2, 1, [(29, 8)]),
    (13, 10, 1, [(30, 8)]),
    (13, 11, 1, [(31, 2)]),
    (13, 14, 1, [(32, 8)]),
    (13, 15, 1, [(33, 8)]),
    (17, 2, 1, [(34, 8)]),
    (17, 10, 1, [(35, 8)]),
    (17, 11, 1, [(36, 2)]),
    (17, 14, 1, [(37, 8)]),
    (17, 15, 1, [(38, 8)]),
    (18, 2, 1, [(39, 2)]),
    (18, 10, 1, [(40, 2)]),
    (18, 11, 1, [(41, 2)]),
    (18, 14, 1, [(42, 2)]),
    (18, 15, 1, [(43, 2)])
  ]
}
private def E6Star_orb2_sub4_cert_st1_E_0 : List (List Int) := [
  [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, -2, 0, -1, 4, 0, 0, 0, 0, 2],
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
  [0, -2, 2, -2, 2, 5, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 0, 0, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, 0, 0, 0, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 2, 0, 1, 0, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 4, 0, 0, -2, -5, 0, 2, 4, 0, -2, 2],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 2, 0, 0, -1, -2, 0, 1, 2, 0, -2, 0],
  [0, -1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [4, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, -2, 2, 3, 0, 0, -2, 2, 2, 0, 2, -2, -3, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0],
  [0, -2, 2, -2, 0, 1, 0, 0, 2, 0, -2, 0, -2, 0, 1, 4, 0, -2, 0, 0, 2],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0],
  [0, -1, 1, -1, 1, 1, 2, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [0, -1, 1, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, -2, 0, 2, 2, 4, -2, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [0, 0, 2, -2, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [2, -1, 0, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 0, 3, 0, 0, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 1, -1, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, 0, 0, -3, 0, 0, 2, 0, -2, 2],
  [0, -2, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [0, -2, 2, -2, 2, 1, 0, 0, 2, -2, -2, 0, -2, 0, 1, 4, -2, -2, 4, 2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, -1, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 2, 1, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 0, 0, 0, 6],
  [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 4, 0, 2],
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 0, 0, -1, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 2, 0, 0, 0, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 0, 0, 0, 1, 2, -2, 0, 0, 1, 2, -1, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 0, 3, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 1, -1, 0, 1, 2, -1, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [2, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 2, -1, 0, -1, 0, 1, 1, 0, -1, 0],
  [4, -2, 0, -2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, -2, 2],
  [2, 0, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 2, 4, -2, 0, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1, 2],
  [0, 0, 2, -2, 0, 1, 0, 0, -2, 0, 2, 0, 0, 0, -3, 0, 2, 2, 0, -2, 2]
]
private def E6Star_orb2_sub4_cert_st1_E_1 : List (List Int) := [
  [0, -2, 0, 0, 2, 1, 0, 2, 0, -2, -2, 0, 0, -2, -1, 0, 0, 0, 4, 2, 2],
  [0, -1, 0, 0, 1, 1, 0, 1, -1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [0, -2, 0, 0, 2, 3, 4, -2, 0, 0, 0, 4, -2, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -2, 1, -1, 1, 2, 2, 0, 0, 0, -1, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [0, -2, 2, -2, 2, 3, 4, 0, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [4, -2, -2, 0, 2, 3, 0, 0, 0, 0, 0, 4, -2, -2, -3, 0, 2, 2, 0, 0, 2],
  [2, -2, 0, -1, 1, 2, 0, 1, 0, 0, -1, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [4, -2, 0, -2, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, -1, -1, -2, 0, 1, 1, 0, 0, 2],
  [0, -4, 2, -2, 2, 3, 0, 2, 0, 0, -2, 0, 0, -2, -3, 0, 2, 0, 0, 0, 6],
  [0, -1, 1, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 0, 0, 1, 1, 2, -2, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 4, -2, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 1, -1, 1, 1, 2, -1, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [2, 0, -1, 0, 1, 1, 0, -1, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
  [4, -2, 0, -2, 2, 3, 0, 0, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [2, 0, 0, -1, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, 2, 1, 0, -2, 0, 2, 2, 4, -2, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, -1, 2],
  [0, 0, 2, -2, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 0, 0, 0, 1, -1, 0, 0, -1, 0, 0, 2, -1, 0, 2, 0, 0],
  [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, -2, 0, -1, 4, 0, 0, 0, -2, 2],
  [0, -1, 1, 0, 0, -1, 0, 0, 1, -1, -1, 0, -1, 0, 1, 2, -1, -1, 2, 1, 0],
  [0, -2, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, -2, 0, 1, 4, 0, -2, 0, 0, 2],
  [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, 0, -2, -3, 0, 0, 2, 4, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 2, 0, 0, -1, -2, 0, 1, 1, 0, -1, 2],
  [0, -2, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 4, 2, 2],
  [0, -1, 1, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 2, -1, 0],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 4, 0, 0, -2, -3, 0, 2, 2, 0, -4, 2],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2]
]
private def E6Star_orb2_sub4_cert_st1_pd_0 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (0, 6, 1, [(33, 2)]),
    (0, 11, 1, [(34, 8)]),
    (0, 19, 1, [(12, 2), (18, 4)]),
    (0, 21, 1, [(12, 4), (19, 4)]),
    (0, 23, 1, [(12, 2), (20, 4)]),
    (0, 29, 1, [(13, 2), (18, 4)]),
    (0, 31, 1, [(13, 4), (19, 4)]),
    (0, 33, 1, [(13, 2), (20, 4)]),
    (0, 39, 1, [(14, 8), (18, 8)]),
    (0, 41, 1, [(14, 4), (19, 2)]),
    (0, 43, 1, [(14, 8), (20, 8)]),
    (2, 6, 1, [(35, 2)]),
    (2, 11, 1, [(36, 2)]),
    (2, 19, 1, [(12, 1), (23, 1)]),
    (2, 21, 1, [(12, 2), (24, 4)]),
    (2, 23, 1, [(12, 1), (25, 1)]),
    (2, 29, 1, [(13, 1), (23, 1)]),
    (2, 31, 1, [(13, 2), (24, 4)]),
    (2, 33, 1, [(13, 1), (25, 1)]),
    (2, 39, 1, [(14, 4), (23, 2)]),
    (2, 41, 1, [(14, 2), (24, 2)]),
    (2, 43, 1, [(14, 4), (25, 2)]),
    (4, 6, 1, [(37, 2)]),
    (4, 11, 1, [(38, 8)]),
    (4, 19, 1, [(12, 2), (28, 4)]),
    (4, 21, 1, [(12, 4), (29, 4)]),
    (4, 23, 1, [(12, 2), (30, 4)]),
    (4, 29, 1, [(13, 2), (28, 4)]),
    (4, 31, 1, [(13, 4), (29, 4)]),
    (4, 33, 1, [(13, 2), (30, 4)]),
    (4, 39, 1, [(14, 8), (28, 8)]),
    (4, 41, 1, [(14, 4), (29, 2)]),
    (4, 43, 1, [(14, 8), (30, 8)]),
    (9, 6, 1, [(39, 2)]),
    (9, 11, 1, [(40, 2)]),
    (9, 19, 1, [(41, 2)]),
    (9, 21, 1, [(42, 2)]),
    (9, 23, 1, [(43, 2)]),
    (9, 29, 1, [(44, 2)]),
    (9, 31, 1, [(45, 2)]),
    (9, 33, 1, [(46, 2)]),
    (9, 39, 1, [(47, 2)]),
    (9, 41, 1, [(48, 2)]),
    (9, 43, 1, [(49, 2)]),
    (10, 6, 1, [(50, 2)]),
    (10, 11, 1, [(51, 8)]),
    (10, 19, 1, [(52, 2)]),
    (10, 21, 1, [(53, 8)]),
    (10, 23, 1, [(54, 2)]),
    (10, 29, 1, [(55, 2)])
  ]
private def E6Star_orb2_sub4_cert_st1_pd_1 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (10, 31, 1, [(56, 8)]),
    (10, 33, 1, [(57, 2)]),
    (10, 39, 1, [(58, 8)]),
    (10, 41, 1, [(59, 2)]),
    (10, 43, 1, [(60, 8)]),
    (13, 6, 1, [(61, 2)]),
    (13, 11, 1, [(62, 2)]),
    (13, 19, 1, [(63, 2)]),
    (13, 21, 1, [(64, 2)]),
    (13, 23, 1, [(65, 2)]),
    (13, 29, 1, [(66, 2)]),
    (13, 31, 1, [(67, 2)]),
    (13, 33, 1, [(68, 2)]),
    (13, 39, 1, [(69, 2)]),
    (13, 41, 1, [(70, 2)]),
    (13, 43, 1, [(71, 2)]),
    (15, 6, 1, [(72, 2)]),
    (15, 11, 1, [(73, 2)]),
    (15, 19, 1, [(18, 2), (21, 2)]),
    (15, 21, 1, [(19, 2), (21, 4)]),
    (15, 23, 1, [(20, 2), (21, 2)]),
    (15, 29, 1, [(18, 2), (26, 2)]),
    (15, 31, 1, [(19, 2), (26, 4)]),
    (15, 33, 1, [(20, 2), (26, 2)]),
    (15, 39, 1, [(18, 4), (31, 2)]),
    (15, 41, 1, [(19, 1), (31, 1)]),
    (15, 43, 1, [(20, 4), (31, 2)]),
    (17, 6, 1, [(74, 2)]),
    (17, 11, 1, [(75, 2)]),
    (17, 19, 1, [(18, 2), (22, 2)]),
    (17, 21, 1, [(19, 2), (22, 4)]),
    (17, 23, 1, [(20, 2), (22, 2)]),
    (17, 29, 1, [(18, 2), (27, 2)]),
    (17, 31, 1, [(19, 2), (27, 4)]),
    (17, 33, 1, [(20, 2), (27, 2)]),
    (17, 39, 1, [(18, 4), (32, 2)]),
    (17, 41, 1, [(19, 1), (32, 1)]),
    (17, 43, 1, [(20, 4), (32, 2)]),
    (25, 6, 1, [(76, 2)]),
    (25, 11, 1, [(77, 8)]),
    (25, 19, 1, [(21, 4), (23, 2)]),
    (25, 21, 1, [(21, 8), (24, 8)]),
    (25, 23, 1, [(21, 4), (25, 2)]),
    (25, 29, 1, [(23, 2), (26, 4)]),
    (25, 31, 1, [(24, 8), (26, 8)]),
    (25, 33, 1, [(25, 2), (26, 4)]),
    (25, 39, 1, [(23, 4), (31, 4)]),
    (25, 41, 1, [(24, 4), (31, 2)]),
    (25, 43, 1, [(25, 4), (31, 4)]),
    (27, 6, 1, [(78, 2)])
  ]
private def E6Star_orb2_sub4_cert_st1_pd_2 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (27, 11, 1, [(79, 8)]),
    (27, 19, 1, [(22, 4), (23, 2)]),
    (27, 21, 1, [(22, 8), (24, 8)]),
    (27, 23, 1, [(22, 4), (25, 2)]),
    (27, 29, 1, [(23, 2), (27, 4)]),
    (27, 31, 1, [(24, 8), (27, 8)]),
    (27, 33, 1, [(25, 2), (27, 4)]),
    (27, 39, 1, [(23, 4), (32, 4)]),
    (27, 41, 1, [(24, 4), (32, 2)]),
    (27, 43, 1, [(25, 4), (32, 4)]),
    (35, 6, 1, [(80, 2)]),
    (35, 11, 1, [(81, 2)]),
    (35, 19, 1, [(21, 2), (28, 2)]),
    (35, 21, 1, [(21, 4), (29, 2)]),
    (35, 23, 1, [(21, 2), (30, 2)]),
    (35, 29, 1, [(26, 2), (28, 2)]),
    (35, 31, 1, [(26, 4), (29, 2)]),
    (35, 33, 1, [(26, 2), (30, 2)]),
    (35, 39, 1, [(28, 4), (31, 2)]),
    (35, 41, 1, [(29, 1), (31, 1)]),
    (35, 43, 1, [(30, 4), (31, 2)]),
    (37, 6, 1, [(82, 2)]),
    (37, 11, 1, [(83, 2)]),
    (37, 19, 1, [(22, 2), (28, 2)]),
    (37, 21, 1, [(22, 4), (29, 2)]),
    (37, 23, 1, [(22, 2), (30, 2)]),
    (37, 29, 1, [(27, 2), (28, 2)]),
    (37, 31, 1, [(27, 4), (29, 2)]),
    (37, 33, 1, [(27, 2), (30, 2)]),
    (37, 39, 1, [(28, 4), (32, 2)]),
    (37, 41, 1, [(29, 1), (32, 1)]),
    (37, 43, 1, [(30, 4), (32, 2)])
  ]
private def E6Star_orb2_sub4_cert_st1 : DDMStepData := {
  h_idx := 20,
  E_next := [E6Star_orb2_sub4_cert_st1_E_0, E6Star_orb2_sub4_cert_st1_E_1].flatten,
  keep_map := [(0, 0), (1, 12), (2, 1), (3, 13), (4, 2), (5, 14), (7, 15), (8, 16), (9, 3), (10, 4), (12, 17), (13, 5), (14, 18), (15, 6), (16, 19), (17, 7), (18, 20), (20, 21), (22, 22), (24, 23), (25, 8), (26, 24), (27, 9), (28, 25), (30, 26), (32, 27), (34, 28), (35, 10), (36, 29), (37, 11), (38, 30), (40, 31), (42, 32)],
  pair_decomps := [E6Star_orb2_sub4_cert_st1_pd_0, E6Star_orb2_sub4_cert_st1_pd_1, E6Star_orb2_sub4_cert_st1_pd_2].flatten
}
private def E6Star_orb2_sub4_cert_st2_E_0 : List (List Int) := [
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
  [0, -2, 2, -2, 2, 5, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, 0, 0, 0, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 4, 0, 0, -2, -5, 0, 2, 4, 0, -2, 2],
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 2, 0, 0, -1, -2, 0, 1, 2, 0, -2, 0],
  [0, -2, 2, -2, 2, 3, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, -2, 2, 3, 0, 0, -2, 2, 2, 0, 2, -2, -3, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [0, -1, 1, -1, 1, 1, 2, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [0, 0, 2, -2, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, 0, 1, -1, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 0, 0, 0, 6],
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 0, 0, -1, 2],
  [0, 0, 1, -1, 0, 1, 2, -1, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 4, 0, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, 0, 0, 0, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 0, 0, 1, 1, 2, -2, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 4, -2, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 1, -1, 1, 1, 2, -1, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [2, 0, 0, -1, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 2, -2, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 2, 0, 0, -1, -2, 0, 1, 1, 0, -1, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 4, 0, 0, -2, -3, 0, 2, 2, 0, -4, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, -2, 0, -1, 4, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 0, 0, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 2, 0, 1, 0, -1, 0],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [4, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0],
  [0, -1, 1, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, -2, 0, 2, 2, 4, -2, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [2, -1, 0, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 0, 3, 0, 0, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, 0, 0, -3, 0, 0, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, -1, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 2, 1, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 4, 0, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 2, 0, 0, 0, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 0, 0, 0, 1, 2, -2, 0, 0, 1, 2, -1, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 0, 3, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, -2, 2],
  [2, 0, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 2, -2, 0, 1, 0, 0, -2, 0, 2, 0, 0, 0, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 0, 0, 1, 1, 0, 1, -1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [0, -2, 0, 0, 2, 3, 4, -2, 0, 0, 0, 4, -2, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -2, 1, -1, 1, 2, 2, 0, 0, 0, -1, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2]
]
private def E6Star_orb2_sub4_cert_st2_E_1 : List (List Int) := [
  [4, -2, 0, -2, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0],
  [2, 0, -1, 0, 1, 1, 0, -1, 0, 1, 1, 2, -1, -1, -1, 0, 1, 1, 0, -1, 0],
  [4, -2, 0, -2, 2, 3, 0, 0, 0, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, 0, 0, 0, 2, 1, 0, -2, 0, 2, 2, 4, -2, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, -1, 2],
  [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, -2, 0, -1, 4, 0, 0, 0, -2, 2],
  [0, -2, 2, -2, 2, 1, 0, 0, 0, 0, 2, 0, 0, -2, -3, 0, 0, 2, 4, 0, 2],
  [0, -1, 1, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 0, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 2, -1, 0],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 6],
  [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, 2],
  [0, -1, 1, 0, 1, 1, 0, 0, -1, 1, 1, 0, -1, -1, -1, 2, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, 2, 1, 0, 0, -2, 2, 0, 0, 0, -2, -1, 0, 2, 2, 0, -2, 2],
  [0, 0, 0, 0, 1, 1, 0, -1, 0, 1, 1, 2, -2, -1, -1, 2, 1, 1, 0, -1, 0],
  [0, -2, 2, -2, 2, 3, 0, 0, 0, 2, 0, 0, -2, -2, -1, 4, 2, 0, 0, -2, 2],
  [2, -1, 0, 0, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 2, 0, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 2, 0, -1, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 4, 0, -4, 2],
  [0, -1, 1, -1, 1, 1, 2, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, -2, 2, -2, 2, 3, 4, -4, 2, 0, 0, 4, -4, 0, -1, 4, 0, 0, 0, 0, 2],
  [0, -2, 2, -2, 1, 2, 2, -1, 1, 0, -1, 0, -1, 0, 0, 2, 0, -1, 0, 0, 2],
  [0, -2, 2, -2, 2, 2, 2, -1, 1, -1, -1, 0, -1, 0, 0, 2, -1, -1, 2, 1, 2],
  [0, -2, 2, -2, 2, 3, 4, -2, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 4, 0, 2],
  [0, -2, 1, -1, 2, 2, 2, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 2, 1, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 2, 0, 0, -2, -3, 4, 0, 0, 0, 0, 2],
  [0, 0, 0, -1, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, -2, 2, 3, 0, -2, 0, 2, 2, 4, -2, -2, -3, 4, 0, 0, 0, 0, 2],
  [0, -1, 1, -2, 1, 2, 0, 0, 0, 1, 0, 0, 0, -1, -1, 2, 0, -1, 0, 0, 2],
  [4, -2, 0, -2, 2, 3, 0, 0, -2, 2, 2, 0, 2, -2, -3, 0, 0, 0, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 1, 0, 1, -1, -2, 0, 0, 0, 0, 0, 2],
  [0, -1, 1, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 2, -1, -1, 2, 1, 2],
  [0, 0, 0, -2, 2, 3, 0, 0, -2, 0, 2, 0, 2, -2, -3, 0, 0, 0, 4, 0, 2],
  [4, 0, -2, -2, 2, 5, 0, -2, -2, 2, 4, 4, 0, -2, -5, 0, 2, 2, 0, -2, 2],
  [2, -1, 0, -2, 1, 3, 0, 0, -1, 1, 1, 0, 1, -1, -2, 0, 1, 0, 0, -1, 2],
  [0, 0, 0, -1, 1, 2, 0, -1, -1, 1, 2, 2, 0, -1, -3, 0, 1, 1, 0, -1, 2],
  [0, -2, 2, -4, 2, 5, 0, 0, -2, 2, 2, 0, 2, -2, -5, 0, 2, 0, 0, -2, 6],
  [0, -1, 0, -1, 2, 2, 0, 1, -1, 0, 0, 0, 1, -2, -2, 0, 0, 0, 2, 1, 2],
  [2, -1, -1, -1, 2, 3, 0, 0, -1, 1, 1, 2, 0, -2, -3, 0, 1, 1, 0, 0, 2],
  [4, -4, 0, -4, 4, 7, 0, 2, -2, 2, 0, 0, 2, -4, -5, 0, 2, 0, 0, 0, 6],
  [0, -2, 0, -2, 4, 5, 0, 0, -2, 2, 2, 4, 0, -4, -7, 0, 2, 2, 0, 0, 6],
  [0, -2, 1, -2, 2, 3, 0, 1, -1, 1, 0, 0, 1, -2, -3, 0, 1, 0, 0, 0, 4],
  [0, -2, 2, -4, 4, 3, 0, 0, 0, 0, 2, 0, 0, -2, -3, 4, -2, 0, 4, 0, 2],
  [0, -1, 1, -2, 2, 2, 0, 0, -1, 1, 1, 0, 1, -2, -2, 2, -1, -1, 2, 1, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 2, 0, -1, 0, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 1, 0, 1, -2, -2, 0, 0, 0, 2, 1, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 2, 0, 2, -4, -3, 0, 0, 0, 4, 0, 2]
]
private def E6Star_orb2_sub4_cert_st2_E_2 : List (List Int) := [
  [0, -1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, -1, 0, -1, 2, 0, 1, 0, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, -2, 2, 0, 0, 0, 0, -1, 0, 0, 2, 0, -2, 2],
  [0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 2, -2, 0, -1, 2, 0, 1, 0, -1, 0],
  [0, -2, 2, -2, 0, 3, 0, 0, 0, 2, 0, 0, -2, 0, -1, 4, 0, 0, 0, -2, 2],
  [2, -1, 0, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, 0, -3, 0, 0, 2, 0, -2, 2],
  [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, -2, 0, -1, 4, -2, 0, 4, 0, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 0, 1, 2, -1, 0],
  [2, 0, -1, 0, 0, 2, 0, -1, -1, 1, 2, 2, -1, 0, -2, 0, 1, 2, 0, -2, 0],
  [4, -2, 0, -2, 0, 5, 0, 0, -2, 2, 2, 0, 0, 0, -3, 0, 2, 2, 0, -4, 2],
  [0, 0, 0, 0, 0, 3, 0, -2, -2, 2, 4, 4, -2, 0, -5, 0, 2, 4, 0, -4, 2],
  [0, -1, 1, -1, 0, 2, 0, 0, -1, 1, 1, 0, 0, 0, -2, 0, 1, 1, 0, -2, 2],
  [0, -2, 0, 0, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 0, 2, 4, 0, 2],
  [4, -2, -2, 0, 2, 5, 0, 0, -2, 2, 2, 4, -2, -2, -5, 0, 2, 4, 0, -2, 2],
  [2, -2, 0, -1, 1, 3, 0, 1, -1, 1, 0, 0, 0, -1, -2, 0, 1, 1, 0, -1, 2],
  [0, -1, 0, 0, 1, 2, 0, 0, -1, 1, 1, 2, -1, -1, -3, 0, 1, 2, 0, -1, 2],
  [0, -4, 2, -2, 2, 5, 0, 2, -2, 2, 0, 0, 0, -2, -5, 0, 2, 2, 0, -2, 6],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 2, -1, 1, 2, -1, 0],
  [0, -1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, -1, 0, -1, 2, -1, 1, 2, -1, 0],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, -2, 0, -1, 4, 0, 0, 0, -2, 2],
  [0, -2, 2, 0, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 0, 2, 4, 0, 2],
  [0, -1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 2, -1, 0],
  [0, -2, 2, -2, 2, 1, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 2, -2, 1, 0, 1, 2, -2, 0, -1, 2, 0, 1, 0, -1, 0],
  [0, -4, 4, -4, 2, 3, 4, -2, 2, 0, 0, 0, -2, 0, -1, 4, 0, 0, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 2, -1, 0, -1, 1, 0, 0, 0, -1, 0, 0, 1, 2, -1, 0],
  [0, -4, 2, -2, 4, 3, 4, 0, 0, -2, 0, 0, 0, -2, -3, 0, 0, 2, 4, 0, 2],
  [0, -2, 2, -2, 2, 1, 2, -1, 1, -1, 1, 0, -1, 0, -1, 2, -1, 1, 2, -1, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, 0, 2],
  [4, -2, 2, -2, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
  [0, -1, 2, -1, 0, 0, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
  [0, 0, 2, -2, 0, 1, 0, 0, -2, 0, 2, 0, 0, -2, -3, 0, 2, 2, 4, 0, 2],
  [0, -1, 1, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, -2, -2, 0, 1, 1, 2, 1, 2],
  [0, -1, 2, -1, 0, 0, 0, 0, -1, 1, 1, 0, 0, -2, -2, 0, 1, 1, 2, 1, 2],
  [0, 0, 2, -2, 0, 1, 0, 0, -2, 2, 0, 0, 0, -2, -1, 0, 2, 2, 0, -2, 2],
  [2, -1, 1, -1, 0, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, -2, 4, -2, 0, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
  [0, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 0, -1, -1, 0, 1, 1, 2, -1, 0],
  [0, -2, 2, -2, 2, 3, 0, 2, -2, 0, 0, 0, 0, -4, -3, 0, 2, 2, 4, 0, 2],
  [0, -1, 2, -1, 0, 1, 0, 0, -1, 1, 1, 0, 0, -2, -1, 0, 1, 1, 2, -1, 0],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 4],
  [0, -2, 2, -2, 2, 3, 0, 0, -2, 2, 0, 0, 0, -2, -1, 0, 2, 0, 0, -2, 6],
  [0, 0, 2, -2, 0, 1, 4, -2, -2, 0, 0, 0, 0, 0, -1, 0, 2, 2, 0, -2, 2],
  [0, 0, 1, -1, 0, 1, 2, -1, -1, -1, 1, 0, 0, 0, -1, 0, 1, 1, 2, -1, 0],
  [0, -1, 1, -1, 1, 1, 2, 0, -1, 0, -1, 0, 0, -1, -1, 0, 1, 1, 0, 0, 2],
  [0, -2, 1, -1, 2, 2, 2, 1, -1, -1, -1, 0, 0, -2, -2, 0, 1, 1, 2, 1, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 2],
  [0, 0, 0, 0, 2, 1, 0, -2, 0, 2, 2, 4, -4, -2, -1, 4, 2, 0, 0, -2, 2],
  [0, -1, 1, -1, 1, 1, 0, 0, 0, 1, 0, 0, -1, -1, 0, 2, 1, -1, 0, -1, 2],
  [4, -2, 0, 0, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -1, 0, 2, 0, 0, -2, 2]
]
private def E6Star_orb2_sub4_cert_st2_E_3 : List (List Int) := [
  [0, -1, 1, 0, 1, 0, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 0, 0, -1, 2],
  [0, -1, 1, 0, 1, 0, 0, 0, -1, 1, 1, 0, -1, -1, 0, 2, 1, -1, 0, -1, 2],
  [0, 0, 0, 0, 2, 1, 4, -4, 0, 2, 0, 4, -2, -2, -1, 0, 2, 2, 0, -2, 2],
  [0, 0, 0, 0, 1, 1, 2, -3, 1, 1, 1, 4, -3, -1, -1, 2, 1, 1, 0, -1, 0],
  [0, -1, 1, -1, 1, 1, 2, -1, 0, 1, -1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 2],
  [0, -2, 2, -2, 1, 2, 2, -1, 1, 1, -1, 0, -1, -1, 0, 2, 1, -1, 0, -1, 2],
  [0, 0, 1, -1, 1, 0, 2, -1, -1, 1, -1, 0, 0, -1, 0, 0, 1, 1, 0, -1, 2],
  [4, 0, 0, -2, 2, 1, 0, 0, -2, 2, 0, 0, 0, -2, -1, 0, 2, 2, 0, -2, 2],
  [4, -1, 0, -1, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 1, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, 2],
  [0, -1, 2, -1, 1, 0, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 1, 0, -1, 2],
  [0, -2, 2, -2, 2, 1, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 6],
  [0, -1, 1, -1, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -2, 2]
]
private def E6Star_orb2_sub4_cert_st2_pd_0 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (1, 7, 1, [(23, 1), (27, 1)]),
    (1, 16, 1, [(62, 2)]),
    (1, 18, 1, [(23, 1), (33, 1)]),
    (1, 19, 1, [(23, 2), (34, 4)]),
    (1, 27, 1, [(27, 1), (29, 1)]),
    (1, 32, 1, [(27, 2), (30, 4)]),
    (1, 33, 1, [(23, 2), (40, 4)]),
    (1, 39, 1, [(24, 2), (40, 2)]),
    (1, 44, 1, [(24, 2), (29, 1), (33, 1)]),
    (1, 45, 1, [(24, 4), (29, 2), (34, 4)]),
    (1, 47, 1, [(24, 4), (30, 4), (33, 2)]),
    (1, 48, 1, [(24, 2), (30, 2), (34, 2)]),
    (1, 50, 1, [(25, 2), (40, 4)]),
    (1, 55, 1, [(25, 2), (29, 2), (33, 2)]),
    (1, 56, 1, [(25, 1), (29, 1), (34, 2)]),
    (1, 58, 1, [(25, 1), (30, 2), (33, 1)]),
    (1, 59, 1, [(25, 2), (30, 4), (34, 4)]),
    (1, 72, 1, [(23, 1), (58, 1)]),
    (1, 74, 1, [(23, 1), (27, 1), (40, 2)]),
    (1, 75, 1, [(27, 2), (39, 4)]),
    (1, 78, 1, [(27, 2), (40, 4)]),
    (1, 82, 1, [(27, 1), (41, 1)]),
    (2, 7, 1, [(23, 2), (28, 4)]),
    (2, 16, 1, [(63, 8)]),
    (2, 18, 1, [(23, 2), (36, 4)]),
    (2, 19, 1, [(23, 4), (37, 4)]),
    (2, 27, 1, [(28, 4), (29, 2)]),
    (2, 32, 1, [(28, 8), (30, 8)]),
    (2, 33, 1, [(23, 4), (41, 4)]),
    (2, 39, 1, [(24, 4), (41, 2)]),
    (2, 44, 1, [(24, 4), (29, 2), (36, 4)]),
    (2, 45, 1, [(24, 8), (29, 4), (37, 4)]),
    (2, 47, 1, [(24, 8), (30, 8), (36, 8)]),
    (2, 48, 1, [(24, 4), (30, 4), (37, 2)]),
    (2, 50, 1, [(25, 4), (41, 4)]),
    (2, 55, 1, [(25, 4), (29, 4), (36, 8)]),
    (2, 56, 1, [(25, 2), (29, 2), (37, 2)]),
    (2, 58, 1, [(25, 2), (30, 4), (36, 4)]),
    (2, 59, 1, [(25, 4), (30, 8), (37, 4)]),
    (2, 72, 1, [(26, 4), (41, 2)]),
    (2, 74, 1, [(23, 2), (28, 4), (41, 2)]),
    (2, 75, 1, [(23, 4), (61, 4)]),
    (2, 78, 1, [(27, 4), (41, 4)]),
    (2, 82, 1, [(28, 4), (41, 2)]),
    (5, 7, 1, [(64, 2)]),
    (5, 16, 1, [(65, 2)]),
    (5, 18, 1, [(66, 2)]),
    (5, 19, 1, [(67, 2)]),
    (5, 27, 1, [(68, 2)]),
    (5, 32, 1, [(69, 2)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_1 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (5, 33, 1, [(23, 2), (52, 4)]),
    (5, 39, 1, [(24, 2), (52, 2)]),
    (5, 44, 1, [(24, 2), (53, 2)]),
    (5, 45, 1, [(24, 4), (54, 2)]),
    (5, 47, 1, [(24, 4), (55, 2)]),
    (5, 48, 1, [(24, 2), (56, 2)]),
    (5, 50, 1, [(25, 2), (52, 4)]),
    (5, 55, 1, [(25, 2), (53, 4)]),
    (5, 56, 1, [(25, 1), (54, 1)]),
    (5, 58, 1, [(25, 1), (55, 1)]),
    (5, 59, 1, [(25, 2), (56, 4)]),
    (5, 72, 1, [(26, 2), (52, 2)]),
    (5, 74, 1, [(52, 2), (64, 2)]),
    (5, 75, 1, [(64, 2), (151, 2)]),
    (5, 78, 1, [(27, 2), (52, 4)]),
    (5, 82, 1, [(28, 2), (52, 2)]),
    (8, 7, 1, [(26, 4), (27, 2)]),
    (8, 16, 1, [(70, 8)]),
    (8, 18, 1, [(26, 4), (33, 2)]),
    (8, 19, 1, [(26, 8), (34, 8)]),
    (8, 27, 1, [(27, 2), (35, 4)]),
    (8, 32, 1, [(27, 4), (38, 4)]),
    (8, 33, 1, [(23, 4), (58, 4)]),
    (8, 39, 1, [(24, 4), (58, 2)]),
    (8, 44, 1, [(24, 4), (33, 2), (35, 4)]),
    (8, 45, 1, [(24, 8), (34, 8), (35, 8)]),
    (8, 47, 1, [(24, 8), (33, 4), (38, 4)]),
    (8, 48, 1, [(24, 4), (34, 4), (38, 2)]),
    (8, 50, 1, [(25, 4), (58, 4)]),
    (8, 55, 1, [(25, 4), (33, 4), (35, 8)]),
    (8, 56, 1, [(25, 2), (34, 4), (35, 4)]),
    (8, 58, 1, [(25, 2), (33, 2), (38, 2)]),
    (8, 59, 1, [(25, 4), (34, 8), (38, 4)]),
    (8, 72, 1, [(26, 4), (58, 2)]),
    (8, 74, 1, [(26, 4), (27, 2), (58, 2)]),
    (8, 75, 1, [(27, 4), (57, 4)]),
    (8, 78, 1, [(27, 4), (58, 4)]),
    (8, 82, 1, [(28, 4), (58, 2)]),
    (10, 7, 1, [(26, 2), (28, 2)]),
    (10, 16, 1, [(71, 2)]),
    (10, 18, 1, [(26, 2), (36, 2)]),
    (10, 19, 1, [(26, 4), (37, 2)]),
    (10, 27, 1, [(28, 2), (35, 2)]),
    (10, 32, 1, [(28, 4), (38, 2)]),
    (10, 33, 1, [(26, 4), (41, 2)]),
    (10, 39, 1, [(24, 2), (60, 2)]),
    (10, 44, 1, [(24, 2), (35, 2), (36, 2)]),
    (10, 45, 1, [(24, 4), (35, 4), (37, 2)]),
    (10, 47, 1, [(24, 4), (36, 4), (38, 2)]),
    (10, 48, 1, [(24, 2), (37, 1), (38, 1)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_2 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (10, 50, 1, [(25, 2), (60, 4)]),
    (10, 55, 1, [(25, 2), (35, 4), (36, 4)]),
    (10, 56, 1, [(25, 1), (35, 2), (37, 1)]),
    (10, 58, 1, [(25, 1), (36, 2), (38, 1)]),
    (10, 59, 1, [(25, 2), (37, 2), (38, 2)]),
    (10, 72, 1, [(26, 2), (60, 2)]),
    (10, 74, 1, [(26, 2), (28, 2), (60, 2)]),
    (10, 75, 1, [(26, 4), (61, 2)]),
    (10, 78, 1, [(28, 4), (58, 2)]),
    (10, 82, 1, [(28, 2), (60, 2)]),
    (12, 7, 1, [(23, 2), (32, 4)]),
    (12, 16, 1, [(72, 8)]),
    (12, 18, 1, [(73, 2)]),
    (12, 19, 1, [(74, 8)]),
    (12, 27, 1, [(29, 2), (32, 4)]),
    (12, 32, 1, [(30, 8), (32, 8)]),
    (12, 33, 1, [(75, 8)]),
    (12, 39, 1, [(76, 2)]),
    (12, 44, 1, [(29, 2), (43, 4)]),
    (12, 45, 1, [(29, 4), (44, 4)]),
    (12, 47, 1, [(30, 8), (43, 8)]),
    (12, 48, 1, [(30, 4), (44, 2)]),
    (12, 50, 1, [(77, 8)]),
    (12, 55, 1, [(29, 4), (48, 4)]),
    (12, 56, 1, [(29, 2), (49, 4)]),
    (12, 58, 1, [(30, 4), (48, 2)]),
    (12, 59, 1, [(30, 8), (49, 8)]),
    (12, 72, 1, [(75, 2), (127, 2)]),
    (12, 74, 1, [(32, 4), (75, 4)]),
    (12, 75, 1, [(32, 8), (39, 8)]),
    (12, 78, 1, [(32, 8), (40, 8)]),
    (12, 82, 1, [(32, 4), (41, 2)]),
    (15, 7, 1, [(78, 2)]),
    (15, 16, 1, [(79, 8)]),
    (15, 18, 1, [(80, 2)]),
    (15, 19, 1, [(81, 8)]),
    (15, 27, 1, [(82, 2)]),
    (15, 32, 1, [(83, 8)]),
    (15, 33, 1, [(84, 8)]),
    (15, 39, 1, [(85, 2)]),
    (15, 44, 1, [(86, 2)]),
    (15, 45, 1, [(87, 8)]),
    (15, 47, 1, [(88, 8)]),
    (15, 48, 1, [(89, 2)]),
    (15, 50, 1, [(90, 8)]),
    (15, 55, 1, [(91, 8)]),
    (15, 56, 1, [(92, 2)]),
    (15, 58, 1, [(93, 2)]),
    (15, 59, 1, [(94, 8)]),
    (15, 72, 1, [(95, 2)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_3 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (15, 74, 1, [(96, 4)]),
    (15, 75, 1, [(97, 8)]),
    (15, 78, 1, [(98, 8)]),
    (15, 82, 1, [(99, 2)]),
    (17, 7, 1, [(100, 2)]),
    (17, 16, 1, [(101, 2)]),
    (17, 18, 1, [(102, 2)]),
    (17, 19, 1, [(103, 2)]),
    (17, 27, 1, [(104, 2)]),
    (17, 32, 1, [(105, 2)]),
    (17, 33, 1, [(106, 2)]),
    (17, 39, 1, [(107, 2)]),
    (17, 44, 1, [(108, 2)]),
    (17, 45, 1, [(109, 2)]),
    (17, 47, 1, [(110, 2)]),
    (17, 48, 1, [(111, 2)]),
    (17, 50, 1, [(112, 2)]),
    (17, 55, 1, [(113, 2)]),
    (17, 56, 1, [(114, 2)]),
    (17, 58, 1, [(115, 2)]),
    (17, 59, 1, [(116, 2)]),
    (17, 72, 1, [(117, 2)]),
    (17, 74, 1, [(118, 2)]),
    (17, 75, 1, [(119, 2)]),
    (17, 78, 1, [(120, 2)]),
    (17, 82, 1, [(121, 2)]),
    (21, 7, 1, [(26, 2), (32, 2)]),
    (21, 16, 1, [(122, 2)]),
    (21, 18, 1, [(123, 2)]),
    (21, 19, 1, [(124, 2)]),
    (21, 27, 1, [(32, 2), (35, 2)]),
    (21, 32, 1, [(32, 4), (38, 2)]),
    (21, 33, 1, [(75, 2), (127, 2)]),
    (21, 39, 1, [(125, 2)]),
    (21, 44, 1, [(35, 2), (43, 2)]),
    (21, 45, 1, [(35, 4), (44, 2)]),
    (21, 47, 1, [(38, 2), (43, 4)]),
    (21, 48, 1, [(38, 1), (44, 1)]),
    (21, 50, 1, [(126, 2)]),
    (21, 55, 1, [(35, 4), (48, 2)]),
    (21, 56, 1, [(35, 2), (49, 2)]),
    (21, 58, 1, [(38, 1), (48, 1)]),
    (21, 59, 1, [(38, 2), (49, 4)]),
    (21, 72, 1, [(127, 2)]),
    (21, 74, 1, [(32, 2), (127, 2)]),
    (21, 75, 1, [(32, 4), (57, 2)]),
    (21, 78, 1, [(32, 4), (58, 2)]),
    (21, 82, 1, [(32, 2), (60, 2)]),
    (25, 7, 1, [(27, 2), (31, 4)]),
    (25, 16, 1, [(128, 8)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_4 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (25, 18, 1, [(31, 4), (33, 2)]),
    (25, 19, 1, [(31, 8), (34, 8)]),
    (25, 27, 1, [(129, 2)]),
    (25, 32, 1, [(130, 8)]),
    (25, 33, 1, [(31, 8), (40, 8)]),
    (25, 39, 1, [(131, 2)]),
    (25, 44, 1, [(33, 2), (45, 4)]),
    (25, 45, 1, [(34, 8), (45, 8)]),
    (25, 47, 1, [(33, 4), (46, 4)]),
    (25, 48, 1, [(34, 4), (46, 2)]),
    (25, 50, 1, [(132, 8)]),
    (25, 55, 1, [(33, 4), (50, 4)]),
    (25, 56, 1, [(34, 4), (50, 2)]),
    (25, 58, 1, [(33, 2), (51, 4)]),
    (25, 59, 1, [(34, 8), (51, 8)]),
    (25, 72, 1, [(31, 4), (58, 2)]),
    (25, 74, 1, [(31, 4), (133, 4)]),
    (25, 75, 1, [(31, 8), (59, 8)]),
    (25, 78, 1, [(133, 8)]),
    (25, 82, 1, [(133, 2), (139, 2)]),
    (30, 7, 1, [(28, 2), (31, 2)]),
    (30, 16, 1, [(134, 2)]),
    (30, 18, 1, [(31, 2), (36, 2)]),
    (30, 19, 1, [(31, 4), (37, 2)]),
    (30, 27, 1, [(135, 2)]),
    (30, 32, 1, [(136, 2)]),
    (30, 33, 1, [(31, 4), (41, 2)]),
    (30, 39, 1, [(137, 2)]),
    (30, 44, 1, [(36, 2), (45, 2)]),
    (30, 45, 1, [(37, 2), (45, 4)]),
    (30, 47, 1, [(36, 4), (46, 2)]),
    (30, 48, 1, [(37, 1), (46, 1)]),
    (30, 50, 1, [(138, 2)]),
    (30, 55, 1, [(36, 4), (50, 2)]),
    (30, 56, 1, [(37, 1), (50, 1)]),
    (30, 58, 1, [(36, 2), (51, 2)]),
    (30, 59, 1, [(37, 2), (51, 4)]),
    (30, 72, 1, [(31, 2), (60, 2)]),
    (30, 74, 1, [(31, 2), (139, 2)]),
    (30, 75, 1, [(31, 4), (61, 2)]),
    (30, 78, 1, [(133, 2), (139, 2)]),
    (30, 82, 1, [(139, 2)]),
    (36, 7, 1, [(27, 2), (39, 4)]),
    (36, 16, 1, [(140, 8)]),
    (36, 18, 1, [(33, 2), (39, 4)]),
    (36, 19, 1, [(34, 8), (39, 8)]),
    (36, 27, 1, [(29, 2), (59, 4)]),
    (36, 32, 1, [(30, 8), (59, 8)]),
    (36, 33, 1, [(39, 8), (40, 8)]),
    (36, 39, 1, [(40, 4), (42, 2)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_5 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (36, 44, 1, [(29, 2), (33, 2), (42, 2)]),
    (36, 45, 1, [(29, 4), (34, 8), (42, 4)]),
    (36, 47, 1, [(30, 8), (33, 4), (42, 4)]),
    (36, 48, 1, [(30, 4), (34, 4), (42, 2)]),
    (36, 50, 1, [(40, 8), (47, 8)]),
    (36, 55, 1, [(29, 4), (33, 4), (47, 8)]),
    (36, 56, 1, [(29, 2), (34, 4), (47, 4)]),
    (36, 58, 1, [(30, 4), (33, 2), (47, 4)]),
    (36, 59, 1, [(30, 8), (34, 8), (47, 8)]),
    (36, 72, 1, [(40, 4), (57, 2)]),
    (36, 74, 1, [(39, 4), (40, 4), (59, 4)]),
    (36, 75, 1, [(39, 8), (59, 8)]),
    (36, 78, 1, [(40, 8), (59, 8)]),
    (36, 82, 1, [(40, 4), (61, 2)]),
    (38, 7, 1, [(23, 1), (61, 1)]),
    (38, 16, 1, [(141, 2)]),
    (38, 18, 1, [(36, 2), (39, 2)]),
    (38, 19, 1, [(37, 2), (39, 4)]),
    (38, 27, 1, [(29, 1), (61, 1)]),
    (38, 32, 1, [(30, 4), (61, 2)]),
    (38, 33, 1, [(39, 4), (41, 2)]),
    (38, 39, 1, [(41, 1), (42, 1)]),
    (38, 44, 1, [(29, 1), (36, 2), (42, 1)]),
    (38, 45, 1, [(29, 2), (37, 2), (42, 2)]),
    (38, 47, 1, [(30, 4), (36, 4), (42, 2)]),
    (38, 48, 1, [(30, 2), (37, 1), (42, 1)]),
    (38, 50, 1, [(41, 2), (47, 4)]),
    (38, 55, 1, [(29, 2), (36, 4), (47, 4)]),
    (38, 56, 1, [(29, 1), (37, 1), (47, 2)]),
    (38, 58, 1, [(30, 2), (36, 2), (47, 2)]),
    (38, 59, 1, [(30, 4), (37, 2), (47, 4)]),
    (38, 72, 1, [(41, 1), (57, 1)]),
    (38, 74, 1, [(39, 2), (41, 1), (61, 1)]),
    (38, 75, 1, [(39, 4), (61, 2)]),
    (38, 78, 1, [(40, 4), (61, 2)]),
    (38, 82, 1, [(41, 1), (61, 1)]),
    (43, 7, 1, [(24, 2), (31, 2), (32, 2)]),
    (43, 16, 1, [(142, 2)]),
    (43, 18, 1, [(31, 2), (43, 2)]),
    (43, 19, 1, [(31, 4), (44, 2)]),
    (43, 27, 1, [(32, 2), (45, 2)]),
    (43, 32, 1, [(32, 4), (46, 2)]),
    (43, 33, 1, [(31, 2), (75, 2), (143, 2)]),
    (43, 39, 1, [(143, 2)]),
    (43, 44, 1, [(43, 2), (45, 2)]),
    (43, 45, 1, [(44, 2), (45, 4)]),
    (43, 47, 1, [(43, 4), (46, 2)]),
    (43, 48, 1, [(44, 1), (46, 1)]),
    (43, 50, 1, [(143, 2), (145, 2)]),
    (43, 55, 1, [(43, 4), (50, 2)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_6 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (43, 56, 1, [(44, 1), (50, 1)]),
    (43, 58, 1, [(46, 1), (48, 1)]),
    (43, 59, 1, [(44, 2), (51, 4)]),
    (43, 72, 1, [(31, 1), (127, 1), (143, 1)]),
    (43, 74, 1, [(31, 2), (32, 2), (143, 2)]),
    (43, 75, 1, [(31, 4), (32, 4), (42, 2)]),
    (43, 78, 1, [(32, 4), (131, 2)]),
    (43, 82, 1, [(32, 1), (139, 1), (143, 1)]),
    (54, 7, 1, [(25, 2), (31, 4), (32, 4)]),
    (54, 16, 1, [(144, 8)]),
    (54, 18, 1, [(31, 4), (48, 2)]),
    (54, 19, 1, [(31, 8), (49, 8)]),
    (54, 27, 1, [(32, 4), (50, 2)]),
    (54, 32, 1, [(32, 8), (51, 8)]),
    (54, 33, 1, [(31, 4), (75, 4), (145, 4)]),
    (54, 39, 1, [(143, 2), (145, 2)]),
    (54, 44, 1, [(43, 4), (50, 2)]),
    (54, 45, 1, [(44, 4), (50, 4)]),
    (54, 47, 1, [(46, 4), (48, 4)]),
    (54, 48, 1, [(44, 2), (51, 4)]),
    (54, 50, 1, [(145, 8)]),
    (54, 55, 1, [(48, 4), (50, 4)]),
    (54, 56, 1, [(49, 4), (50, 2)]),
    (54, 58, 1, [(48, 2), (51, 4)]),
    (54, 59, 1, [(49, 8), (51, 8)]),
    (54, 72, 1, [(31, 2), (127, 2), (145, 2)]),
    (54, 74, 1, [(31, 4), (32, 4), (145, 4)]),
    (54, 75, 1, [(31, 8), (32, 8), (47, 8)]),
    (54, 78, 1, [(32, 4), (133, 4), (145, 4)]),
    (54, 82, 1, [(32, 4), (138, 2)]),
    (62, 7, 1, [(64, 2), (151, 2)]),
    (62, 16, 1, [(146, 8)]),
    (62, 18, 1, [(147, 2)]),
    (62, 19, 1, [(148, 8)]),
    (62, 27, 1, [(149, 2)]),
    (62, 32, 1, [(150, 8)]),
    (62, 33, 1, [(39, 8), (52, 8)]),
    (62, 39, 1, [(42, 2), (52, 4)]),
    (62, 44, 1, [(42, 2), (53, 4)]),
    (62, 45, 1, [(42, 4), (54, 4)]),
    (62, 47, 1, [(42, 4), (55, 4)]),
    (62, 48, 1, [(42, 2), (56, 4)]),
    (62, 50, 1, [(47, 8), (52, 8)]),
    (62, 55, 1, [(47, 8), (53, 8)]),
    (62, 56, 1, [(47, 4), (54, 2)]),
    (62, 58, 1, [(47, 4), (55, 2)]),
    (62, 59, 1, [(47, 8), (56, 8)]),
    (62, 72, 1, [(52, 4), (57, 2)]),
    (62, 74, 1, [(52, 4), (151, 4)]),
    (62, 75, 1, [(151, 8)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_7 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (62, 78, 1, [(52, 8), (59, 8)]),
    (62, 82, 1, [(52, 4), (61, 2)]),
    (63, 7, 1, [(32, 1), (64, 1), (153, 1)]),
    (63, 16, 1, [(152, 2)]),
    (63, 18, 1, [(153, 2)]),
    (63, 19, 1, [(153, 2), (155, 2)]),
    (63, 27, 1, [(32, 2), (53, 2)]),
    (63, 32, 1, [(32, 4), (55, 2)]),
    (63, 33, 1, [(52, 4), (73, 2)]),
    (63, 39, 1, [(43, 2), (52, 2)]),
    (63, 44, 1, [(43, 2), (53, 2)]),
    (63, 45, 1, [(44, 2), (53, 4)]),
    (63, 47, 1, [(43, 4), (55, 2)]),
    (63, 48, 1, [(44, 1), (55, 1)]),
    (63, 50, 1, [(48, 2), (52, 4)]),
    (63, 55, 1, [(48, 2), (53, 4)]),
    (63, 56, 1, [(48, 1), (54, 1)]),
    (63, 58, 1, [(48, 1), (55, 1)]),
    (63, 59, 1, [(49, 4), (55, 2)]),
    (63, 72, 1, [(52, 1), (127, 1), (153, 1)]),
    (63, 74, 1, [(32, 2), (52, 2), (153, 2)]),
    (63, 75, 1, [(32, 2), (151, 2), (153, 2)]),
    (63, 78, 1, [(32, 4), (33, 2), (52, 4)]),
    (63, 82, 1, [(32, 2), (36, 2), (52, 2)]),
    (64, 7, 1, [(32, 2), (64, 2), (155, 2)]),
    (64, 16, 1, [(154, 8)]),
    (64, 18, 1, [(153, 2), (155, 2)]),
    (64, 19, 1, [(155, 8)]),
    (64, 27, 1, [(32, 4), (54, 2)]),
    (64, 32, 1, [(32, 8), (56, 8)]),
    (64, 33, 1, [(52, 4), (75, 4), (155, 4)]),
    (64, 39, 1, [(44, 2), (52, 4)]),
    (64, 44, 1, [(44, 2), (53, 4)]),
    (64, 45, 1, [(44, 4), (54, 4)]),
    (64, 47, 1, [(44, 4), (55, 4)]),
    (64, 48, 1, [(44, 2), (56, 4)]),
    (64, 50, 1, [(49, 8), (52, 8)]),
    (64, 55, 1, [(48, 4), (54, 4)]),
    (64, 56, 1, [(49, 4), (54, 2)]),
    (64, 58, 1, [(49, 4), (55, 2)]),
    (64, 59, 1, [(49, 8), (56, 8)]),
    (64, 72, 1, [(52, 2), (127, 2), (155, 2)]),
    (64, 74, 1, [(32, 4), (52, 4), (155, 4)]),
    (64, 75, 1, [(32, 4), (151, 4), (155, 4)]),
    (64, 78, 1, [(32, 8), (34, 8), (52, 8)]),
    (64, 82, 1, [(32, 4), (37, 2), (52, 4)]),
    (65, 7, 1, [(31, 2), (32, 2), (64, 2)]),
    (65, 16, 1, [(156, 4)]),
    (65, 18, 1, [(31, 2), (153, 2)]),
    (65, 19, 1, [(31, 4), (155, 4)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_8 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (65, 27, 1, [(32, 2), (158, 2)]),
    (65, 32, 1, [(32, 4), (160, 4)]),
    (65, 33, 1, [(31, 4), (52, 4), (75, 4)]),
    (65, 39, 1, [(52, 2), (143, 2)]),
    (65, 44, 1, [(43, 2), (45, 2), (53, 2)]),
    (65, 45, 1, [(44, 2), (45, 4), (54, 2)]),
    (65, 47, 1, [(43, 4), (46, 2), (55, 2)]),
    (65, 48, 1, [(44, 1), (46, 1), (56, 2)]),
    (65, 50, 1, [(52, 4), (145, 4)]),
    (65, 55, 1, [(48, 2), (50, 2), (53, 4)]),
    (65, 56, 1, [(49, 2), (50, 1), (54, 1)]),
    (65, 58, 1, [(48, 1), (51, 2), (55, 1)]),
    (65, 59, 1, [(49, 4), (51, 4), (56, 4)]),
    (65, 72, 1, [(31, 2), (52, 2), (127, 2)]),
    (65, 74, 1, [(31, 4), (32, 4), (52, 4)]),
    (65, 75, 1, [(31, 4), (32, 4), (151, 4)]),
    (65, 78, 1, [(32, 4), (52, 4), (133, 4)]),
    (65, 82, 1, [(32, 2), (52, 2), (139, 2)]),
    (68, 7, 1, [(31, 1), (64, 1), (158, 1)]),
    (68, 16, 1, [(157, 2)]),
    (68, 18, 1, [(31, 2), (53, 2)]),
    (68, 19, 1, [(31, 4), (54, 2)]),
    (68, 27, 1, [(158, 2)]),
    (68, 32, 1, [(158, 2), (160, 2)]),
    (68, 33, 1, [(29, 2), (31, 4), (52, 4)]),
    (68, 39, 1, [(45, 2), (52, 2)]),
    (68, 44, 1, [(45, 2), (53, 2)]),
    (68, 45, 1, [(45, 4), (54, 2)]),
    (68, 47, 1, [(45, 4), (55, 2)]),
    (68, 48, 1, [(46, 1), (54, 1)]),
    (68, 50, 1, [(50, 2), (52, 4)]),
    (68, 55, 1, [(50, 2), (53, 4)]),
    (68, 56, 1, [(50, 1), (54, 1)]),
    (68, 58, 1, [(50, 1), (55, 1)]),
    (68, 59, 1, [(51, 4), (54, 2)]),
    (68, 72, 1, [(31, 2), (35, 2), (52, 2)]),
    (68, 74, 1, [(31, 2), (52, 2), (158, 2)]),
    (68, 75, 1, [(31, 2), (151, 2), (158, 2)]),
    (68, 78, 1, [(52, 4), (129, 2)]),
    (68, 82, 1, [(52, 1), (139, 1), (158, 1)]),
    (71, 7, 1, [(31, 4), (69, 2)]),
    (71, 16, 1, [(159, 8)]),
    (71, 18, 1, [(31, 4), (55, 2)]),
    (71, 19, 1, [(31, 8), (56, 8)]),
    (71, 27, 1, [(158, 2), (160, 2)]),
    (71, 32, 1, [(160, 8)]),
    (71, 33, 1, [(30, 8), (31, 8), (52, 8)]),
    (71, 39, 1, [(46, 2), (52, 4)]),
    (71, 44, 1, [(45, 4), (55, 2)]),
    (71, 45, 1, [(46, 4), (54, 4)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_9 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (71, 47, 1, [(46, 4), (55, 4)]),
    (71, 48, 1, [(46, 2), (56, 4)]),
    (71, 50, 1, [(51, 8), (52, 8)]),
    (71, 55, 1, [(50, 4), (55, 4)]),
    (71, 56, 1, [(51, 4), (54, 2)]),
    (71, 58, 1, [(51, 4), (55, 2)]),
    (71, 59, 1, [(51, 8), (56, 8)]),
    (71, 72, 1, [(31, 4), (38, 2), (52, 4)]),
    (71, 74, 1, [(31, 4), (52, 4), (160, 4)]),
    (71, 75, 1, [(31, 4), (151, 4), (160, 4)]),
    (71, 78, 1, [(52, 4), (133, 4), (160, 4)]),
    (71, 82, 1, [(52, 4), (136, 2)]),
    (77, 7, 1, [(27, 1), (57, 1)]),
    (77, 16, 1, [(161, 2)]),
    (77, 18, 1, [(33, 1), (57, 1)]),
    (77, 19, 1, [(34, 4), (57, 2)]),
    (77, 27, 1, [(35, 2), (59, 2)]),
    (77, 32, 1, [(38, 2), (59, 4)]),
    (77, 33, 1, [(40, 4), (57, 2)]),
    (77, 39, 1, [(42, 1), (58, 1)]),
    (77, 44, 1, [(33, 1), (35, 2), (42, 1)]),
    (77, 45, 1, [(34, 4), (35, 4), (42, 2)]),
    (77, 47, 1, [(33, 2), (38, 2), (42, 2)]),
    (77, 48, 1, [(34, 2), (38, 1), (42, 1)]),
    (77, 50, 1, [(47, 4), (58, 2)]),
    (77, 55, 1, [(33, 2), (35, 4), (47, 4)]),
    (77, 56, 1, [(34, 2), (35, 2), (47, 2)]),
    (77, 58, 1, [(33, 1), (38, 1), (47, 2)]),
    (77, 59, 1, [(34, 4), (38, 2), (47, 4)]),
    (77, 72, 1, [(57, 1), (58, 1)]),
    (77, 74, 1, [(57, 1), (58, 1), (59, 2)]),
    (77, 75, 1, [(57, 2), (59, 4)]),
    (77, 78, 1, [(58, 2), (59, 4)]),
    (77, 82, 1, [(58, 1), (61, 1)]),
    (81, 7, 1, [(26, 4), (61, 2)]),
    (81, 16, 1, [(162, 8)]),
    (81, 18, 1, [(36, 4), (57, 2)]),
    (81, 19, 1, [(37, 4), (57, 4)]),
    (81, 27, 1, [(35, 4), (61, 2)]),
    (81, 32, 1, [(38, 4), (61, 4)]),
    (81, 33, 1, [(41, 4), (57, 4)]),
    (81, 39, 1, [(42, 2), (60, 4)]),
    (81, 44, 1, [(35, 4), (36, 4), (42, 2)]),
    (81, 45, 1, [(35, 8), (37, 4), (42, 4)]),
    (81, 47, 1, [(36, 8), (38, 4), (42, 4)]),
    (81, 48, 1, [(37, 2), (38, 2), (42, 2)]),
    (81, 50, 1, [(47, 8), (60, 8)]),
    (81, 55, 1, [(35, 8), (36, 8), (47, 8)]),
    (81, 56, 1, [(35, 4), (37, 2), (47, 4)]),
    (81, 58, 1, [(36, 4), (38, 2), (47, 4)])
  ]
private def E6Star_orb2_sub4_cert_st2_pd_10 : List (Nat × Nat × Nat × List (Nat × Nat)) := [
    (81, 59, 1, [(37, 4), (38, 4), (47, 8)]),
    (81, 72, 1, [(57, 2), (60, 4)]),
    (81, 74, 1, [(57, 2), (60, 4), (61, 2)]),
    (81, 75, 1, [(57, 4), (61, 4)]),
    (81, 78, 1, [(58, 4), (61, 4)]),
    (81, 82, 1, [(60, 4), (61, 2)])
  ]
private def E6Star_orb2_sub4_cert_st2 : DDMStepData := {
  h_idx := 21,
  E_next := [E6Star_orb2_sub4_cert_st2_E_0, E6Star_orb2_sub4_cert_st2_E_1, E6Star_orb2_sub4_cert_st2_E_2, E6Star_orb2_sub4_cert_st2_E_3].flatten,
  keep_map := [(0, 23), (1, 0), (2, 1), (3, 24), (4, 25), (5, 2), (6, 26), (8, 3), (9, 27), (10, 4), (11, 28), (12, 5), (13, 29), (14, 30), (15, 6), (17, 7), (20, 31), (21, 8), (22, 32), (23, 33), (24, 34), (25, 9), (26, 35), (28, 36), (29, 37), (30, 10), (31, 38), (34, 39), (35, 40), (36, 11), (37, 41), (38, 12), (40, 42), (41, 43), (42, 44), (43, 13), (46, 45), (49, 46), (51, 47), (52, 48), (53, 49), (54, 14), (57, 50), (60, 51), (61, 52), (62, 15), (63, 16), (64, 17), (65, 18), (66, 53), (67, 54), (68, 19), (69, 55), (70, 56), (71, 20), (73, 57), (76, 58), (77, 21), (79, 59), (80, 60), (81, 22), (83, 61)],
  pair_decomps := [E6Star_orb2_sub4_cert_st2_pd_0, E6Star_orb2_sub4_cert_st2_pd_1, E6Star_orb2_sub4_cert_st2_pd_2, E6Star_orb2_sub4_cert_st2_pd_3, E6Star_orb2_sub4_cert_st2_pd_4, E6Star_orb2_sub4_cert_st2_pd_5, E6Star_orb2_sub4_cert_st2_pd_6, E6Star_orb2_sub4_cert_st2_pd_7, E6Star_orb2_sub4_cert_st2_pd_8, E6Star_orb2_sub4_cert_st2_pd_9, E6Star_orb2_sub4_cert_st2_pd_10].flatten
}
def E6Star_orb2_sub4_cert : DDMCertData := {
  chosen := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
  A0_inv_lcm := 12,
  A0_inv_Z := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [1, 0, 0, -6, 6, 0, 0, 0, -6, -6, 0, 0, 0, 0, -6, -6, 0, 6, 0, -6, -6],
    [-1, 0, 0, 6, -6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 6],
    [1, 0, 0, -6, 6, -6, 0, 0, -6, 0, 0, 0, 0, 0, -6, -6, 6, 0, 0, -6, -6],
    [-1, 0, 0, 6, -6, 6, 0, 0, 6, 6, 0, 0, 0, -6, 6, 6, -6, -6, 6, 6, 6],
    [1, -3, -6, 9, -9, 9, -3, 6, 9, 9, -3, 6, -3, -6, 12, 9, -9, -9, 6, 15, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -6, 0, 0, 0, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 6, 0, 6, -6, 0, -6, 0, -6, 0, -6, 0, 6, -6, 0, 0, 0, -6, -6, 0],
    [-1, 0, -6, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 6, 6, 0],
    [-1, 0, -6, 0, 0, 6, -6, 6, 0, 0, 0, 6, 6, -6, 6, 0, 0, 0, 6, 6, 0],
    [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -6, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, -6, 0, 0, 0, -6, -6, 0],
    [-1, 3, 6, -3, 3, -9, 3, -6, -3, -9, 3, -6, -3, 6, -12, -3, 3, 3, -6, -9, -6],
    [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, -6, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 6, 6, 0],
    [-1, 0, -6, 0, 0, 0, 0, 6, 0, 6, -6, 6, 6, -6, 6, 0, 0, 0, 6, 6, 0],
    [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 6, 0, 0, 0, 0, -6, 0, 0, 0, -6, -6, 0, 0, 0, 0, 0, -6, -6, 0],
    [4, -6, 0, 6, -6, 6, 6, 0, 6, 6, 6, 0, -6, 0, 12, 6, -6, -6, 0, 6, 12]
],
  E0 := [
    [0, 0, 0, 0, 0, -1, 0, 0, 1, -1, -1, 0, 0, 0, 1, 0, -1, -1, 2, 1, 0],
    [0, -2, 2, -2, 2, 3, 0, 0, 0, 0, 0, 0, -2, 0, -1, 4, 0, 0, 0, 0, 2],
    [0, 2, -2, 2, -2, -3, 0, -2, 2, 0, 0, 4, -2, 0, 1, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, -2, 2, 3, 0, 0, -2, 2, 2, 0, 2, -2, -3, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, -2, 2, -2, 2, 3, 4, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
    [0, -2, 0, 0, 2, 3, 0, 2, -2, 0, 0, 0, 0, -2, -3, 0, 2, 2, 0, 0, 2],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, 2],
    [0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 2, 0, -2, -2],
    [0, 0, 0, 0, -1, -1, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0],
    [0, -1, 1, -1, 1, 2, 0, 0, -1, 1, 1, 0, 0, -1, -2, 0, 1, 1, 0, 0, 2],
    [4, -2, 0, -2, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 2, -2, -3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2],
    [0, 2, 0, 0, -2, -3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 0, 1, 1, 0, 0, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0],
    [0, -2, 2, -2, 2, 5, 0, 0, -2, 2, 2, 0, 0, -2, -3, 0, 2, 2, 0, -2, 2],
    [0, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2]
],
  E0_mults := [6, 3, 3, 3, 3, 6, 3, 3, 3, 6, 3, 6, 6, 3, 3, 3, 6, 3, 6],
  steps := [E6Star_orb2_sub4_cert_st0, E6Star_orb2_sub4_cert_st1, E6Star_orb2_sub4_cert_st2]
}
def E6Star_orb2_sub4_wits : List DirWitnessData := [
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, 1], [0, -1, 0, 1, 1, 1], [1, -1, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, -1, 2, 1, 0], [1, 0, -1, 1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨1, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, -1, 1, 0, -1, -1], [0, -1, 0, 1, -1, -1], [0, -1, 0, 1, 0, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 0, -1, 1, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 2, -1, -2, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 1, -1, 1, 0, 0], [1, 1, -1, 0, 1, 0], [0, 2, -1, 0, 1, 0], [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, 0, 1, -1, -1, 1], [0, -1, 2, -1, -1, 1], [1, -1, 1, -1, 0, 1], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[0, 0, 0, 1, 0, -1], [1, 0, 0, 0, 1, -1], [1, -1, 1, 0, 1, -1], [1, -1, 1, 0, 0, -1], [1, -1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 2, -1, 0, -1, 0], [0, 2, 0, -1, -2, 0], [1, 1, 0, -1, -1, 0], [0, 1, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[1, 0, -1, 1, 0, 0], [2, 0, -1, 0, 1, 0], [3, -1, -1, 0, 1, 0], [2, 0, -1, 0, 0, 0], [1, 0, -1, 0, 1, 0], [1, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [1, 1, -1, 0, 1, 0], [0, 1, -1, 0, 1, 0], [0, 1, 0, 0, 0, -1]], [[0, 0, 0, 1, -1, 0], [0, 0, 1, 0, -1, 0], [0, -1, 2, 0, -2, 0], [1, -1, 1, 0, -1, 0], [0, -1, 1, 0, 0, 0], [0, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨0, [[0, -1, 1, -1, 0, 0], [0, -1, 0, 0, 0, 0], [0, -2, 1, 0, -1, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨1, [[1, 0, 0, 0, 0, 0], [1, 1, -1, 0, 1, 0], [1, 1, 0, -1, 1, 0], [1, 1, 0, -1, 0, 0], [1, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, -1]], [[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0], [1, -1, 2, -1, -1, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨0, [[0, 1, 0, 0, 0, -1], [0, 0, 1, 0, 0, -1], [1, 0, 1, -1, 1, -1], [1, 0, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [1, 0, 0, -1, 1, 1], [0, 1, 0, -1, 1, 1], [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, -1, 1, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, -1, -1], [0, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [1, -1, -1, 1, 1, -1], [0, -1, 0, 1, 0, -1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-2, 1, 0, 1, -1, -1], [-1, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 0, -1, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [0, 1, 0, -1, -1, -1], [0, 1, 0, -1, 0, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 0, 0], [0, -1, 0, 2, 0, 0], [1, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, 0, 1, 0, -1]], [[0, 1, -1, 1, 0, 0], [0, 2, -1, 0, 0, 0], [0, 2, -1, 0, 1, 0], [0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 1], [0, -1, 1, -1, 1, 1], [1, -1, 1, -2, 2, 1], [1, -1, 0, -1, 2, 1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [0, 0, 1, -1, 1, -1], [-1, 1, 1, -1, 1, -1], [-1, 1, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1], [1, -1, 1, -1, 2, -1], [0, -1, 1, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [-1, 1, 0, 0, 1, -1], [-2, 1, 0, 1, 1, -1], [-1, 0, 0, 1, 1, -1], [0, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 1, 0]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [1, 0, 1, -3, 1, 0], [0, 0, 1, -2, 1, 0], [0, 1, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 1, 0], [-2, -1, 0, 2, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [-1, 0, 0, 1, 0, -1]], 4, 1⟩,
  ⟨4, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [1, -3, 1, 0, 1, 0], [0, -2, 1, 0, 1, 0], [0, -1, 0, 1, 0, 0], [0, -1, 1, 0, 0, -1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 0, 0], [-2, -1, 0, 2, 0, 0], [-1, -1, 0, 1, 1, 0], [0, -1, 0, 1, 0, 0], [-1, 0, 0, 1, 0, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 1, -1, 0, -1], [0, -1, 2, -1, -1, -1], [0, -1, 3, -2, -1, -1], [0, -1, 2, -1, 0, -1], [1, -1, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, -1, 0, 0, 1, 1], [0, -2, 1, 0, 0, 1], [-1, -2, 1, 1, 0, 1], [-1, -1, 0, 1, 0, 1], [0, -1, 0, 1, 0, 0], [-1, -1, 1, 0, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [1, -1, 1, -1, -1, -1], [0, -1, 1, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [1, -1, 1, -1, 0, -1], [2, -1, 0, -1, 1, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, -1]], [[-1, 0, 0, 0, 0, 1], [-1, 0, -1, 1, 0, 1], [-2, 1, -1, 1, -1, 1], [-1, 0, 0, 0, -1, 1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 1], [0, -1, 1, -1, 1, 1], [1, -1, 1, -2, 2, 1], [1, -1, 1, -2, 1, 1], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [0, 0, 1, -1, 1, -1], [-1, 1, 1, -1, 1, -1], [-1, 1, 1, -1, 0, -1], [0, 0, 1, -1, 0, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 1], [0, -1, 1, -1, 1, 1], [1, -1, 1, -2, 2, 1], [1, -1, 0, -1, 2, 1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [0, 0, 1, -1, 1, -1], [-1, 1, 1, -1, 1, -1], [-1, 1, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 2, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 1, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 0, 0], [0, 1, 0, -2, 0, 0], [-1, 1, 0, -1, 0, 0], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, 0, 1, -1], [0, -1, 0, 1, 1, -1], [0, -1, 0, 1, 2, -1], [0, -1, 1, 0, 1, -1], [1, -1, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, -1, 0, 0, 1, 1], [0, -2, 1, 0, 0, 1], [-1, -2, 1, 1, 0, 1], [-1, -1, 1, 0, 0, 1], [0, -1, 1, 0, 0, 0], [-1, -1, 1, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, -1, 0], [0, 2, -1, 0, -1, 0], [0, 2, -1, 0, -2, 0], [1, 1, -1, 0, -1, 0], [0, 1, -1, 0, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 1, -1, 1, -1, 0], [0, 2, -1, 0, -1, 0], [0, 2, -1, 0, -2, 0], [1, 1, -1, 0, -1, 0], [0, 1, -1, 0, 0, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 1, 0], [0, -2, 0, 1, 2, 0], [0, -1, 0, 0, 2, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[1, 0, 0, 0, -1, 0], [1, 1, -1, 0, -1, 0], [1, 1, 0, -1, -2, 0], [1, 1, 0, -1, -1, 0], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[1, 0, -1, 1, 0, 0], [0, 0, -1, 2, -1, 0], [1, -1, -1, 2, -1, 0], [1, 0, -1, 1, -1, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, 1, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 1, -1], [0, -1, 1, 0, 1, -1], [0, -1, 0, 1, 2, -1], [0, -1, 0, 1, 1, -1], [1, -1, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [-1, 1, 1, -2, 0, 1], [-1, 0, 1, -1, 0, 1], [0, 0, 1, -1, 0, 0], [-1, 0, 1, -1, 0, 0]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [1, -1, -1, 1, 1, -1], [0, -1, 0, 1, 0, -1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 0, 0, -1, -1], [-2, 1, 0, 1, -2, -1], [-2, 1, 0, 1, -1, -1], [-1, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨3, [[0, -1, 1, -1, 0, 0], [0, -2, 2, -1, 0, 0], [0, -2, 3, -2, -1, 0], [0, -1, 2, -2, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -2, -1, 1, 1, 1], [1, -2, 0, 0, 1, 1], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 0, 0, 1, -1, -1], [-1, -1, 0, 2, -1, -1], [-1, -1, 1, 1, -1, -1], [-1, 0, 0, 1, -1, 0], [0, 0, 0, 1, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, -1, 0, 1, 1], [0, -1, -1, 1, 1, 1], [1, -1, -2, 1, 2, 1], [1, -1, -1, 0, 2, 1], [0, 0, -1, 1, 1, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 0, 1, 0, -1], [0, 0, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 1, -1], [0, 0, -1, 1, 1, 0], [0, 1, -1, 1, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 0, -1, 0, 1, 1], [0, -1, -1, 1, 1, 1], [1, -1, -2, 1, 2, 1], [1, -1, -1, 0, 1, 1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 1, -1, -1, -1], [0, 0, 1, -1, -1, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨4, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [1, 0, -1, -1, 3, 0], [0, 0, -1, 0, 2, 0], [0, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, -1]], [[-1, 0, 1, -1, 0, 0], [-1, 1, 0, -1, 1, 0], [-2, 2, 0, -1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨1, [[1, 0, -1, 1, 0, 0], [1, 1, -2, 1, 1, 0], [1, 1, -3, 2, 1, 0], [1, 1, -2, 1, 0, 0], [1, 0, -1, 0, 1, 0], [0, 1, -1, 1, 0, -1]], [[1, 1, -1, 0, 0, 0], [0, 2, -1, 0, -1, 0], [1, 2, -1, -1, -1, 0], [1, 1, 0, -1, -1, 0], [0, 1, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 2, 1⟩,
  ⟨3, [[0, 0, 1, -1, 0, -1], [0, -1, 2, -1, 0, -1], [0, -1, 3, -2, -1, -1], [0, -1, 2, -1, -1, -1], [1, -1, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [-1, 1, 1, -2, 0, 1], [-1, 1, 0, -1, 0, 1], [0, 1, 0, -1, 0, 0], [-1, 0, 1, -1, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 1], [0, 0, 1, -2, 0, 1], [1, 0, 1, -3, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [1, 0, 0, -1, 0, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 2, -3, 0, 1], [1, -1, 1, -2, 0, 1], [1, -1, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 1], [0, 0, -1, 0, 2, 1], [1, 0, -1, -1, 3, 1], [1, 0, -1, -1, 2, 1], [0, 1, -1, 0, 1, 0], [1, 0, -1, 0, 1, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 2, -3, 0, 1], [0, 0, 1, -2, 0, 1], [0, 0, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, -1], [1, -1, 0, 1, 0, -1], [1, -2, 1, 1, -1, -1], [1, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [0, -1, 1, 0, 0, -1]], [[-1, 1, 0, 1, -1, -1], [-1, 1, 0, 1, -2, -1], [-2, 1, 1, 1, -3, -1], [-1, 1, 1, 0, -2, -1], [-1, 1, 0, 0, -1, 0], [-1, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [0, 1, -2, 1, 1, -1], [0, 1, -1, 0, 1, -1], [1, 0, -1, 0, 1, 0], [0, 1, -1, 1, 0, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [0, 1, 0, -1, -1, -1], [0, 1, 0, -1, 0, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, 1], [0, -1, 0, 1, 0, 1], [0, -1, 0, 1, 1, 1], [1, -1, 0, 0, 1, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 0, 1, 1]], [[0, 0, 0, 1, 0, -1], [1, -1, 1, 0, 0, -1], [1, -1, 1, 0, 1, -1], [0, 0, 1, 0, 0, -1], [0, -1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 1, 0, -1, 0, -1], [0, 1, 0, -1, -1, -1], [0, 0, 1, -1, -1, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, 0], [0, 0, -1, 2, 0, 0], [0, 0, -1, 2, 1, 0], [1, 0, -1, 1, 1, 0], [0, 0, -1, 1, 1, 0], [0, 0, 0, 1, 0, -1]], [[0, 0, 0, 1, -1, 0], [1, -1, 1, 0, -1, 0], [0, -1, 2, 0, -2, 0], [0, 0, 1, 0, -1, 0], [0, -1, 1, 0, 0, 0], [0, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨0, [[0, -1, 1, -1, 0, 0], [0, 0, 0, -1, 0, 0], [0, 0, 1, -2, -1, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [-1, -1, 0, 1, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[1, 0, 0, 0, 0, 0], [1, 0, -1, 1, 1, 0], [1, -1, 0, 1, 1, 0], [1, -1, 0, 1, 0, 0], [1, -1, 0, 0, 1, 0], [0, 0, 0, 1, 0, -1]], [[1, 0, 0, 0, 0, 0], [1, 0, 1, -1, -1, 0], [1, -1, 2, -1, -1, 0], [0, 0, 1, 0, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 1, 0, -1], [0, 0, 1, 0, 0, -1], [1, -1, 1, 0, 1, -1], [1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [0, 1, 0, -1, 0, 1], [0, 1, 0, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 1, -1, 0, 0], [0, 0, 0, -1, 1, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, -1], [0, 1, 0, -1, -1, -1], [0, 1, 0, -1, 0, -1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [1, 0, -1, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, -1], [0, 1, -1, 1, -1, -1], [1, 1, -1, 0, -1, -1], [1, 1, -1, 0, 0, -1], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]], [[0, 0, 0, 1, -1, -1], [1, 0, -1, 1, 0, -1], [1, 0, -1, 1, -1, -1], [0, 1, -1, 1, -1, -1], [0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, -1, 1, -1, 1, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, 0, 0], [0, -2, 2, -1, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[0, -1, 1, -1, 1, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, 0, 0], [0, -2, 2, -1, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 1, 1], [1, -2, 2, -2, 1, 1], [1, -2, 1, -1, 1, 1], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [-1, 0, 2, -1, -1, -1], [-1, -1, 3, -1, -1, -1], [-1, -1, 2, 0, -1, -1], [-1, 0, 1, 0, -1, 0], [0, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 1], [0, -1, 1, -1, 1, 1], [1, -1, 1, -2, 2, 1], [1, -1, 0, -1, 2, 1], [0, 0, 0, 0, 1, 0], [0, -1, 1, -1, 1, 0]], [[-1, 0, 1, 0, 0, -1], [0, 0, 1, -1, 1, -1], [-1, 1, 1, -1, 1, -1], [-1, 1, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, -1, 1, -1, 1, 0], [0, -1, 0, 0, 2, 0], [0, -2, 1, 0, 2, 0], [0, -2, 1, 0, 1, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[0, -1, 1, -1, 1, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, 0, 0], [-1, -1, 2, -1, 0, 0], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, -1, 0, 0, 1, 1], [1, -1, -1, 0, 2, 1], [1, -2, -1, 1, 2, 1], [1, -2, 0, 0, 1, 1], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 0]], [[0, 0, 0, 0, 1, -1], [1, 0, 0, -1, 1, -1], [2, -1, 0, -1, 2, -1], [1, -1, 1, -1, 1, -1], [1, 0, 0, -1, 1, 0], [1, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 0], [0, 1, 0, -2, 0, 0], [0, 0, 1, -2, 0, 0], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨4, [[0, 0, 0, 0, 0, -1], [0, 1, 0, -1, 0, -1], [1, 1, -1, -1, 1, -1], [0, 1, -1, 0, 1, -1], [0, 1, -1, 0, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-2, 1, 0, 1, -1, -1], [-2, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, -1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩,
  ⟨3, [[0, -1, 1, -1, 0, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, -1, 0], [0, -2, 2, -1, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 0, 1, 0, 0], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [1, 0, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, -1, 1, 1, -1, -1], [-1, -1, 0, 2, -1, -1], [-1, 0, 0, 1, -1, -1], [-1, 0, 0, 1, -1, 0], [0, 0, 0, 1, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 1, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 1, 0, -1, -1], [-1, 1, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [-1, 1, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 1], [1, 0, -1, -1, 2, 1], [1, 1, -1, -2, 2, 1], [1, 0, 0, -2, 1, 1], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, 0, 0, 0, 1, -1], [1, -1, 1, -1, 1, -1], [2, -1, 0, -1, 2, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [1, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 2, 0], [0, -2, 0, 1, 2, 0], [0, -2, 1, 0, 1, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[1, 0, -1, 0, 0, 1], [1, 1, -1, -1, 0, 1], [2, 1, -2, -1, 1, 1], [1, 1, -2, 0, 1, 1], [0, 1, -1, 0, 0, 0], [1, 1, -1, 0, 0, 0]], [[0, 0, 0, 0, -1, 1], [-1, 1, -1, 1, -1, 1], [-1, 1, -1, 1, -2, 1], [0, 0, -1, 1, -1, 1], [-1, 0, 0, 1, -1, 0], [0, 1, -1, 1, -1, 0]], 2, 1⟩,
  ⟨1, [[1, 0, -1, 0, 0, 1], [1, 0, 0, -1, -1, 1], [1, 1, -1, -1, -1, 1], [1, 1, -1, -1, 0, 1], [1, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 1, -1, 1, 0, -1], [-1, 1, -1, 2, -1, -1], [-1, 2, -2, 2, -1, -1], [0, 1, -1, 1, -1, -1], [0, 0, -1, 1, 0, 0], [0, 1, -1, 1, -1, 0]], 4, 1⟩,
  ⟨1, [[0, 1, -1, 0, 0, 1], [0, 1, -1, 0, -1, 1], [0, 2, -1, -1, -1, 1], [1, 1, -1, -1, 0, 1], [0, 1, -1, 0, 0, 0], [0, 0, 0, -1, 0, 1]], [[0, 0, 0, 1, -1, -1], [1, -1, 1, 0, -1, -1], [1, -1, 1, 0, -2, -1], [1, 0, 0, 0, -1, -1], [1, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0]], 4, 1⟩,
  ⟨0, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, -1, 0, 1, 1], [1, 0, -1, -1, 1, 1], [1, 1, -2, -1, 2, 1], [1, 0, -1, -1, 2, 1], [1, 0, -1, 0, 1, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, -1, 1, 1, -1, -1], [-1, -1, 0, 2, -1, -1], [0, -1, 0, 1, 0, -1], [0, -1, 0, 1, 0, 0], [0, 0, 0, 1, -1, -1]], 4, 1⟩,
  ⟨1, [[1, 0, -1, 0, 0, 1], [1, 0, -2, 1, 1, 1], [1, 1, -3, 1, 1, 1], [1, 1, -2, 0, 1, 1], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, 1, -1, 1, 0, -1], [-1, 1, -1, 2, -1, -1], [-1, 2, -2, 2, -1, -1], [-1, 2, -1, 1, -1, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, -1, 0]], 4, 1⟩,
  ⟨0, [[1, -1, 0, -1, 1, 1], [1, 0, -1, -1, 1, 1], [2, -1, -1, -1, 1, 1], [1, -1, 0, -1, 0, 1], [1, 0, 0, -1, 0, 0], [1, 0, -1, 0, 0, 1]], [[1, -1, 0, -1, 1, 1], [1, 0, -1, -1, 1, 1], [2, -1, -1, -1, 1, 1], [1, -1, 0, -1, 0, 1], [1, 0, 0, -1, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 0, 1], [1, 0, -2, 0, 1, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [1, -1, 0, -1, 0, 1], [1, -1, 0, 0, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1], [1, 0, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1], [0, 1, -1, 0, 0, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [1, -1, -1, 0, 1, 1], [1, -1, -1, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [1, -1, 0, -1, 2, 0], [2, -1, 0, -2, 2, 0], [1, -1, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [1, -1, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [0, 0, -1, 0, 2, 0], [-1, 1, -2, 1, 2, 0], [-1, 1, -1, 0, 1, 0], [0, 1, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 1, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 1, 1], [1, 0, 0, -2, 1, 1], [0, 1, 0, -1, 0, 0], [0, 0, 0, -1, 1, 0]], [[-1, 0, 0, 1, 0, -1], [-1, 1, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 1], [0, 1, -1, -1, 1, 1], [1, 1, -1, -2, 2, 1], [1, 0, -1, -1, 2, 1], [0, 1, -1, 0, 1, 0], [0, 0, 0, -1, 1, 0]], [[0, -1, 1, 0, 0, -1], [1, -1, 1, -1, 1, -1], [2, -2, 1, -1, 1, -1], [1, -1, 0, 0, 1, -1], [1, -1, 0, 0, 1, 0], [1, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, -1, 2, -1, 0], [0, -1, 0, 2, -2, 0], [1, -1, 0, 1, -1, 0], [0, -1, 0, 1, 0, 0], [0, 0, 0, 1, -1, -1]], [[1, 0, -1, 1, 0, 0], [2, 0, -1, 0, 0, 0], [3, -1, -1, 0, 1, 0], [2, 0, -1, 0, 1, 0], [1, 0, -1, 0, 1, 0], [1, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 1, -1], [0, 1, 0, -1, 1, -1], [0, 1, 0, -1, 2, -1], [0, 0, 1, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, -1]], [[0, -1, 0, 0, 1, 1], [-1, -1, 1, 0, 0, 1], [-1, -2, 1, 1, 0, 1], [0, -2, 1, 0, 0, 1], [0, -1, 1, 0, 0, 0], [-1, -1, 1, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, -1, 0], [0, 0, -1, 2, -1, 0], [0, 0, -1, 2, -2, 0], [1, 0, -1, 1, -1, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, 1, -1, -1]], [[0, 1, -1, 1, -1, 0], [1, 1, -1, 0, -1, 0], [0, 2, -1, 0, -2, 0], [0, 2, -1, 0, -1, 0], [0, 1, -1, 0, 0, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 1, -2, 1, 0], [0, 1, 0, -2, 2, 0], [0, 0, 0, -1, 2, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 0, 1, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[1, 0, 0, 0, -1, 0], [1, 0, -1, 1, -1, 0], [1, -1, 0, 1, -2, 0], [1, -1, 0, 1, -1, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1]], [[1, 0, -1, 1, 0, 0], [1, 0, -1, 1, -1, 0], [1, -1, -1, 2, -1, 0], [0, 0, -1, 2, -1, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, 1, -1, -1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1], [0, 1, 0, -1, 2, -1], [0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, -1]], [[0, 0, 0, -1, 1, 1], [-1, 0, 1, -1, 0, 1], [-1, 1, 1, -2, 0, 1], [0, 0, 1, -2, 0, 1], [0, 0, 1, -1, 0, 0], [-1, 0, 1, -1, 0, 0]], 2, 1⟩,
  ⟨0, [[0, -1, 1, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 0, 1, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[0, -1, 1, -1, 1, 0], [-1, -1, 2, -1, 0, 0], [0, -2, 3, -2, 0, 0], [0, -1, 2, -2, 0, 0], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 1, -1, 1, -1, 0], [0, 0, 0, 1, -2, 0], [0, 0, -1, 2, -2, 0], [1, 0, -1, 1, -1, 0], [0, 0, 0, 0, -1, 0], [0, 0, 0, 1, -1, -1]], [[0, 1, -1, 1, -1, 0], [1, 1, -1, 0, -1, 0], [0, 2, -1, 0, -2, 0], [0, 1, 0, 0, -2, 0], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨2, [[0, 1, -1, 1, -1, 0], [1, 0, -1, 1, -1, 0], [1, 1, -2, 1, -1, 0], [1, 1, -1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], [[0, 1, -1, 1, -1, 0], [1, 0, -1, 1, -1, 0], [1, 1, -2, 1, -1, 0], [1, 1, -1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], 4, 1⟩,
  ⟨0, [[1, 0, 0, 0, -1, 0], [1, 0, -1, 1, -1, 0], [2, 0, -1, 0, -1, 0], [1, 1, -1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], [[1, 0, 0, 0, -1, 0], [1, 0, -1, 1, -1, 0], [2, 0, -1, 0, -1, 0], [1, 1, -1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[0, 1, -1, 1, -1, 0], [1, 0, -1, 1, -1, 0], [1, 1, -2, 1, -1, 0], [1, 1, -1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], [[0, 1, -1, 1, -1, 0], [1, 0, -1, 1, -1, 0], [1, 1, -2, 1, -1, 0], [1, 1, -1, 0, -1, 0], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, -1, 1], [0, 0, -1, 1, -1, 1], [0, -1, 0, 1, -2, 1], [1, -1, 0, 0, -1, 1], [0, 0, 0, 0, -1, 0], [0, -1, 0, 0, 0, 1]], [[0, 0, 0, 1, -1, -1], [1, 0, 0, 0, -1, -1], [1, -1, 1, 0, -2, -1], [0, 0, 1, 0, -2, -1], [0, 0, 0, 0, -1, 0], [1, 0, 0, 0, -1, 0]], 4, 1⟩,
  ⟨3, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 2, 1⟩,
  ⟨0, [[1, 0, -1, 1, 0, 0], [1, 0, -1, 1, -1, 0], [2, 0, -2, 1, 0, 0], [1, 1, -2, 1, 0, 0], [0, 0, -1, 1, 0, 0], [1, 0, -1, 0, 0, 1]], [[1, 0, 0, 0, -1, 0], [1, 0, -1, 1, -1, 0], [2, 0, -1, 0, -1, 0], [2, 0, -1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[1, 0, -1, 0, 0, 1], [1, -1, 0, 0, -1, 1], [1, -1, -1, 1, -1, 1], [1, -1, -1, 1, 0, 1], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, 1, -1, 1, 0, -1], [0, 1, -1, 1, -1, -1], [-1, 2, -2, 2, -1, -1], [-1, 1, -1, 2, -1, -1], [0, 0, -1, 1, 0, 0], [0, 1, -1, 1, -1, 0]], 4, 1⟩,
  ⟨1, [[0, 0, -1, 1, 0, 1], [0, 0, -1, 1, -1, 1], [0, -1, -1, 2, -1, 1], [1, -1, -1, 1, 0, 1], [0, 0, -1, 1, 0, 0], [0, -1, 0, 0, 0, 1]], [[0, 0, 0, 1, -1, -1], [1, 0, 0, 0, -1, -1], [1, -1, 1, 0, -2, -1], [1, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0]], 4, 1⟩,
  ⟨0, [[0, -1, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1], [1, -1, -1, 0, 0, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], [[0, -1, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1], [1, -1, -1, 0, 0, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0], [0, 1, 0, -2, 2, 0], [0, 0, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 0, 1, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 1, -1, -1], [0, 0, -1, 2, 0, -1], [1, -1, -1, 2, 0, -1], [1, -1, 0, 1, 0, -1], [0, -1, 0, 1, 0, 0], [1, 0, -1, 1, 0, 0]], [[0, 0, -1, 1, 0, 1], [0, 1, -2, 1, 0, 1], [0, 1, -3, 2, 1, 1], [0, 1, -2, 1, 1, 1], [-1, 1, -1, 1, 0, 0], [0, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨0, [[0, 0, 0, 1, -1, -1], [0, 0, 1, 0, -2, -1], [1, -1, 1, 0, -2, -1], [1, -1, 1, 0, -1, -1], [0, -1, 1, 0, -1, 0], [1, 0, 0, 0, -1, 0]], [[0, 0, -1, 1, 0, 1], [0, 1, -2, 1, 0, 1], [0, 1, -3, 2, 1, 1], [1, 0, -2, 1, 1, 1], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, -1, 0], [0, 0, 0, 1, -2, 0], [0, -1, 0, 2, -2, 0], [1, -1, 0, 1, -1, 0], [0, -1, 1, 0, -1, 0], [0, 0, 0, 1, -1, -1]], [[1, 0, -1, 1, 0, 0], [2, 0, -1, 0, 0, 0], [3, -1, -1, 0, 1, 0], [2, -1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨3, [[0, -1, 0, 0, 1, 1], [0, -2, 1, 0, 0, 1], [1, -3, 1, 0, 1, 1], [1, -2, 0, 0, 1, 1], [0, -1, 0, 1, 0, 0], [1, -1, 0, 0, 0, 1]], [[0, -1, 1, -1, 0, 1], [1, -1, 1, -2, 0, 1], [1, -1, 2, -3, 0, 1], [1, -1, 1, -2, 1, 1], [1, -1, 1, -1, 0, 0], [1, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, -1, 1, -1, 0, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, -1, 0], [0, -2, 2, -1, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 0, 1, 0, 0], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨0, [[0, -1, 1, -1, 0, 0], [1, -1, 0, -1, 1, 0], [2, -2, 1, -2, 1, 0], [1, -1, 1, -2, 1, 0], [1, 0, 0, -1, 0, 0], [1, -1, 0, -1, 1, 1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 0, 0], [-1, -2, 1, 1, -1, 0], [-1, -1, 1, 0, -1, 0], [-1, 0, 0, 1, -1, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 2, 0], [0, -2, 0, 1, 2, 0], [0, -2, 1, 0, 1, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨0, [[0, -1, 0, 0, 1, 0], [1, -1, 0, -1, 1, 0], [2, -2, 0, -1, 2, 0], [1, -1, 0, -1, 2, 0], [1, 0, -1, 0, 1, 0], [1, -1, 0, -1, 1, 1]], [[-1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 0, 0], [-1, -2, 1, 1, -1, 0], [0, -2, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [1, -1, 0, -1, 2, 0], [2, -1, 0, -2, 2, 0], [1, -1, 1, -2, 1, 0], [1, 0, 0, -1, 1, 0], [1, -1, 0, -1, 1, 1]], [[-1, 0, 0, 0, 1, 0], [0, 0, -1, 0, 2, 0], [-1, 1, -2, 1, 2, 0], [-1, 1, -1, 0, 1, 0], [0, 1, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], 4, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, -1], [1, 0, 1, -1, -1, -1], [1, 1, 1, -2, -1, -1], [1, 1, 0, -1, 0, -1], [1, 0, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1]], [[-1, 1, 0, 1, -1, -1], [-1, 0, 1, 1, -2, -1], [-2, 1, 1, 1, -3, -1], [-1, 1, 0, 1, -2, -1], [-1, 0, 0, 1, -1, 0], [-1, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨0, [[1, 0, 0, 0, 0, -1], [1, 0, 0, 0, -1, -1], [2, -1, 1, -1, -1, -1], [1, -1, 1, 0, -1, -1], [1, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0]], [[1, -1, 0, 0, 0, 1], [1, -1, 0, 0, -1, 1], [1, -2, 0, 1, -1, 1], [1, -1, -1, 1, 0, 1], [1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 1, 0, -1, -1], [1, -1, 1, 0, 0, -1], [1, -2, 2, 0, -1, -1], [1, -1, 1, 0, -1, -1], [1, -1, 1, -1, 0, 0], [0, -1, 1, 0, 0, -1]], [[0, 1, 0, 0, 0, -1], [1, 1, 0, -1, 0, -1], [1, 1, 1, -2, 0, -1], [0, 1, 1, -1, -1, -1], [0, 1, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 1, 0, 0, -1, -1], [0, 0, 1, 0, -2, -1], [1, 0, 1, -1, -2, -1], [1, 0, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [1, 0, 0, 0, -1, 0]], [[0, 0, 0, 0, -1, 1], [1, 0, 0, -1, -1, 1], [0, 1, 0, -1, -2, 1], [0, 1, -1, 0, -1, 1], [0, 0, 0, 0, -1, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, -1, 0, 1, 1], [0, -1, -1, 1, 1, 1], [1, -1, -2, 1, 2, 1], [1, -1, -1, 0, 2, 1], [0, 0, -1, 1, 1, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 0, 1, 0, -1], [0, 0, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 1, -1], [0, 0, -1, 1, 1, 0], [0, 1, -1, 1, 0, -1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, 1, -1, -1], [0, 0, 1, 0, -2, -1], [1, -1, 1, 0, -2, -1], [1, -1, 1, 0, -1, -1], [0, -1, 1, 0, -1, 0], [1, 0, 0, 0, -1, 0]], [[0, 0, -1, 1, 0, 1], [0, 1, -2, 1, 0, 1], [0, 1, -3, 2, 1, 1], [1, 0, -2, 1, 1, 1], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 1]], 4, 1⟩,
  ⟨3, [[0, 0, 0, 0, 0, -1], [0, 1, -1, 0, 1, -1], [0, 1, -2, 1, 1, -1], [0, 0, -1, 1, 1, -1], [1, 0, -1, 0, 1, 0], [0, 1, -1, 1, 0, -1]], [[0, 0, -1, 0, 1, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[1, 0, 0, 0, -1, 0], [1, 0, 1, -1, -1, 0], [1, -1, 2, -1, -2, 0], [1, -1, 1, 0, -1, 0], [1, -1, 1, -1, 0, 0], [0, 0, 1, 0, -1, -1]], [[0, 1, -1, 1, 0, 0], [-1, 2, -1, 1, -1, 0], [-2, 2, -1, 2, -1, 0], [-1, 1, -1, 2, -1, 0], [-1, 1, -1, 1, 0, 0], [-1, 1, 0, 1, -1, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 1, 0, -1, -1], [0, 0, 1, 0, 0, -1], [1, -1, 2, -1, 0, -1], [1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [0, 1, 0, -1, 0, 1], [0, 1, 0, -1, 1, 1], [0, 1, -1, 0, 1, 1], [-1, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 1]], 2, 1⟩,
  ⟨1, [[0, 1, 0, 0, -1, 0], [0, 0, 1, 0, -2, 0], [0, 0, 2, -1, -2, 0], [1, 0, 1, -1, -1, 0], [0, 0, 1, -1, -1, 0], [0, 0, 1, 0, -1, -1]], [[0, 0, 0, 1, -1, 0], [1, -1, 1, 0, -1, 0], [0, -1, 2, 0, -2, 0], [0, 0, 1, 0, -2, 0], [0, -1, 1, 0, -1, 0], [0, 0, 1, 0, -1, -1]], 4, 1⟩,
  ⟨0, [[0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0], [0, 0, -2, 1, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [-1, -1, 0, 1, 0, 0], [0, -2, 0, 1, 0, 0], [0, -2, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 2, 1⟩,
  ⟨2, [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 1, -2, 0, 2, 0], [0, 0, -1, 0, 2, 0], [1, 0, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], [[0, -1, 0, 0, 1, 0], [0, -2, 1, 0, 0, 0], [0, -2, 0, 1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, 1, -1, -1], [0, 1, -1, 1, -1, -1], [1, 0, -1, 1, -1, -1], [1, 0, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1]], [[0, 0, 0, 1, -1, -1], [0, 1, -1, 1, -1, -1], [1, 0, -1, 1, -1, -1], [1, 0, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [0, 1, -2, 1, 1, -1], [0, 1, -1, 0, 1, -1], [1, 0, -1, 0, 1, 0], [0, 1, -1, 1, 0, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨0, [[0, 1, 0, 0, -1, -1], [0, 2, -1, 0, 0, -1], [1, 2, -1, -1, 0, -1], [1, 1, 0, -1, 0, -1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], [[0, 0, -1, 1, 0, 1], [0, 1, -2, 1, 1, 1], [0, 1, -3, 2, 1, 1], [0, 1, -2, 1, 0, 1], [-1, 1, -1, 1, 0, 0], [0, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨2, [[0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 2, 0], [0, -2, 0, 1, 2, 0], [0, -2, 1, 0, 1, 0], [1, -1, 0, 0, 1, 0], [0, -1, 0, 0, 1, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨1, [[0, 1, 0, 0, 0, -1], [0, 1, 1, -1, -1, -1], [1, 1, 1, -2, 0, -1], [1, 1, 0, -1, 0, -1], [0, 1, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1]], [[0, 0, 1, 0, -1, -1], [1, 0, 1, -1, 0, -1], [1, 0, 2, -2, -1, -1], [1, 0, 1, -1, -1, -1], [1, -1, 1, -1, 0, 0], [0, 0, 1, -1, 0, -1]], 4, 1⟩,
  ⟨2, [[0, 0, -1, 0, 1, 1], [0, -1, -1, 1, 1, 1], [1, -1, -2, 1, 2, 1], [1, -1, -1, 0, 2, 1], [0, 0, -1, 1, 1, 0], [0, -1, 0, 0, 1, 0]], [[-1, 0, 0, 1, 0, -1], [0, 0, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 1, -1], [0, 0, -1, 1, 1, 0], [0, 1, -1, 1, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 1, -1, 1, 0, -1], [1, 0, -1, 1, 0, -1], [1, 1, -2, 1, 0, -1], [1, 1, -1, 0, 0, -1], [1, 0, -1, 0, 1, 0], [0, 0, 0, 0, 0, -1]], [[0, 1, -1, 1, 0, -1], [1, 0, -1, 1, 0, -1], [1, 1, -2, 1, 0, -1], [1, 1, -1, 0, 0, -1], [1, 0, -1, 0, 1, 0], [0, 0, 0, 0, 0, -1]], 4, 1⟩,
  ⟨0, [[0, 1, -1, 1, 0, -1], [0, 0, -1, 2, 0, -1], [1, 0, -2, 2, 1, -1], [1, 0, -1, 1, 0, -1], [0, 0, -1, 1, 0, 0], [1, 0, -1, 1, 0, 0]], [[0, 0, 0, 0, -1, 1], [1, 0, 0, -1, -1, 1], [0, 1, 0, -1, -2, 1], [0, 1, 0, -1, -1, 1], [0, 0, 1, -1, -1, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 1, -2, 0, 1], [0, 0, 1, -1, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 0, 1, 0, -1], [0, 0, -1, 1, 1, -1], [-1, 1, -2, 2, 1, -1], [-1, 1, -1, 1, 0, -1], [0, 0, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 4, 1⟩,
  ⟨0, [[1, 0, 0, 0, 0, -1], [1, 0, -1, 1, 1, -1], [2, -1, -1, 1, 1, -1], [1, -1, 0, 1, 0, -1], [1, -1, 0, 0, 1, 0], [1, 0, -1, 1, 0, 0]], [[1, 0, -1, 0, 1, 1], [1, 1, -2, 0, 1, 1], [1, 1, -3, 1, 2, 1], [0, 1, -2, 1, 1, 1], [0, 1, -1, 0, 1, 0], [0, 0, -1, 0, 1, 1]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 1, 0, -1], [1, -1, 0, 1, 0, -1], [1, -2, 1, 1, 0, -1], [1, -1, 1, 0, 0, -1], [1, -1, 0, 0, 1, 0], [0, -1, 1, 0, 0, -1]], [[0, 0, 0, 1, 0, -1], [1, -1, 0, 1, 0, -1], [1, -2, 1, 1, 0, -1], [1, -1, 1, 0, 0, -1], [1, -1, 0, 0, 1, 0], [0, -1, 1, 0, 0, -1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, 1, -1, -1], [0, 0, -1, 2, 0, -1], [1, -1, -1, 2, 0, -1], [1, -1, 0, 1, 0, -1], [0, -1, 0, 1, 0, 0], [1, 0, -1, 1, 0, 0]], [[0, 0, -1, 1, 0, 1], [0, 1, -2, 1, 0, 1], [0, 1, -3, 2, 1, 1], [0, 1, -2, 1, 1, 1], [-1, 1, -1, 1, 0, 0], [0, 0, -1, 0, 1, 1]], 4, 1⟩,
  ⟨0, [[0, 1, -1, 1, 0, -1], [0, 2, -1, 0, 0, -1], [1, 2, -2, 0, 1, -1], [1, 1, -1, 0, 0, -1], [0, 1, -1, 0, 0, 0], [1, 1, -1, 0, 0, 0]], [[0, 0, 0, 0, -1, 1], [0, 1, 0, -1, -1, 1], [0, 1, 0, -1, -2, 1], [1, 0, 0, -1, -1, 1], [0, 0, 1, -1, -1, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨2, [[0, -1, 1, -1, 0, 0], [0, -1, 2, -2, 0, 0], [0, -2, 3, -2, -1, 0], [0, -2, 2, -1, 0, 0], [1, -1, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]], [[-1, 0, 0, 0, 1, 0], [-2, 1, 0, 0, 0, 0], [-3, 1, 0, 1, 0, 0], [-2, 0, 0, 1, 0, 0], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 1]], 4, 1⟩,
  ⟨1, [[0, 1, 0, 0, 0, -1], [0, 1, -1, 1, 1, -1], [1, 1, -1, 0, 2, -1], [1, 1, -1, 0, 1, -1], [0, 1, -1, 0, 1, 0], [0, 0, 0, 0, 1, -1]], [[0, 0, 1, 0, -1, -1], [1, 0, 1, -1, 0, -1], [1, 0, 2, -2, -1, -1], [0, 1, 1, -1, -1, -1], [0, 0, 1, -1, 0, 0], [0, 0, 1, -1, 0, -1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, -1, 0, 1], [0, -1, 1, -1, -1, 1], [1, -1, 1, -2, -1, 1], [1, -1, 0, -1, 0, 1], [0, 0, 0, 0, -1, 0], [0, -1, 1, -1, 0, 0]], [[-1, 0, 1, 0, -1, -1], [0, 0, 1, -1, -1, -1], [-1, 1, 1, -1, -2, -1], [-1, 1, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0], [0, 1, 0, 0, -1, -1]], 4, 1⟩,
  ⟨2, [[0, 1, 0, 0, -1, -1], [0, 2, -1, 0, 0, -1], [1, 2, -1, -1, 0, -1], [1, 1, 0, -1, 0, -1], [0, 1, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], [[0, 0, -1, 1, 0, 1], [0, 1, -2, 1, 1, 1], [0, 1, -3, 2, 1, 1], [0, 1, -2, 1, 0, 1], [-1, 1, -1, 1, 0, 0], [0, 0, -1, 0, 1, 1]], 4, 1⟩,
  ⟨0, [[1, 0, 0, 0, 0, -1], [1, 1, 0, -1, 0, -1], [2, 1, -1, -1, 1, -1], [1, 1, -1, 0, 0, -1], [1, 0, 0, -1, 0, 0], [1, 1, -1, 0, 0, 0]], [[1, 0, 0, -1, 0, 1], [0, 1, 0, -1, -1, 1], [1, 1, 0, -2, -1, 1], [1, 0, 0, -1, -1, 1], [0, 0, 1, -1, -1, 0], [0, 0, 0, -1, 0, 1]], 2, 1⟩,
  ⟨2, [[1, 0, 0, 0, -1, 0], [2, 0, 0, -1, 0, 0], [3, -1, 0, -1, 0, 0], [2, -1, 0, 0, 0, 0], [1, -1, 1, -1, 0, 0], [1, 0, 0, 0, 0, -1]], [[0, 1, -1, 1, 0, 0], [0, 2, -2, 1, 0, 0], [0, 2, -3, 2, 1, 0], [0, 1, -2, 2, 0, 0], [-1, 1, -1, 1, 0, 0], [0, 1, -1, 1, 0, -1]], 4, 1⟩,
  ⟨1, [[0, 1, 0, 0, 0, -1], [1, 0, 1, -1, 0, -1], [1, 1, 1, -2, 0, -1], [1, 1, 0, -1, 0, -1], [1, 0, 0, -1, 1, 0], [0, 0, 1, -1, 0, -1]], [[0, 1, 0, 0, 0, -1], [1, 0, 1, -1, 0, -1], [1, 1, 1, -2, 0, -1], [1, 1, 0, -1, 0, -1], [1, 0, 0, -1, 1, 0], [0, 0, 1, -1, 0, -1]], 4, 1⟩,
  ⟨2, [[0, 0, 0, 1, 0, -1], [0, 0, 1, 0, 0, -1], [1, -1, 1, 0, 1, -1], [1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1], [0, 1, 0, -1, 0, 1], [0, 1, 0, -1, 1, 1], [1, 0, 0, -1, 1, 1], [0, 0, 1, -1, 0, 0], [0, 0, 0, -1, 1, 1]], 4, 1⟩,
  ⟨0, [[0, 0, 0, 0, 0, -1], [1, -1, 1, -1, 0, -1], [2, -1, 0, -1, 1, -1], [1, 0, 0, -1, 1, -1], [1, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, -1]], [[-1, 0, 0, 0, 0, 1], [-1, 0, -1, 1, 0, 1], [-2, 1, -1, 1, -1, 1], [-1, 0, 0, 0, -1, 1], [-1, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 0]], 2, 1⟩,
  ⟨1, [[0, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1], [0, 1, -2, 1, 1, -1], [0, 1, -1, 0, 1, -1], [1, 0, -1, 0, 1, 0], [0, 1, -1, 1, 0, -1]], [[0, 0, -1, 0, 1, 1], [-1, 0, -1, 1, 0, 1], [-1, 1, -2, 1, 0, 1], [-1, 1, -1, 0, 0, 1], [-1, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0]], 4, 1⟩
]

theorem E6Star_orb2_sub4_ddm_ok :
    checkDDMCert [E6Star_uL, E6Star_d2_u1L] (E6Star_orb2_sub4_act.map fun idx => E6Star_d2_actRows.getD idx zero21L)
      E6Star_orb2_sub4_cert = true := by
  decide +kernel

theorem E6Star_orb2_sub4_wits_ok :
    checkStabWitnessList (P6_4L 4) (E6Star_orbW.getD 2 zero21L) E6Star_d2_subD0 E6Star_d2_subU1
      (E6Star_d2_subD0.getD 4 zero21L) (E6Star_d2_subU1.getD 4 0)
      (finalRays E6Star_orb2_sub4_cert) E6Star_orb2_sub4_wits = true := by
  decide +kernel

theorem E6Star_orb2_sub4_act_ok :
    (E6Star_orb2_sub4_act.all fun idx => Nat.blt idx E6Star_d2_actRows.length &&
      decide (dot21L (E6Star_d2_subD0.getD 4 zero21L) (E6Star_d2_actRows.getD idx zero21L) = 0)) = true := by
  decide +kernel


theorem form4_decomp {X : Matrix (Fin 6) (Fin 6) ℝ} {U0 U0inv : Matrix (Fin 6) (Fin 6) ℤ}
    (hU0a : U0 * U0inv = 1) (hU0b : U0inv * U0 = 1) (hXsym : Xᵀ = X)
    (hPY_pos : 0 < Matrix.trace (P6R 4 * (matZ2R U0 * X * (matZ2R U0)ᵀ)))
    (hmin : ∀ (k : Fin 7) (V Vinv : Matrix (Fin 6) (Fin 6) ℤ), V * Vinv = 1 → Vinv * V = 1 →
      Matrix.trace ((matZ2R U0)ᵀ * P6R 4 * matZ2R U0 * X) ≤
      Matrix.trace ((matZ2R V)ᵀ * P6R k * matZ2R V * X)) :
    ∃ lam : Fin 27 → ℝ, (∀ r, 0 ≤ lam r) ∧
      matZ2R U0 * X * (matZ2R U0)ᵀ =
        Matrix.of (fun a b => ∑ r : Fin 27, lam r * ((E6Star_vs.getD r.val 0) a : ℝ) * ((E6Star_vs.getD r.val 0) b : ℝ)) := by
  classical
  let Y := matZ2R U0 * X * (matZ2R U0)ᵀ
  have hYsym : Yᵀ = Y := by
    dsimp only [Y]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXsym, Matrix.mul_assoc]
  have hB := E6Star_basic_ok
  have hD := E6Star_d2_basic_ok
  have hOrbLen : E6Star_orbW.length = 3 ∧ E6Star_orbU.length = 3 := ⟨hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1⟩
  have hW21 : ∀ w ∈ E6Star_orbW, w.length = 21 := hB.2.2.2.2.2.2.2.2.2.2.2.1
  have hUpos : ∀ u ∈ E6Star_orbU, 0 < u := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRowsLen : E6Star_rows.length = E6Star_vs.length ∧ ∀ r ∈ E6Star_rows, r.length = 21 :=
    ⟨by omega, hB.2.2.2.2.2.2.1⟩
  have hvs_P : ∀ v ∈ E6Star_vs, quadVal (P6R 4) (fun i => (v i : ℝ)) = 1 := fun v hv => by
    have h := congrArg (Rat.cast : ℚ → ℝ) (hB.2.2.2.2.2.1 v hv)
    simpa [quadVal, P6R, matQ2R] using h
  have hAut_perm : ∀ U, IsAut6 (P6 4) U → ∀ v ∈ E6Star_vs, ∃ w ∈ E6Star_vs, U.mulVec v = w ∨ U.mulVec v = -w :=
    fun U hU v hv => E6Star_aut_perm U hU v hv (hvs_P v hv)
  have hnull : ∀ f : Fin 21 → ℝ, (∀ v ∈ E6Star_vs, vdot f (vecZ2R (ray21Z v)) = 0) → f = 0 := by
    intro f hf
    apply zero_of_checkA0Inv (E6Star_null_ch.map fun idx => E6Star_rows.getD idx zero21L) E6Star_null_inv _ hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    intro r hr; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr
    have hlt : idx < 27 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (List.all_eq_true.mp hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hidx))
    have hltV : idx < E6Star_vs.length := by omega
    rw [E6Star_rows_eq idx hltV, vdot_comm]
    have hvmem : E6Star_vs.getD idx 0 ∈ E6Star_vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltV]; exact List.getElem_mem hltV
    exact hf _ hvmem
  have horbU_pos : ∀ j : Fin 3, (0 : ℝ) < (E6Star_orbU.getD j.val 0 : ℝ) := fun j => by
    have hlt : j.val < E6Star_orbU.length := by omega
    have hm : E6Star_orbU.getD j.val 0 ∈ E6Star_orbU := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    exact_mod_cast hUpos _ hm
  have horbW_21 : ∀ j : Fin 3, (E6Star_orbW.getD j.val zero21L).length = 21 := fun j => by
    have hlt : j.val < E6Star_orbW.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hW21 _ (List.getElem_mem hlt)
  have huL_21 : E6Star_uL.length = 21 := by decide
  have horb_u : ∀ j : Fin 3, vdot (sumRays E6Star_vs) (vecOfL (E6Star_orbW.getD j.val zero21L)) = (E6Star_orbU.getD j.val 0 : ℝ) := fun j => by
    rw [← E6Star_u_eq, ← dot21L_eq_vdot huL_21 (horbW_21 j), hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j]; simp
  have horb_nn : ∀ j : Fin 3, ∀ v ∈ E6Star_vs, 0 ≤ vdot (vecOfL (E6Star_orbW.getD j.val zero21L)) (vecZ2R (ray21Z v)) := fun j v hv => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    have hget : E6Star_vs.getD idx 0 = E6Star_vs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
    rw [← hget, ← E6Star_rows_eq idx hidx]
    have hltR : idx < E6Star_rows.length := by omega
    have hrmem : E6Star_rows.getD idx zero21L ∈ E6Star_rows := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact List.getElem_mem hltR
    rw [← dot21L_eq_vdot (horbW_21 j) (hRowsLen.2 _ hrmem)]
    exact_mod_cast hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j _ hrmem
  have horb_Y : ∀ j : Fin 3, ∀ U, IsAut6 (P6 4) U →
      0 ≤ vdot (matAction21 U (vecOfL (E6Star_orbW.getD j.val zero21L))) (yToVec21 Y) := by
    intro j U hU
    have htr_all := List.all_eq_true.mp hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htr_len : E6Star_trans.length = 3 := by
      have h1 := congrArg List.length hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [List.length_map] at h1; omega
    have hj : j.val < E6Star_trans.length := by omega
    have hgetW : E6Star_orbW.getD j.val zero21L = (E6Star_trans.getD j.val ⟨[], 0, 0, [], []⟩).w := by
      rw [← hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rw [hgetW]
    have htmem : E6Star_trans.getD j.val ⟨[], 0, 0, [], []⟩ ∈ E6Star_trans := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    exact vdot_trans6_nonneg hU0a hU0b hXsym hmin _ (htr_all _ htmem) U hU
  -- Prove depth-2 tangent-cone completeness for orbit `2` via `depth2_tangent_complete`!
  have horb_loc_d2 : ∀ d : Fin 21 → ℝ, vdot (sumRays E6Star_vs) d = 0 →
      (∀ v ∈ E6Star_vs, vdot (vecOfL (E6Star_orbW.getD 2 zero21L)) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ j' : Fin 3, ∃ U, IsAut6 (P6 4) U ∧
          x = ((E6Star_orbU.getD j'.val 0 : ℝ))⁻¹ • matAction21 U (vecOfL (E6Star_orbW.getD j'.val zero21L))) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d k = ∑ x ∈ S, c x * (x k - (((E6Star_orbU.getD 2 0 : ℝ))⁻¹ • vecOfL (E6Star_orbW.getD 2 zero21L)) k) := by
    intro d hdu hd_act
    let autSet : Finset (Matrix (Fin 6) (Fin 6) ℤ) := (isAut6_finite (check_P6_all.2.1 4) (check_P6_all.2.2.1 4) (check_P6_all.2.2.2.1 4)).toFinset
    have hmem_aut : ∀ U, U ∈ autSet ↔ IsAut6 (P6 4) U := fun U => Set.Finite.mem_toFinset _
    let mkE : Fin 3 × Matrix (Fin 6) (Fin 6) ℤ → (Fin 21 → ℝ) :=
      fun q => ((E6Star_orbU.getD q.1.val 0 : ℝ))⁻¹ • matAction21 q.2 (vecOfL (E6Star_orbW.getD q.1.val zero21L))
    let E : Finset (Fin 21 → ℝ) := (Finset.univ ×ˢ autSet).image mkE
    have hw_d2_21 : (E6Star_orbW.getD 2 zero21L).length = 21 := horbW_21 ⟨2, by omega⟩
    have hu_d2_pos : 0 < E6Star_orbU.getD 2 0 := by
      have hlt : 2 < E6Star_orbU.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hUpos _ (List.getElem_mem hlt)
    have hE_stab : ∀ e' ∈ E, ∀ H, IsStab6 (P6 4) (listToSym6Z (E6Star_orbW.getD 2 zero21L)) H → matAction21 H e' ∈ E := by
      intro e' he' H hH
      obtain ⟨⟨j', U'⟩, hp, rfl⟩ := Finset.mem_image.mp he'
      have hU' := (hmem_aut U').mp (Finset.mem_product.mp hp).2
      have hmem : mkE (j', U' * H) ∈ E := Finset.mem_image_of_mem mkE (Finset.mem_product.mpr ⟨Finset.mem_univ j',
        (hmem_aut (U' * H)).mpr (isAut6_mul hU' hH.1)⟩)
      dsimp only [mkE]; rw [matAction21_smul, ← matAction21_mul]; exact hmem
    have hSubLen : E6Star_d2_subD0.length = 5 ∧ E6Star_d2_subU1.length = 5 := ⟨hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.1⟩
    have hD21 : ∀ w ∈ E6Star_d2_subD0, w.length = 21 := hD.2.2.2.2.2.2.2.2.2.2.2.1
    have hU1pos : ∀ u ∈ E6Star_d2_subU1, 0 < u := hD.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hActRLen : E6Star_d2_actRows.length = E6Star_d2_actVs.length ∧ ∀ r ∈ E6Star_d2_actRows, r.length = 21 :=
      ⟨by omega, hD.2.2.2.2.1⟩
    have hsubD0_21 : ∀ m : Fin 5, (E6Star_d2_subD0.getD m.val zero21L).length = 21 := fun m => by
      have hlt : m.val < E6Star_d2_subD0.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hD21 _ (List.getElem_mem hlt)
    have hsubU1_pos : ∀ m : Fin 5, (0 : ℝ) < (E6Star_d2_subU1.getD m.val 0 : ℝ) := fun m => by
      have hlt : m.val < E6Star_d2_subU1.length := by omega
      have hm : E6Star_d2_subU1.getD m.val 0 ∈ E6Star_d2_subU1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      exact_mod_cast hU1pos _ hm
    have hu1L_21 : E6Star_d2_u1L.length = 21 := by decide
    have hact_zero : ∀ v ∈ E6Star_d2_actVs, vdot (vecOfL (E6Star_orbW.getD 2 zero21L)) (vecZ2R (ray21Z v)) = 0 := by
      intro v hv; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have hget : E6Star_d2_actVs.getD idx 0 = E6Star_d2_actVs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
      rw [← hget, ← E6Star_actRows_eq idx hidx]
      have hlt : idx < 24 := by omega
      have hr21 : (E6Star_d2_actRows.getD idx zero21L).length = 21 := by
        have hltR : idx < E6Star_d2_actRows.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact hActRLen.2 _ (List.getElem_mem hltR)
      rw [← dot21L_eq_vdot hw_d2_21 hr21, hD.2.2.2.2.2.2.1 ⟨idx, hlt⟩, Int.cast_zero]
    have hact_iff : ∀ v ∈ E6Star_vs, vdot (vecOfL (E6Star_orbW.getD 2 zero21L)) (vecZ2R (ray21Z v)) = 0 → v ∈ E6Star_d2_actVs := by
      intro v hv hv0; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have hget : E6Star_vs.getD idx 0 = E6Star_vs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
      rw [← hget] at hv0 ⊢
      rw [← E6Star_rows_eq idx hidx] at hv0
      have hlt : idx < 27 := by omega
      have hltR : idx < E6Star_rows.length := by omega
      have hr21 : (E6Star_rows.getD idx zero21L).length = 21 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact hRowsLen.2 _ (List.getElem_mem hltR)
      rw [← dot21L_eq_vdot hw_d2_21 hr21] at hv0
      exact hD.2.2.2.2.2.2.2.1 ⟨idx, hlt⟩ (by exact_mod_cast hv0)
    have hnull2 : ∀ d' : Fin 21 → ℝ, vdot (sumRays E6Star_vs) d' = 0 →
        (∀ v ∈ E6Star_d2_actVs, vdot d' (vecZ2R (ray21Z v)) = 0) → d' = 0 := by
      intro d' hd'u hd'0
      apply zero_of_checkA0Inv (E6Star_uL :: E6Star_d2_null_ch.map fun idx => E6Star_d2_actRows.getD idx zero21L)
        E6Star_d2_null_inv _ hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [E6Star_u_eq]; exact hd'u
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr'
        have hlt : idx < 24 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true
          (List.all_eq_true.mp hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hidx))
        have hltV : idx < E6Star_d2_actVs.length := by omega
        rw [E6Star_actRows_eq idx hltV, vdot_comm]
        have hvmem : E6Star_d2_actVs.getD idx 0 ∈ E6Star_d2_actVs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltV]; exact List.getElem_mem hltV
        exact hd'0 _ hvmem
    have hd0_wits_ok := checkDirWitnessList_sound (check_P6_all.2.2.2.2.2.2 4) E6Star_orbW E6Star_orbU hW21 hUpos
      (E6Star_orbW.getD 2 zero21L) hw_d2_21 (E6Star_orbU.getD 2 0) hu_d2_pos
      E6Star_d2_subD0 hD21 E6Star_d2_d0Wits hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsub_diff : ∀ m : Fin 5, ∃ e' ∈ E, ∃ s : ℝ, 0 ≤ s ∧
        vecOfL (E6Star_d2_subD0.getD m.val zero21L) =
          s • (e' - (((E6Star_orbU.getD 2 0 : ℝ))⁻¹ • vecOfL (E6Star_orbW.getD 2 zero21L))) := by
      intro m
      obtain ⟨j', U', c', hAut', hc'pos, hEq'⟩ := hd0_wits_ok ⟨m.val, by omega⟩
      let jF : Fin 3 := ⟨j'.val, by omega⟩
      have hmem : mkE (jF, U') ∈ E := Finset.mem_image_of_mem mkE (Finset.mem_product.mpr ⟨Finset.mem_univ jF,
        (hmem_aut U').mpr hAut'⟩)
      exact ⟨mkE (jF, U'), hmem, c', hc'pos.le, hEq'⟩
    have hsub_loc : ∀ m : Fin 5, ∀ d' : Fin 21 → ℝ,
        vdot (sumRays E6Star_vs) d' = 0 → vdot (sumRays E6Star_d2_actVs) d' = 0 →
        (∀ v ∈ E6Star_d2_actVs, vdot (vecOfL (E6Star_d2_subD0.getD m.val zero21L)) (vecZ2R (ray21Z v)) = 0 →
          0 ≤ vdot d' (vecZ2R (ray21Z v))) →
        ∃ c : (Fin 21 → ℝ) → ℝ,
          (∀ x, c x ≠ 0 → ∃ m' : Fin 5, ∃ H, IsStab6 (P6 4) (listToSym6Z (E6Star_orbW.getD 2 zero21L)) H ∧
            x = ((E6Star_d2_subU1.getD m'.val 0 : ℝ))⁻¹ • matAction21 H (vecOfL (E6Star_d2_subD0.getD m'.val zero21L))) ∧
          (∀ x, 0 ≤ c x) ∧
          ∃ S : Finset (Fin 21 → ℝ), ∀ k, d' k = ∑ x ∈ S, c x * (x k - (((E6Star_d2_subU1.getD m.val 0 : ℝ))⁻¹ • vecOfL (E6Star_d2_subD0.getD m.val zero21L)) k) := by
      intro m d' hd'u hd'u1 hd'_act
      fin_cases m
      · exact d2_sub_loc_of_checks E6Star_vs E6Star_d2_actVs E6Star_d2_actRows E6Star_uL E6Star_d2_u1L (E6Star_orbW.getD 2 zero21L) hw_d2_21 E6Star_d2_subD0 E6Star_d2_subU1 hSubLen hD21 hU1pos hActRLen E6Star_actRows_eq E6Star_u_eq E6Star_u1_eq ⟨0, by omega⟩ E6Star_orb2_sub0_act E6Star_orb2_sub0_cert E6Star_orb2_sub0_wits E6Star_orb2_sub0_ddm_ok E6Star_orb2_sub0_wits_ok E6Star_orb2_sub0_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6Star_vs E6Star_d2_actVs E6Star_d2_actRows E6Star_uL E6Star_d2_u1L (E6Star_orbW.getD 2 zero21L) hw_d2_21 E6Star_d2_subD0 E6Star_d2_subU1 hSubLen hD21 hU1pos hActRLen E6Star_actRows_eq E6Star_u_eq E6Star_u1_eq ⟨1, by omega⟩ E6Star_orb2_sub1_act E6Star_orb2_sub1_cert E6Star_orb2_sub1_wits E6Star_orb2_sub1_ddm_ok E6Star_orb2_sub1_wits_ok E6Star_orb2_sub1_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6Star_vs E6Star_d2_actVs E6Star_d2_actRows E6Star_uL E6Star_d2_u1L (E6Star_orbW.getD 2 zero21L) hw_d2_21 E6Star_d2_subD0 E6Star_d2_subU1 hSubLen hD21 hU1pos hActRLen E6Star_actRows_eq E6Star_u_eq E6Star_u1_eq ⟨2, by omega⟩ E6Star_orb2_sub2_act E6Star_orb2_sub2_cert E6Star_orb2_sub2_wits E6Star_orb2_sub2_ddm_ok E6Star_orb2_sub2_wits_ok E6Star_orb2_sub2_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6Star_vs E6Star_d2_actVs E6Star_d2_actRows E6Star_uL E6Star_d2_u1L (E6Star_orbW.getD 2 zero21L) hw_d2_21 E6Star_d2_subD0 E6Star_d2_subU1 hSubLen hD21 hU1pos hActRLen E6Star_actRows_eq E6Star_u_eq E6Star_u1_eq ⟨3, by omega⟩ E6Star_orb2_sub3_act E6Star_orb2_sub3_cert E6Star_orb2_sub3_wits E6Star_orb2_sub3_ddm_ok E6Star_orb2_sub3_wits_ok E6Star_orb2_sub3_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6Star_vs E6Star_d2_actVs E6Star_d2_actRows E6Star_uL E6Star_d2_u1L (E6Star_orbW.getD 2 zero21L) hw_d2_21 E6Star_d2_subD0 E6Star_d2_subU1 hSubLen hD21 hU1pos hActRLen E6Star_actRows_eq E6Star_u_eq E6Star_u1_eq ⟨4, by omega⟩ E6Star_orb2_sub4_act E6Star_orb2_sub4_cert E6Star_orb2_sub4_wits E6Star_orb2_sub4_ddm_ok E6Star_orb2_sub4_wits_ok E6Star_orb2_sub4_act_ok d' hd'u hd'u1 hd'_act
    obtain ⟨w, hw_nn, hw_eq⟩ := depth2_tangent_complete (check_P6_all.2.1 4) (check_P6_all.2.2.1 4) (check_P6_all.2.2.2.1 4)
      E6Star_vs hB.2.2.1 hB.2.2.2.1 hAut_perm E hw_d2_21 (E6Star_orbU.getD 2 0) hu_d2_pos hE_stab
      E6Star_d2_actVs hD.2.2.2.1 hD.2.2.1 hact_zero hact_iff hnull2 (by decide : 0 < 5)
      (fun m => vecOfL (E6Star_d2_subD0.getD m.val zero21L))
      (fun m => (E6Star_d2_subU1.getD m.val 0 : ℝ)) hsubU1_pos
      (fun m => by rw [← E6Star_u_eq, ← dot21L_eq_vdot huL_21 (hsubD0_21 m), hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m, Int.cast_zero])
      (fun m => by rw [← E6Star_u1_eq, ← dot21L_eq_vdot hu1L_21 (hsubD0_21 m), hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m]; simp)
      (fun m v hv => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
        have hget : E6Star_d2_actVs.getD idx 0 = E6Star_d2_actVs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
        rw [← hget, ← E6Star_actRows_eq idx hidx]
        have hltR : idx < E6Star_d2_actRows.length := by omega
        have hrmem : E6Star_d2_actRows.getD idx zero21L ∈ E6Star_d2_actRows := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact List.getElem_mem hltR
        rw [← dot21L_eq_vdot (hsubD0_21 m) (hActRLen.2 _ hrmem)]
        exact_mod_cast hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m _ hrmem)
      hsub_diff hsub_loc hdu (fun v hv => hd_act v (hD.2.2.2.1 v hv) (hact_zero v hv))
    refine ⟨fun x => if x ∈ E then w x else 0, ?_, fun x => by dsimp only; split_ifs with hx; exact hw_nn x hx; exact le_rfl,
      E, fun k => ?_⟩
    · intro x hx
      have hxE : x ∈ E := by by_contra hn; simp [hn] at hx
      obtain ⟨⟨j', U'⟩, hp, rfl⟩ := Finset.mem_image.mp hxE
      exact ⟨j', U', (hmem_aut U').mp (Finset.mem_product.mp hp).2, rfl⟩
    · rw [hw_eq k]; refine Finset.sum_congr rfl fun x hx => by simp [hx]
  have horb_loc : ∀ j : Fin 3, ∀ d : Fin 21 → ℝ,
      vdot (sumRays E6Star_vs) d = 0 →
      (∀ v ∈ E6Star_vs, vdot (vecOfL (E6Star_orbW.getD j.val zero21L)) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ j' : Fin 3, ∃ U, IsAut6 (P6 4) U ∧
          x = ((E6Star_orbU.getD j'.val 0 : ℝ))⁻¹ • matAction21 U (vecOfL (E6Star_orbW.getD j'.val zero21L))) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d k = ∑ x ∈ S, c x * (x k - (((E6Star_orbU.getD j.val 0 : ℝ))⁻¹ • vecOfL (E6Star_orbW.getD j.val zero21L)) k) := by
    intro j d hdu hd_act
    fin_cases j
    · exact d1_loc_of_checks E6Star_vs E6Star_rows E6Star_uL E6Star_orbW E6Star_orbU hOrbLen hW21 hUpos hRowsLen E6Star_rows_eq E6Star_u_eq ⟨0, by omega⟩ E6Star_orb0_act E6Star_orb0_cert E6Star_orb0_wits E6Star_orb0_ddm_ok E6Star_orb0_wits_ok E6Star_orb0_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6Star_vs E6Star_rows E6Star_uL E6Star_orbW E6Star_orbU hOrbLen hW21 hUpos hRowsLen E6Star_rows_eq E6Star_u_eq ⟨1, by omega⟩ E6Star_orb1_act E6Star_orb1_cert E6Star_orb1_wits E6Star_orb1_ddm_ok E6Star_orb1_wits_ok E6Star_orb1_act_ok d hdu hd_act
    · exact horb_loc_d2 d hdu hd_act
  have hcone := l2g_form_inCone (check_P6_all.2.1 4) (check_P6_all.2.2.1 4) (check_P6_all.2.2.2.1 4)
    (hP6R_sym 4) E6Star_vs hB.2.2.1 hB.2.2.2.1 hvs_P hAut_perm hnull (by decide : 0 < 3)
    (fun j => vecOfL (E6Star_orbW.getD j.val zero21L))
    (fun j => (E6Star_orbU.getD j.val 0 : ℝ)) horbU_pos horb_u horb_nn hYsym hPY_pos horb_Y horb_loc
  have hcone' : InCone (fun r : Fin 27 => vecZ2R (ray21Z (E6Star_vs.getD r.val 0))) (yToVec21 Y) := by
    obtain ⟨c, hc_nn, hc_eq⟩ := hcone
    refine ⟨fun r => c ⟨r.val, by omega⟩, fun r => hc_nn _, fun k => ?_⟩
    rw [hc_eq k]
    refine Finset.sum_bij (fun (i : Fin E6Star_vs.length) _ => (⟨i.val, by omega⟩ : Fin 27)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; exact Fin.ext (congrArg Fin.val h)
    · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  exact mat_eq_of_yToVec21_inCone (fun r : Fin 27 => E6Star_vs.getD r.val 0) hYsym hcone'


end HermiteSVP.Bkz.VoronoiExact6E6Star
