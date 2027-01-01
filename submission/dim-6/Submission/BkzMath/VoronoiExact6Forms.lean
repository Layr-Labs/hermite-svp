import Submission.BkzMath.VoronoiExact6Engine

/-!
# Barnes's 7 Exact Perfect Forms in Dimension 6 (`det ≥ 3/64`, `γ_6^6 = 64/3`)
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz.VoronoiExact6Forms

open scoped BigOperators Matrix
open HermiteSVP.Bkz.VoronoiExact6Engine

def P6_0 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 2 : ℚ), 0, 0, 0, 0],
    ![(-1 / 2 : ℚ), 1, (-1 / 2 : ℚ), 0, 0, 0],
    ![0, (-1 / 2 : ℚ), 1, (-1 / 2 : ℚ), 0, (-1 / 2 : ℚ)],
    ![0, 0, (-1 / 2 : ℚ), 1, (-1 / 2 : ℚ), 0],
    ![0, 0, 0, (-1 / 2 : ℚ), 1, 0],
    ![0, 0, (-1 / 2 : ℚ), 0, 0, 1]
  ]
def P6_0_4L : List (List Int) := [
  [4, -2, 0, 0, 0, 0],
  [-2, 4, -2, 0, 0, 0],
  [0, -2, 4, -2, 0, -2],
  [0, 0, -2, 4, -2, 0],
  [0, 0, 0, -2, 4, 0],
  [0, 0, -2, 0, 0, 4]
]
def L6_0 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 2 : ℚ), 0, 0, 0, 0],
    ![0, 1, (-2 / 3 : ℚ), 0, 0, 0],
    ![0, 0, 1, (-3 / 4 : ℚ), 0, (-3 / 4 : ℚ)],
    ![0, 0, 0, 1, (-4 / 5 : ℚ), (-3 / 5 : ℚ)],
    ![0, 0, 0, 0, 1, (-1 / 2 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_0 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 2 : ℚ), (1 / 3 : ℚ), (1 / 4 : ℚ), (1 / 5 : ℚ), (1 / 2 : ℚ)],
    ![0, 1, (2 / 3 : ℚ), (1 / 2 : ℚ), (2 / 5 : ℚ), 1],
    ![0, 0, 1, (3 / 4 : ℚ), (3 / 5 : ℚ), (3 / 2 : ℚ)],
    ![0, 0, 0, 1, (4 / 5 : ℚ), 1],
    ![0, 0, 0, 0, 1, (1 / 2 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_0 : Fin 6 → ℚ := ![1, (3 / 4 : ℚ), (2 / 3 : ℚ), (5 / 8 : ℚ), (3 / 5 : ℚ), (1 / 4 : ℚ)]

def P6_1 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)],
    ![(1 / 2 : ℚ), 1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)],
    ![(1 / 2 : ℚ), (1 / 2 : ℚ), 1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)],
    ![(1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), 1, (1 / 2 : ℚ), (1 / 2 : ℚ)],
    ![(1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), 1, (1 / 2 : ℚ)],
    ![(1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), 1]
  ]
def P6_1_4L : List (List Int) := [
  [4, 2, 2, 2, 2, 2],
  [2, 4, 2, 2, 2, 2],
  [2, 2, 4, 2, 2, 2],
  [2, 2, 2, 4, 2, 2],
  [2, 2, 2, 2, 4, 2],
  [2, 2, 2, 2, 2, 4]
]
def L6_1 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)],
    ![0, 1, (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ)],
    ![0, 0, 1, (1 / 4 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ)],
    ![0, 0, 0, 1, (1 / 5 : ℚ), (1 / 5 : ℚ)],
    ![0, 0, 0, 0, 1, (1 / 6 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_1 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 2 : ℚ), (-1 / 3 : ℚ), (-1 / 4 : ℚ), (-1 / 5 : ℚ), (-1 / 6 : ℚ)],
    ![0, 1, (-1 / 3 : ℚ), (-1 / 4 : ℚ), (-1 / 5 : ℚ), (-1 / 6 : ℚ)],
    ![0, 0, 1, (-1 / 4 : ℚ), (-1 / 5 : ℚ), (-1 / 6 : ℚ)],
    ![0, 0, 0, 1, (-1 / 5 : ℚ), (-1 / 6 : ℚ)],
    ![0, 0, 0, 0, 1, (-1 / 6 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_1 : Fin 6 → ℚ := ![1, (3 / 4 : ℚ), (2 / 3 : ℚ), (5 / 8 : ℚ), (3 / 5 : ℚ), (7 / 12 : ℚ)]

def P6_2 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, 0, (1 / 2 : ℚ), 0, 0, 0],
    ![0, 1, (-1 / 2 : ℚ), 0, 0, 0],
    ![(1 / 2 : ℚ), (-1 / 2 : ℚ), 1, (-1 / 2 : ℚ), 0, 0],
    ![0, 0, (-1 / 2 : ℚ), 1, (-1 / 2 : ℚ), 0],
    ![0, 0, 0, (-1 / 2 : ℚ), 1, (-1 / 2 : ℚ)],
    ![0, 0, 0, 0, (-1 / 2 : ℚ), 1]
  ]
def P6_2_4L : List (List Int) := [
  [4, 0, 2, 0, 0, 0],
  [0, 4, -2, 0, 0, 0],
  [2, -2, 4, -2, 0, 0],
  [0, 0, -2, 4, -2, 0],
  [0, 0, 0, -2, 4, -2],
  [0, 0, 0, 0, -2, 4]
]
def L6_2 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, 0, (1 / 2 : ℚ), 0, 0, 0],
    ![0, 1, (-1 / 2 : ℚ), 0, 0, 0],
    ![0, 0, 1, (-1 : ℚ), 0, 0],
    ![0, 0, 0, 1, (-1 : ℚ), 0],
    ![0, 0, 0, 0, 1, (-1 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_2 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, 0, (-1 / 2 : ℚ), (-1 / 2 : ℚ), (-1 / 2 : ℚ), (-1 / 2 : ℚ)],
    ![0, 1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)],
    ![0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_2 : Fin 6 → ℚ := ![1, 1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)]

def P6_3 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 4 : ℚ), (1 / 4 : ℚ), (-1 / 2 : ℚ), (1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![(-1 / 4 : ℚ), 1, (-1 / 2 : ℚ), 0, 0, 0],
    ![(1 / 4 : ℚ), (-1 / 2 : ℚ), 1, (-1 : ℚ), (1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![(-1 / 2 : ℚ), 0, (-1 : ℚ), 2, (-3 / 4 : ℚ), 0],
    ![(1 / 4 : ℚ), 0, (1 / 4 : ℚ), (-3 / 4 : ℚ), 1, (-1 / 4 : ℚ)],
    ![(-1 / 4 : ℚ), 0, (-1 / 4 : ℚ), 0, (-1 / 4 : ℚ), 1]
  ]
def P6_3_4L : List (List Int) := [
  [4, -1, 1, -2, 1, -1],
  [-1, 4, -2, 0, 0, 0],
  [1, -2, 4, -4, 1, -1],
  [-2, 0, -4, 8, -3, 0],
  [1, 0, 1, -3, 4, -1],
  [-1, 0, -1, 0, -1, 4]
]
def L6_3 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 4 : ℚ), (1 / 4 : ℚ), (-1 / 2 : ℚ), (1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![0, 1, (-7 / 15 : ℚ), (-2 / 15 : ℚ), (1 / 15 : ℚ), (-1 / 15 : ℚ)],
    ![0, 0, 1, (-14 / 11 : ℚ), (13 / 44 : ℚ), (-13 / 44 : ℚ)],
    ![0, 0, 0, 1, (-5 / 8 : ℚ), (-3 / 4 : ℚ)],
    ![0, 0, 0, 0, 1, (-4 / 7 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_3 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 4 : ℚ), (-2 / 15 : ℚ), (4 / 11 : ℚ), 0, (1 / 2 : ℚ)],
    ![0, 1, (7 / 15 : ℚ), (8 / 11 : ℚ), (1 / 4 : ℚ), (25 / 28 : ℚ)],
    ![0, 0, 1, (14 / 11 : ℚ), (1 / 2 : ℚ), (43 / 28 : ℚ)],
    ![0, 0, 0, 1, (5 / 8 : ℚ), (31 / 28 : ℚ)],
    ![0, 0, 0, 0, 1, (4 / 7 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_3 : Fin 6 → ℚ := ![1, (15 / 16 : ℚ), (11 / 15 : ℚ), (6 / 11 : ℚ), (21 / 32 : ℚ), (39 / 112 : ℚ)]

def P6_4 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ)],
    ![(-1 / 4 : ℚ), 1, (-1 / 2 : ℚ), (1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![(-1 / 4 : ℚ), (-1 / 2 : ℚ), 1, (-1 / 2 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![(-1 / 4 : ℚ), (1 / 4 : ℚ), (-1 / 2 : ℚ), 1, (-1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![(1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), 1, (1 / 4 : ℚ)],
    ![(1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), (1 / 4 : ℚ), 1]
  ]
def P6_4_4L : List (List Int) := [
  [4, -1, -1, -1, 1, 1],
  [-1, 4, -2, 1, -1, -1],
  [-1, -2, 4, -2, -1, -1],
  [-1, 1, -2, 4, -1, -1],
  [1, -1, -1, -1, 4, 1],
  [1, -1, -1, -1, 1, 4]
]
def L6_4 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ)],
    ![0, 1, (-3 / 5 : ℚ), (1 / 5 : ℚ), (-1 / 5 : ℚ), (-1 / 5 : ℚ)],
    ![0, 0, 1, (-3 / 4 : ℚ), (-1 / 2 : ℚ), (-1 / 2 : ℚ)],
    ![0, 0, 0, 1, (-2 / 3 : ℚ), (-2 / 3 : ℚ)],
    ![0, 0, 0, 0, 1, (-1 / 2 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_4 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 4 : ℚ), (2 / 5 : ℚ), (1 / 2 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ)],
    ![0, 1, (3 / 5 : ℚ), (1 / 4 : ℚ), (2 / 3 : ℚ), 1],
    ![0, 0, 1, (3 / 4 : ℚ), 1, (3 / 2 : ℚ)],
    ![0, 0, 0, 1, (2 / 3 : ℚ), 1],
    ![0, 0, 0, 0, 1, (1 / 2 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_4 : Fin 6 → ℚ := ![1, (15 / 16 : ℚ), (3 / 5 : ℚ), (9 / 16 : ℚ), (1 / 2 : ℚ), (3 / 8 : ℚ)]

def P6_5 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 2 : ℚ), (-1 / 4 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ), 0],
    ![(-1 / 2 : ℚ), 1, (-1 / 4 : ℚ), (-1 / 2 : ℚ), (1 / 4 : ℚ), 0],
    ![(-1 / 4 : ℚ), (-1 / 4 : ℚ), 1, (-1 / 4 : ℚ), (-1 / 2 : ℚ), (-1 / 2 : ℚ)],
    ![(1 / 4 : ℚ), (-1 / 2 : ℚ), (-1 / 4 : ℚ), 1, (-1 / 2 : ℚ), 0],
    ![(1 / 4 : ℚ), (1 / 4 : ℚ), (-1 / 2 : ℚ), (-1 / 2 : ℚ), (3 / 2 : ℚ), 0],
    ![0, 0, (-1 / 2 : ℚ), 0, 0, 1]
  ]
def P6_5_4L : List (List Int) := [
  [4, -2, -1, 1, 1, 0],
  [-2, 4, -1, -2, 1, 0],
  [-1, -1, 4, -1, -2, -2],
  [1, -2, -1, 4, -2, 0],
  [1, 1, -2, -2, 6, 0],
  [0, 0, -2, 0, 0, 4]
]
def L6_5 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 2 : ℚ), (-1 / 4 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ), 0],
    ![0, 1, (-1 / 2 : ℚ), (-1 / 2 : ℚ), (1 / 2 : ℚ), 0],
    ![0, 0, 1, (-1 / 2 : ℚ), (-1 / 3 : ℚ), (-2 / 3 : ℚ)],
    ![0, 0, 0, 1, (-8 / 9 : ℚ), (-4 / 9 : ℚ)],
    ![0, 0, 0, 0, 1, (-7 / 13 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_5 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 4 : ℚ), (-1 / 9 : ℚ), (5 / 13 : ℚ)],
    ![0, 1, (1 / 2 : ℚ), (3 / 4 : ℚ), (1 / 3 : ℚ), (11 / 13 : ℚ)],
    ![0, 0, 1, (1 / 2 : ℚ), (7 / 9 : ℚ), (17 / 13 : ℚ)],
    ![0, 0, 0, 1, (8 / 9 : ℚ), (12 / 13 : ℚ)],
    ![0, 0, 0, 0, 1, (7 / 13 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_5 : Fin 6 → ℚ := ![1, (3 / 4 : ℚ), (3 / 4 : ℚ), (9 / 16 : ℚ), (13 / 18 : ℚ), (9 / 26 : ℚ)]

def P6_6 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![(3 / 2 : ℚ), (-3 / 4 : ℚ), 0, (-1 / 2 : ℚ), (1 / 4 : ℚ), (1 / 2 : ℚ)],
    ![(-3 / 4 : ℚ), 2, (-1 : ℚ), (1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ)],
    ![0, (-1 : ℚ), 1, (-1 / 4 : ℚ), 0, (-1 / 4 : ℚ)],
    ![(-1 / 2 : ℚ), (1 / 4 : ℚ), (-1 / 4 : ℚ), 1, (-1 / 2 : ℚ), (-1 / 2 : ℚ)],
    ![(1 / 4 : ℚ), (-1 / 4 : ℚ), 0, (-1 / 2 : ℚ), 1, (1 / 4 : ℚ)],
    ![(1 / 2 : ℚ), (-1 / 4 : ℚ), (-1 / 4 : ℚ), (-1 / 2 : ℚ), (1 / 4 : ℚ), 1]
  ]
def P6_6_4L : List (List Int) := [
  [6, -3, 0, -2, 1, 2],
  [-3, 8, -4, 1, -1, -1],
  [0, -4, 4, -1, 0, -1],
  [-2, 1, -1, 4, -2, -2],
  [1, -1, 0, -2, 4, 1],
  [2, -1, -1, -2, 1, 4]
]
def L6_6 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (-1 / 2 : ℚ), 0, (-1 / 3 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ)],
    ![0, 1, (-8 / 13 : ℚ), 0, (-1 / 13 : ℚ), 0],
    ![0, 0, 1, (-13 / 20 : ℚ), (-1 / 5 : ℚ), (-13 / 20 : ℚ)],
    ![0, 0, 0, 1, (-16 / 23 : ℚ), (-17 / 23 : ℚ)],
    ![0, 0, 0, 0, 1, (-3 / 8 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def Linv6_6 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
    ![1, (1 / 2 : ℚ), (4 / 13 : ℚ), (8 / 15 : ℚ), (7 / 23 : ℚ), (3 / 8 : ℚ)],
    ![0, 1, (8 / 13 : ℚ), (2 / 5 : ℚ), (11 / 23 : ℚ), (7 / 8 : ℚ)],
    ![0, 0, 1, (13 / 20 : ℚ), (15 / 23 : ℚ), (11 / 8 : ℚ)],
    ![0, 0, 0, 1, (16 / 23 : ℚ), 1],
    ![0, 0, 0, 0, 1, (3 / 8 : ℚ)],
    ![0, 0, 0, 0, 0, 1]
  ]
def D6_6 : Fin 6 → ℚ := ![(3 / 2 : ℚ), (13 / 8 : ℚ), (5 / 13 : ℚ), (161 / 240 : ℚ), (14 / 23 : ℚ), (7 / 32 : ℚ)]

def P6 : Fin 7 → Matrix (Fin 6) (Fin 6) ℚ := ![P6_0, P6_1, P6_2, P6_3, P6_4, P6_5, P6_6]
def P6_4L : Fin 7 → List (List Int) := ![P6_0_4L, P6_1_4L, P6_2_4L, P6_3_4L, P6_4_4L, P6_5_4L, P6_6_4L]
def L6 : Fin 7 → Matrix (Fin 6) (Fin 6) ℚ := ![L6_0, L6_1, L6_2, L6_3, L6_4, L6_5, L6_6]
def Linv6 : Fin 7 → Matrix (Fin 6) (Fin 6) ℚ := ![Linv6_0, Linv6_1, Linv6_2, Linv6_3, Linv6_4, Linv6_5, Linv6_6]
def D6 : Fin 7 → Fin 6 → ℚ := ![D6_0, D6_1, D6_2, D6_3, D6_4, D6_5, D6_6]

abbrev P6R (k : Fin 7) : Matrix (Fin 6) (Fin 6) ℝ := matQ2R (P6 k)
abbrev L6R (k : Fin 7) : Matrix (Fin 6) (Fin 6) ℝ := matQ2R (L6 k)
abbrev Linv6R (k : Fin 7) : Matrix (Fin 6) (Fin 6) ℝ := matQ2R (Linv6 k)
abbrev D6R (k : Fin 7) (i : Fin 6) : ℝ := (D6 k i : ℝ)

private theorem check_P6_all_raw :
    (∀ p : Fin 7 × Fin 6 × Fin 6, (P6 p.1) p.2.2 p.2.1 = P6 p.1 p.2.1 p.2.2) ∧
    (∀ p : Fin 7 × Fin 6 × Fin 6, P6 p.1 p.2.1 p.2.2 = ((L6 p.1)ᵀ * Matrix.diagonal (D6 p.1) * L6 p.1) p.2.1 p.2.2) ∧
    (∀ p : Fin 7 × Fin 6 × Fin 6, (Linv6 p.1 * L6 p.1) p.2.1 p.2.2 = (1 : Matrix (Fin 6) (Fin 6) ℚ) p.2.1 p.2.2) ∧
    (∀ p : Fin 7 × Fin 6, 0 < D6 p.1 p.2) ∧
    (∀ p : Fin 7 × Fin 6 × Fin 6, p.2.2 < p.2.1 → L6 p.1 p.2.1 p.2.2 = 0) ∧
    (∀ p : Fin 7 × Fin 6, L6 p.1 p.2 p.2 = 1) ∧
    (∀ k : Fin 7, (3 : ℚ) / 64 ≤ ∏ i : Fin 6, D6 k i) ∧
    (∀ p : Fin 7 × Fin 6 × Fin 6, matZ2Q (listToMat6Z (P6_4L p.1)) p.2.1 p.2.2 = ((4 : ℚ) • P6 p.1) p.2.1 p.2.2) := by
  decide +kernel

theorem check_P6_all :
    (∀ k : Fin 7, (P6 k)ᵀ = P6 k) ∧
    (∀ k : Fin 7, P6 k = (L6 k)ᵀ * Matrix.diagonal (D6 k) * L6 k) ∧
    (∀ k : Fin 7, Linv6 k * L6 k = 1) ∧
    (∀ k : Fin 7, ∀ i : Fin 6, 0 < D6 k i) ∧
    (∀ k : Fin 7, (∀ i j : Fin 6, j < i → L6 k i j = 0) ∧ (∀ i : Fin 6, L6 k i i = 1)) ∧
    (∀ k : Fin 7, (3 : ℚ) / 64 ≤ ∏ i : Fin 6, D6 k i) ∧
    (∀ k : Fin 7, matZ2Q (listToMat6Z (P6_4L k)) = (4 : ℚ) • P6 k) :=
  ⟨fun k => by ext i j; exact check_P6_all_raw.1 (k, i, j),
   fun k => by ext i j; exact check_P6_all_raw.2.1 (k, i, j),
   fun k => by ext i j; exact check_P6_all_raw.2.2.1 (k, i, j),
   fun k i => check_P6_all_raw.2.2.2.1 (k, i),
   fun k => ⟨fun i j h => check_P6_all_raw.2.2.2.2.1 (k, i, j) h, fun i => check_P6_all_raw.2.2.2.2.2.1 (k, i)⟩,
   check_P6_all_raw.2.2.2.2.2.2.1,
   fun k => by ext i j; exact check_P6_all_raw.2.2.2.2.2.2.2 (k, i, j)⟩

theorem hP6R_sym (k : Fin 7) : (P6R k)ᵀ = P6R k := by
  rw [← matQ2R_transpose, check_P6_all.1 k]

theorem hP6R_eq (k : Fin 7) : P6R k = (L6R k)ᵀ * Matrix.diagonal (D6R k) * L6R k := by
  unfold P6R L6R D6R
  rw [check_P6_all.2.1 k, matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_diagonal]

theorem hLinv6R (k : Fin 7) : Linv6R k * L6R k = 1 := by
  unfold Linv6R L6R; rw [← matQ2R_mul, check_P6_all.2.2.1 k, matQ2R_one]

theorem hD6R_pos (k : Fin 7) (i : Fin 6) : 0 < D6R k i := by
  exact_mod_cast check_P6_all.2.2.2.1 k i

theorem hL6R_ut (k : Fin 7) : (L6R k).IsUpperTriangular := fun i j hij => by
  simp [L6R, matQ2R, (check_P6_all.2.2.2.2.1 k).1 i j hij]

theorem hL6R_diag (k : Fin 7) (i : Fin 6) : L6R k i i = 1 := by
  simp [L6R, matQ2R, (check_P6_all.2.2.2.2.1 k).2 i]

theorem hDet6_ge (k : Fin 7) : ((3 : ℝ) / 64) ≤ ∏ i : Fin 6, D6R k i := by
  have h := (Rat.cast_le (K := ℝ)).mpr (check_P6_all.2.2.2.2.2.1 k)
  simpa [D6R] using h

/-- Pure-`ℤ` transition checker: `P6 k0 + (rho4 / 4) • W = Uᵀ * P6 tgt * U` (scaled by 4)! -/
structure Trans6Data where
  w    : List Int
  rho4 : Nat
  tgt  : Nat
  U    : List (List Int)
  Uinv : List (List Int)

def addMat6L (s : Int) (A B : List (List Int)) : List (List Int) :=
  (List.range 6).map fun r => (List.range 6).map fun c =>
    (A.getD r zero6L).getD c 0 + s * (B.getD r zero6L).getD c 0

def checkTrans6 (k0 : Fin 7) (t : Trans6Data) : Bool :=
  Nat.blt 0 t.rho4 &&
  Nat.blt t.tgt 7 &&
  checkMat6Eq (mat6MulL t.U t.Uinv) idMat6L &&
  checkMat6Eq (mat6MulL t.Uinv t.U) idMat6L &&
  let P4_src := P6_4L k0
  let P4_tgt := if h : t.tgt < 7 then P6_4L ⟨t.tgt, h⟩ else P6_4L 0
  checkMat6Eq (addMat6L (t.rho4 : Int) P4_src (sym21ToMat6L t.w))
    (mat6MulL (mat6TransL t.U) (mat6MulL P4_tgt t.U))

theorem listToMat6Z_addMat6L (s : Int) (A B : List (List Int)) :
    listToMat6Z (addMat6L s A B) = listToMat6Z A + s • listToMat6Z B := by
  ext i j
  simp only [listToMat6Z, addMat6L, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hi : i.val < 6 := i.isLt; have hj : j.val < 6 := j.isLt
  simp only [List.getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

/-- Universal transition inequality: from `checkTrans6 k0 t = true` and global optimality of `(k0, U0)`,
for EVERY `A ∈ IsAut6 (P6 k0)`, `0 ≤ vdot (matAction21 A (vecOfL t.w)) (yToVec21 Y)`! -/
theorem vdot_trans6_nonneg {k0 : Fin 7} {X : Matrix (Fin 6) (Fin 6) ℝ}
    {U0 U0inv : Matrix (Fin 6) (Fin 6) ℤ}
    (hU0a : U0 * U0inv = 1) (hU0b : U0inv * U0 = 1)
    (hXsym : Xᵀ = X)
    (hmin : ∀ (k : Fin 7) (U Uinv : Matrix (Fin 6) (Fin 6) ℤ), U * Uinv = 1 → Uinv * U = 1 →
      Matrix.trace ((matZ2R U0)ᵀ * P6R k0 * matZ2R U0 * X) ≤
      Matrix.trace ((matZ2R U)ᵀ * P6R k * matZ2R U * X))
    (t : Trans6Data) (hchk : checkTrans6 k0 t = true)
    (A : Matrix (Fin 6) (Fin 6) ℤ) (hA : IsAut6 (P6 k0) A) :
    0 ≤ vdot (matAction21 A (vecOfL t.w)) (yToVec21 (matZ2R U0 * X * (matZ2R U0)ᵀ)) := by
  unfold checkTrans6 at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hrho_b, htgt_b⟩, hUa_b⟩, hUb_b⟩, hmat_b⟩ := hchk
  have hrho_pos : (0 : ℝ) < (t.rho4 : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hrho_b))
  have htgt_lt : t.tgt < 7 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true htgt_b)
  let tgtFin : Fin 7 := ⟨t.tgt, htgt_lt⟩
  let U := listToMat6Z t.U
  let Uinv := listToMat6Z t.Uinv
  have hUa : U * Uinv = 1 := by dsimp only [U, Uinv]; rw [← listToMat6Z_mulL, ← listToMat6Z_idMat6L]; exact checkMat6Eq_sound hUa_b
  have hUb : Uinv * U = 1 := by dsimp only [U, Uinv]; rw [← listToMat6Z_mulL, ← listToMat6Z_idMat6L]; exact checkMat6Eq_sound hUb_b
  have h4eq : listToMat6Z (P6_4L k0) + (t.rho4 : ℤ) • listToSym6Z t.w = Uᵀ * listToMat6Z (P6_4L tgtFin) * U := by
    have h := checkMat6Eq_sound hmat_b
    simp only [htgt_lt, ↓reduceDIte] at h
    rw [listToMat6Z_addMat6L, listToMat6Z_sym21ToMat6L, listToMat6Z_mulL, listToMat6Z_transL, listToMat6Z_mulL] at h
    rwa [Matrix.mul_assoc]
  -- Cast `4 * P_src + rho4 * W = Uᵀ * (4 * P_tgt) * U` to `ℝ` and conjugate by `A ∈ IsAut6 (P6 k0)`!
  obtain ⟨⟨Ainv, hAa, hAb⟩, hAP⟩ := hA
  have hP_src4 : matZ2R (listToMat6Z (P6_4L k0)) = (4 : ℝ) • P6R k0 := by
    have h := congrArg matQ2R (check_P6_all.2.2.2.2.2.2 k0)
    rw [matQ2R_matZ2Q] at h; rw [h]; ext i j; simp [P6R, matQ2R]
  have hP_tgt4 : matZ2R (listToMat6Z (P6_4L tgtFin)) = (4 : ℝ) • P6R tgtFin := by
    have h := congrArg matQ2R (check_P6_all.2.2.2.2.2.2 tgtFin)
    rw [matQ2R_matZ2Q] at h; rw [h]; ext i j; simp [P6R, matQ2R]
  have h4R : (4 : ℝ) • P6R k0 + (t.rho4 : ℝ) • vec21ToSym6 (vecOfL t.w) =
      (matZ2R U)ᵀ * ((4 : ℝ) • P6R tgtFin) * matZ2R U := by
    have h := congrArg matZ2R h4eq
    have hadd : matZ2R (listToMat6Z (P6_4L k0) + (t.rho4 : ℤ) • listToSym6Z t.w) =
        matZ2R (listToMat6Z (P6_4L k0)) + (t.rho4 : ℝ) • matZ2R (listToSym6Z t.w) := by
      ext i j
      simp only [matZ2R, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hadd, hP_src4, ← vec21ToSym6_vecOfL, matZ2R_mul, matZ2R_mul, matZ2R_transpose, hP_tgt4] at h
    exact h
  have hAPR : (matZ2R A)ᵀ * P6R k0 * matZ2R A = P6R k0 := by
    have h := congrArg matQ2R hAP
    rwa [matQ2R_mul, matQ2R_mul, matQ2R_transpose, matQ2R_matZ2Q] at h
  -- Conjugate `h4R` by `A`: `4 • P6R k0 + rho4 • (Aᵀ W A) = (U * A)ᵀ * (4 • P6R tgt) * (U * A)`!
  have hconj : (4 : ℝ) • P6R k0 + (t.rho4 : ℝ) • ((matZ2R A)ᵀ * vec21ToSym6 (vecOfL t.w) * matZ2R A) =
      (4 : ℝ) • ((matZ2R (U * A))ᵀ * P6R tgtFin * matZ2R (U * A)) := by
    have hc := congrArg (fun M => (matZ2R A)ᵀ * M * matZ2R A) h4R
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at hc
    rw [hAPR] at hc
    rw [hc, matZ2R_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  let Y := matZ2R U0 * X * (matZ2R U0)ᵀ
  have hYsym : Yᵀ = Y := by
    dsimp only [Y]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXsym, Matrix.mul_assoc]
  -- Apply `hmin` to `U' = (U * A) * U0`!
  have hle := hmin tgtFin ((U * A) * U0) (U0inv * (Ainv * Uinv))
    (by calc (U * A) * U0 * (U0inv * (Ainv * Uinv))
          = U * A * (U0 * U0inv) * Ainv * Uinv := by simp only [Matrix.mul_assoc]
        _ = U * (A * Ainv) * Uinv := by rw [hU0a, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAa, Matrix.mul_one, hUa])
    (by calc U0inv * (Ainv * Uinv) * ((U * A) * U0)
          = U0inv * Ainv * (Uinv * U) * A * U0 := by simp only [Matrix.mul_assoc]
        _ = U0inv * (Ainv * A) * U0 := by rw [hUb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAb, Matrix.mul_one, hU0b])
  have htr_cyc : ∀ M : Matrix (Fin 6) (Fin 6) ℝ,
      Matrix.trace ((matZ2R U0)ᵀ * M * matZ2R U0 * X) = Matrix.trace (M * Y) := fun M => by
    calc Matrix.trace ((matZ2R U0)ᵀ * M * matZ2R U0 * X)
        = Matrix.trace ((matZ2R U0)ᵀ * (M * matZ2R U0 * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((M * matZ2R U0 * X) * (matZ2R U0)ᵀ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (M * Y) := by dsimp only [Y]; simp only [Matrix.mul_assoc]
  have hleY : Matrix.trace (P6R k0 * Y) ≤ Matrix.trace (((matZ2R (U * A))ᵀ * P6R tgtFin * matZ2R (U * A)) * Y) := by
    rw [← htr_cyc, ← htr_cyc]
    have hUAU0 : (matZ2R (U * A * U0))ᵀ * P6R tgtFin * matZ2R (U * A * U0) =
        (matZ2R U0)ᵀ * ((matZ2R (U * A))ᵀ * P6R tgtFin * matZ2R (U * A)) * matZ2R U0 := by
      rw [matZ2R_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rwa [← hUAU0]
  have htr_conj := congrArg (fun M => Matrix.trace (M * Y)) hconj
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr_conj
  have htr_nn : 0 ≤ Matrix.trace (((matZ2R A)ᵀ * vec21ToSym6 (vecOfL t.w) * matZ2R A) * Y) := by
    nlinarith [hleY, htr_conj, hrho_pos]
  have hsymA : ((matZ2R A)ᵀ * vec21ToSym6 (vecOfL t.w) * matZ2R A)ᵀ =
      (matZ2R A)ᵀ * vec21ToSym6 (vecOfL t.w) * matZ2R A := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, vec21ToSym6_transpose, Matrix.mul_assoc]
  unfold matAction21
  rw [vdot_sym6_y hsymA hYsym, ← trace_eq_double_sum _ _ hYsym]
  exact htr_nn

/-- Convert `InCone ray21Z (yToVec21 Y)` directly into the exact matrix identity required by `det_ge_of_cone_decomp`! -/
theorem mat_eq_of_yToVec21_inCone {m : Nat} (vs : Fin m → Fin 6 → ℤ)
    {Y : Matrix (Fin 6) (Fin 6) ℝ} (hYsym : Yᵀ = Y)
    (hcone : InCone (fun r : Fin m => vecZ2R (ray21Z (vs r))) (yToVec21 Y)) :
    ∃ lam : Fin m → ℝ, (∀ r, 0 ≤ lam r) ∧
      Y = Matrix.of (fun a b => ∑ r : Fin m, lam r * (vs r a : ℝ) * (vs r b : ℝ)) := by
  obtain ⟨c, hc_nn, hceq⟩ := hcone
  refine ⟨c, hc_nn, ?_⟩
  have hYs : ∀ a b : Fin 6, Y b a = Y a b := fun a b => by
    have := congrFun (congrFun hYsym a) b; simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ (p : Fin 21) (i : Fin 6), symPairs21 p = (i, i) →
      Y i i = ∑ r : Fin m, c r * (vs r i : ℝ) * (vs r i : ℝ) := fun p i hp => by
    have h := hceq p
    simp only [yToVec21, vecZ2R, ray21Z, hp, ↓reduceIte, one_mul, Int.cast_mul] at h
    rw [h]; refine Finset.sum_congr rfl fun r _ => by ring
  have hoff : ∀ (p : Fin 21) (i j : Fin 6), symPairs21 p = (i, j) → i ≠ j →
      Y i j = ∑ r : Fin m, c r * (vs r i : ℝ) * (vs r j : ℝ) := fun p i j hp hne => by
    have h := hceq p
    simp only [yToVec21, vecZ2R, ray21Z, hp, hne, ↓reduceIte, Int.cast_mul, Int.cast_ofNat] at h
    have h2 : (2 : ℝ) * Y i j = (2 : ℝ) * ∑ r : Fin m, c r * (vs r i : ℝ) * (vs r j : ℝ) := by
      rw [h, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  have hoff_sym : ∀ (p : Fin 21) (i j : Fin 6), symPairs21 p = (i, j) → i ≠ j →
      Y j i = ∑ r : Fin m, c r * (vs r j : ℝ) * (vs r i : ℝ) := fun p i j hp hne => by
    rw [hYs i j, hoff p i j hp hne]; refine Finset.sum_congr rfl fun r _ => by ring
  ext a b
  change Y a b = ∑ r : Fin m, c r * (vs r a : ℝ) * (vs r b : ℝ)
  match a, b with
  | 0, 0 => exact hdiag 0 0 rfl
  | 0, 1 => exact hoff 1 0 1 rfl (by decide)
  | 0, 2 => exact hoff 2 0 2 rfl (by decide)
  | 0, 3 => exact hoff 3 0 3 rfl (by decide)
  | 0, 4 => exact hoff 4 0 4 rfl (by decide)
  | 0, 5 => exact hoff 5 0 5 rfl (by decide)
  | 1, 0 => exact hoff_sym 1 0 1 rfl (by decide)
  | 1, 1 => exact hdiag 6 1 rfl
  | 1, 2 => exact hoff 7 1 2 rfl (by decide)
  | 1, 3 => exact hoff 8 1 3 rfl (by decide)
  | 1, 4 => exact hoff 9 1 4 rfl (by decide)
  | 1, 5 => exact hoff 10 1 5 rfl (by decide)
  | 2, 0 => exact hoff_sym 2 0 2 rfl (by decide)
  | 2, 1 => exact hoff_sym 7 1 2 rfl (by decide)
  | 2, 2 => exact hdiag 11 2 rfl
  | 2, 3 => exact hoff 12 2 3 rfl (by decide)
  | 2, 4 => exact hoff 13 2 4 rfl (by decide)
  | 2, 5 => exact hoff 14 2 5 rfl (by decide)
  | 3, 0 => exact hoff_sym 3 0 3 rfl (by decide)
  | 3, 1 => exact hoff_sym 8 1 3 rfl (by decide)
  | 3, 2 => exact hoff_sym 12 2 3 rfl (by decide)
  | 3, 3 => exact hdiag 15 3 rfl
  | 3, 4 => exact hoff 16 3 4 rfl (by decide)
  | 3, 5 => exact hoff 17 3 5 rfl (by decide)
  | 4, 0 => exact hoff_sym 4 0 4 rfl (by decide)
  | 4, 1 => exact hoff_sym 9 1 4 rfl (by decide)
  | 4, 2 => exact hoff_sym 13 2 4 rfl (by decide)
  | 4, 3 => exact hoff_sym 16 3 4 rfl (by decide)
  | 4, 4 => exact hdiag 18 4 rfl
  | 4, 5 => exact hoff 19 4 5 rfl (by decide)
  | 5, 0 => exact hoff_sym 5 0 5 rfl (by decide)
  | 5, 1 => exact hoff_sym 10 1 5 rfl (by decide)
  | 5, 2 => exact hoff_sym 14 2 5 rfl (by decide)
  | 5, 3 => exact hoff_sym 17 3 5 rfl (by decide)
  | 5, 4 => exact hoff_sym 19 4 5 rfl (by decide)
  | 5, 5 => exact hdiag 20 5 rfl

/-- Reduction from scaled `det ≥ c` to the exact `BasisQRBridge` upper-triangular Hermite bound! -/
theorem upperTriangular_of_scaled_det_ge {d : Nat} (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (hscaled : ∀ R_s Q_s : Matrix (Fin d) (Fin d) ℝ,
      R_s * Q_s = 1 →
      (∀ v : Fin d → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin d, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2) →
      c ≤ R_s.det ^ 2)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hR_ut : R.IsUpperTriangular) (hR_pos : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (c ^ (-(1 : ℝ) / (d : ℝ))) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hR_det : R.det = ∏ i : Fin d, R i i := Matrix.det_of_isUpperTriangular hR_ut
  have hR_det_pos : 0 < R.det := hR_det ▸ Finset.prod_pos fun i _ => hR_pos i
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det_pos.ne'
  let Q : Matrix (Fin d) (Fin d) ℝ := R⁻¹
  have hRQ : R * Q = 1 := Matrix.mul_nonsing_inv R hR_unit
  obtain ⟨v0, hv0_ne, hv0_pos, hv0_min⟩ := exists_shortest_int_vec hd R Q hRQ
  let lam1 : ℝ := ∑ i : Fin d, (R.mulVec (fun j => (v0 j : ℝ)) i) ^ 2
  let t : ℝ := Real.sqrt lam1
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hv0_pos
  have ht_sq : t ^ 2 = lam1 := Real.sq_sqrt hv0_pos.le
  let R_s : Matrix (Fin d) (Fin d) ℝ := t⁻¹ • R
  let Q_s : Matrix (Fin d) (Fin d) ℝ := t • Q
  have hRQ_s : R_s * Q_s = 1 := by
    dsimp only [R_s, Q_s]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, hRQ]
  have hmin_s : ∀ v : Fin d → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin d, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    intro v hv_ne
    have hscale : ∑ i : Fin d, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2 =
        (lam1)⁻¹ * ∑ i : Fin d, (R.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hmv : R_s.mulVec (fun j => (v j : ℝ)) i = t⁻¹ * R.mulVec (fun j => (v j : ℝ)) i := by
        dsimp only [R_s]; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hmv, mul_pow, inv_pow, ht_sq]
    rw [hscale, inv_mul_eq_div, one_le_div hv0_pos]
    exact hv0_min v hv_ne
  have hdet_ge := hscaled R_s Q_s hRQ_s hmin_s
  have hRs_det2 : R_s.det ^ 2 = (lam1)⁻¹ ^ d * R.det ^ 2 := by
    dsimp only [R_s]; rw [Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, inv_pow, ht_sq]
  rw [hRs_det2, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hv0_pos d)] at hdet_ge
  have hlam_pow : lam1 ^ d ≤ c⁻¹ * (∏ i : Fin d, R i i ^ 2) := by
    have h1 : lam1 ^ d ≤ R.det ^ 2 / c := (le_div_iff₀ hc).mpr (by linarith only [hdet_ge])
    rw [hR_det, ← Finset.prod_pow, div_eq_inv_mul] at h1; exact h1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrpow := Real.rpow_le_rpow (pow_nonneg hv0_pos.le d) hlam_pow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ))
  have hlhs : (lam1 ^ d) ^ ((1 : ℝ) / (d : ℝ)) = lam1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hrhs : (c⁻¹ * ∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) =
      c ^ (-(1 : ℝ) / (d : ℝ)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (Finset.prod_nonneg fun _ _ => sq_nonneg _),
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_div]
  rw [hlhs, hrhs] at hrpow
  refine ⟨v0, hv0_ne, ?_⟩
  have hsum_eq : ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v0 j : ℝ)) ^ 2 = lam1 := by
    dsimp only [lam1]; refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [Finset.mem_Ici, not_le] at hj; rw [hR_ut hj, zero_mul]
  rwa [hsum_eq]

end HermiteSVP.Bkz.VoronoiExact6Forms
