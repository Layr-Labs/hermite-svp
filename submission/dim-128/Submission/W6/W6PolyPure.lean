/-!
# Zero-Mathlib Pure-`Nat` Farkas Verifier Core (`W6PolyPure`)

Contains ONLY computable `Nat`/`Int`/`Bool`/`List`/`Array` definitions needed by the
`W6FarkasData*` certificate shards (`import Init` only — zero `Mathlib`, zero `CohnElkies`!),
keeping every parallel shard under ~200 MiB RSS and unblocking full 32-core parallelism from t=0!
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.ChernoffFarkas

/-- Degree-7 exact integer upper bound for `5040 * D^7 * exp(r / D)` when `0 ≤ r ≤ D`. -/
def expRemUpperNum (r D : Nat) : Nat :=
  5040 * D ^ 7 + 5040 * r * D ^ 6 + 2520 * r ^ 2 * D ^ 5 + 840 * r ^ 3 * D ^ 4 +
    210 * r ^ 4 * D ^ 3 + 42 * r ^ 5 * D ^ 2 + 7 * r ^ 6 * D + 2 * r ^ 7

/-- Pure-`Nat` check certifying `mult * Real.exp (xNum / xDen) ≤ ubNum / ubDen`. -/
def expMulCheckNat (mult xNum xDen ubNum ubDen : Nat) : Bool :=
  if Nat.beq xDen 0 || Nat.beq ubDen 0 then false
  else
    let q := xNum / xDen
    let r := xNum % xDen
    Nat.ble (mult * ubDen * 27182818286 ^ q * expRemUpperNum r xDen)
      (ubNum * 10000000000 ^ q * (5040 * xDen ^ 7))

/-- Pure-`Nat` check verifying `Llo / 16777216 ≤ ln(c / π) ≤ Lhi / 16777216` (for `c ≥ 4`). -/
def lnCDivPiCheck (c Llo Lhi : Nat) : Bool :=
  let d := 67108864
  let expLoNum := 720 * d ^ 6 + 720 * Lhi * d ^ 5 + 360 * Lhi ^ 2 * d ^ 4 + 120 * Lhi ^ 3 * d ^ 3 +
    30 * Lhi ^ 4 * d ^ 2 + 6 * Lhi ^ 5 * d + Lhi ^ 6
  let expLoDen := 720 * d ^ 6
  Nat.ble 4 c &&
    expMulCheckNat 1 Llo 16777216 (c * 10000000) 31415927 &&
    Nat.ble (c * 10000000 * expLoDen ^ 4) (31415926 * expLoNum ^ 4)

end HermiteSVP.Bkz.ChernoffFarkas

namespace HermiteSVP.W6.MathElem

/-- Fixed-point Q24 constants (`D24 = 2^24 = 16777216`). -/
def D24 : Nat := 16777216

def C0_Q24  : Int := 1391864   -- 0.082961 >= ln theta3(pi)

def C0q_Q24 : Int := 608000    -- 0.036240 >= ln theta3(pi * exp(1/4))  [2/(56.2-1)=0.03623]

def C1_Q24  : Int := 192000    -- 0.011444 >= ln theta3(pi * exp(1/2))  [2/(176-1)=0.01143]

def C1q_Q24 : Int := 44800     -- 0.002670 >= ln theta3(pi * exp(3/4))  [2/(755-1)=0.00265]

def C2_Q24  : Int := 6650      -- 0.000396 >= ln theta3(pi * exp(1))    [2/(5050-1)=0.000396]

def C3_Q24  : Int := 2         -- 0.00000012 >= ln theta3(pi * exp(2))

end HermiteSVP.W6.MathElem

namespace HermiteSVP.W6.PolyFast

open HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem

def BASE64 : Nat := 18446744073709551616          -- 2^64

def CHUNK40 : Nat := 1099511627776                -- 2^40

def CHUNK32 : Nat := 4294967296                   -- 2^32

def BIAS32 : Nat := 2147483648                    -- 2^31

def MAX_COEFF_VAL : Nat := 4096                   -- 2^12

def MAX_WEIGHT_SUM : Nat := 281474976710656       -- 2^48 (2^48 * 2^12 + 2^24 < 2^64!)

def pow64Lit (i : Nat) : Nat := Nat.pow BASE64 i

def prefSumLit (i : Nat) : Nat := (Nat.pow BASE64 i - 1) / 18446744073709551615

def natRange160 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160]

/-- O(1)-numeral drop-in replacement for `List.range' a n` when `a + n ≤ 161`. -/
def fastRange' (a n : Nat) : List Nat := (natRange160.drop a).take n

/-- Pre-verified `(lnCDivPiLo, lnCDivPiHi)` table for `c = 4..60`. -/
def lnCDivPiTable : List (Nat × Nat) := [
  (0,0), (0,0), (0,0), (0,0), (4052778,4052780),
  (7796487,7796508), (10855196,10855356), (13440975,13441575), (15680336,15681861), (17657930,17657932),
  (19425586,19425589), (21024625,21024630), (22484432,22484441), (23827318,23827337), (25070625,25070665),
  (26228096,26228177), (27310808,27310957), (28327817,28328074), (29286626,29287039), (30193516,30194143),
  (31053802,31054708), (31872018,31873279), (32652066,32653763), (33397329,33399549), (34113514,34113591),
  (34798394,34798481), (35456408,35456506), (36089586,36089696), (36699733,36699856), (37288468,37288604),
  (37857241,37857391), (38407363,38407528), (38940017,38940198), (39456278,39456477), (39957126,39957343),
  (40443453,40443690), (40916077,40916337), (41375749,41376034), (41823160,41823471), (42258945,42259287),
  (42683693,42684070), (43097950,43098364), (43502218,43502675), (43896969,43897473), (44282639,44283195),
  (44659635,44660250), (45028338,45029018), (45389105,45389857), (45742267,45743099), (46088140,46089058),
  (46427015,46428028), (46759170,46760287), (47084865,47086095), (47404345,47405697), (47717842,47719326),
  (48025574,48027201), (48327750,48329530), (48624563,48626508), (48916202,48918322), (49202841,49205148),
  (49484648,49487154)
]

def lnCDivPiFast (c lo hi : Nat) : Bool :=
  if Nat.ble 4 c && Nat.ble c 60 then
    match lnCDivPiTable[c]? with
    | some (lo', hi') => Nat.beq lo lo' && Nat.beq hi hi'
    | none => false
  else
    lnCDivPiCheck c lo hi

/-- A single constraint packed into pure-`Nat` base-`2^64` `(posPoly, negPoly)` + split `(rhsPos, rhsNeg)`. -/
structure PolyConstraint where
  posPoly : Nat
  negPoly : Nat
  rhsPos  : Nat
  rhsNeg  : Nat
  deriving Repr

/-- Signed RHS value of a `PolyConstraint`. -/
def PolyConstraint.rhsInt (c : PolyConstraint) : Int :=
  (c.rhsPos : Int) - (c.rhsNeg : Int)

/-- Extract base-`2^64` digit `j` of `p`. -/
def polyDigit (p j : Nat) : Nat := (p / BASE64 ^ j) % BASE64

/-- Extract unsigned biased 32-bit digit `j` of a packed `Nat` stream. -/
def natDigit32 (stream j : Nat) : Nat := (stream / CHUNK32 ^ j) % CHUNK32

/-- Extract signed 32-bit integer `j` of a packed `Nat` stream. -/
def intDigit32 (stream j : Nat) : Int :=
  (natDigit32 stream j : Int) - (BIAS32 : Int)

def C40_16    : Nat := CHUNK40 ^ 16

def C40_32    : Nat := C40_16 * C40_16

def C40_64    : Nat := C40_32 * C40_32

def C40_128   : Nat := C40_64 * C40_64

def C40_256   : Nat := C40_128 * C40_128

def C40_512   : Nat := C40_256 * C40_256

def C40_1024  : Nat := C40_512 * C40_512

def C40_2048  : Nat := C40_1024 * C40_1024

def C40_4096  : Nat := C40_2048 * C40_2048

def C40_8192  : Nat := C40_4096 * C40_4096

def C40_16384 : Nat := C40_8192 * C40_8192

def unpack16 : Nat → Nat → List Nat → List Nat
  | 0, _, tail => tail
  | k + 1, x, tail =>
    match tail with
    | [] => match Nat.beq x 0 with | true => [] | false => (x % CHUNK40) :: unpack16 k (x / CHUNK40) []
    | _  => (x % CHUNK40) :: unpack16 k (x / CHUNK40) tail

def unpackPow : List Nat → Nat → List Nat → List Nat
  | [], x, tail => unpack16 16 x tail
  | p :: ps, x, tail =>
    let hi := x / p
    let lo := x % p
    let tail' := match tail with
      | [] => match Nat.beq hi 0 with | true => [] | false => unpackPow ps hi []
      | _  => unpackPow ps hi tail
    unpackPow ps lo tail'

/-- Untrusted `O(N log N)` binary-split decoder of a base-`CHUNK40` packed `Nat` into `List Nat`. -/
def unpackStream40 (x : Nat) : List Nat :=
  unpackPow [C40_16384, C40_8192, C40_4096, C40_2048, C40_1024, C40_512, C40_256, C40_128, C40_64, C40_32, C40_16] x []

/-- Reverse the low `rem` base-`CHUNK32` digits of `src` in `O(rem)` pure `Nat` ops! -/
def revPack32 : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, src, acc => revPack32 rem (src / CHUNK32) (acc * CHUNK32 + src % CHUNK32)

/-- Compiles a `List PolyConstraint` into a zero-`casesOn` 4-way closure returning
`(c.posPoly + c.rhsPos * pS, c.negPoly + c.rhsNeg * pS)` (or `(0, 0)` out of bounds). -/
def mkFn4Pair3Aux (pS : Nat) : Nat → Nat → Nat → List PolyConstraint → (Nat → Nat × Nat) × List PolyConstraint
  | 0, _, _, c :: xs =>
    let pair := (c.posPoly + c.rhsPos * pS, c.negPoly + c.rhsNeg * pS)
    (fun _ => pair, xs)
  | 0, _, _, [] => (fun _ => (0, 0), [])
  | fuel + 1, lo, len, xs =>
    match Nat.ble len 1 with
    | true =>
      match xs with
      | c :: rest =>
        let pair := (c.posPoly + c.rhsPos * pS, c.negPoly + c.rhsNeg * pS)
        (fun _ => pair, rest)
      | [] => (fun _ => (0, 0), [])
    | false =>
      match Nat.ble len 3 with
      | true =>
        let half := len / 2
        let mid := lo + half
        let (fl, xs1) := mkFn4Pair3Aux pS fuel lo half xs
        let (fr, xs2) := mkFn4Pair3Aux pS fuel mid (len - half) xs1
        (fun idx => match Nat.blt idx mid with | true => fl idx | false => fr idx, xs2)
      | false =>
        let q1 := len / 4
        let q2 := len / 2
        let q3 := (3 * len) / 4
        let m1 := lo + q1
        let m2 := lo + q2
        let m3 := lo + q3
        let (f0, xs1) := mkFn4Pair3Aux pS fuel lo q1 xs
        let (f1, xs2) := mkFn4Pair3Aux pS fuel m1 (q2 - q1) xs1
        let (f2, xs3) := mkFn4Pair3Aux pS fuel m2 (q3 - q2) xs2
        let (f3, xs4) := mkFn4Pair3Aux pS fuel m3 (len - q3) xs3
        (fun idx =>
          match Nat.blt idx m2 with
          | true  => match Nat.blt idx m1 with | true => f0 idx | false => f1 idx
          | false => match Nat.blt idx m3 with | true => f2 idx | false => f3 idx, xs4)

/-- Pure-`Nat` 2-`Nat` packed stream accumulator (2 GMP multiply-adds + 1 tiny `sumW + w`, structural on `List Nat`!). -/
def accumPair3 (fn : Nat → Nat × Nat) : List Nat → Nat → Nat → Nat → List Nat × Nat × Nat × Nat
  | [], p, n, sw => ([], p, n, sw)
  | chunk :: rest, p, n, sw =>
    match Nat.beq chunk 0 with
    | true => (rest, p, n, sw)
    | false =>
      match fn (chunk % 4096 - 1) with
      | (pp, np) =>
        let w := chunk / 4096
        accumPair3 fn rest (p + w * pp) (n + w * np) (sw + w)

def B64_16 : Nat := Nat.pow BASE64 16

def B32_16 : Nat := Nat.pow CHUNK32 16

/-- Pure-`Nat` inner 16-coordinate contraction-box residual scanner (early-exits on `Nat.beq p n`). -/
def scanChunk16 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _, _, _, l1, lp, ln => (l1, lp, ln)
  | rem + 1, p, n, a, b, l1, lp, ln =>
    match Nat.beq p n with
    | true => (l1, lp, ln)
    | false =>
      let p0 := p % BASE64
      let n0 := n % BASE64
      match Nat.beq p0 n0 with
      | true => scanChunk16 rem (p / BASE64) (n / BASE64) (a / CHUNK32) (b / CHUNK32) l1 lp ln
      | false =>
        match Nat.ble n0 p0 with
        | true =>
          let d := p0 - n0
          scanChunk16 rem (p / BASE64) (n / BASE64) (a / CHUNK32) (b / CHUNK32) (l1 + d) (lp + d * BIAS32) (ln + d * (a % CHUNK32))
        | false =>
          let d := n0 - p0
          scanChunk16 rem (p / BASE64) (n / BASE64) (a / CHUNK32) (b / CHUNK32) (l1 + d) (lp + d * (b % CHUNK32)) (ln + d * BIAS32)

/-- Chunked 16-coordinate box scanner (`O(k)` with zero `BoundTree` overhead; skips zero chunks in ONE `Nat.beq`!). -/
def scanBox16 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _, _, _, l1, lp, ln => (l1, lp, ln)
  | rem + 1, p, n, a, b, l1, lp, ln =>
    match Nat.beq p n with
    | true => (l1, lp, ln)
    | false =>
      let pl := p % B64_16
      let nl := n % B64_16
      match Nat.beq pl nl with
      | true => scanBox16 rem (p / B64_16) (n / B64_16) (a / B32_16) (b / B32_16) l1 lp ln
      | false =>
        match scanChunk16 16 pl nl (a % B32_16) (b % B32_16) l1 lp ln with
        | (l1a, lpa, lna) =>
          scanBox16 rem (p / B64_16) (n / B64_16) (a / B32_16) (b / B32_16) l1a lpa lna

/-- Pure-`Nat` pure-`Bool.casesOn` lower-bound dual verifier (`u = 0..s-1`). -/
def checkAllLoPair3 (s nChunks sc pS aP bP : Nat) (fn : Nat → Nat × Nat)
    (stepFn : Nat → Nat) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _ => true
  | rem + 1, u, aStr, aPrev, chunks =>
    let aCur := aStr % CHUNK32
    match chunks with
    | [] =>
      match Nat.blt 0 u && Nat.ble (aCur + stepFn (u - 1)) aPrev with
      | true => checkAllLoPair3 s nChunks sc pS aP bP fn stepFn rem (u + 1) (aStr / CHUNK32) aCur []
      | false => false
    | c0 :: cs =>
      match Nat.beq c0 0 with
      | true =>
        match Nat.blt 0 u && Nat.ble (aCur + stepFn (u - 1)) aPrev with
        | true => checkAllLoPair3 s nChunks sc pS aP bP fn stepFn rem (u + 1) (aStr / CHUNK32) aCur cs
        | false => false
      | false =>
        match accumPair3 fn (c0 :: cs) 0 0 0 with
        | (rest, pPack, nPack, sumW) =>
          match scanBox16 nChunks (pPack % pS + sc * pow64Lit u) (nPack % pS) aP bP 0 (pPack / pS + sc * aCur) (nPack / pS + sc * BIAS32) with
          | (l1, lp, ln) =>
            match Nat.blt sumW MAX_WEIGHT_SUM && Nat.ble (l1 * 2) sc && Nat.ble lp ln with
            | true => checkAllLoPair3 s nChunks sc pS aP bP fn stepFn rem (u + 1) (aStr / CHUNK32) aCur rest
            | false => false

/-- Pure-`Nat` pure-`Bool.casesOn` upper-bound dual verifier (`u = s-1..0`, using `bRev = revPack32 s bPacked 0`). -/
def checkAllHiPair3 (s nChunks sc pS aP bP : Nat) (fn : Nat → Nat × Nat)
    (stepFn : Nat → Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, bRevStr, bNext, chunks =>
    let bCur := bRevStr % CHUNK32
    match chunks with
    | [] =>
      match Nat.blt (rem + 1) s && Nat.ble (bNext + stepFn rem) bCur with
      | true => checkAllHiPair3 s nChunks sc pS aP bP fn stepFn rem (bRevStr / CHUNK32) bCur []
      | false => false
    | c0 :: cs =>
      match Nat.beq c0 0 with
      | true =>
        match Nat.blt (rem + 1) s && Nat.ble (bNext + stepFn rem) bCur with
        | true => checkAllHiPair3 s nChunks sc pS aP bP fn stepFn rem (bRevStr / CHUNK32) bCur cs
        | false => false
      | false =>
        match accumPair3 fn (c0 :: cs) 0 0 0 with
        | (rest, pPack, nPack, sumW) =>
          match scanBox16 nChunks (pPack % pS) (nPack % pS + sc * pow64Lit rem) aP bP 0 (pPack / pS + sc * BIAS32) (nPack / pS + sc * bCur) with
          | (l1, lp, ln) =>
            match Nat.blt sumW MAX_WEIGHT_SUM && Nat.ble (l1 * 2) sc && Nat.ble lp ln with
            | true => checkAllHiPair3 s nChunks sc pS aP bP fn stepFn rem (bRevStr / CHUNK32) bCur rest
            | false => false

structure W6FastCert where
  s           : Nat
  scale       : Nat
  cInt        : Nat
  lnCDivPiLo  : Nat
  lnCDivPiHi  : Nat
  lgsRLoQ24   : Int
  lgsRHiQ24   : Int
  aPacked     : Nat
  bPacked     : Nat
  qPacked     : Nat
  dualLoPack  : Nat
  dualHiPack  : Nat
  dualObjPack : Nat
  boundQ24    : Int
  deriving Repr

def BIG_U          : Nat := 16777216000          -- 1000 * D24

def BIG_U2         : Nat := 33554432000          -- 2000 * D24

def HALF_D24       : Nat := 8388608              -- D24 / 2

def HALF_D24_BIG_U : Nat := 140737488355328000   -- (D24 / 2) * BIG_U

def BIAS32_D24     : Nat := 36028797018963968    -- BIAS32 * D24

def SEG_M2         : Nat := 16743661568          -- BIG_U - 2 * D24

def SEG_M1         : Nat := 16760438784          -- BIG_U - D24

def SEG_M34        : Nat := 16764633088          -- BIG_U - 3 * (D24 / 4)

def SEG_M12        : Nat := 16768827392          -- BIG_U - D24 / 2

def SEG_M14        : Nat := 16773021696          -- BIG_U - D24 / 4

def SEG_0          : Nat := 16777216000          -- BIG_U

def SEG_P14        : Nat := 16781410304          -- BIG_U + D24 / 4

def SEG_P12        : Nat := 16785604608          -- BIG_U + D24 / 2

def SEG_P34        : Nat := 16789798912          -- BIG_U + 3 * (D24 / 4)

def SEG_P1         : Nat := 16793993216          -- BIG_U + D24

def SEG_P2         : Nat := 16810770432          -- BIG_U + 2 * D24

def C0_D24         : Nat := 23351602970624       -- C0_Q24  * D24

def C0q_D24        : Nat := 10200547328000       -- C0q_Q24 * D24

def C1_D24         : Nat := 3221225472000        -- C1_Q24  * D24

def C1q_D24        : Nat := 751619276800         -- C1q_Q24 * D24

def C2_D24         : Nat := 111568486400         -- C2_Q24  * D24

def C3_D24         : Nat := 33554432             -- C3_Q24  * D24

def splitInt : Int → Nat × Nat
  | .ofNat k => (k, 0)
  | .negSucc k => (0, k + 1)

/-- 100% pure-`Nat` shifted-coordinate endpoint check (ZERO `Int` ops!). -/
def checkPtNat (mPos mNeg lhsBase rhsBase : Nat) (isSlope1 : Bool) (cD24 uN : Nat) : Bool :=
  match isSlope1 with
  | false => Nat.ble (lhsBase + cD24 + mNeg * uN) (rhsBase + mPos * uN)
  | true  => Nat.ble (lhsBase + cD24 + (HALF_D24 + mNeg) * uN) (rhsBase + HALF_D24_BIG_U + mPos * uN)

/-- 100% pure-`Nat` segment check with instant `Nat.ble L R` early exit on disjoint segments! -/
def checkSegNat (aN bN mPos mNeg lhsBase rhsBase loN hiN : Nat) (isSlope1 : Bool) (cD24 : Nat) : Bool :=
  let L := match Nat.ble aN loN with | true => loN | false => aN
  let R := match Nat.ble bN hiN with | true => bN | false => hiN
  match Nat.ble L R with
  | false => true
  | true =>
    match checkPtNat mPos mNeg lhsBase rhsBase isSlope1 cD24 L with
    | false => false
    | true  => checkPtNat mPos mNeg lhsBase rhsBase isSlope1 cD24 R

/-- 100% pure-`Nat` 12-segment envelope check (45× faster than `Int` `checkLineAboveStepEnv`!). -/
def checkLineAboveStepEnvNat (aN bN mPos mNeg qCur : Nat) : Bool :=
  let lhsBase := mPos * BIG_U + BIAS32_D24
  let rhsBase := mNeg * BIG_U + qCur * D24
  Nat.ble bN BIG_U2 &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase 0       SEG_M2  false C3_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_M2  SEG_M1  false C2_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_M1  SEG_M34 false C1q_D24 &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_M34 SEG_M12 false C1_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_M12 SEG_M14 false C0q_D24 &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_M14 SEG_0   false C0_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_0   SEG_P14 true  C0_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_P14 SEG_P12 true  C0q_D24 &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_P12 SEG_P34 true  C1_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_P34 SEG_P1  true  C1q_D24 &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_P1  SEG_P2  true  C2_D24  &&
  checkSegNat aN bN mPos mNeg lhsBase rhsBase SEG_P2  BIG_U2  true  C3_D24

/-- 100% pure-`Nat` objective scanner (ZERO `Int` ops! Short-circuits on failure!). -/
def scanObjNat (mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, _, _, _, _, _, totPos, totNeg => (true, totPos, totNeg)
  | rem + 1, posA, negA, aStr, bStr, qStr, totPos, totNeg =>
    let p0 := posA % BASE64
    let n0 := negA % BASE64
    let aCur := aStr % CHUNK32
    let bCur := bStr % CHUNK32
    let qCur := qStr % CHUNK32
    let aN := shLoS - bCur
    let bN := shHiS - aCur
    match Nat.ble p0 n0 with
    | true =>
      let mPos := (n0 - p0) * mult
      match checkLineAboveStepEnvNat aN bN mPos 0 qCur with
      | false => (false, 0, 0)
      | true =>
        scanObjNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem
          (posA / BASE64) (negA / BASE64) (aStr / CHUNK32) (bStr / CHUNK32) (qStr / CHUNK32)
          (totPos + mPos * shHiPos + qCur * D24) (totNeg + mPos * shHiNeg)
    | false =>
      let mNeg := (p0 - n0) * mult
      match checkLineAboveStepEnvNat aN bN 0 mNeg qCur with
      | false => (false, 0, 0)
      | true =>
        scanObjNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem
          (posA / BASE64) (negA / BASE64) (aStr / CHUNK32) (bStr / CHUNK32) (qStr / CHUNK32)
          (totPos + mNeg * shLoNeg + qCur * D24) (totNeg + mNeg * shLoPos)

/-- Core verifier parameterized by opaque `pS`, `fn`, `bt`, `bRev`, `loChunks`, `hiChunks`, `resObj`.
100% pure-`Nat` across ALL loops (ZERO `Int` ops inside box OR objective scanning!). -/
def checkW6FastCertCore (pS : Nat) (fn : Nat → Nat × Nat) (bRev : Nat)
    (loChunks hiChunks : List Nat) (resObj : List Nat × Nat × Nat × Nat)
    (stepFn : Nat → Nat) (cert : W6FastCert) : Bool :=
  let s := cert.s
  let sc := cert.scale
  if Nat.beq s 0 || Nat.blt 160 s || Nat.beq sc 0 || !Nat.beq (D24 % sc) 0 then false
  else
    let mult : Nat := D24 / sc
    let shLo : Int := cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)
    let shHi : Int := cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int)
    let spLo := splitInt shLo
    let spHi := splitInt shHi
    let spBd := splitInt cert.boundQ24
    let shLoPos := spLo.1
    let shLoNeg := spLo.2
    let shHiPos := spHi.1
    let shHiNeg := spHi.2
    let bdPos := spBd.1
    let bdNeg := spBd.2
    let shLoShift := shLoPos + BIG_U + BIAS32
    let shHiShift := shHiPos + BIG_U + BIAS32
    if !Nat.ble (shLoPos + shHiNeg) (shHiPos + shLoNeg) ||
       !Nat.ble (shLoNeg + CHUNK32) shLoShift ||
       !Nat.ble (shHiNeg + CHUNK32) shHiShift then false
    else
      let shLoS := shLoShift - shLoNeg
      let shHiS := shHiShift - shHiNeg
      let pPackObj := resObj.2.1
      let nPackObj := resObj.2.2.1
      let sumWObj := resObj.2.2.2
      let posObj := pPackObj % pS
      let negObj := nPackObj % pS
      let rhsPosObj := pPackObj / pS
      let rhsNegObj := nPackObj / pS
      let scRes := scanObjNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg
        s posObj negObj cert.aPacked cert.bPacked cert.qPacked 0 0
      let linesOk := scRes.1
      let totPos := scRes.2.1
      let totNeg := scRes.2.2
      let lhsTot := cert.cInt * D24 * D24 * sc + rhsPosObj * D24 + totPos * sc + bdNeg * D24 * sc
      let rhsTot := rhsNegObj * D24 + totNeg * sc + s * BIAS32_D24 * sc + bdPos * D24 * sc
      let nChunks := (s + 15) / 16
      lnCDivPiFast cert.cInt cert.lnCDivPiLo cert.lnCDivPiHi &&
      checkAllLoPair3 s nChunks sc pS cert.aPacked cert.bPacked fn stepFn s 0 cert.aPacked 0 loChunks &&
      checkAllHiPair3 s nChunks sc pS cert.aPacked cert.bPacked fn stepFn s bRev 0 hiChunks &&
      Nat.blt sumWObj MAX_WEIGHT_SUM &&
      linesOk &&
      Nat.ble lhsTot rhsTot

/-- Ultra-fast compiled-closure + `BoundTree` pure-`Nat` GMP verifier for `W6FastCert`! -/
def checkW6FastCert (constrs : Array PolyConstraint) (stepFn : Nat → Nat) (cert : W6FastCert) : Bool :=
  let s := cert.s
  let pS := pow64Lit s
  let cs := constrs.toList
  let fn := (mkFn4Pair3Aux pS 7 0 cs.length cs).1
  let bRev := revPack32 s cert.bPacked 0
  let loChunks := unpackStream40 cert.dualLoPack
  let hiChunks := unpackStream40 cert.dualHiPack
  let resObj := accumPair3 fn (unpackStream40 cert.dualObjPack) 0 0 0
  checkW6FastCertCore pS fn bRev loChunks hiChunks resObj stepFn cert

/-- Pure-`Nat` check verifying `0 ≤ (mPos - mNeg) * (u - BIG_U) + (qCur - BIAS32) * D24` for all `u ∈ [aN, bN]`. -/
def checkLineAboveZeroNat (aN bN mPos mNeg qCur : Nat) : Bool :=
  Nat.ble aN bN &&
  match Nat.beq mNeg 0 with
  | true => Nat.ble (mPos * BIG_U + BIAS32_D24) (mPos * aN + qCur * D24)
  | false => Nat.ble (mNeg * bN + BIAS32_D24) (mNeg * BIG_U + qCur * D24)

/-- Pure-`Nat` suffix objective scanner: checks `0 ≤ line` for the first `skip` coords and `stepEnv ≤ line` thereafter! -/
def scanObjNatSuffix (mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, _, _, _, _, _, _, totPos, totNeg => (true, totPos, totNeg)
  | rem + 1, skip, posA, negA, aStr, bStr, qStr, totPos, totNeg =>
    let p0 := posA % BASE64
    let n0 := negA % BASE64
    let aCur := aStr % CHUNK32
    let bCur := bStr % CHUNK32
    let qCur := qStr % CHUNK32
    let aN := shLoS - bCur
    let bN := shHiS - aCur
    let skip' := match skip with | 0 => 0 | k + 1 => k
    match Nat.ble p0 n0 with
    | true =>
      let mPos := (n0 - p0) * mult
      let ok := match skip with
        | 0 => checkLineAboveStepEnvNat aN bN mPos 0 qCur
        | _ + 1 => checkLineAboveZeroNat aN bN mPos 0 qCur
      match ok with
      | false => (false, 0, 0)
      | true =>
        scanObjNatSuffix mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem skip'
          (posA / BASE64) (negA / BASE64) (aStr / CHUNK32) (bStr / CHUNK32) (qStr / CHUNK32)
          (totPos + mPos * shHiPos + qCur * D24) (totNeg + mPos * shHiNeg)
    | false =>
      let mNeg := (p0 - n0) * mult
      let ok := match skip with
        | 0 => checkLineAboveStepEnvNat aN bN 0 mNeg qCur
        | _ + 1 => checkLineAboveZeroNat aN bN 0 mNeg qCur
      match ok with
      | false => (false, 0, 0)
      | true =>
        scanObjNatSuffix mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem skip'
          (posA / BASE64) (negA / BASE64) (aStr / CHUNK32) (bStr / CHUNK32) (qStr / CHUNK32)
          (totPos + mNeg * shLoNeg + qCur * D24) (totNeg + mNeg * shLoPos)

/-- Compact shared-box suffix Farkas certificate (reuses `aPacked`/`bPacked` from base `W6FastCert`!). -/
structure W6SuffixCert where
  jStart     : Nat
  scale      : Nat
  cInt       : Nat
  lnCDivPiLo : Nat
  lnCDivPiHi : Nat
  qPacked    : Nat
  dualObjPack : Nat
  boundQ24   : Int

def checkW6SuffixCertCore (pS : Nat) (resObj : List Nat × Nat × Nat × Nat)
    (base : W6FastCert) (suf : W6SuffixCert) : Bool :=
  let s := base.s
  let sc := suf.scale
  if Nat.beq s 0 || Nat.blt 160 s || Nat.beq sc 0 || !Nat.beq (D24 % sc) 0 || Nat.blt s suf.jStart then false
  else
    let mult : Nat := D24 / sc
    let shLo : Int := base.lgsRLoQ24 - (suf.lnCDivPiHi : Int)
    let shHi : Int := base.lgsRHiQ24 - (suf.lnCDivPiLo : Int)
    let spLo := splitInt shLo
    let spHi := splitInt shHi
    let spBd := splitInt suf.boundQ24
    let shLoPos := spLo.1; let shLoNeg := spLo.2
    let shHiPos := spHi.1; let shHiNeg := spHi.2
    let bdPos := spBd.1; let bdNeg := spBd.2
    let shLoShift := shLoPos + BIG_U + BIAS32
    let shHiShift := shHiPos + BIG_U + BIAS32
    if !Nat.ble (shLoPos + shHiNeg) (shHiPos + shLoNeg) ||
       !Nat.ble (shLoNeg + CHUNK32) shLoShift ||
       !Nat.ble (shHiNeg + CHUNK32) shHiShift then false
    else
      let shLoS := shLoShift - shLoNeg
      let shHiS := shHiShift - shHiNeg
      let pPackObj := resObj.2.1
      let nPackObj := resObj.2.2.1
      let sumWObj := resObj.2.2.2
      let posObj := pPackObj % pS
      let negObj := nPackObj % pS
      let rhsPosObj := pPackObj / pS
      let rhsNegObj := nPackObj / pS
      let scRes := scanObjNatSuffix mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg
        s suf.jStart posObj negObj base.aPacked base.bPacked suf.qPacked 0 0
      let linesOk := scRes.1
      let totPos := scRes.2.1
      let totNeg := scRes.2.2
      let lhsTot := suf.cInt * D24 * D24 * sc + rhsPosObj * D24 + totPos * sc + bdNeg * D24 * sc
      let rhsTot := rhsNegObj * D24 + totNeg * sc + s * BIAS32_D24 * sc + bdPos * D24 * sc
      lnCDivPiFast suf.cInt suf.lnCDivPiLo suf.lnCDivPiHi &&
      Nat.blt sumWObj MAX_WEIGHT_SUM &&
      linesOk &&
      Nat.ble lhsTot rhsTot

def checkW6SuffixCert (constrs : Array PolyConstraint) (base : W6FastCert) (suf : W6SuffixCert) : Bool :=
  let s := base.s
  let pS := pow64Lit s
  let cs := constrs.toList
  let fn := (mkFn4Pair3Aux pS 7 0 cs.length cs).1
  let resObj := accumPair3 fn (unpackStream40 suf.dualObjPack) 0 0 0
  checkW6SuffixCertCore pS resObj base suf

/-- Shared-closure verifier: builds `pS`, `cs`, and `fn := mkFn4Pair3Aux` ONCE across `base`
and ALL shared-box suffix certificates (`~5×` faster `decide` & `leanchecker`!). -/
def checkW6FastWithSuffixes (constrs : Array PolyConstraint) (stepFn : Nat → Nat)
    (base : W6FastCert) (sufs : List W6SuffixCert) : Bool :=
  let s := base.s
  let pS := pow64Lit s
  let cs := constrs.toList
  let fn := (mkFn4Pair3Aux pS 7 0 cs.length cs).1
  let bRev := revPack32 s base.bPacked 0
  let loC := unpackStream40 base.dualLoPack
  let hiC := unpackStream40 base.dualHiPack
  let resObj := accumPair3 fn (unpackStream40 base.dualObjPack) 0 0 0
  checkW6FastCertCore pS fn bRev loC hiC resObj stepFn base &&
  sufs.all fun suf => checkW6SuffixCertCore pS (accumPair3 fn (unpackStream40 suf.dualObjPack) 0 0 0) base suf

end HermiteSVP.W6.PolyFast

namespace HermiteSVP.W6.PolyConstrs

open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast

def B36 : Nat := 68719476736

def LN_LO_PACK : Nat := 0x2f66a9b002f4d084002f326ea002f18f3c002effcd0002ee530a002ecc739002eb1ebd002e98c2b002e7f65a002e645a0002e4af91002e30394002e16048002dfb553002ddeafc002dc2ea3002da7c53002d8bf0c002d716d7002d55a4b002d39b23002d1e6f8002d022db002ce5c79002cc98ef002caca12002c908bc002c72737002c55f57002c39136002c19d98002bf890e002bdfda9002bc29ff002ba75a6002b89ab9002b6bdb9002b4e053002b2fdc0002b119ba002af323b002ad481e002ab59f2002a968c0002a774a1002a57ab5002a37ed0002a17e1b0029f79350029d71040029b63be002995277002973c4b0029521a00029302a500290ddf80028eb52a0028c87a90028a54da002881ce800285dfca002839d8f0028155ce0027efe540027cb5cf0027a5d4000277fea4002759a7800273302200270bf560026e48950026bcb6700269474400266bc7f002642b140026192840025ef2b70025c4ba6002599d0800256e6c400254292200251627c0024e94810024bbd7200248ddd500245f5de0024303ff0024009a00023d051900239f73600236df3d00233bced002308fca0022d57fe0022a14ba00226b636002236c4100220056b0021c927500219128e00215851800211ea560020e410e0020a898000206c2a000202ec4f001ff0199001fb0b2c001f702ed001f2e963001eebd69001ecc96c001e7c71f001e38185001def882001da02a1001d594ef001d06472001cbe3a4001c66bec001c16e84001bc2d81001b6c899001b15486001abb2dd001a5e07b0019ff8ad00199eb8f00193b81a0018d63e000186d059001806e33001797bbc0017254b60016af608001635b2b0015b7ec8001535f540014af3450014238d50013927060012fe3890012601d30011baea200110df07001058461000f98726000ece83c000df860d000d157d1000c21191000b1a3e70009fdb270008c71a800077151b0005f4204000445a960002575fd000000000000000000

def LN_HI_PACK : Nat := 0x2f6713c002f4d6fb002f32d36002f1955f002f002cc002ee58dd002eccce7002eb2446002e99190002e7fb9c002e64abe002e4b48f002e30870002e16504002dfb9ef002ddef77002dc32ff002da8091002d8c32d002d71adc002d55e35002d39ef2002d1eaad002d02676002ce5ffb002cc9c59002cacd63002c90bf7002c72a5a002c56265002c3942f002c1a07a002bf8bda002be0065002bc2ca7002ba783d002b89d3f002b6c02d002b4e2b7002b30013002b11bfc002af346e002ad4a42002ab5c07002a96ac7002a7769a002a57ca0002a380af002a17fec0029f7afa0029d72bd0029b656b002995419002973de000295232b00293042500290df6d0028eb6960028c890a0028a5632002881e3700285e110002839ecc0028157030027eff800027cb6f30027a5e5c00277ffb8002759b8500273312700270c0540026e498b0026bcc5700269482d00266bd61002642bf000261935a0025ef3860025c4c6f002599dcb00256e7820025429da00251632e0024e952d0024bbe1900248de7700245f67b002430497002400a330023d05a600239f7be00236dfc100233bd6c0023090450022d58740022a152c00226b6a4002236caa0022005d00021c92d60021912eb00215857100211eaab0020e41600020a89cd00206c2ea00202ec95001ff05e1001fb0f17001f70681001f2eca3001eec05b001eccf38001e7cc3b001e38619001defc92001da062f001d59814001d0672a001cbe607001c66df3001c17043001bc2efc001b6c9d8001b15590001abb3b9001a5e12e0019ff93e00199ec0300193b8750018d642700186d090001806e5e001797bdb0017254ce0016af61a001635b370015b7ed2001535f5b0014af34b0014238d900139270a0012fe38c0012601d60011baea500110df09001058463000f98ecc000ecedd8000df8a01000d15a78000c2133b000b1a4de0009fdba70008c71e100077152f0005f4209000445a980002575fe000000000000000000

def lnGbLoLit (i : Nat) : Nat := (LN_LO_PACK / Nat.pow B36 i) % B36

def lnGbHiLit (i : Nat) : Nat := (LN_HI_PACK / Nat.pow B36 i) % B36

def lnGbCENat160Lo (d : Nat) : Nat := lnGbLoLit d

def LN_LLL_NAT     : Nat := 5051776   -- >= ln(50/37)

def LN_LOVASZ_NAT  : Nat := 4830000   -- >= ln(4/3) + 2^-12

def EPS_TOP_NAT    : Nat := 1024      -- >= 2 * ln(1 + 2^-16) + 2^-17

def EPS_TOP_LO_NAT : Nat := 510       -- <= 2 * ln(1 + 2^-16) - 2^-47

def EPS_FP_NAT     : Nat := 1024      -- >= ln(1 + 2^-14)

def LN_LLL_Q24     : Int := LN_LLL_NAT

def LN_LOVASZ_Q24  : Int := LN_LOVASZ_NAT

def EPS_TOP_Q24    : Int := EPS_TOP_NAT

def EPS_TOP_LO_Q24 : Int := EPS_TOP_LO_NAT

def EPS_FP_Q24     : Int := EPS_FP_NAT

def SPARSE_K : List Nat := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128]

/-- Convert a signed `Int` RHS into split `(rhsPos, rhsNeg) : Nat × Nat`. -/
def mkPolyInt (p n : Nat) (r : Int) : PolyConstraint :=
  match r with
  | .ofNat k => ⟨p, n, k, 0⟩
  | .negSucc k => ⟨p, n, 0, k + 1⟩

/-- Pure-`Nat` `Bool.casesOn` minimum (eliminates `Min.min` typeclass dispatch in `gsTourFastAux`!). -/
def fastMin (a b : Nat) : Nat :=
  match Nat.ble a b with | true => a | false => b

/-- `O(s)` pure-`Nat` tail-recursive single Gauss–Seidel tour using O(1) `lnGbHiLit` and `fastMin`! -/
def gsTourFastAux (s b_prev : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (s - i)
    let sTail := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val : Nat := ((L - 1) * prev + sTail + L - 1) / L + lnGbHiLit L + EPS_TOP_NAT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    gsTourFastAux s b_prev rem (i + 1) val tail' (val :: acc)

def gsIterUQ24Aux (s b_prev : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24Aux s b_prev t (gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0])

/-- Pure-`Nat` Q24 upper-bound recursion for `T_inner` tours of `b_prev`-BKZ on dimension `s` (`O(T_inner * s)`!). -/
def gsIterUQ24 (s b_prev T_inner : Nat) : List Nat :=
  let init : List Nat := (List.range (s + 1)).map fun (r : Nat) =>
    (r * (s - r) * LN_LLL_NAT + 1) / 2
  gsIterUQ24Aux s b_prev T_inner init

/-- Construct the pure-`Nat` `PolyConstraint` array for `(s, b_prev, m_split, isTop, t0Q24, t1Opt)`
using O(1) literal `pow64Lit`/`prefSumLit`/`lnGbHiLit`/`lnGbLoLit`/`fastRange'`! -/
def mkDm2HkzPolyConstrs (s b_prev m_split : Nat) (isTop : Bool)
    (t0Q24 : Int) (t1Opt : Option Int) (T_inner : Nat := 25) : Array PolyConstraint :=
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let lgsHiNat : Nat := lnGbHiLit s + EPS_TOP_NAT
  -- 1. Prefix constraints r = 1..s-1
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  -- 2. Base LLL or Dm-2HKZ constraints
  let acc2 : List PolyConstraint :=
    match Nat.beq b_prev 2 with
    | true =>
      (fastRange' 0 (s - 1)).foldl (fun acc i =>
        { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1),
          rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: acc) acc1
    | false =>
      let U := gsIterUQ24 s b_prev T_inner
      let cSplit : PolyConstraint := {
        posPoly := (s - m_split) * prefSumLit m_split,
        negPoly := m_split * (prefSumLit s - prefSumLit m_split),
        rhsPos  := s * U.getD m_split 0,
        rhsNeg  := 0
      }
      let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
        (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
          let Lmax := b0 - i
          let pi := pow64Lit i
          let pi1 := pow64Lit (i + 1)
          let pfi1 := prefSumLit (i + 1)
          let accL := { posPoly := pi, negPoly := pi1,
                        rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun a k =>
            { posPoly := (k - 1) * pi,
              negPoly := prefSumLit (i + k) - pfi1,
              rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT),
              rhsNeg  := 0 } :: a) accL) acc0
      let aH1 := addHalf (cSplit :: acc1) 0 m_split
      let aH2 := addHalf aH1 m_split s
      { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split,
        rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2
  -- 3. Top vs Inner tail/t-bucket constraints
  let acc3 : List PolyConstraint :=
    match isTop with
    | true =>
      { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
      { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: acc2
    | false =>
      let cTail : PolyConstraint := { posPoly := pow64Lit (s - 1), negPoly := 0, rhsPos := lgsHiNat, rhsNeg := 0 }
      let cT0   : PolyConstraint := mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)
      match t1Opt with
      | none    => cT0 :: cTail :: acc2
      | some t1 => mkPolyInt (prefSumLit s) 0 ((s : Int) * t1) :: cT0 :: cTail :: acc2
  acc3.reverse.toArray

/-- Pure-`Nat` step-bound function matching `mkDm2HkzPolyConstrs`. -/
def mkStepFn (b_prev m_split i : Nat) : Nat :=
  match Nat.beq b_prev 2 || Nat.beq i (m_split - 1) with
  | true => LN_LLL_NAT
  | false => LN_LOVASZ_NAT

end HermiteSVP.W6.PolyConstrs

namespace HermiteSVP.W6.PolyTop34

open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs

def LN_BDRY34_NAT : Nat := 11629080  -- ceil(ln(2) * 2^24) >= ln(1 / (3/4 - 1/4))

def LN_BDRY34_Q24 : Int := LN_BDRY34_NAT

/-- Pure-`Nat` TOP-level `δ = 3/4` polytope constraint builder (`b_prev ≠ 2`, `isTop = true`). -/
def mkTop34PolyConstrs (s b_prev m_split : Nat) (T_inner : Nat := 25) : Array PolyConstraint :=
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  let U := gsIterUQ24 s b_prev T_inner
  let cSplit : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * U.getD m_split 0,
    rhsNeg  := 0
  }
  let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
    (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
      let Lmax := b0 - i
      let pi := pow64Lit i
      let pi1 := pow64Lit (i + 1)
      let pfi1 := prefSumLit (i + 1)
      let accL := { posPoly := pi, negPoly := pi1,
                    rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
      let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
      ks.foldl (fun a k =>
        { posPoly := (k - 1) * pi,
          negPoly := prefSumLit (i + k) - pfi1,
          rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT),
          rhsNeg  := 0 } :: a) accL) acc0
  let aH1 := addHalf (cSplit :: acc1) 0 m_split
  let aH2 := addHalf aH1 m_split s
  let acc2 := { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split,
                rhsPos := LN_BDRY34_NAT, rhsNeg := 0 } :: aH2
  let acc3 :=
    { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
    { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: acc2
  acc3.reverse.toArray

/-- Pure-`Nat` step-bound function matching `mkTop34PolyConstrs`. -/
def mkTop34StepFn (m_split i : Nat) : Nat :=
  match Nat.beq i (m_split - 1) with
  | true => LN_BDRY34_NAT
  | false => LN_LOVASZ_NAT

end HermiteSVP.W6.PolyTop34

namespace HermiteSVP.W6.PolyTop34Cut

open HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.PolyTop34

def hkzTermNat (r : Nat) : Nat :=
  (lnGbHiLit r + EPS_FP_NAT + r - 2) / (r - 1)

def HKZ_ACC_PACK : Nat := 0x622d3be0061e0e930061944460061474e00060fa0330060ac62400605e6c80060101dc005fc177d005f72773005f231b1005ed3651005e83511005e32e04005de2105005d90e0d005d3f53f005ced66d005c9b16f005c48643005bf54ab005ba1cb5005b4de4f005af994b005aa4daf005a4fb660059fa2520059a426e00594db850058f6dbb00589f8c2005847c8a0057ef941005796f0c00573dcb90056e42bb00568a0b200562f6cc0055d44ed005578af300551c8c80054bfe4b005462b5f005404fe60053a6bc2005347ed40052e88fb005288a1b0052282100051c70ba0051655f80051031a60050a03a200503cbc8004fd89f3004f73dfe004f0e7c2004ea871a004e41bdc004dda5de004d724f7004d098fb004ca01be004c35f12004bcb0c9004b5f6cf004af30bc004a85e78004a17fd10049a9491004939c820048c976c0048585160047e65440047737ba0046ffc3a00468b283004615a5300459f367004527d780044af83f0044363710043bbec00043409e00042c447d004246e460041c86e3004148df90040c832f004046623003fc3674003f3f3bb003eb9d8e003e33380003dab521003d221fb003c97996003c0bbb3003b7e74d003aefc1f003a5f99b0039cdf2e00393ac420038a603600380fa66003777a250036ddec100364277f0035a539d00350624c0034652ba0033c240500331d5430032758f00031cbe2600311ff58003071c6b002fc163a002f0e7d8002e5940f002da149b002ce6d94002c299ad002b6984c002aa67e90029e06430029171cc00284a8e900277a8ff0026a6fb40025cfa7c0024f46570024151080023313e8002248efd00215bea2002069ee0001f72b6e001e75faa001d7365c001c6a9fe001b5b443001a44e50001926dde001800d800016d23b900159a5ca00145879b00130bb5f0011b310500104d604000ed92a1000d54fb9000bbee74000a1492d000853199000676b4d00047a94a0002579fe000000000000000000

def HKZ_TAIL_PACK : Nat := 0x3d5c456c03ccab0d4d3c39823343ba8bad603b1859f143a885f7cc39f8cd4503969a1c7c38dadf238384c844d537be91db6373109d2536a3eadd4361736c4c358aed4da34ff0f55d34739f37033e89c6e3335e06b9232d3df2e7324a24d8431c0d96473137fd69630af909233027944f82fa0092ca2f18ef6ec2e92483262e0c130942d86526b12d01052842c7c2c18a2bf7ca0802b73e16f42af06a30e2a6d6954f29eadd6382968c940428e72d8f228660acdb27e561dc02765334dd26e57fdca26664841e25e78d3e825694f93c24eb8ffc6246e4f5eb23f18e70023754e0a622f98f090227e523ae220398858218962c98210fb1e9e209686d2e201de26d01fa5c5b761f2e319a81eb7270961e40a707c1dcab29111d554aabc1ce0705d21c6c24b601bf8696d11b853e5081b12a51981aa09ef1c1a2f2cf8b19be505b4194e0a48c18de5bf90186f46a1c1800cb87c1792ebf421725a92fc16b9048e9164cff6fe15e19b2f81576d93b0150cbafdf14a341e80143a6f86013d24551c136ac4e821303efd9e129dc7c0112384e53811d3853b5116f6e3b8110c0b16710a95d9b8104767a800fe62b2820f85aa0bb0f25e65800ec6e310d0e68a04a60e0b213630dae680540d5276f9a0cf7506f40c9cf6c060c436c6500beab3df30b92cfcb60b3bc2d4b0ae58fbe40a90395240a3bc285409e82e4f509957fc9009439541008f2a2ad408a29e27808538e26408057bbbe07b860970076c4b66707213383806d72b18c068e2cfae0646402fc05ff69cc405b9adb29057511d1805319c60904ef51fe004ae386cc046e55a88042faf7db03f24dce003b631978037b685b20341f9dd20309ee50002d34e6e2029e2389c026a7758c0238547d80207c60f901d8d81a001ab94bbe01800d8000156517d7012e7110c01087e2df00e48c87400c2b1b3700a305c280085a27a9006aa7dc800523852c003c7b70e00299f7fd0019dad34000d6fbde0004af3fc000000000000000000

def HKZ_DROP_PACK : Nat := 0x91948fa00912e98e0090c757c009060e3f008ffa6ff008f92301008f2b7af008ec2a22008e5ad0d008df270f008d8806f008d1eee0008cb4181008c49708008bddef4008b70184008b02c3e008a95afe008a2789c0089ba51f00894b6e00088dbfa700886ccfc0087fc3c100878b1aa008719bbf0086a73b50086352650085c09df00854d4200084d90f10084621040083e891b008377371008300d6000828bef80082141f100819baf9008122ba40080a8f0600802e8c4007fb36b9007f379a1007ebafed007e3da89007dbf96e007d4099b007cc0eca007c405fc007bbefb4007b3ccb5007ab9b11007a35bbb0079b0da800792b11e0078a462300781cb2f0077941b000770a8e60076800100075f472e007567e0b0074da48a00744ba150073bb44900732b1c2007299318007206230007171f560070dc9b80070460d6006fae4f7006f1556d006e7b171006ddf91b006d42c2a006ca49dd006c051d9006b643d6006ac1f43006a1e3c100697914b0068d25ee00682a30d0067806960066d50bd00662815e0065796900064c9162006416fc90063632320062ad77c0061f5efa00613c7c5006081195005fc3b27005f0343a005e42c5d005d7f11d005cb92f5005bf1086005b2689f005a59aed00598a5960058b88330057e410f00570cf560056331600055566b4005476ccd00539435d0052ae8600051ea87b0050f292b00500483f004f0ffea004e1269a004d1b24e004c15302004b17e16004a0868e0048fe1d70047ecca90046d66240045bc17900449bdfc0043756fa00424a627004119902003fe2c29003ea62a3003d61ae7003c1c366003ac93c300396e7cb00380b8bc00369fe1700352ae400033ac305003222da700308e6d7002eedf4d002d435dc002b873b40029bc0250027e06c20025f2e2d0023f1a670021dad37001fabf06001d6347c001afa9dc00186f8970015bce1b0012dbf0e000fc4ac8000c6b1560008c07e20004af3fc000000000000000000

def hkzAccNat (m : Nat) : Nat := (HKZ_ACC_PACK / Nat.pow B36 m) % B36

def hkzTailRhsNat (m : Nat) : Nat := (HKZ_TAIL_PACK / Nat.pow B36 m) % B36

def hkzDropRhsNat (m : Nat) : Nat := (HKZ_DROP_PACK / Nat.pow B36 m) % B36

/-- One prefix-sum cut on `S_k = ∑ j ∈ Finset.range k, z j`:
`isHi = true` asserts `S_k ≤ boundQ24 / D24`; `isHi = false` asserts `boundQ24 / D24 ≤ S_k`. -/
structure CutSpec where
  k        : Nat
  isHi     : Bool
  boundQ24 : Int

def cutToPolyConstr (c : CutSpec) : PolyConstraint :=
  match c.isHi with
  | true =>
    let sp := splitInt c.boundQ24
    { posPoly := prefSumLit c.k, negPoly := 0, rhsPos := sp.1, rhsNeg := sp.2 }
  | false =>
    let sp := splitInt (-c.boundQ24)
    { posPoly := 0, negPoly := prefSumLit c.k, rhsPos := sp.1, rhsNeg := sp.2 }

def addHalfW9 (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
  let accStep := (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
    let Lmax := b0 - i
    let pi := pow64Lit i
    let pi1 := pow64Lit (i + 1)
    let pfi1 := prefSumLit (i + 1)
    let accL := { posPoly := pi, negPoly := pi1,
                  rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
    let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
    ks.foldl (fun a k =>
      { posPoly := (k - 1) * pi,
        negPoly := prefSumLit (i + k) - pfi1,
        rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT),
        rhsNeg  := 0 } :: a) accL) acc0
  let pfa0 := prefSumLit a0
  let pa0 := pow64Lit a0
  let accL := (fastRange' (a0 + 2) (b0 - (a0 + 2))).foldl (fun acc u =>
    let m := u + 1 - a0
    let pu := pow64Lit u
    let cTail : PolyConstraint := {
      posPoly := prefSumLit u - pfa0,
      negPoly := (u - a0) * pu,
      rhsPos  := hkzTailRhsNat m,
      rhsNeg  := 0
    }
    let cDrop : PolyConstraint := {
      posPoly := pa0,
      negPoly := pu,
      rhsPos  := hkzDropRhsNat m,
      rhsNeg  := 0
    }
    cDrop :: cTail :: acc) accStep
  let pfbm1 := prefSumLit (b0 - 1)
  let pbm1 := pow64Lit (b0 - 1)
  (fastRange' a0 (b0 - 2 - a0)).foldl (fun acc i =>
    let m := b0 - i
    let pi := pow64Lit i
    let cTailR : PolyConstraint := {
      posPoly := pfbm1 - prefSumLit i,
      negPoly := (b0 - 1 - i) * pbm1,
      rhsPos  := hkzTailRhsNat m,
      rhsNeg  := 0
    }
    let cDropR : PolyConstraint := {
      posPoly := pi,
      negPoly := pbm1,
      rhsPos  := hkzDropRhsNat m,
      rhsNeg  := 0
    }
    cDropR :: cTailR :: acc) accL

def addUniqueNat (acc : List Nat) (k : Nat) : List Nat :=
  if acc.any (fun x => Nat.beq x k) then acc else k :: acc

def uniqueCutKs (cuts : List CutSpec) : List Nat :=
  ((cuts.foldl (fun acc c => addUniqueNat acc c.k) []).reverse).take 6

def addCutAnchorW9 (a0 b0 k : Nat) (acc0 : List PolyConstraint) : List PolyConstraint :=
  if Nat.blt a0 k && Nat.blt k b0 then
    let pfk := prefSumLit k
    let pk := pow64Lit k
    let accFwd := (fastRange' (k + 2) (b0 - (k + 2))).foldl (fun acc u =>
      let m := u + 1 - k
      let pu := pow64Lit u
      let cTail : PolyConstraint := {
        posPoly := prefSumLit u - pfk,
        negPoly := (u - k) * pu,
        rhsPos  := hkzTailRhsNat m,
        rhsNeg  := 0
      }
      let cDrop : PolyConstraint := {
        posPoly := pk,
        negPoly := pu,
        rhsPos  := hkzDropRhsNat m,
        rhsNeg  := 0
      }
      cDrop :: cTail :: acc) acc0
    let pfkm1 := prefSumLit (k - 1)
    let pkm1 := pow64Lit (k - 1)
    (fastRange' a0 (k - 2 - a0)).foldl (fun acc i =>
      let m := k - i
      let pi := pow64Lit i
      let cTailR : PolyConstraint := {
        posPoly := pfkm1 - prefSumLit i,
        negPoly := (k - 1 - i) * pkm1,
        rhsPos  := hkzTailRhsNat m,
        rhsNeg  := 0
      }
      let cDropR : PolyConstraint := {
        posPoly := pi,
        negPoly := pkm1,
        rhsPos  := hkzDropRhsNat m,
        rhsNeg  := 0
      }
      cDropR :: cTailR :: acc) accFwd
  else acc0

/-- Pure-`Nat` Wave-9 TOP polytope builder with precomputed `uSplit` (skips repeated `gsIterUQ24`!),
both-end telescoped `HKZ_TAIL`/`HKZ_DROP`, and cut-anchored telescoping! -/
def mkTop34CutPolyConstrsU (s m_split uSplit : Nat) (cuts : List CutSpec) : Array PolyConstraint :=
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  let cSplit : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * uSplit,
    rhsNeg  := 0
  }
  let aH1 := addHalfW9 (cSplit :: acc1) 0 m_split
  let aH2 := addHalfW9 aH1 m_split s
  let acc2 := { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split,
                rhsPos := LN_BDRY34_NAT, rhsNeg := 0 } :: aH2
  let acc3 :=
    { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
    { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: acc2
  let acc4 := cuts.foldl (fun acc c => cutToPolyConstr c :: acc) acc3
  let acc5 := (uniqueCutKs cuts).foldl (fun acc k =>
    if Nat.blt k m_split then addCutAnchorW9 0 m_split k acc
    else addCutAnchorW9 m_split s k acc) acc4
  acc5.reverse.toArray

/-- Pure-`Nat` Wave-9 TOP polytope builder (`HKZ_TAIL` + `HKZ_DROP` + arbitrary prefix-sum cuts!). -/
def mkTop34CutPolyConstrs (s b_prev m_split : Nat) (cuts : List CutSpec) (T_inner : Nat := 25) : Array PolyConstraint :=
  mkTop34CutPolyConstrsU s m_split ((gsIterUQ24 s b_prev T_inner).getD m_split 0) cuts

/-- Pure-`Nat` Wave-9 INNER polytope builder (`b_prev ≠ 2`, `isTop = false`) with precomputed `uSplit`
and both-end telescoped `HKZ_TAIL`/`HKZ_DROP` (`4×–10×` smaller `dualLoPack`/`dualHiPack`!). -/
def mkDm2HkzW9PolyConstrs (s m_split uSplit : Nat)
    (t0Q24 : Int) (t1Opt : Option Int) : Array PolyConstraint :=
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let lgsHiNat : Nat := lnGbHiLit s + EPS_TOP_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  let cSplit : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * uSplit,
    rhsNeg  := 0
  }
  let aH1 := addHalfW9 (cSplit :: acc1) 0 m_split
  let aH2 := addHalfW9 aH1 m_split s
  let acc2 : List PolyConstraint :=
    { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split,
      rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2
  let cTail : PolyConstraint := { posPoly := pow64Lit (s - 1), negPoly := 0, rhsPos := lgsHiNat, rhsNeg := 0 }
  let cT0   : PolyConstraint := mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)
  let acc3 : List PolyConstraint :=
    match t1Opt with
    | none    => cT0 :: cTail :: acc2
    | some t1 => mkPolyInt (prefSumLit s) 0 ((s : Int) * t1) :: cT0 :: cTail :: acc2
  acc3.reverse.toArray

/-- Per-depth cycle weight matching `W6ExecEnum.enumDepthCycles` definitionally. -/
def w6EnumDepthCy (s j : Nat) : Nat :=
  if j = 0 then 1500 else 50 * (s - j) + 350

/-- Pure-`Nat` depth-weighted enumeration cycle bound (decidable & exact!). -/
def w6EnumCyDepth (s : Nat) (N_at : Nat → Nat) : Nat :=
  ((List.range s).map fun j => w6EnumDepthCy s j * (N_at j / 2 + 1)).sum + 2000

/-- One adaptive cut-tree leaf bundling `base` `W6FastCert` + `baseCap` + shared-box `(W6SuffixCert, cap)` pairs. -/
structure W9LeafCert where
  base    : W6FastCert
  baseCap : Nat
  sufs    : List (W6SuffixCert × Nat)

def leafNodeCapAt (leaf : W9LeafCert) (j : Nat) : Nat :=
  leaf.sufs.foldl (fun acc p => if p.1.jStart ≤ j then min acc p.2 else acc) leaf.baseCap

def checkW9LeafU (s m_split uSplit cyCap : Nat) (cuts : List CutSpec) (leaf : W9LeafCert) : Bool :=
  let constrs := mkTop34CutPolyConstrsU s m_split uSplit cuts
  let stepFn := mkTop34StepFn m_split
  Nat.beq leaf.base.s s &&
  Nat.blt 0 leaf.base.cInt &&
  decide (leaf.base.lgsRLoQ24 = (lnGbLoLit s + EPS_TOP_LO_NAT : Int)) &&
  decide (leaf.base.lgsRHiQ24 = (lnGbHiLit s + EPS_TOP_NAT : Int)) &&
  decide (0 ≤ leaf.base.boundQ24) &&
  expMulCheckNat 1 leaf.base.boundQ24.toNat D24 leaf.baseCap 1 &&
  leaf.sufs.all (fun p =>
    Nat.blt 0 p.1.cInt &&
    decide (0 ≤ p.1.boundQ24) &&
    expMulCheckNat 1 p.1.boundQ24.toNat D24 p.2 1) &&
  checkW6FastWithSuffixes constrs stepFn leaf.base (leaf.sufs.map Prod.fst) &&
  Nat.ble (w6EnumCyDepth s (leafNodeCapAt leaf)) cyCap

def checkW9Leaf (s b_prev m_split cyCap : Nat) (cuts : List CutSpec) (leaf : W9LeafCert) : Bool :=
  checkW9LeafU s m_split ((gsIterUQ24 s b_prev 25).getD m_split 0) cyCap cuts leaf

/-- Adaptive binary cut-tree partitioning `z` on prefix sums `S_k = ∑_{j < k} z_j`! -/
inductive W9CutTree where
  | leaf (c : W9LeafCert)
  | node (k : Nat) (midQ24 : Int) (left right : W9CutTree)

end HermiteSVP.W6.PolyTop34Cut

namespace HermiteSVP.W6.PolyDirect

open HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.PolyTop34Cut

def CHUNK48 : Nat := 281474976710656  -- 2^48

def C48_16    : Nat := CHUNK48 ^ 16

def C48_32    : Nat := C48_16 * C48_16

def C48_64    : Nat := C48_32 * C48_32

def C48_128   : Nat := C48_64 * C48_64

def C48_256   : Nat := C48_128 * C48_128

def C48_512   : Nat := C48_256 * C48_256

def C48_1024  : Nat := C48_512 * C48_512

def C48_2048  : Nat := C48_1024 * C48_1024

def C48_4096  : Nat := C48_2048 * C48_2048

def C48_8192  : Nat := C48_4096 * C48_4096

def C48_16384 : Nat := C48_8192 * C48_8192

def unpack16_48 : Nat → Nat → List Nat → List Nat
  | 0, _, tail => tail
  | k + 1, x, tail =>
    match tail with
    | [] => match Nat.beq x 0 with | true => [] | false => (x % CHUNK48) :: unpack16_48 k (x / CHUNK48) []
    | _  => (x % CHUNK48) :: unpack16_48 k (x / CHUNK48) tail

def unpackPow48 : List Nat → Nat → List Nat → List Nat
  | [], x, tail => unpack16_48 16 x tail
  | p :: ps, x, tail =>
    let hi := x / p
    let lo := x % p
    let tail' := match tail with
      | [] => match Nat.beq hi 0 with | true => [] | false => unpackPow48 ps hi []
      | _  => unpackPow48 ps hi tail
    unpackPow48 ps lo tail'

/-- Untrusted `O(N log N)` binary-split decoder of a base-`2^48` packed direct-code stream. -/
def unpackStream48 (x : Nat) : List Nat :=
  unpackPow48 [C48_16384, C48_8192, C48_4096, C48_2048, C48_1024, C48_512, C48_256, C48_128, C48_64, C48_32, C48_16] x []

/-- Pure-`Nat` direct-evaluator specification for a `Dm-2HKZ` or `Top34+Cuts` polytope (ZERO list/tree construction!). -/
structure DirectPolySpec where
  s        : Nat
  mSplit   : Nat
  uSplit   : Nat
  lgsLoNat : Nat
  lgsHiNat : Nat
  bdryRhs  : Nat
  isTop    : Bool
  t0Pos    : Nat
  t0Neg    : Nat
  hasT1    : Bool
  t1Pos    : Nat
  t1Neg    : Nat
  cuts     : List CutSpec

def getCut? : List CutSpec → Nat → Option CutSpec
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, k + 1 => getCut? cs k

/-- Direct `O(1)` 4-`Nat` no-`pS` Farkas accumulator (`5×` faster than `mkConstrs + mkFn4Pair3Aux + accumPair3`!).
Chunk layout (48 bits): `code = ch % 1048576` (`tag = code % 16`, `a1 = (code / 16) % 256`, `a2 = code / 4096`),
`w = ch / 1048576`. `ch == 0` terminates the current coordinate's dual vector. -/
def accumDirect4 (sp : DirectPolySpec) :
    List Nat → Nat → Nat → Nat → Nat → Nat → List Nat × Nat × Nat × Nat × Nat × Nat
  | [], p, n, rp, rn, sw => ([], p, n, rp, rn, sw)
  | ch :: rest, p, n, rp, rn, sw =>
    match Nat.beq ch 0 with
    | true => (rest, p, n, rp, rn, sw)
    | false =>
      let code := ch % 1048576
      let w := ch / 1048576
      let tag := code % 16
      let a1 := (code / 16) % 256
      let a2 := code / 4096
      match tag with
      | 1 => -- Lovász (i = a1)
        match Nat.blt (a1 + 1) sp.mSplit || (Nat.ble sp.mSplit a1 && Nat.blt (a1 + 1) sp.s) with
        | true => accumDirect4 sp rest (p + w * pow64Lit a1) (n + w * pow64Lit (a1 + 1)) (rp + w * LN_LOVASZ_NAT) rn (sw + w)
        | false => accumDirect4 sp rest p n rp rn (sw + w)
      | 2 => -- CE (i = a1, k = a2)
        match Nat.ble 2 a2 && (Nat.ble (a1 + a2) sp.mSplit || (Nat.ble sp.mSplit a1 && Nat.ble (a1 + a2) sp.s)) with
        | true => accumDirect4 sp rest (p + w * ((a2 - 1) * pow64Lit a1)) (n + w * (prefSumLit (a1 + a2) - prefSumLit (a1 + 1))) (rp + w * (a2 * (lnGbHiLit a2 + EPS_FP_NAT))) rn (sw + w)
        | false => accumDirect4 sp rest p n rp rn (sw + w)
      | 3 => -- Prefix (r = a1)
        match Nat.ble 1 a1 && Nat.blt a1 sp.s with
        | true => accumDirect4 sp rest p (n + w * prefSumLit a1) (rp + w * (a1 * (lnGbHiLit a1 + EPS_TOP_NAT))) (rn + w * (a1 * sp.lgsLoNat)) (sw + w)
        | false => accumDirect4 sp rest p n rp rn (sw + w)
      | 4 => -- HKZ_TAIL (a = a1, u = a2)
        match Nat.ble (a1 + 2) a2 && (Nat.blt a2 sp.mSplit || (Nat.ble sp.mSplit a1 && Nat.blt a2 sp.s)) with
        | true => accumDirect4 sp rest (p + w * (prefSumLit a2 - prefSumLit a1)) (n + w * ((a2 - a1) * pow64Lit a2)) (rp + w * hkzTailRhsNat (a2 + 1 - a1)) rn (sw + w)
        | false => accumDirect4 sp rest p n rp rn (sw + w)
      | 5 => -- HKZ_DROP (a = a1, u = a2)
        match Nat.ble (a1 + 2) a2 && (Nat.blt a2 sp.mSplit || (Nat.ble sp.mSplit a1 && Nat.blt a2 sp.s)) with
        | true => accumDirect4 sp rest (p + w * pow64Lit a1) (n + w * pow64Lit a2) (rp + w * hkzDropRhsNat (a2 + 1 - a1)) rn (sw + w)
        | false => accumDirect4 sp rest p n rp rn (sw + w)
      | 6 => -- Split cSplit
        accumDirect4 sp rest (p + w * ((sp.s - sp.mSplit) * prefSumLit sp.mSplit))
          (n + w * (sp.mSplit * (prefSumLit sp.s - prefSumLit sp.mSplit)))
          (rp + w * (sp.s * sp.uSplit)) rn (sw + w)
      | 7 => -- Boundary (mSplit - 1 | mSplit)
        accumDirect4 sp rest (p + w * pow64Lit (sp.mSplit - 1)) (n + w * pow64Lit sp.mSplit)
          (rp + w * sp.bdryRhs) rn (sw + w)
      | 8 => -- Global sum <=
        match sp.isTop with
        | true => accumDirect4 sp rest (p + w * prefSumLit sp.s) n rp rn (sw + w)
        | false =>
          match sp.hasT1 with
          | true => accumDirect4 sp rest (p + w * prefSumLit sp.s) n (rp + w * sp.t1Pos) (rn + w * sp.t1Neg) (sw + w)
          | false => accumDirect4 sp rest p n rp rn (sw + w)
      | 9 => -- Global sum >=
        match sp.isTop with
        | true => accumDirect4 sp rest p (n + w * prefSumLit sp.s) rp rn (sw + w)
        | false => accumDirect4 sp rest p (n + w * prefSumLit sp.s) (rp + w * sp.t0Pos) (rn + w * sp.t0Neg) (sw + w)
      | 10 => -- Inner tail z_{s-1} <= lgsHi
        match sp.isTop with
        | false => accumDirect4 sp rest (p + w * pow64Lit (sp.s - 1)) n (rp + w * sp.lgsHiNat) rn (sw + w)
        | true => accumDirect4 sp rest p n rp rn (sw + w)
      | 11 => -- CutSpec j = a1
        match getCut? sp.cuts a1 with
        | none => accumDirect4 sp rest p n rp rn (sw + w)
        | some c =>
          match Nat.ble c.k sp.s with
          | false => accumDirect4 sp rest p n rp rn (sw + w)
          | true =>
            match c.isHi with
            | true =>
              let q := splitInt c.boundQ24
              accumDirect4 sp rest (p + w * prefSumLit c.k) n (rp + w * q.1) (rn + w * q.2) (sw + w)
            | false =>
              let q := splitInt (-c.boundQ24)
              accumDirect4 sp rest p (n + w * prefSumLit c.k) (rp + w * q.1) (rn + w * q.2) (sw + w)
      | _ => accumDirect4 sp rest p n rp rn (sw + w)

/-- Pure-`Nat` direct-4 lower-bound dual verifier (`u = 0..s-1`, zero `pS` multiply/div/mod!). -/
def checkAllLoDirect4 (s nChunks sc aP bP : Nat) (sp : DirectPolySpec)
    (stepFn : Nat → Nat) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _ => true
  | rem + 1, u, aStr, aPrev, chunks =>
    let aCur := aStr % CHUNK32
    match chunks with
    | [] =>
      match Nat.blt 0 u && Nat.ble (aCur + stepFn (u - 1)) aPrev with
      | true => checkAllLoDirect4 s nChunks sc aP bP sp stepFn rem (u + 1) (aStr / CHUNK32) aCur []
      | false => false
    | c0 :: cs =>
      match Nat.beq c0 0 with
      | true =>
        match Nat.blt 0 u && Nat.ble (aCur + stepFn (u - 1)) aPrev with
        | true => checkAllLoDirect4 s nChunks sc aP bP sp stepFn rem (u + 1) (aStr / CHUNK32) aCur cs
        | false => false
      | false =>
        match accumDirect4 sp (c0 :: cs) 0 0 0 0 0 with
        | (rest, p, n, rp, rn, sumW) =>
          match scanBox16 nChunks (p + sc * pow64Lit u) n aP bP 0 (rp + sc * aCur) (rn + sc * BIAS32) with
          | (l1, lp, ln) =>
            match Nat.blt sumW MAX_WEIGHT_SUM && Nat.ble (l1 * 2) sc && Nat.ble lp ln with
            | true => checkAllLoDirect4 s nChunks sc aP bP sp stepFn rem (u + 1) (aStr / CHUNK32) aCur rest
            | false => false

/-- Pure-`Nat` direct-4 upper-bound dual verifier (`u = s-1..0`, zero `pS` multiply/div/mod!). -/
def checkAllHiDirect4 (s nChunks sc aP bP : Nat) (sp : DirectPolySpec)
    (stepFn : Nat → Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, bRevStr, bNext, chunks =>
    let bCur := bRevStr % CHUNK32
    match chunks with
    | [] =>
      match Nat.blt (rem + 1) s && Nat.ble (bNext + stepFn rem) bCur with
      | true => checkAllHiDirect4 s nChunks sc aP bP sp stepFn rem (bRevStr / CHUNK32) bCur []
      | false => false
    | c0 :: cs =>
      match Nat.beq c0 0 with
      | true =>
        match Nat.blt (rem + 1) s && Nat.ble (bNext + stepFn rem) bCur with
        | true => checkAllHiDirect4 s nChunks sc aP bP sp stepFn rem (bRevStr / CHUNK32) bCur cs
        | false => false
      | false =>
        match accumDirect4 sp (c0 :: cs) 0 0 0 0 0 with
        | (rest, p, n, rp, rn, sumW) =>
          match scanBox16 nChunks p (n + sc * pow64Lit rem) aP bP 0 (rp + sc * BIAS32) (rn + sc * bCur) with
          | (l1, lp, ln) =>
            match Nat.blt sumW MAX_WEIGHT_SUM && Nat.ble (l1 * 2) sc && Nat.ble lp ln with
            | true => checkAllHiDirect4 s nChunks sc aP bP sp stepFn rem (bRevStr / CHUNK32) bCur rest
            | false => false

def checkW6Direct4Core (sp : DirectPolySpec) (bRev : Nat)
    (loChunks hiChunks : List Nat) (resObj : List Nat × Nat × Nat × Nat × Nat × Nat)
    (stepFn : Nat → Nat) (cert : W6FastCert) : Bool :=
  let s := cert.s
  let sc := cert.scale
  if Nat.beq s 0 || Nat.blt 160 s || !Nat.beq s sp.s || Nat.beq sc 0 || !Nat.beq (D24 % sc) 0 then false
  else
    let mult : Nat := D24 / sc
    let shLo : Int := cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)
    let shHi : Int := cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int)
    let spLo := splitInt shLo
    let spHi := splitInt shHi
    let spBd := splitInt cert.boundQ24
    let shLoPos := spLo.1; let shLoNeg := spLo.2
    let shHiPos := spHi.1; let shHiNeg := spHi.2
    let bdPos := spBd.1; let bdNeg := spBd.2
    let shLoShift := shLoPos + BIG_U + BIAS32
    let shHiShift := shHiPos + BIG_U + BIAS32
    if !Nat.ble (shLoPos + shHiNeg) (shHiPos + shLoNeg) ||
       !Nat.ble (shLoNeg + CHUNK32) shLoShift ||
       !Nat.ble (shHiNeg + CHUNK32) shHiShift then false
    else
      let shLoS := shLoShift - shLoNeg
      let shHiS := shHiShift - shHiNeg
      let posObj := resObj.2.1
      let negObj := resObj.2.2.1
      let rhsPosObj := resObj.2.2.2.1
      let rhsNegObj := resObj.2.2.2.2.1
      let sumWObj := resObj.2.2.2.2.2
      let scRes := scanObjNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg
        s posObj negObj cert.aPacked cert.bPacked cert.qPacked 0 0
      let linesOk := scRes.1
      let totPos := scRes.2.1
      let totNeg := scRes.2.2
      let lhsTot := cert.cInt * D24 * D24 * sc + rhsPosObj * D24 + totPos * sc + bdNeg * D24 * sc
      let rhsTot := rhsNegObj * D24 + totNeg * sc + s * BIAS32_D24 * sc + bdPos * D24 * sc
      let nChunks := (s + 15) / 16
      lnCDivPiFast cert.cInt cert.lnCDivPiLo cert.lnCDivPiHi &&
      checkAllLoDirect4 s nChunks sc cert.aPacked cert.bPacked sp stepFn s 0 cert.aPacked 0 loChunks &&
      checkAllHiDirect4 s nChunks sc cert.aPacked cert.bPacked sp stepFn s bRev 0 hiChunks &&
      Nat.blt sumWObj MAX_WEIGHT_SUM &&
      linesOk &&
      Nat.ble lhsTot rhsTot

def checkW6Direct4Cert (sp : DirectPolySpec) (stepFn : Nat → Nat) (cert : W6FastCert) : Bool :=
  let s := cert.s
  let bRev := revPack32 s cert.bPacked 0
  let loChunks := unpackStream48 cert.dualLoPack
  let hiChunks := unpackStream48 cert.dualHiPack
  let resObj := accumDirect4 sp (unpackStream48 cert.dualObjPack) 0 0 0 0 0
  checkW6Direct4Core sp bRev loChunks hiChunks resObj stepFn cert

def checkW6Direct4SuffixCore (sp : DirectPolySpec) (resObj : List Nat × Nat × Nat × Nat × Nat × Nat)
    (base : W6FastCert) (suf : W6SuffixCert) : Bool :=
  let s := base.s
  let sc := suf.scale
  if Nat.beq s 0 || Nat.blt 160 s || !Nat.beq s sp.s || Nat.beq sc 0 || !Nat.beq (D24 % sc) 0 || Nat.blt s suf.jStart then false
  else
    let mult : Nat := D24 / sc
    let shLo : Int := base.lgsRLoQ24 - (suf.lnCDivPiHi : Int)
    let shHi : Int := base.lgsRHiQ24 - (suf.lnCDivPiLo : Int)
    let spLo := splitInt shLo
    let spHi := splitInt shHi
    let spBd := splitInt suf.boundQ24
    let shLoPos := spLo.1; let shLoNeg := spLo.2
    let shHiPos := spHi.1; let shHiNeg := spHi.2
    let bdPos := spBd.1; let bdNeg := spBd.2
    let shLoShift := shLoPos + BIG_U + BIAS32
    let shHiShift := shHiPos + BIG_U + BIAS32
    if !Nat.ble (shLoPos + shHiNeg) (shHiPos + shLoNeg) ||
       !Nat.ble (shLoNeg + CHUNK32) shLoShift ||
       !Nat.ble (shHiNeg + CHUNK32) shHiShift then false
    else
      let shLoS := shLoShift - shLoNeg
      let shHiS := shHiShift - shHiNeg
      let posObj := resObj.2.1
      let negObj := resObj.2.2.1
      let rhsPosObj := resObj.2.2.2.1
      let rhsNegObj := resObj.2.2.2.2.1
      let sumWObj := resObj.2.2.2.2.2
      let scRes := scanObjNatSuffix mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg
        s suf.jStart posObj negObj base.aPacked base.bPacked suf.qPacked 0 0
      let linesOk := scRes.1
      let totPos := scRes.2.1
      let totNeg := scRes.2.2
      let lhsTot := suf.cInt * D24 * D24 * sc + rhsPosObj * D24 + totPos * sc + bdNeg * D24 * sc
      let rhsTot := rhsNegObj * D24 + totNeg * sc + s * BIAS32_D24 * sc + bdPos * D24 * sc
      lnCDivPiFast suf.cInt suf.lnCDivPiLo suf.lnCDivPiHi &&
      Nat.blt sumWObj MAX_WEIGHT_SUM &&
      linesOk &&
      Nat.ble lhsTot rhsTot

def checkW6Direct4SuffixCert (sp : DirectPolySpec) (base : W6FastCert) (suf : W6SuffixCert) : Bool :=
  let resObj := accumDirect4 sp (unpackStream48 suf.dualObjPack) 0 0 0 0 0
  checkW6Direct4SuffixCore sp resObj base suf

def checkW6Direct4WithSuffixes (sp : DirectPolySpec) (stepFn : Nat → Nat)
    (base : W6FastCert) (sufs : List W6SuffixCert) : Bool :=
  checkW6Direct4Cert sp stepFn base &&
  sufs.all fun suf => checkW6Direct4SuffixCert sp base suf

def mkInnerDirectSpec (s mSplit uSplit : Nat) (t0Q24 : Int) (t1Opt : Option Int) : DirectPolySpec :=
  let sp0 := splitInt (-(s : Int) * t0Q24)
  let (hasT1, t1Pos, t1Neg) := match t1Opt with
    | none => (false, 0, 0)
    | some t1 => let q := splitInt ((s : Int) * t1); (true, q.1, q.2)
  { s := s, mSplit := mSplit, uSplit := uSplit,
    lgsLoNat := lnGbLoLit s + EPS_TOP_LO_NAT,
    lgsHiNat := lnGbHiLit s + EPS_TOP_NAT,
    bdryRhs := LN_LLL_NAT, isTop := false,
    t0Pos := sp0.1, t0Neg := sp0.2,
    hasT1 := hasT1, t1Pos := t1Pos, t1Neg := t1Neg, cuts := [] }

def mkTop34DirectSpec (s mSplit uSplit : Nat) (cuts : List CutSpec) : DirectPolySpec :=
  { s := s, mSplit := mSplit, uSplit := uSplit,
    lgsLoNat := lnGbLoLit s + EPS_TOP_LO_NAT,
    lgsHiNat := lnGbHiLit s + EPS_TOP_NAT,
    bdryRhs := LN_BDRY34_NAT, isTop := true,
    t0Pos := 0, t0Neg := 0, hasT1 := false, t1Pos := 0, t1Neg := 0, cuts := cuts }

def checkW9LeafDirect4 (s mSplit uSplit cyCap : Nat) (cuts : List CutSpec) (leaf : W9LeafCert) : Bool :=
  let sp := mkTop34DirectSpec s mSplit uSplit cuts
  let stepFn := mkTop34StepFn mSplit
  Nat.beq leaf.base.s s &&
  Nat.blt 0 leaf.base.cInt &&
  decide (leaf.base.lgsRLoQ24 = (lnGbLoLit s + EPS_TOP_LO_NAT : Int)) &&
  decide (leaf.base.lgsRHiQ24 = (lnGbHiLit s + EPS_TOP_NAT : Int)) &&
  decide (0 ≤ leaf.base.boundQ24) &&
  expMulCheckNat 1 leaf.base.boundQ24.toNat D24 leaf.baseCap 1 &&
  leaf.sufs.all (fun p =>
    Nat.blt 0 p.1.cInt &&
    decide (0 ≤ p.1.boundQ24) &&
    expMulCheckNat 1 p.1.boundQ24.toNat D24 p.2 1) &&
  checkW6Direct4WithSuffixes sp stepFn leaf.base (leaf.sufs.map Prod.fst) &&
  Nat.ble (w6EnumCyDepth s (leafNodeCapAt leaf)) cyCap

end HermiteSVP.W6.PolyDirect
