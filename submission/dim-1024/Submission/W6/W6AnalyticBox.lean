import Submission.W6.W6PolyConstrs

/-!
# Pure-`Nat` `O(s)` Exact-Integer Q24 Acyclic Analytic Box Builder (`W6AnalyticBox`)

Computes tight Q24 coordinate bounds directly from
`W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z` in 6 acyclic `O(s)` pure-`Nat` passes
shifted by `ZOFF = 2^34` (`~1024` nats, so every intermediate value stays in a single 64-bit limb):
1. `zHi0`: backward Lovász + HKZ-drop from `hinner_tail`, `hbdry_lll`, `hlovasz_*`, `hce_*`.
2. `pLo0`: backward tighten from `hprefix`, `hinner_t0`, and `zHi0`.
3. `pHi0`: forward `hce_*` + `zHi0` from `hinner_t1`, `sum zHi0`, and `hsplit_U`.
4. `zHi`: backward tighten using `pHi0 - pLo0`, `hce`, `hkzDrop`, and cross-boundary `P_m`-cancelling bound.
5. `pLo1` & `diffLo`: backward tighten from `zHi` and `hsplit_U + hinner_t0`.
6. `zLo`: forward tighten using `pLo1 - pHi0`, `hkzTail`, `hkzDrop`, `diffLo`, and cross-boundary `P_m`-cancelling bound.

Exports BOTH:
- `computeAnBoxNat` + `computeAnBoxNat_sound`: pure-`Nat` shifted by `+ZOFF` (`2.5×` faster in kernel!).
- `computeAnBox` + `computeAnBox_sound`: signed `(List Int × List Int)` wrapper.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.W6.AnalyticBox

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs

/-! ## Section 1: Pure-`Nat` Primitives (`O(1)` Native Kernel GMP Ops) -/

/-- Translation shift `2^34 ≈ 1024` nats in Q24 (`160 * ZOFF ≈ 2.7e12 << 2^64`). -/
def ZOFF : Nat := 17179869184

def intBle : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

def nMin (a b : Nat) : Nat :=
  match Nat.ble a b with | true => a | false => b

def nMax (a b : Nat) : Nat :=
  match Nat.ble a b with | true => b | false => a

def nCeilDiv (a d : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub d 1)) d

def nMaxSub (cur a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => nMax cur (Nat.sub a b)
  | false => cur

def nMaxSubDiv (cur a b d : Nat) : Nat :=
  match Nat.ble b a with
  | true => nMax cur (Nat.div (Nat.sub a b) d)
  | false => cur

def cNat (L : Nat) : Nat :=
  Nat.add (lnGbHiLit L) EPS_FP_NAT

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private theorem d24_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity

private theorem intBle_imp_le {a b : Int} (h : intBle a b = true) : a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp only [intBle] at h
      have := Nat.le_of_ble_eq_true h
      exact Int.ofNat_le.mpr this
    | negSucc n => simp [intBle] at h
  | negSucc m =>
    cases b with
    | ofNat n => exact Int.le_trans (Int.negSucc_lt_zero m).le (Int.natCast_nonneg n)
    | negSucc n =>
      simp only [intBle] at h
      have := Nat.le_of_ble_eq_true h
      rw [Int.negSucc_eq, Int.negSucc_eq]; omega

private theorem real_le_nMin {x : ℝ} {a b : Nat}
    (ha : x ≤ (a : ℝ) / (D24 : ℝ)) (hb : x ≤ (b : ℝ) / (D24 : ℝ)) :
    x ≤ (nMin a b : ℝ) / (D24 : ℝ) := by
  unfold nMin; cases Nat.ble a b <;> assumption

private theorem nMax_le_real {x : ℝ} {a b : Nat}
    (ha : (a : ℝ) / (D24 : ℝ) ≤ x) (hb : (b : ℝ) / (D24 : ℝ) ≤ x) :
    (nMax a b : ℝ) / (D24 : ℝ) ≤ x := by
  unfold nMax; cases Nat.ble a b <;> assumption

private theorem nMaxSub_le_real {x : ℝ} {cur a b : Nat}
    (hcur : (cur : ℝ) / (D24 : ℝ) ≤ x) (hab : ((a : ℝ) - (b : ℝ)) / (D24 : ℝ) ≤ x) :
    (nMaxSub cur a b : ℝ) / (D24 : ℝ) ≤ x := by
  unfold nMaxSub
  cases h : Nat.ble b a with
  | false => exact hcur
  | true =>
    have hba : b ≤ a := Nat.le_of_ble_eq_true h
    apply nMax_le_real hcur
    rwa [nat_sub_eq, Nat.cast_sub hba]

private theorem nMaxSubDiv_le_real {x : ℝ} {cur a b d : Nat} (hd : 0 < d)
    (hcur : (cur : ℝ) / (D24 : ℝ) ≤ x) (hab : ((a : ℝ) - (b : ℝ)) / (D24 : ℝ) ≤ (d : ℝ) * x) :
    (nMaxSubDiv cur a b d : ℝ) / (D24 : ℝ) ≤ x := by
  unfold nMaxSubDiv
  cases h : Nat.ble b a with
  | false => exact hcur
  | true =>
    have hba : b ≤ a := Nat.le_of_ble_eq_true h
    apply nMax_le_real hcur
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hmul : (d : ℝ) * (((Nat.div (Nat.sub a b) d : Nat) : ℝ) / (D24 : ℝ)) ≤ (d : ℝ) * x := by
      have hnat : d * ((a - b) / d) ≤ a - b := Nat.mul_div_le (a - b) d
      have hcast : (d : ℝ) * (((a - b) / d : Nat) : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
        rw [← Nat.cast_sub hba]; exact_mod_cast hnat
      calc (d : ℝ) * (((Nat.div (Nat.sub a b) d : Nat) : ℝ) / (D24 : ℝ))
          = ((d : ℝ) * (((a - b) / d : Nat) : ℝ)) / (D24 : ℝ) := by rw [nat_div_eq, nat_sub_eq]; ring
        _ ≤ ((a : ℝ) - (b : ℝ)) / (D24 : ℝ) := div_le_div_of_nonneg_right hcast d24_pos.le
        _ ≤ (d : ℝ) * x := hab
    exact le_of_mul_le_mul_left hmul hd_pos

private theorem real_sub_le_nat_sub (a b : Nat) :
    (a : ℝ) - (b : ℝ) ≤ ((Nat.sub a b : Nat) : ℝ) := by
  rw [nat_sub_eq]
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have h0 : a - b = 0 := by omega
    rw [h0, Nat.cast_zero]
    have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
    linarith

private theorem real_div_le_ceil_div (a d : Nat) (hd : 1 ≤ d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + (d - 1)) / d : Nat) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hd_pos]
  have hnat : a ≤ ((a + (d - 1)) / d) * d := by
    have h1 := Nat.div_add_mod (a + (d - 1)) d
    have h2 : (a + (d - 1)) % d < d := Nat.mod_lt _ (by omega)
    have h3 : ((a + (d - 1)) / d) * d = d * ((a + (d - 1)) / d) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

private theorem real_le_nCeilDiv {x : ℝ} {a d : Nat} (hd : 0 < d)
    (h : (d : ℝ) * x ≤ (a : ℝ) / (D24 : ℝ)) :
    x ≤ (nCeilDiv a d : ℝ) / (D24 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc := real_div_le_ceil_div a d hd
  have h1 : (a : ℝ) ≤ (d : ℝ) * (nCeilDiv a d : ℝ) := by
    unfold nCeilDiv; rw [nat_div_eq, nat_add_eq, nat_sub_eq]
    have := (div_le_iff₀ hd_pos).mp hc
    linarith
  have h2 : (d : ℝ) * x ≤ (d : ℝ) * ((nCeilDiv a d : ℝ) / (D24 : ℝ)) := by
    calc (d : ℝ) * x ≤ (a : ℝ) / (D24 : ℝ) := h
      _ ≤ ((d : ℝ) * (nCeilDiv a d : ℝ)) / (D24 : ℝ) := div_le_div_of_nonneg_right h1 d24_pos.le
      _ = (d : ℝ) * ((nCeilDiv a d : ℝ) / (D24 : ℝ)) := by ring
  exact le_of_mul_le_mul_left h2 hd_pos

private theorem checkLnGbHiLeZoff :
    (List.range 161).all (fun r => Nat.ble (Nat.add (lnGbHiLit r) EPS_TOP_NAT) ZOFF) = true := by
  decide

private theorem lnGbHi_add_eps_le_ZOFF {r : Nat} (hr : r ≤ 160) :
    lnGbHiLit r + EPS_TOP_NAT ≤ ZOFF :=
  Nat.le_of_ble_eq_true (List.all_eq_true.mp checkLnGbHiLeZoff r (List.mem_range.mpr (by omega)))

/-! ## Section 2: O(1) Verified HKZ Tail & Drop Tables (`0..160`) -/

def hkzTailTbl (i : Nat) : Nat :=
  match Nat.blt i 161 with
  | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 4830000 | false => (match Nat.blt i 4 with | true => 13970604 | false => 26956700))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 43456254 | false => 63197452) | false => (match Nat.blt i 8 with | true => 85957671 | false => (match Nat.blt i 9 with | true => 111547251 | false => 139804037)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 170587017 | false => 203765069) | false => (match Nat.blt i 13 with | true => 239232597 | false => (match Nat.blt i 14 with | true => 276891023 | false => 316651901))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 358434519 | false => 402165345) | false => (match Nat.blt i 18 with | true => 447777343 | false => (match Nat.blt i 19 with | true => 495208691 | false => 544387524))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 595272383 | false => 647813924) | false => (match Nat.blt i 23 with | true => 701966713 | false => (match Nat.blt i 24 with | true => 757687192 | false => 814935564))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 873673642 | false => 933865676) | false => (match Nat.blt i 28 with | true => 995478116 | false => (match Nat.blt i 29 with | true => 1058479112 | false => 1122813343)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 1188476759 | false => 1255437057) | false => (match Nat.blt i 33 with | true => 1323670497 | false => (match Nat.blt i 34 with | true => 1393152584 | false => 1463859676))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 1535772882 | false => 1608866712) | false => (match Nat.blt i 38 with | true => 1683116895 | false => (match Nat.blt i 39 with | true => 1758507514 | false => 1835017752)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 1912618807 | false => 1991331885) | false => (match Nat.blt i 43 with | true => 2071082581 | false => (match Nat.blt i 44 with | true => 2151906334 | false => 2233742958))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 2316618326 | false => 2400495322) | false => (match Nat.blt i 48 with | true => 2485347469 | false => (match Nat.blt i 49 with | true => 2571215303 | false => 2658033466)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 2745772780 | false => 2834455002) | false => (match Nat.blt i 53 with | true => 2924067930 | false => (match Nat.blt i 54 with | true => 3014599720 | false => 3106016346))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 3198329124 | false => 3291527166) | false => (match Nat.blt i 58 with | true => 3385599946 | false => (match Nat.blt i 59 with | true => 3480537167 | false => 3576307920))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 3672923308 | false => 3770373847) | false => (match Nat.blt i 63 with | true => 3868650259 | false => (match Nat.blt i 64 with | true => 3967743525 | false => 4067625394))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 4168249005 | false => 4269663555) | false => (match Nat.blt i 68 with | true => 4371842106 | false => (match Nat.blt i 69 with | true => 4474795353 | false => 4578515527)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 4682976924 | false => 4788190117) | false => (match Nat.blt i 73 with | true => 4894147772 | false => (match Nat.blt i 74 with | true => 5000842792 | false => 5108250984))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 5216382662 | false => 5325231145) | false => (match Nat.blt i 78 with | true => 5434789876 | false => (match Nat.blt i 79 with | true => 5545052423 | false => 5656012506))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 5767663933 | false => 5879905520) | false => (match Nat.blt i 83 with | true => 5992826387 | false => (match Nat.blt i 84 with | true => 6106420744 | false => 6220667484))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 6335576405 | false => 6451142020) | false => (match Nat.blt i 88 with | true => 6567344024 | false => (match Nat.blt i 89 with | true => 6684192037 | false => 6801504732)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 6919350471 | false => 7037812179) | false => (match Nat.blt i 93 with | true => 7156885053 | false => (match Nat.blt i 94 with | true => 7276564404 | false => 7396845617))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 7517724135 | false => 7639202448) | false => (match Nat.blt i 98 with | true => 7761269249 | false => (match Nat.blt i 99 with | true => 7883920196 | false => 8007151065))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 8130957666 | false => 8255335908) | false => (match Nat.blt i 103 with | true => 8380281718 | false => (match Nat.blt i 104 with | true => 8505791142 | false => 8631866735))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 8758498176 | false => 8885681659) | false => (match Nat.blt i 108 with | true => 9013413456 | false => (match Nat.blt i 109 with | true => 9141689876 | false => 9270513509)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 9399874574 | false => 9529769576) | false => (match Nat.blt i 113 with | true => 9660195011 | false => (match Nat.blt i 114 with | true => 9791147506 | false => 9922623650))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 10054626061 | false => 10187145551) | false => (match Nat.blt i 118 with | true => 10320178892 | false => (match Nat.blt i 119 with | true => 10453722906 | false => 10587774458)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 10722330431 | false => 10857387814) | false => (match Nat.blt i 123 with | true => 10992943551 | false => (match Nat.blt i 124 with | true => 11129077956 | false => 11265616720))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 11402650525 | false => 11540176514) | false => (match Nat.blt i 128 with | true => 11678202622 | false => (match Nat.blt i 129 with | true => 11816709847 | false => 11955684832)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 12095135482 | false => 12235059123) | false => (match Nat.blt i 133 with | true => 12375458331 | false => (match Nat.blt i 134 with | true => 12516330465 | false => 12657667789))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 12799467712 | false => 12941732821) | false => (match Nat.blt i 138 with | true => 13084460602 | false => (match Nat.blt i 139 with | true => 13227648574 | false => 13371294259))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 13515395233 | false => 13659939315) | false => (match Nat.blt i 143 with | true => 13804933907 | false => (match Nat.blt i 144 with | true => 13950381513 | false => 14096274984))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 14242578567 | false => 14389313930) | false => (match Nat.blt i 148 with | true => 14536483625 | false => (match Nat.blt i 149 with | true => 14684080770 | false => 14832121900)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 14980600160 | false => 15129494948) | false => (match Nat.blt i 153 with | true => 15278813381 | false => (match Nat.blt i 154 with | true => 15428562519 | false => 15578735724))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 15729326451 | false => (match Nat.blt i 157 with | true => 15880332710 | false => 16031752516)) | false => (match Nat.blt i 159 with | true => 16183583902 | false => (match Nat.blt i 160 with | true => 16335829320 | false => 16488482472))))))))
  | false => 0

def hkzDropTbl (i : Nat) : Nat :=
  match Nat.blt i 161 with
  | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 4830000 | false => (match Nat.blt i 4 with | true => 9140604 | false => 12986096))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 16499554 | false => 19741198) | false => (match Nat.blt i 8 with | true => 22760219 | false => (match Nat.blt i 9 with | true => 25589582 | false => 28256787)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 30782984 | false => 33178053) | false => (match Nat.blt i 13 with | true => 35467533 | false => (match Nat.blt i 14 with | true => 37658429 | false => 39760880))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 41782624 | false => 43730832) | false => (match Nat.blt i 18 with | true => 45611999 | false => (match Nat.blt i 19 with | true => 47431356 | false => 49178839))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 50884867 | false => 52541548) | false => (match Nat.blt i 23 with | true => 54152796 | false => (match Nat.blt i 24 with | true => 55720483 | false => 57248384))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 58738085 | false => 60192047) | false => (match Nat.blt i 28 with | true => 61612446 | false => (match Nat.blt i 29 with | true => 63001011 | false => 64334241)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 65663431 | false => 66960307) | false => (match Nat.blt i 33 with | true => 68233455 | false => (match Nat.blt i 34 with | true => 69482100 | false => 70707108))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 71913216 | false => 73093844) | false => (match Nat.blt i 38 with | true => 74250196 | false => (match Nat.blt i 39 with | true => 75390636 | false => 76510251)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 77601072 | false => 78713093) | false => (match Nat.blt i 43 with | true => 79750716 | false => (match Nat.blt i 44 with | true => 80823762 | false => 81836646))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 82875387 | false => 83877012) | false => (match Nat.blt i 48 with | true => 84852163 | false => (match Nat.blt i 49 with | true => 85867861 | false => 86818175)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 87739337 | false => 88682240) | false => (match Nat.blt i 53 with | true => 89612953 | false => (match Nat.blt i 54 with | true => 90531809 | false => 91416650))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 92312801 | false => 93198071) | false => (match Nat.blt i 58 with | true => 94072799 | false => (match Nat.blt i 59 with | true => 94937245 | false => 95770778))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 96615421 | false => 97450566) | false => (match Nat.blt i 63 with | true => 98276433 | false => (match Nat.blt i 64 with | true => 99093294 | false => 99881898))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 100623643 | false => 101414580) | false => (match Nat.blt i 68 with | true => 102178578 | false => (match Nat.blt i 69 with | true => 102953284 | false => 103720199)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 104461433 | false => 105213222) | false => (match Nat.blt i 73 with | true => 105957694 | false => (match Nat.blt i 74 with | true => 106695044 | false => 107408230))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 108131714 | false => 108848520) | false => (match Nat.blt i 78 with | true => 109558769 | false => (match Nat.blt i 79 with | true => 110262580 | false => 110960115))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 111651469 | false => 112241630) | false => (match Nat.blt i 83 with | true => 112920907 | false => (match Nat.blt i 84 with | true => 113594390 | false => 114246785))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 114908966 | false => 115565647) | false => (match Nat.blt i 88 with | true => 116202048 | false => (match Nat.blt i 89 with | true => 116848061 | false => 117312735)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 117845787 | false => 118461745) | false => (match Nat.blt i 93 with | true => 119072921 | false => (match Nat.blt i 94 with | true => 119679397 | false => 120281253))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 120878571 | false => 121478362) | false => (match Nat.blt i 98 with | true => 122066838 | false => (match Nat.blt i 99 with | true => 122650998 | false => 123230914))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 123806654 | false => 124378286) | false => (match Nat.blt i 103 with | true => 124945862 | false => (match Nat.blt i 104 with | true => 125509473 | false => 126075644))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 126631492 | false => 127183532) | false => (match Nat.blt i 108 with | true => 127731846 | false => (match Nat.blt i 109 with | true => 128276478 | false => 128823682)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 129361124 | false => 129895046) | false => (match Nat.blt i 113 with | true => 130425501 | false => (match Nat.blt i 114 with | true => 130952538 | false => 131476207))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 132002463 | false => 132519544) | false => (match Nat.blt i 118 with | true => 133033398 | false => (match Nat.blt i 119 with | true => 133544070 | false => 134051604)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 134556043 | false => 135057429) | false => (match Nat.blt i 123 with | true => 135555802 | false => (match Nat.blt i 124 with | true => 136134461 | false => 136538820))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 137033874 | false => 137526047) | false => (match Nat.blt i 128 with | true => 138026161 | false => (match Nat.blt i 129 with | true => 138507291 | false => 138975041)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 139450714 | false => 139923701) | false => (match Nat.blt i 133 with | true => 140399278 | false => (match Nat.blt i 134 with | true => 140872201 | false => 141337373))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 141799998 | false => 142265180) | false => (match Nat.blt i 138 with | true => 142727844 | false => (match Nat.blt i 139 with | true => 143188033 | false => 143645755))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 144101049 | false => 144544140) | false => (match Nat.blt i 143 with | true => 144994661 | false => (match Nat.blt i 144 with | true => 145447676 | false => 145893549))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 146303648 | false => 146735438) | false => (match Nat.blt i 148 with | true => 147169769 | false => (match Nat.blt i 149 with | true => 147597211 | false => 148041202)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 148478336 | false => 148894861) | false => (match Nat.blt i 153 with | true => 149318514 | false => (match Nat.blt i 154 with | true => 149749211 | false => 150173280))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 150590805 | false => (match Nat.blt i 157 with | true => 151006331 | false => 151419876)) | false => (match Nat.blt i 159 with | true => 151831462 | false => (match Nat.blt i 160 with | true => 152245501 | false => 152653234))))))))
  | false => 0

private theorem checkHkzTailTblAll :
    (List.range' 2 159).all (fun L => Nat.beq (hkzTailTbl L) (hkzTailRhsNat L)) = true := by
  decide

private theorem checkHkzDropTblAll :
    (List.range' 2 159).all (fun L => Nat.beq (hkzDropTbl L) (hkzDropRhsNat L)) = true := by
  decide

private theorem hkzTailTbl_eq {L : Nat} (h2 : 2 ≤ L) (h160 : L ≤ 160) :
    hkzTailTbl L = hkzTailRhsNat L := by
  have hmem : L ∈ List.range' 2 159 := List.mem_range'.mpr ⟨L - 2, by omega, by omega⟩
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp checkHkzTailTblAll L hmem)

private theorem hkzDropTbl_eq {L : Nat} (h2 : 2 ≤ L) (h160 : L ≤ 160) :
    hkzDropTbl L = hkzDropRhsNat L := by
  have hmem : L ∈ List.range' 2 159 := List.mem_range'.mpr ⟨L - 2, by omega, by omega⟩
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp checkHkzDropTblAll L hmem)

private theorem ico_succ_self (i : Nat) : Finset.Ico i (i + 1) = {i} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega

private theorem foldl_add_eq_sum (f : Nat → Nat) (ls : List Nat) (init : Nat) :
    ls.foldl (fun acc r => acc + f r) init = init + (ls.map f).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem fastRange'_2_eq_range' {L : Nat} (hL : L ≤ 160) :
    fastRange' 2 (L - 1) = List.range' 2 (L - 1) := by
  have hall : (List.range 161).all (fun n => decide (fastRange' 2 (n - 1) = List.range' 2 (n - 1))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall L (List.mem_range.mpr (by omega)))

private theorem list_sum_range'_eq_finset_ico (f : Nat → Nat) (a n : Nat) :
    ((List.range' a n).map f).sum = ∑ r ∈ Finset.Ico a (a + n), f r := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1)]
    have hsplit : Finset.Ico a (a + (k + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

private theorem hkz_telescope_div {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ k, 1 ≤ k → k ≤ u + 1 - a0 →
      (∑ j ∈ Finset.Ico (u + 1 - k) (u + 1), z j) / (k : ℝ) - z u ≤
        (∑ r ∈ Finset.Ico 2 (k + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
  have hD := d24_pos
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => simp
    | succ m =>
      have hprev := ih (by omega) (by omega)
      set i := u - (m + 1)
      have hi_eq : u + 1 - (m + 2) = i := by omega
      have hi1_eq : u + 1 - (m + 1) = i + 1 := by omega
      have hP_split : ∑ j ∈ Finset.Ico i (u + 1), z j = z i + ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j := by
        have hs : Finset.Ico i (u + 1) = insert i (Finset.Ico (i + 1) (u + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
      have hsum_step : ∑ r ∈ Finset.Ico 2 (m + 3), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) =
          (∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) +
          (hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ) := by
        have hs : Finset.Ico 2 (m + 3) = insert (m + 2) (Finset.Ico 2 (m + 2)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), add_comm]
      have hstep_div :
          (∑ j ∈ Finset.Ico i (u + 1), z j) / ((m + 2 : Nat) : ℝ) -
          (∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((m + 1 : Nat) : ℝ) ≤
          ((hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
        cases m with
        | zero =>
          have hu_eq : i + 1 = u := by omega
          have hico1 : Finset.Ico (i + 1) (u + 1) = {u} := by
            rw [hu_eq]; exact ico_succ_self u
          rw [hP_split, hico1, Finset.sum_singleton]
          have hlov_i := hlov i (by omega) (by omega)
          rw [hu_eq] at hlov_i
          have ht2 : hkzStepTerm 2 = LN_LOVASZ_NAT / 2 := rfl
          rw [ht2]
          unfold LN_LOVASZ_Q24 LN_LOVASZ_NAT D24 at hlov_i
          unfold LN_LOVASZ_NAT D24
          norm_num at hlov_i ⊢
          linarith
        | succ m' =>
          set r := m' + 3
          have hr_eq : i + r = u + 1 := by omega
          have hce_i := hce i (by omega) (by omega) r (by omega) (by omega)
          rw [hr_eq] at hce_i
          have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
          have hr1_pos : (0 : ℝ) < ((r - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hne2 : Nat.beq r 2 = false := by
            cases h : Nat.beq r 2
            · rfl
            · have := Nat.eq_of_beq_eq_true h; omega
          have ht_eq : (hkzStepTerm r : ℝ) = (lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ) := by
            unfold hkzStepTerm; rw [hne2]; dsimp only
            rw [lnGbHiLit_eq (by omega)]; push_cast; rfl
          have halg : (∑ j ∈ Finset.Ico i (u + 1), z j) / (r : ℝ) -
              (∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r - 1 : Nat) : ℝ) =
              (((r - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := by
            rw [hP_split]
            have hcast : (r : ℝ) = ((r - 1 : Nat) : ℝ) + 1 := by
              have : r = (r - 1) + 1 := by omega
              exact_mod_cast this
            field_simp; rw [hcast]; ring
          have hcast_ce : ((r : Int) * ((lnGbCENat160 r : Int) + EPS_FP_Q24) : ℝ) =
              (r : ℝ) * ((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) := by
            unfold EPS_FP_Q24; push_cast; ring
          rw [show m' + 1 + 1 = r - 1 by omega]
          rw [halg, ht_eq]
          rw [hcast_ce] at hce_i
          have hdiv := div_le_div_of_nonneg_right hce_i (mul_pos hr_pos hr1_pos).le
          calc (((r - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ))
              ≤ ((r : ℝ) * ((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ)) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := hdiv
            _ = (((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
                field_simp
      rw [hi_eq, hsum_step]
      rw [hi1_eq] at hprev
      have hadd_div : ((∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) +
          (hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) =
          (∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) +
          ((hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) := add_div _ _ _
      rw [hadd_div]
      linarith

theorem hkzTailTbl_sound {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 ≤ u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    (∑ j ∈ Finset.Ico a0 (u + 1), z j) - ((u + 1 - a0 : Nat) : ℝ) * z u ≤
      (hkzTailTbl (u + 1 - a0) : ℝ) / (D24 : ℝ) := by
  by_cases heq : a0 = u
  · subst heq
    have h1 : a0 + 1 - a0 = 1 := by omega
    rw [h1, ico_succ_self, Finset.sum_singleton]
    have ht1 : hkzTailTbl 1 = 0 := rfl
    rw [ht1]; simp
  · have ha0lt : a0 < u := by omega
    set L := u + 1 - a0
    have hL2 : 2 ≤ L := by omega
    have hL160 : L ≤ 160 := by omega
    rw [hkzTailTbl_eq hL2 hL160]
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_pos := d24_pos
    have htele := hkz_telescope_div hs160 hb0 ha0lt hu hlov hce L (by omega) (le_refl _)
    rw [show u + 1 - L = a0 by omega] at htele
    have hmul := mul_le_mul_of_nonneg_left htele hL_pos.le
    have hlhs : (L : ℝ) * ((∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) - z u) =
        (∑ j ∈ Finset.Ico a0 (u + 1), z j) - (L : ℝ) * z u := by field_simp
    rw [hlhs] at hmul
    have hrhs_eq : (hkzTailRhsNat L : Nat) = ∑ r ∈ Finset.Ico 2 (L + 1), (L * hkzStepTerm r + (r - 2)) / (r - 1) := by
      unfold hkzTailRhsNat
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
      rw [foldl_add_eq_sum, Nat.zero_add, fastRange'_2_eq_range' (by omega), list_sum_range'_eq_finset_ico,
        show 2 + (L - 1) = L + 1 by omega]
    have hsum_le : (L : ℝ) * ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) ≤
        (hkzTailRhsNat L : ℝ) := by
      rw [hrhs_eq, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have h1 := real_div_le_ceil_div (L * hkzStepTerm r) (r - 1) (by omega)
      have hr_sub : r - 1 - 1 = r - 2 := by omega
      rw [hr_sub, Nat.cast_mul] at h1
      simpa [mul_div_assoc] using h1
    have hrhs_div : (L : ℝ) * ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ)) ≤
        (hkzTailRhsNat L : ℝ) / (D24 : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum_le hD_pos.le
    exact hmul.trans hrhs_div

theorem hkzDropTbl_sound {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 ≤ u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    z a0 - z u ≤ (hkzDropTbl (u + 1 - a0) : ℝ) / (D24 : ℝ) := by
  by_cases heq : a0 = u
  · subst heq
    have h1 : a0 + 1 - a0 = 1 := by omega
    rw [h1]
    have hd1 : hkzDropTbl 1 = 0 := rfl
    rw [hd1]; simp
  · have ha0lt : a0 < u := by omega
    set L := u + 1 - a0
    have hL2 : 2 ≤ L := by omega
    have hL160 : L ≤ 160 := by omega
    rw [hkzDropTbl_eq hL2 hL160]
    have hD_pos := d24_pos
    by_cases hLeq2 : L = 2
    · have hu_eq : u = a0 + 1 := by omega
      have hbeq : Nat.beq L 2 = true := by rw [hLeq2]; rfl
      unfold hkzDropRhsNat; rw [hbeq]; dsimp only
      rw [hu_eq]; simpa [LN_LOVASZ_Q24] using hlov a0 (le_refl _) (by omega)
    · have hL3 : 3 ≤ L := by omega
      have hbeq : Nat.beq L 2 = false := by
        cases h : Nat.beq L 2
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hLeq2
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hce0 := hce a0 (le_refl _) (by omega) L (by omega) (by omega)
      have ha0L : a0 + L = u + 1 := by omega
      rw [ha0L] at hce0
      have hP_split : ∑ j ∈ Finset.Ico a0 (u + 1), z j = z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
        have hs : Finset.Ico a0 (u + 1) = insert a0 (Finset.Ico (a0 + 1) (u + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
      have hcast_ce : ((L : Int) * ((lnGbCENat160 L : Int) + EPS_FP_Q24) : ℝ) =
          (L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) := by
        unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
      have htop : z a0 - (∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) ≤
          ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by
        have hL1 : ((L - 1 : Nat) : ℝ) + 1 = (L : ℝ) := by
          have : (L - 1) + 1 = L := by omega
          exact_mod_cast this
        have h1 : (L : ℝ) * z a0 - ∑ j ∈ Finset.Ico a0 (u + 1), z j ≤
            (L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by
          have hlhs : (L : ℝ) * z a0 - (z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j) =
              ((L - 1 : Nat) : ℝ) * z a0 - ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
            rw [← hL1]; ring
          rw [hP_split, hlhs]; rw [hcast_ce] at hce0; exact hce0
        have hdiv := div_le_div_of_nonneg_right h1 hL_pos.le
        calc z a0 - (∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ)
            = ((L : ℝ) * z a0 - ∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) := by field_simp
          _ ≤ ((L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ)) / (L : ℝ) := hdiv
          _ = ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by field_simp
      have htele := hkz_telescope_div hs160 hb0 ha0lt hu hlov hce L (by omega) (le_refl _)
      rw [show u + 1 - L = a0 by omega] at htele
      have hrhs_eq : (hkzDropRhsNat L : Nat) =
          (lnGbHiLit L + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) := by
        unfold hkzDropRhsNat; rw [hbeq]; dsimp only
        simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
        rw [foldl_add_eq_sum, Nat.zero_add, fastRange'_2_eq_range' (by omega), list_sum_range'_eq_finset_ico,
          show 2 + (L - 1) = L + 1 by omega]
      have hsum_le : ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) ≤
          ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) : Nat) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
        have h1 := real_div_le_ceil_div (hkzStepTerm r) (r - 1) (by omega)
        have hr_sub : r - 1 - 1 = r - 2 := by omega
        rwa [hr_sub] at h1
      have hsum_div := div_le_div_of_nonneg_right hsum_le hD_pos.le
      have hcomb : z a0 - z u ≤ (((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) +
          ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) : Nat) : ℝ)) / (D24 : ℝ) := by
        rw [add_div]; linarith
      rw [hrhs_eq]
      simpa [Nat.cast_add] using hcomb

/-! ## Section 3: Pure-`Nat` Shifted 6-Stage `O(s)` Box Computation (`+ZOFF`) -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (sumNat xs)

/-- Stage 1a: `zHi0[m..s-1]` shifted by `+ZOFF`. -/
def buildZHi0HiN (s lgsHiS u : Nat) : Nat → List Nat
  | 0 => [lgsHiS]
  | rem + 1 =>
    let tail := buildZHi0HiN s lgsHiS (Nat.add u 1) rem
    let v := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT)
                  (Nat.add lgsHiS (hkzDropTbl (Nat.sub s u)))
    v :: tail

/-- Stage 1b: `zHi0[0..m-1]` shifted by `+ZOFF`. -/
def buildZHi0LoN (m zEnd u : Nat) : Nat → List Nat
  | 0 => [zEnd]
  | rem + 1 =>
    let tail := buildZHi0LoN m zEnd (Nat.add u 1) rem
    let v := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT)
                  (Nat.add zEnd (hkzDropTbl (Nat.sub m u)))
    v :: tail

/-- Stage 2: `pLo0[start..start+xs.length]` shifted by `+r*ZOFF`. -/
def buildPLo0SegN (lgsLoS pEnd : Nat) : Nat → List Nat → List Nat
  | _, [] => [pEnd]
  | r, zh :: rest =>
    let tail := buildPLo0SegN lgsLoS pEnd (Nat.add r 1) rest
    let raw := match Nat.beq r 0 with
      | true => 0
      | false => Nat.mul r (Nat.sub lgsLoS (Nat.add (lnGbHiLit r) EPS_TOP_NAT))
    nMaxSub raw (tail.headD 0) zh :: tail

/-- Stage 3: `pHi0[start..endIdx]` shifted by `+r*ZOFF`. -/
def buildPHiSegN (endIdx pEnd : Nat) : Nat → Nat → List Nat → List Nat
  | _, _, [] => [pEnd]
  | _, prev, [_] => [prev, pEnd]
  | i, prev, zh :: rest =>
    let L := Nat.sub endIdx i
    let ceCand := Nat.add (nCeilDiv (Nat.add (Nat.mul (Nat.sub L 1) prev) pEnd) L) (cNat L)
    let nxt := nMin ceCand (Nat.add prev zh)
    prev :: buildPHiSegN endIdx pEnd (Nat.add i 1) nxt rest

/-- Stage 4a: `zHi[m..s-1]` shifted by `+ZOFF`, returning `(list, zHi[s-1])`. -/
def buildZHiHiN (s pHiS : Nat) : Nat → List Nat → List Nat → List Nat → List Nat × Nat
  | _, [zh0], pl :: _, [ph1] =>
    let v := nMin zh0 (Nat.sub ph1 pl)
    ([v], v)
  | u, zh0 :: zh0r, pl :: plr, ph1 :: ph1r =>
    let (tail, zEnd) := buildZHiHiN s pHiS (Nat.add u 1) zh0r plr ph1r
    let L := Nat.sub s u
    let v0 := nMin zh0 (Nat.sub ph1 pl)
    let v1 := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT) (Nat.add zEnd (hkzDropTbl L))
    let v2 := Nat.add (nCeilDiv (Nat.sub pHiS pl) L) (cNat L)
    let v := nMin v0 (nMin v1 v2)
    (v :: tail, zEnd)
  | _, _, _, _ => ([], 0)

/-- Stage 4b: `zHi[0..m-1]` shifted by `+ZOFF`, returning `(list, zHi[m-1])`. -/
def buildZHiLoN (s m pHiM pHiS zHiM : Nat) : Nat → List Nat → List Nat → List Nat → List Nat × Nat
  | u, [zh0], pl :: _, [ph1] =>
    let v0 := nMin (nMin zh0 (Nat.sub ph1 pl)) (Nat.add zHiM LN_LLL_NAT)
    let L2 := Nat.sub s m
    let v := match Nat.ble 2 L2 with
      | true =>
        let num := Nat.add (Nat.sub pHiS pl) (Nat.mul L2 (Nat.add (cNat L2) LN_LLL_NAT))
        nMin v0 (nCeilDiv num (Nat.sub s u))
      | false => v0
    ([v], v)
  | u, zh0 :: zh0r, pl :: plr, ph1 :: ph1r =>
    let (tail, zEnd) := buildZHiLoN s m pHiM pHiS zHiM (Nat.add u 1) zh0r plr ph1r
    let L1 := Nat.sub m u
    let L2 := Nat.sub s m
    let v0 := nMin zh0 (Nat.sub ph1 pl)
    let v1 := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT) (Nat.add zEnd (hkzDropTbl L1))
    let v2 := Nat.add (nCeilDiv (Nat.sub pHiM pl) L1) (cNat L1)
    let vBase := nMin v0 (nMin v1 v2)
    let v := match Nat.ble 2 L2 with
      | true =>
        let num := Nat.add (Nat.add (Nat.sub pHiS pl) (Nat.mul L1 (cNat L1)))
                           (Nat.mul L2 (Nat.add (Nat.add (cNat L2) LN_LLL_NAT) (hkzDropTbl L1)))
        nMin vBase (nCeilDiv num (Nat.sub s u))
      | false => vBase
    (v :: tail, zEnd)
  | _, _, _, _ => ([], 0)

/-- Stage 5a: `pLo1` backward tighten via `zHi`. -/
def buildPLo1SegN (pEnd : Nat) : List Nat → List Nat → List Nat
  | _, [] => [pEnd]
  | pl :: plr, zh :: zhr =>
    let tail := buildPLo1SegN pEnd plr zhr
    nMaxSub pl (tail.headD 0) zh :: tail
  | [], _ :: _ => [pEnd]

/-- Stage 5b: `diffLo[m..s]` lower-bounding `Q_r - Q_m`, returning `(ok, list)`. -/
def buildDiffLoN (pHiM diffS : Nat) : List Nat → List Nat → Bool × List Nat
  | _, [] => (true, [diffS])
  | pl :: plr, zh :: zhr =>
    let (okT, tail) := buildDiffLoN pHiM diffS plr zhr
    let dNxt := tail.headD 0
    match Nat.ble zh dNxt with
    | true => (okT, nMaxSub (Nat.sub dNxt zh) pl pHiM :: tail)
    | false =>
      match Nat.ble pHiM pl with
      | true => (okT, Nat.sub pl pHiM :: tail)
      | false => (false, 0 :: tail)
  | [], _ :: _ => (false, [diffS])

/-- Stage 6a: `zLo[0..m-1]` shifted by `+ZOFF`, returning `(ok, list, zLo[m-1])`. -/
def buildZLoLoN : Nat → Option (Nat × Nat) → List Nat → List Nat → Bool × List Nat × Nat
  | _, _, [], _ => (false, [], 0)
  | _, _, _, [] => (false, [], 0)
  | u, st, pl1 :: pl1r, ph :: phr =>
    let ok0 := Nat.ble ph pl1
    let vDiff := Nat.sub pl1 ph
    let v := match st with
      | none => vDiff
      | some (z0, zPrev) =>
        let v1 := nMaxSub vDiff zPrev LN_LOVASZ_NAT
        let v2 := nMaxSubDiv v1 pl1 (hkzTailTbl (Nat.add u 1)) (Nat.add u 1)
        nMaxSub v2 z0 (hkzDropTbl (Nat.add u 1))
    let stNext := match st with
      | none => some (v, v)
      | some (z0, _) => some (z0, v)
    match pl1r with
    | [] => (ok0, [v], v)
    | _ :: _ =>
      let (okT, tail, zLast) := buildZLoLoN (Nat.add u 1) stNext pl1r phr
      (ok0 && okT, v :: tail, zLast)

/-- Stage 6b: `zLo[m..s-1]` shifted by `+ZOFF`, returning `(ok, list)`. -/
def buildZLoHiN (m zLoM1 : Nat) : Nat → Option (Nat × Nat) → List Nat → List Nat → List Nat → Bool × List Nat
  | _, _, [], _, _ => (true, [])
  | _, _, _, [], _ => (false, [])
  | _, _, _, _, [] => (false, [])
  | u, st, pl1 :: pl1r, ph :: phr, dl1 :: dl1r =>
    let k := Nat.sub (Nat.add u 1) m
    let ok0 := Nat.ble ph pl1
    let vDiff := Nat.sub pl1 ph
    let v1 := match st with
      | none => nMaxSub vDiff zLoM1 LN_LLL_NAT
      | some (_, zPrev) => nMaxSub vDiff zPrev LN_LOVASZ_NAT
    let htk := hkzTailTbl k
    let v2 := nMaxSubDiv v1 dl1 htk k
    let crossSub := Nat.add (Nat.add (hkzTailTbl m) (Nat.mul m (Nat.add LN_LLL_NAT (hkzDropTbl k)))) htk
    let v3 := nMaxSubDiv v2 pl1 crossSub (Nat.add u 1)
    let v := match st with
      | none => v3
      | some (zM, _) => nMaxSub v3 zM (hkzDropTbl k)
    let stNext := match st with
      | none => some (v, v)
      | some (zM, _) => some (zM, v)
    let (okT, tail) := buildZLoHiN m zLoM1 (Nat.add u 1) stNext pl1r phr dl1r
    (ok0 && okT, v :: tail)

/-- Master pure-`Nat` `O(s)` exact Q24 analytic box builder (shifted by `+ZOFF`). -/
def computeAnBoxNat (s b_prev : Nat) (t0Q24 : Int) (t1Opt : Option Int) (uValQ24 : Nat) :
    Bool × List Nat × List Nat :=
  let m := Nat.sub s b_prev
  let t0Off := Int.add t0Q24 (ZOFF : Int)
  let t1Ok := match t1Opt with
    | none => true
    | some t1 => intBle 0 (Int.add t1 (ZOFF : Int))
  match Nat.ble 1 m && Nat.blt m s && intBle 0 t0Off && t1Ok with
  | false => (false, [], [])
  | true =>
    let t0S := t0Off.toNat
    let t1SOpt := match t1Opt with
      | none => none
      | some t1 => some (Int.add t1 (ZOFF : Int)).toNat
    let lgsHiS := Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)
    let lgsLoS := Nat.add ZOFF (Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT)
    -- Stage 1: zHi0
    let zHi0Hi := buildZHi0HiN s lgsHiS m (Nat.sub (Nat.sub s m) 1)
    let zHi0Lo := buildZHi0LoN m (Nat.add (zHi0Hi.headD 0) LN_LLL_NAT) 0 (Nat.sub m 1)
    -- Stage 2: pLo0
    let pLoS := Nat.mul s t0S
    let pLo0Hi := buildPLo0SegN lgsLoS pLoS m zHi0Hi
    let pLo0LoFull := buildPLo0SegN lgsLoS (pLo0Hi.headD 0) 0 zHi0Lo
    -- Stage 3: pHi0
    let sumHiLo := sumNat zHi0Lo
    let sumHiAll := Nat.add sumHiLo (sumNat zHi0Hi)
    let pHiS := match t1SOpt with
      | some t1S => nMin (Nat.mul s t1S) sumHiAll
      | none => sumHiAll
    let pHiM := nMin (Nat.add (nCeilDiv (Nat.mul m pHiS) s) uValQ24) sumHiLo
    let pHi0LoFull := buildPHiSegN m pHiM 0 0 zHi0Lo
    let pHi0HiFull := buildPHiSegN s pHiS m pHiM zHi0Hi
    -- Stage 4: zHi
    let (zHiHi, _) := buildZHiHiN s pHiS m zHi0Hi pLo0Hi pHi0HiFull.tail
    let (zHiLo, _) := buildZHiLoN s m pHiM pHiS (zHiHi.headD 0) 0 zHi0Lo pLo0LoFull pHi0LoFull.tail
    -- Stage 5: pLo1 & diffLo
    let pLo1Hi := buildPLo1SegN pLoS pLo0Hi zHiHi
    let pLo1LoFull := buildPLo1SegN (pLo1Hi.headD 0) pLo0LoFull zHiLo
    let smT0 := Nat.mul (Nat.sub s m) t0S
    let okDiffS := Nat.ble uValQ24 smT0
    let diffS := nMaxSub (Nat.sub smT0 uValQ24) pLoS pHiM
    let (okDiff, diffLo) := buildDiffLoN pHiM diffS pLo1Hi.tail zHiHi.tail
    -- Stage 6: zLo
    let (okLo, zLoLo, zLoM1) := buildZLoLoN 0 none pLo1LoFull.tail pHi0LoFull
    let (okHi, zLoHi) := buildZLoHiN m zLoM1 m none pLo1Hi.tail pHi0HiFull diffLo
    (okDiffS && okDiff && okLo && okHi, zLoLo ++ zLoHi, zHiLo ++ zHiHi)

/-- Signed `(List Int × List Int)` wrapper over `computeAnBoxNat` (unshifted Q24). -/
def computeAnBox (s b_prev : Nat) (t0Q24 : Int) (t1Opt : Option Int) (uValQ24 : Nat) :
    Bool × List Int × List Int :=
  let (ok, loN, hiN) := computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24
  (ok, loN.map (fun (n : Nat) => (n : Int) - (ZOFF : Int)), hiN.map (fun (n : Nat) => (n : Int) - (ZOFF : Int)))

/-! ## Section 4: Pure-`Nat` List Bound Predicates & Soundness Proofs -/

private def ListUpperN (start : Nat) (f : Nat → ℝ) (xs : List Nat) : Prop :=
  ∀ k < xs.length, f (start + k) ≤ (xs.getD k 0 : ℝ) / (D24 : ℝ)

private def ListLowerN (start : Nat) (f : Nat → ℝ) (xs : List Nat) : Prop :=
  ∀ k < xs.length, (xs.getD k 0 : ℝ) / (D24 : ℝ) ≤ f (start + k)

private theorem listUpperN_cons {start : Nat} {f : Nat → ℝ} {v : Nat} {xs : List Nat}
    (hv : f start ≤ (v : ℝ) / (D24 : ℝ)) (hxs : ListUpperN (start + 1) f xs) :
    ListUpperN start f (v :: xs) := by
  intro k hk
  cases k with
  | zero => simpa using hv
  | succ k' =>
    have h := hxs k' (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h

private theorem listLowerN_cons {start : Nat} {f : Nat → ℝ} {v : Nat} {xs : List Nat}
    (hv : (v : ℝ) / (D24 : ℝ) ≤ f start) (hxs : ListLowerN (start + 1) f xs) :
    ListLowerN start f (v :: xs) := by
  intro k hk
  cases k with
  | zero => simpa using hv
  | succ k' =>
    have h := hxs k' (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h

private theorem listUpperN_head {start : Nat} {f : Nat → ℝ} {v : Nat} {xs : List Nat}
    (h : ListUpperN start f (v :: xs)) : f start ≤ (v : ℝ) / (D24 : ℝ) := by
  simpa using h 0 (by simp)

private theorem listUpperN_tail {start : Nat} {f : Nat → ℝ} {v : Nat} {xs : List Nat}
    (h : ListUpperN start f (v :: xs)) : ListUpperN (start + 1) f xs := by
  intro k hk
  have h1 := h (k + 1) (by simpa using hk)
  simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private theorem listLowerN_head {start : Nat} {f : Nat → ℝ} {v : Nat} {xs : List Nat}
    (h : ListLowerN start f (v :: xs)) : (v : ℝ) / (D24 : ℝ) ≤ f start := by
  simpa using h 0 (by simp)

private theorem listLowerN_tail {start : Nat} {f : Nat → ℝ} {v : Nat} {xs : List Nat}
    (h : ListLowerN start f (v :: xs)) : ListLowerN (start + 1) f xs := by
  intro k hk
  have h1 := h (k + 1) (by simpa using hk)
  simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private theorem listUpperN_append {a : Nat} {f : Nat → ℝ} {xs ys : List Nat}
    (hx : ListUpperN a f xs) (hy : ListUpperN (a + xs.length) f ys) :
    ListUpperN a f (xs ++ ys) := by
  intro k hk
  simp only [List.length_append] at hk
  by_cases hkx : k < xs.length
  · have hget : (xs ++ ys).getD k 0 = xs.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkx]
    rw [hget]; exact hx k hkx
  · have hge : xs.length ≤ k := by omega
    have hget : (xs ++ ys).getD k 0 = ys.getD (k - xs.length) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [hget]
    have h1 := hy (k - xs.length) (by omega)
    rwa [show a + xs.length + (k - xs.length) = a + k by omega] at h1

private theorem listLowerN_append {a : Nat} {f : Nat → ℝ} {xs ys : List Nat}
    (hx : ListLowerN a f xs) (hy : ListLowerN (a + xs.length) f ys) :
    ListLowerN a f (xs ++ ys) := by
  intro k hk
  simp only [List.length_append] at hk
  by_cases hkx : k < xs.length
  · have hget : (xs ++ ys).getD k 0 = xs.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkx]
    rw [hget]; exact hx k hkx
  · have hge : xs.length ≤ k := by omega
    have hget : (xs ++ ys).getD k 0 = ys.getD (k - xs.length) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [hget]
    have h1 := hy (k - xs.length) (by omega)
    rwa [show a + xs.length + (k - xs.length) = a + k by omega] at h1

private theorem sum_ico_succ (f : Nat → ℝ) (a b : Nat) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a (b + 1), f j = (∑ j ∈ Finset.Ico a b, f j) + f b := by
  have hs : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

private theorem sum_ico_split (f : Nat → ℝ) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ j ∈ Finset.Ico a c, f j = (∑ j ∈ Finset.Ico a b, f j) + ∑ j ∈ Finset.Ico b c, f j :=
  (Finset.sum_Ico_consecutive f hab hbc).symm

private theorem sumNat_upper {start : Nat} {w : Nat → ℝ} {xs : List Nat}
    (h : ListUpperN start w xs) :
    ∑ j ∈ Finset.Ico start (start + xs.length), w j ≤ (sumNat xs : ℝ) / (D24 : ℝ) := by
  induction xs generalizing start with
  | nil => simp [sumNat]
  | cons x rest ih =>
    have hx := listUpperN_head h
    have hrest := ih (listUpperN_tail h)
    have hsplit : Finset.Ico start (start + (x :: rest).length) =
        insert start (Finset.Ico (start + 1) (start + 1 + rest.length)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, List.length_cons]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [sumNat, nat_add_eq, Nat.cast_add]; rw [add_div]; linarith

private theorem hce_to_prefix_nat {a0 b0 i L : Nat} {w : Nat → ℝ}
    (hce : ∀ u, a0 ≤ u → u < b0 - 1 → ∀ k, 2 ≤ k → u + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * w u - (∑ j ∈ Finset.Ico (u + 1) (u + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hi0 : a0 ≤ i) (hL2 : 2 ≤ L) (hL160 : L ≤ 160) (hiL : i + L ≤ b0) :
    (L : ℝ) * w i - (∑ j ∈ Finset.Ico i (i + L), w j) ≤
      ((L : ℝ) * (cNat L : ℝ)) / (D24 : ℝ) := by
  have h1 := hce i hi0 (by omega) L hL2 hiL
  have hsplit : Finset.Ico i (i + L) = insert i (Finset.Ico (i + 1) (i + L)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hLsub : ((L - 1 : Nat) : ℝ) + 1 = (L : ℝ) := by
    have : (L - 1) + 1 = L := by omega
    exact_mod_cast this
  have hlhs : (L : ℝ) * w i - (w i + ∑ j ∈ Finset.Ico (i + 1) (i + L), w j) =
      ((L - 1 : Nat) : ℝ) * w i - ∑ j ∈ Finset.Ico (i + 1) (i + L), w j := by
    rw [← hLsub]; ring
  rw [hlhs]
  have hrhs : ((L : Int) * ((lnGbCENat160 L : Int) + EPS_FP_Q24) : ℝ) = (L : ℝ) * (cNat L : ℝ) := by
    unfold cNat EPS_FP_Q24; rw [nat_add_eq, lnGbHiLit_eq hL160]; push_cast; ring
  rw [hrhs] at h1
  exact h1

/-! ### Stage 1 Soundness -/

private theorem buildZHi0HiN_sound {s m lgsHiS : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hm : m < s)
    (htail : w (s - 1) ≤ (lgsHiS : ℝ) / (D24 : ℝ))
    (hlov : ∀ i, m ≤ i → i < s - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (rem u : Nat), m ≤ u → u + rem + 1 = s →
      (buildZHi0HiN s lgsHiS u rem).length = rem + 1 ∧
      ListUpperN u w (buildZHi0HiN s lgsHiS u rem) := by
  intro rem
  induction rem with
  | zero =>
    intro u _ hu
    have hus : u = s - 1 := by omega
    subst hus; unfold buildZHi0HiN
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa using htail
  | succ rem' ih =>
    intro u hmu hu
    have ⟨hlen, hup⟩ := ih (u + 1) (by omega) (by omega)
    unfold buildZHi0HiN
    set tail := buildZHi0HiN s lgsHiS (Nat.add u 1) rem'
    have hhead : w (u + 1) ≤ (tail.headD 0 : ℝ) / (D24 : ℝ) := by
      cases htc : tail with
      | nil => simp [htc] at hlen
      | cons hd tl => rw [htc] at hup; simpa using listUpperN_head hup
    have hv1 : w u ≤ ((Nat.add (tail.headD 0) LN_LOVASZ_NAT : Nat) : ℝ) / (D24 : ℝ) := by
      have hlov_u := hlov u hmu (by omega)
      unfold LN_LOVASZ_Q24 at hlov_u
      rw [nat_add_eq, Nat.cast_add, add_div]; push_cast at hlov_u; linarith
    have hv2 : w u ≤ ((Nat.add lgsHiS (hkzDropTbl (Nat.sub s u)) : Nat) : ℝ) / (D24 : ℝ) := by
      have hdrop := hkzDropTbl_sound (a0 := u) (b0 := s) (u := s - 1) hs160 (le_refl _) (by omega) (by omega)
        (fun i hi1 hi2 => hlov i (by omega) hi2) (fun i hi1 hi2 k hk1 hk2 => hce i (by omega) hi2 k hk1 hk2)
      rw [show s - 1 + 1 - u = s - u by omega] at hdrop
      rw [nat_add_eq, nat_sub_eq, Nat.cast_add, add_div]; linarith
    exact ⟨by simp [hlen], listUpperN_cons (real_le_nMin hv1 hv2) hup⟩

private theorem buildZHi0LoN_sound {s m zEnd : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hm1 : 1 ≤ m) (hms : m < s)
    (hend : w (m - 1) ≤ (zEnd : ℝ) / (D24 : ℝ))
    (hlov : ∀ i, i < m - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, i < m - 1 → ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (rem u : Nat), u + rem + 1 = m →
      (buildZHi0LoN m zEnd u rem).length = rem + 1 ∧
      ListUpperN u w (buildZHi0LoN m zEnd u rem) := by
  intro rem
  induction rem with
  | zero =>
    intro u hu
    have hum : u = m - 1 := by omega
    subst hum; unfold buildZHi0LoN
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa using hend
  | succ rem' ih =>
    intro u hu
    have ⟨hlen, hup⟩ := ih (u + 1) (by omega)
    unfold buildZHi0LoN
    set tail := buildZHi0LoN m zEnd (Nat.add u 1) rem'
    have hhead : w (u + 1) ≤ (tail.headD 0 : ℝ) / (D24 : ℝ) := by
      cases htc : tail with
      | nil => simp [htc] at hlen
      | cons hd tl => rw [htc] at hup; simpa using listUpperN_head hup
    have hv1 : w u ≤ ((Nat.add (tail.headD 0) LN_LOVASZ_NAT : Nat) : ℝ) / (D24 : ℝ) := by
      have hlov_u := hlov u (by omega)
      unfold LN_LOVASZ_Q24 at hlov_u
      rw [nat_add_eq, Nat.cast_add, add_div]; push_cast at hlov_u; linarith
    have hv2 : w u ≤ ((Nat.add zEnd (hkzDropTbl (Nat.sub m u)) : Nat) : ℝ) / (D24 : ℝ) := by
      have hdrop := hkzDropTbl_sound (a0 := u) (b0 := m) (u := m - 1) hs160 (by omega) (by omega) (by omega)
        (fun i _ hi2 => hlov i hi2) (fun i _ hi2 k hk1 hk2 => hce i hi2 k hk1 hk2)
      rw [show m - 1 + 1 - u = m - u by omega] at hdrop
      rw [nat_add_eq, nat_sub_eq, Nat.cast_add, add_div]; linarith
    exact ⟨by simp [hlen], listUpperN_cons (real_le_nMin hv1 hv2) hup⟩

/-! ### Stage 2 Soundness -/

private theorem buildPLo0SegN_sound {s lgsLoS pEnd : Nat} {w : Nat → ℝ}
    (hpref : ∀ r, 1 ≤ r → r < s →
      ((Nat.mul r (Nat.sub lgsLoS (Nat.add (lnGbHiLit r) EPS_TOP_NAT)) : Nat) : ℝ) / (D24 : ℝ) ≤
        ∑ j ∈ Finset.Ico 0 r, w j) :
    ∀ (xs : List Nat) (start : Nat),
      start + xs.length ≤ s →
      (pEnd : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (start + xs.length), w j →
      ListUpperN start w xs →
      (buildPLo0SegN lgsLoS pEnd start xs).length = xs.length + 1 ∧
      ListLowerN start (fun r => ∑ j ∈ Finset.Ico 0 r, w j) (buildPLo0SegN lgsLoS pEnd start xs) := by
  intro xs
  induction xs with
  | nil =>
    intro start _ hEnd _
    unfold buildPLo0SegN
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa using hEnd
  | cons zh rest ih =>
    intro start hle hEnd hup
    have hEnd' : (pEnd : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 ((start + 1) + rest.length), w j := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hEnd
    have ⟨hlen, hlo⟩ := ih (start + 1) (by simp [List.length_cons] at hle; omega) hEnd' (listUpperN_tail hup)
    unfold buildPLo0SegN
    set tail := buildPLo0SegN lgsLoS pEnd (Nat.add start 1) rest
    have hhead : (tail.headD 0 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (start + 1), w j := by
      cases htc : tail with
      | nil => simp [htc] at hlen
      | cons hd tl => rw [htc] at hlo; simpa using listLowerN_head hlo
    have hzh := listUpperN_head hup
    have hv_bwd : ((tail.headD 0 : ℝ) - (zh : ℝ)) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 start, w j := by
      have hsp := sum_ico_succ w 0 start (Nat.zero_le _)
      rw [sub_div]; linarith
    have hv_raw : ((match Nat.beq start 0 with
        | true => 0
        | false => Nat.mul start (Nat.sub lgsLoS (Nat.add (lnGbHiLit start) EPS_TOP_NAT)) : Nat) : ℝ) / (D24 : ℝ) ≤
        ∑ j ∈ Finset.Ico 0 start, w j := by
      cases hb : Nat.beq start 0 with
      | true =>
        have hs0 : start = 0 := Nat.eq_of_beq_eq_true hb
        subst hs0; simp
      | false =>
        have hspos : 1 ≤ start := by
          by_contra h; push Not at h
          have : start = 0 := by omega
          subst this; simp at hb
        simp only [List.length_cons] at hle
        exact hpref start hspos (by omega)
    exact ⟨by simp [hlen], listLowerN_cons (nMaxSub_le_real hv_raw hv_bwd) hlo⟩

/-! ### Stage 3 Soundness -/

private theorem buildPHiSegN_sound {s a0 endIdx pEnd : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hend_le : endIdx ≤ s)
    (hEnd : ∑ j ∈ Finset.Ico 0 endIdx, w j ≤ (pEnd : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < endIdx - 1 → ∀ k, 2 ≤ k → i + k ≤ endIdx →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (xs : List Nat) (i prev : Nat),
      a0 ≤ i → i + xs.length = endIdx →
      ∑ j ∈ Finset.Ico 0 i, w j ≤ (prev : ℝ) / (D24 : ℝ) →
      ListUpperN i w xs →
      (buildPHiSegN endIdx pEnd i prev xs).length = xs.length + 1 ∧
      ListUpperN i (fun r => ∑ j ∈ Finset.Ico 0 r, w j) (buildPHiSegN endIdx pEnd i prev xs) := by
  intro xs
  induction xs with
  | nil =>
    intro i prev _ hi _ _
    have hie : i = endIdx := by simpa using hi
    subst hie; unfold buildPHiSegN
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa using hEnd
  | cons zh rest ih =>
    intro i prev hi0 hi hprev hup
    cases rest with
    | nil =>
      have hi1 : i + 1 = endIdx := by simpa using hi
      unfold buildPHiSegN
      refine ⟨rfl, listUpperN_cons hprev fun k hk => ?_⟩
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simpa [hi1] using hEnd
    | cons zh2 rest2 =>
      set L := endIdx - i
      have hL2 : 2 ≤ L := by simp [List.length_cons] at hi; omega
      have hL160 : L ≤ 160 := by omega
      have hzh := listUpperN_head hup
      have hnxt_step : ∑ j ∈ Finset.Ico 0 (i + 1), w j ≤ ((Nat.add prev zh : Nat) : ℝ) / (D24 : ℝ) := by
        rw [sum_ico_succ w 0 i (Nat.zero_le _), nat_add_eq, Nat.cast_add, add_div]; linarith
      have hnxt_ce : ∑ j ∈ Finset.Ico 0 (i + 1), w j ≤
          ((Nat.add (nCeilDiv (Nat.add (Nat.mul (Nat.sub L 1) prev) pEnd) L) (cNat L) : Nat) : ℝ) / (D24 : ℝ) := by
        have hce_i := hce_to_prefix_nat hce hi0 hL2 hL160 (by omega)
        rw [show i + L = endIdx by omega] at hce_i
        have hsp1 := sum_ico_succ w 0 i (Nat.zero_le _)
        have hsp2 := sum_ico_split w 0 i endIdx (Nat.zero_le _) (by omega)
        have hLsub : ((L - 1 : Nat) : ℝ) + 1 = (L : ℝ) := by
          have : (L - 1) + 1 = L := by omega
          exact_mod_cast this
        have halg : (L : ℝ) * (∑ j ∈ Finset.Ico 0 (i + 1), w j - (cNat L : ℝ) / (D24 : ℝ)) ≤
            ((Nat.add (Nat.mul (Nat.sub L 1) prev) pEnd : Nat) : ℝ) / (D24 : ℝ) := by
          simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul]
          have h1 : (L : ℝ) * ∑ j ∈ Finset.Ico 0 (i + 1), w j - ((L - 1 : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 i, w j -
              ∑ j ∈ Finset.Ico 0 endIdx, w j = (L : ℝ) * w i - ∑ j ∈ Finset.Ico i endIdx, w j := by
            rw [hsp1, hsp2, ← hLsub]; ring
          have hmul_prev : ((L - 1 : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 i, w j ≤
              ((L - 1 : Nat) : ℝ) * ((prev : ℝ) / (D24 : ℝ)) :=
            mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg _)
          have hmul_c : (L : ℝ) * ((cNat L : ℝ) / (D24 : ℝ)) = ((L : ℝ) * (cNat L : ℝ)) / (D24 : ℝ) := by ring
          have hmul_p : (((L - 1 : Nat) : ℝ) * (prev : ℝ) + (pEnd : ℝ)) / (D24 : ℝ) =
              ((L - 1 : Nat) : ℝ) * ((prev : ℝ) / (D24 : ℝ)) + (pEnd : ℝ) / (D24 : ℝ) := by ring
          rw [mul_sub, hmul_c, hmul_p]; linarith
        have hc := real_le_nCeilDiv (by omega : 0 < L) halg
        rw [nat_add_eq, Nat.cast_add, add_div]; linarith
      set nxt := nMin (Nat.add (nCeilDiv (Nat.add (Nat.mul (Nat.sub L 1) prev) pEnd) L) (cNat L)) (Nat.add prev zh)
      have hnxt : ∑ j ∈ Finset.Ico 0 (i + 1), w j ≤ (nxt : ℝ) / (D24 : ℝ) := real_le_nMin hnxt_ce hnxt_step
      have ⟨hlen, hup_rest⟩ := ih (i + 1) nxt (by omega) (by simp [List.length_cons] at hi ⊢; omega) hnxt (listUpperN_tail hup)
      unfold buildPHiSegN
      dsimp only
      have hL_def : Nat.sub endIdx i = L := rfl
      have hi_def : Nat.add i 1 = i + 1 := rfl
      rw [hL_def, hi_def]
      exact ⟨by rw [List.length_cons, hlen]; simp, listUpperN_cons hprev hup_rest⟩

/-! ### Stage 4 Soundness -/

private theorem buildZHiHiN_sound {s m pHiS : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hm : m < s)
    (hpHiS : ∑ j ∈ Finset.Ico 0 s, w j ≤ (pHiS : ℝ) / (D24 : ℝ))
    (hlov : ∀ i, m ≤ i → i < s - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (z0s pls ph1s : List Nat) (u : Nat),
      m ≤ u → 1 ≤ z0s.length → u + z0s.length = s →
      pls.length = z0s.length + 1 → ph1s.length = z0s.length →
      ListUpperN u w z0s →
      ListLowerN u (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pls →
      ListUpperN (u + 1) (fun r => ∑ j ∈ Finset.Ico 0 r, w j) ph1s →
      (buildZHiHiN s pHiS u z0s pls ph1s).1.length = z0s.length ∧
      ListUpperN u w (buildZHiHiN s pHiS u z0s pls ph1s).1 ∧
      w (s - 1) ≤ ((buildZHiHiN s pHiS u z0s pls ph1s).2 : ℝ) / (D24 : ℝ) := by
  intro z0s
  induction z0s with
  | nil => intro _ _ _ _ h1; simp at h1
  | cons zh0 zh0r ih =>
    intro pls ph1s u hmu _ hu hpls hph1 hz0 hpl hph
    cases pls with
    | nil => simp at hpls
    | cons pl plr =>
      cases ph1s with
      | nil => simp at hph1
      | cons ph1 ph1r =>
        have hzh0 := listUpperN_head hz0
        have hpl0 := listLowerN_head hpl
        have hph0 := listUpperN_head hph
        have hv_diff : w u ≤ ((Nat.sub ph1 pl : Nat) : ℝ) / (D24 : ℝ) := by
          have hsp := sum_ico_succ w 0 u (Nat.zero_le _)
          have hsub := div_le_div_of_nonneg_right (real_sub_le_nat_sub ph1 pl) d24_pos.le
          rw [sub_div] at hsub; linarith
        cases zh0r with
        | nil =>
          cases ph1r with
          | cons _ _ => simp at hph1
          | nil =>
            have hus : u = s - 1 := by simp at hu; omega
            unfold buildZHiHiN
            have hv := real_le_nMin hzh0 hv_diff
            refine ⟨rfl, listUpperN_cons hv (fun k hk => by simp at hk), by rwa [← hus]⟩
        | cons zh0' zh0r' =>
          cases ph1r with
          | nil => simp at hph1
          | cons ph1' ph1r' =>
            have ⟨hlen, hup_t, hEnd⟩ := ih plr (ph1' :: ph1r') (u + 1) (by omega) (by simp)
              (by simp at hu ⊢; omega) (by simp at hpls ⊢; omega) (by simp at hph1 ⊢; omega)
              (listUpperN_tail hz0) (listLowerN_tail hpl) (listUpperN_tail hph)
            unfold buildZHiHiN
            set res := buildZHiHiN s pHiS (Nat.add u 1) (zh0' :: zh0r') plr (ph1' :: ph1r')
            set L := s - u
            have hL2 : 2 ≤ L := by simp at hu; omega
            have hhead : w (u + 1) ≤ (res.1.headD 0 : ℝ) / (D24 : ℝ) := by
              cases htc : res.1 with
              | nil => simp [htc] at hlen
              | cons hd tl => rw [htc] at hup_t; simpa using listUpperN_head hup_t
            have hv_step : w u ≤ ((Nat.add (res.1.headD 0) LN_LOVASZ_NAT : Nat) : ℝ) / (D24 : ℝ) := by
              have hlov_u := hlov u hmu (by omega)
              unfold LN_LOVASZ_Q24 at hlov_u
              rw [nat_add_eq, Nat.cast_add, add_div]; push_cast at hlov_u; linarith
            have hv_drop : w u ≤ ((Nat.add res.2 (hkzDropTbl L) : Nat) : ℝ) / (D24 : ℝ) := by
              have hdrop := hkzDropTbl_sound (a0 := u) (b0 := s) (u := s - 1) hs160 (le_refl _) (by omega) (by omega)
                (fun i hi1 hi2 => hlov i (by omega) hi2) (fun i hi1 hi2 k hk1 hk2 => hce i (by omega) hi2 k hk1 hk2)
              rw [show s - 1 + 1 - u = L by omega] at hdrop
              rw [nat_add_eq, Nat.cast_add, add_div]; linarith
            have hv_ce : w u ≤ ((Nat.add (nCeilDiv (Nat.sub pHiS pl) L) (cNat L) : Nat) : ℝ) / (D24 : ℝ) := by
              have hce_u := hce_to_prefix_nat hce hmu hL2 (by omega) (by omega)
              rw [show u + L = s by omega] at hce_u
              have hsp := sum_ico_split w 0 u s (Nat.zero_le _) (by omega)
              have hsub := div_le_div_of_nonneg_right (real_sub_le_nat_sub pHiS pl) d24_pos.le
              rw [sub_div] at hsub
              have halg : (L : ℝ) * (w u - (cNat L : ℝ) / (D24 : ℝ)) ≤ ((Nat.sub pHiS pl : Nat) : ℝ) / (D24 : ℝ) := by
                rw [mul_sub, ← mul_div_assoc]; linarith
              have hc := real_le_nCeilDiv (by omega : 0 < L) halg
              rw [nat_add_eq, Nat.cast_add, add_div]; linarith
            have hv := real_le_nMin (real_le_nMin hzh0 hv_diff) (real_le_nMin (real_le_nMin hv_step hv_drop) hv_ce)
            exact ⟨by simp [hlen], listUpperN_cons hv hup_t, hEnd⟩

private theorem buildZHiLoN_sound {s m pHiM pHiS zHiM : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hm1 : 1 ≤ m) (hms : m < s)
    (hpHiM : ∑ j ∈ Finset.Ico 0 m, w j ≤ (pHiM : ℝ) / (D24 : ℝ))
    (hpHiS : ∑ j ∈ Finset.Ico 0 s, w j ≤ (pHiS : ℝ) / (D24 : ℝ))
    (hzHiM : w m ≤ (zHiM : ℝ) / (D24 : ℝ))
    (hbdry : w (m - 1) - w m ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ))
    (hlov_lo : ∀ i, i < m - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_lo : ∀ i, i < m - 1 → ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (z0s pls ph1s : List Nat) (u : Nat),
      1 ≤ z0s.length → u + z0s.length = m →
      pls.length = z0s.length + 1 → ph1s.length = z0s.length →
      ListUpperN u w z0s →
      ListLowerN u (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pls →
      ListUpperN (u + 1) (fun r => ∑ j ∈ Finset.Ico 0 r, w j) ph1s →
      (buildZHiLoN s m pHiM pHiS zHiM u z0s pls ph1s).1.length = z0s.length ∧
      ListUpperN u w (buildZHiLoN s m pHiM pHiS zHiM u z0s pls ph1s).1 ∧
      w (m - 1) ≤ ((buildZHiLoN s m pHiM pHiS zHiM u z0s pls ph1s).2 : ℝ) / (D24 : ℝ) := by
  have hbdryN : w (m - 1) - w m ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ) := by
    unfold LN_LLL_Q24 at hbdry; simpa using hbdry
  intro z0s
  induction z0s with
  | nil => intro _ _ _ h1; simp at h1
  | cons zh0 zh0r ih =>
    intro pls ph1s u _ hu hpls hph1 hz0 hpl hph
    cases pls with
    | nil => simp at hpls
    | cons pl plr =>
      cases ph1s with
      | nil => simp at hph1
      | cons ph1 ph1r =>
        have hzh0 := listUpperN_head hz0
        have hpl0 := listLowerN_head hpl
        have hph0 := listUpperN_head hph
        have hv_diff : w u ≤ ((Nat.sub ph1 pl : Nat) : ℝ) / (D24 : ℝ) := by
          have hsp := sum_ico_succ w 0 u (Nat.zero_le _)
          have hsub := div_le_div_of_nonneg_right (real_sub_le_nat_sub ph1 pl) d24_pos.le
          rw [sub_div] at hsub; linarith
        cases zh0r with
        | nil =>
          cases ph1r with
          | cons _ _ => simp at hph1
          | nil =>
            have hum : u = m - 1 := by simp at hu; omega
            have hv_bdry : w u ≤ ((Nat.add zHiM LN_LLL_NAT : Nat) : ℝ) / (D24 : ℝ) := by
              rw [hum, nat_add_eq, Nat.cast_add, add_div]; linarith
            have hv0 := real_le_nMin (real_le_nMin hzh0 hv_diff) hv_bdry
            unfold buildZHiLoN
            set L2 := s - m
            have hv_all : w u ≤ ((match Nat.ble 2 L2 with
                | true => nMin (nMin (nMin zh0 (Nat.sub ph1 pl)) (Nat.add zHiM LN_LLL_NAT))
                    (nCeilDiv (Nat.add (Nat.sub pHiS pl) (Nat.mul L2 (Nat.add (cNat L2) LN_LLL_NAT))) (Nat.sub s u))
                | false => nMin (nMin zh0 (Nat.sub ph1 pl)) (Nat.add zHiM LN_LLL_NAT) : Nat) : ℝ) / (D24 : ℝ) := by
              cases hble : Nat.ble 2 L2 with
              | false => exact hv0
              | true =>
                have hL2 : 2 ≤ L2 := Nat.le_of_ble_eq_true hble
                have hce_m := hce_to_prefix_nat hce_hi (le_refl m) hL2 (by omega) (by omega)
                rw [show m + L2 = s by omega] at hce_m
                have hsp_ms := sum_ico_split w 0 m s (Nat.zero_le _) (by omega)
                have hsp_um := sum_ico_succ w 0 u (Nat.zero_le _)
                rw [show u + 1 = m by omega] at hsp_um
                have hsu_eq : ((s - u : Nat) : ℝ) = 1 + (L2 : ℝ) := by
                  have : s - u = 1 + L2 := by omega
                  exact_mod_cast this
                have hmul_b : (L2 : ℝ) * (w u - w m) ≤ (L2 : ℝ) * ((LN_LLL_NAT : ℝ) / (D24 : ℝ)) := by
                  rw [hum]; exact mul_le_mul_of_nonneg_left hbdryN (Nat.cast_nonneg _)
                have hsub := div_le_div_of_nonneg_right (real_sub_le_nat_sub pHiS pl) d24_pos.le
                rw [sub_div] at hsub
                have halg : ((Nat.sub s u : Nat) : ℝ) * w u ≤
                    ((Nat.add (Nat.sub pHiS pl) (Nat.mul L2 (Nat.add (cNat L2) LN_LLL_NAT)) : Nat) : ℝ) / (D24 : ℝ) := by
                  rw [nat_sub_eq, hsu_eq, nat_add_eq, nat_mul_eq, nat_add_eq]
                  push_cast
                  have hdiv_rw : (((Nat.sub pHiS pl : Nat) : ℝ) + (L2 : ℝ) * ((cNat L2 : ℝ) + (LN_LLL_NAT : ℝ))) / (D24 : ℝ) =
                      ((Nat.sub pHiS pl : Nat) : ℝ) / (D24 : ℝ) + ((L2 : ℝ) * (cNat L2 : ℝ)) / (D24 : ℝ) +
                      (L2 : ℝ) * ((LN_LLL_NAT : ℝ) / (D24 : ℝ)) := by ring
                  rw [hdiv_rw]; linarith
                exact real_le_nMin hv0 (real_le_nCeilDiv (by rw [nat_sub_eq]; omega) halg)
            refine ⟨rfl, listUpperN_cons hv_all (fun k hk => by simp at hk), by rwa [← hum]⟩
        | cons zh0' zh0r' =>
          cases ph1r with
          | nil => simp at hph1
          | cons ph1' ph1r' =>
            have ⟨hlen, hup_t, hEnd⟩ := ih plr (ph1' :: ph1r') (u + 1) (by simp)
              (by simp at hu ⊢; omega) (by simp at hpls ⊢; omega) (by simp at hph1 ⊢; omega)
              (listUpperN_tail hz0) (listLowerN_tail hpl) (listUpperN_tail hph)
            unfold buildZHiLoN
            set res := buildZHiLoN s m pHiM pHiS zHiM (Nat.add u 1) (zh0' :: zh0r') plr (ph1' :: ph1r')
            set L1 := m - u
            set L2 := s - m
            have hL1 : 2 ≤ L1 := by simp at hu; omega
            have hhead : w (u + 1) ≤ (res.1.headD 0 : ℝ) / (D24 : ℝ) := by
              cases htc : res.1 with
              | nil => simp [htc] at hlen
              | cons hd tl => rw [htc] at hup_t; simpa using listUpperN_head hup_t
            have hv_step : w u ≤ ((Nat.add (res.1.headD 0) LN_LOVASZ_NAT : Nat) : ℝ) / (D24 : ℝ) := by
              have hlov_u := hlov_lo u (by omega)
              unfold LN_LOVASZ_Q24 at hlov_u
              rw [nat_add_eq, Nat.cast_add, add_div]; push_cast at hlov_u; linarith
            have hdrop_u : w u - w (m - 1) ≤ (hkzDropTbl L1 : ℝ) / (D24 : ℝ) := by
              have hdrop := hkzDropTbl_sound (a0 := u) (b0 := m) (u := m - 1) hs160 (by omega) (by omega) (by omega)
                (fun i _ hi2 => hlov_lo i hi2) (fun i _ hi2 k hk1 hk2 => hce_lo i hi2 k hk1 hk2)
              rwa [show m - 1 + 1 - u = L1 by omega] at hdrop
            have hv_drop : w u ≤ ((Nat.add res.2 (hkzDropTbl L1) : Nat) : ℝ) / (D24 : ℝ) := by
              rw [nat_add_eq, Nat.cast_add, add_div]; linarith
            have hce_u := hce_to_prefix_nat (a0 := 0) (b0 := m) (fun i _ hi2 k hk1 hk2 => hce_lo i hi2 k hk1 hk2)
              (Nat.zero_le u) hL1 (by omega) (by omega)
            rw [show u + L1 = m by omega] at hce_u
            have hv_ce : w u ≤ ((Nat.add (nCeilDiv (Nat.sub pHiM pl) L1) (cNat L1) : Nat) : ℝ) / (D24 : ℝ) := by
              have hsp := sum_ico_split w 0 u m (Nat.zero_le _) (by omega)
              have hsub := div_le_div_of_nonneg_right (real_sub_le_nat_sub pHiM pl) d24_pos.le
              rw [sub_div] at hsub
              have halg : (L1 : ℝ) * (w u - (cNat L1 : ℝ) / (D24 : ℝ)) ≤ ((Nat.sub pHiM pl : Nat) : ℝ) / (D24 : ℝ) := by
                rw [mul_sub, ← mul_div_assoc]; linarith
              have hc := real_le_nCeilDiv (by omega : 0 < L1) halg
              rw [nat_add_eq, Nat.cast_add, add_div]; linarith
            set vBase := nMin (nMin zh0 (Nat.sub ph1 pl))
              (nMin (nMin (Nat.add (res.1.headD 0) LN_LOVASZ_NAT) (Nat.add res.2 (hkzDropTbl L1)))
                    (Nat.add (nCeilDiv (Nat.sub pHiM pl) L1) (cNat L1)))
            have hvBase : w u ≤ (vBase : ℝ) / (D24 : ℝ) :=
              real_le_nMin (real_le_nMin hzh0 hv_diff) (real_le_nMin (real_le_nMin hv_step hv_drop) hv_ce)
            have hv_all : w u ≤ ((match Nat.ble 2 L2 with
                | true =>
                  let num := Nat.add (Nat.add (Nat.sub pHiS pl) (Nat.mul L1 (cNat L1)))
                    (Nat.mul L2 (Nat.add (Nat.add (cNat L2) LN_LLL_NAT) (hkzDropTbl L1)))
                  nMin vBase (nCeilDiv num (Nat.sub s u))
                | false => vBase : Nat) : ℝ) / (D24 : ℝ) := by
              cases hble : Nat.ble 2 L2 with
              | false => exact hvBase
              | true =>
                have hL2 : 2 ≤ L2 := Nat.le_of_ble_eq_true hble
                have hce_m := hce_to_prefix_nat hce_hi (le_refl m) hL2 (by omega) (by omega)
                rw [show m + L2 = s by omega] at hce_m
                have hsp_um := sum_ico_split w 0 u m (Nat.zero_le _) (by omega)
                have hsp_ms := sum_ico_split w 0 m s (Nat.zero_le _) (by omega)
                have hsu_eq : ((s - u : Nat) : ℝ) = (L1 : ℝ) + (L2 : ℝ) := by
                  have : s - u = L1 + L2 := by omega
                  exact_mod_cast this
                have hzm_diff : w u - w m ≤ ((LN_LLL_NAT : ℝ) + (hkzDropTbl L1 : ℝ)) / (D24 : ℝ) := by
                  rw [add_div]; linarith
                have hmul_b : (L2 : ℝ) * (w u - w m) ≤ (L2 : ℝ) * (((LN_LLL_NAT : ℝ) + (hkzDropTbl L1 : ℝ)) / (D24 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hzm_diff (Nat.cast_nonneg _)
                have hsub := div_le_div_of_nonneg_right (real_sub_le_nat_sub pHiS pl) d24_pos.le
                rw [sub_div] at hsub
                have halg : ((Nat.sub s u : Nat) : ℝ) * w u ≤
                    ((Nat.add (Nat.add (Nat.sub pHiS pl) (Nat.mul L1 (cNat L1)))
                      (Nat.mul L2 (Nat.add (Nat.add (cNat L2) LN_LLL_NAT) (hkzDropTbl L1))) : Nat) : ℝ) / (D24 : ℝ) := by
                  rw [nat_sub_eq, hsu_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_add_eq, nat_add_eq]
                  push_cast
                  have hdiv_rw : (((Nat.sub pHiS pl : Nat) : ℝ) + (L1 : ℝ) * (cNat L1 : ℝ) +
                      (L2 : ℝ) * ((cNat L2 : ℝ) + (LN_LLL_NAT : ℝ) + (hkzDropTbl L1 : ℝ))) / (D24 : ℝ) =
                      ((Nat.sub pHiS pl : Nat) : ℝ) / (D24 : ℝ) + ((L1 : ℝ) * (cNat L1 : ℝ)) / (D24 : ℝ) +
                      ((L2 : ℝ) * (cNat L2 : ℝ)) / (D24 : ℝ) +
                      (L2 : ℝ) * (((LN_LLL_NAT : ℝ) + (hkzDropTbl L1 : ℝ)) / (D24 : ℝ)) := by ring
                  rw [hdiv_rw]; linarith
                exact real_le_nMin hvBase (real_le_nCeilDiv (by rw [nat_sub_eq]; omega) halg)
            exact ⟨by simp [hlen], listUpperN_cons hv_all hup_t, hEnd⟩

/-! ### Stage 5 Soundness -/

private theorem buildPLo1SegN_sound {w : Nat → ℝ} :
    ∀ (zhs pls : List Nat) (start pEnd : Nat),
      pls.length = zhs.length + 1 →
      (pEnd : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (start + zhs.length), w j →
      ListLowerN start (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pls →
      ListUpperN start w zhs →
      (buildPLo1SegN pEnd pls zhs).length = zhs.length + 1 ∧
      ListLowerN start (fun r => ∑ j ∈ Finset.Ico 0 r, w j) (buildPLo1SegN pEnd pls zhs) := by
  intro zhs
  induction zhs with
  | nil =>
    intro pls start pEnd _ hEnd _ _
    unfold buildPLo1SegN
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa using hEnd
  | cons zh zhr ih =>
    intro pls start pEnd hlen hEnd hpl hzh
    cases pls with
    | nil => simp at hlen
    | cons pl plr =>
      have hEnd' : (pEnd : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 ((start + 1) + zhr.length), w j := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 zhr.length] using hEnd
      have ⟨htlen, htlo⟩ := ih plr (start + 1) pEnd (by simp at hlen; omega) hEnd' (listLowerN_tail hpl) (listUpperN_tail hzh)
      unfold buildPLo1SegN
      set tail := buildPLo1SegN pEnd plr zhr
      have hhead : (tail.headD 0 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (start + 1), w j := by
        cases htc : tail with
        | nil => simp [htc] at htlen
        | cons hd tl => rw [htc] at htlo; simpa using listLowerN_head htlo
      have hpl0 := listLowerN_head hpl
      have hzh0 := listUpperN_head hzh
      have hv_bwd : ((tail.headD 0 : ℝ) - (zh : ℝ)) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 start, w j := by
        have hsp := sum_ico_succ w 0 start (Nat.zero_le _)
        rw [sub_div]; linarith
      exact ⟨by simp [htlen], listLowerN_cons (nMaxSub_le_real hpl0 hv_bwd) htlo⟩

private theorem buildDiffLoN_sound {m pHiM diffS : Nat} {w : Nat → ℝ}
    (hpHiM : ∑ j ∈ Finset.Ico 0 m, w j ≤ (pHiM : ℝ) / (D24 : ℝ)) :
    ∀ (zhs pls : List Nat) (start : Nat),
      m ≤ start → pls.length = zhs.length + 1 →
      (diffS : ℝ) / (D24 : ℝ) ≤ (∑ j ∈ Finset.Ico 0 (start + zhs.length), w j) - ∑ j ∈ Finset.Ico 0 m, w j →
      ListLowerN start (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pls →
      ListUpperN start w zhs →
      (buildDiffLoN pHiM diffS pls zhs).1 = true →
      (buildDiffLoN pHiM diffS pls zhs).2.length = zhs.length + 1 ∧
      ListLowerN start (fun r => (∑ j ∈ Finset.Ico 0 r, w j) - ∑ j ∈ Finset.Ico 0 m, w j)
        (buildDiffLoN pHiM diffS pls zhs).2 := by
  intro zhs
  induction zhs with
  | nil =>
    intro pls start _ _ hEnd _ _ _
    unfold buildDiffLoN
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa using hEnd
  | cons zh zhr ih =>
    intro pls start hms hlen hEnd hpl hzh hok
    cases pls with
    | nil => simp at hlen
    | cons pl plr =>
      have hEnd' : (diffS : ℝ) / (D24 : ℝ) ≤
          (∑ j ∈ Finset.Ico 0 ((start + 1) + zhr.length), w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 zhr.length] using hEnd
      unfold buildDiffLoN at hok ⊢
      have hpl0 := listLowerN_head hpl
      have hzh0 := listUpperN_head hzh
      have hv1 : ((pl : ℝ) - (pHiM : ℝ)) / (D24 : ℝ) ≤
          (∑ j ∈ Finset.Ico 0 start, w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
        rw [sub_div]; linarith
      cases hres : buildDiffLoN pHiM diffS plr zhr with
      | mk okT tail =>
        rw [hres] at hok; dsimp only at hok ⊢
        cases hb1 : Nat.ble zh (tail.headD 0) with
        | true =>
          rw [hb1] at hok; dsimp only at hok ⊢
          have hokT : (buildDiffLoN pHiM diffS plr zhr).1 = true := by rw [hres]; exact hok
          have ⟨htlen, htlo⟩ := ih plr (start + 1) (by omega) (by simp at hlen; omega) hEnd'
            (listLowerN_tail hpl) (listUpperN_tail hzh) hokT
          rw [hres] at htlen htlo; dsimp only at htlen htlo
          have hhead : (tail.headD 0 : ℝ) / (D24 : ℝ) ≤
              (∑ j ∈ Finset.Ico 0 (start + 1), w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
            cases htc : tail with
            | nil => simp [htc] at htlen
            | cons hd tl => rw [htc] at htlo; simpa using listLowerN_head htlo
          have hle := Nat.le_of_ble_eq_true hb1
          have hv2 : ((Nat.sub (tail.headD 0) zh : Nat) : ℝ) / (D24 : ℝ) ≤
              (∑ j ∈ Finset.Ico 0 start, w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
            have hsp := sum_ico_succ w 0 start (Nat.zero_le _)
            rw [nat_sub_eq, Nat.cast_sub hle, sub_div]; linarith
          exact ⟨by simp [htlen], listLowerN_cons (nMaxSub_le_real hv2 hv1) htlo⟩
        | false =>
          rw [hb1] at hok; dsimp only at hok ⊢
          cases hb2 : Nat.ble pHiM pl with
          | false => rw [hb2] at hok; simp at hok
          | true =>
            rw [hb2] at hok; dsimp only at hok ⊢
            have hokT : (buildDiffLoN pHiM diffS plr zhr).1 = true := by rw [hres]; exact hok
            have ⟨htlen, htlo⟩ := ih plr (start + 1) (by omega) (by simp at hlen; omega) hEnd'
              (listLowerN_tail hpl) (listUpperN_tail hzh) hokT
            rw [hres] at htlen htlo; dsimp only at htlen htlo
            have hle := Nat.le_of_ble_eq_true hb2
            have hv1' : ((Nat.sub pl pHiM : Nat) : ℝ) / (D24 : ℝ) ≤
                (∑ j ∈ Finset.Ico 0 start, w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
              rwa [nat_sub_eq, Nat.cast_sub hle]
            exact ⟨by simp [htlen], listLowerN_cons hv1' htlo⟩

/-! ### Stage 6 Soundness -/

private theorem buildZLoLoN_sound {s m : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hm1 : 1 ≤ m) (hms : m < s)
    (hlov : ∀ i, i < m - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, i < m - 1 → ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (pl1s phs : List Nat) (u : Nat) (st : Option (Nat × Nat)),
      1 ≤ pl1s.length → u + pl1s.length = m → phs.length = pl1s.length + 1 →
      (match st with
        | none => u = 0
        | some (z0, zPrev) => 1 ≤ u ∧ (z0 : ℝ) / (D24 : ℝ) ≤ w 0 ∧ (zPrev : ℝ) / (D24 : ℝ) ≤ w (u - 1)) →
      ListLowerN (u + 1) (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pl1s →
      ListUpperN u (fun r => ∑ j ∈ Finset.Ico 0 r, w j) phs →
      (buildZLoLoN u st pl1s phs).1 = true →
      (buildZLoLoN u st pl1s phs).2.1.length = pl1s.length ∧
      ListLowerN u w (buildZLoLoN u st pl1s phs).2.1 ∧
      ((buildZLoLoN u st pl1s phs).2.2 : ℝ) / (D24 : ℝ) ≤ w (m - 1) := by
  intro pl1s
  induction pl1s with
  | nil => intro _ _ _ h1; simp at h1
  | cons pl1 pl1r ih =>
    intro phs u st _ hu hphlen hst hpl1 hph hok
    cases phs with
    | nil => simp at hphlen
    | cons ph phr =>
      have hpl0 := listLowerN_head hpl1
      have hph0 := listUpperN_head hph
      have hok0 : Nat.ble ph pl1 = true := by
        cases pl1r with
        | nil => unfold buildZLoLoN at hok; exact hok
        | cons _ _ =>
          unfold buildZLoLoN at hok; dsimp only at hok
          exact (Bool.and_eq_true _ _).mp hok |>.1
      have hphle : ph ≤ pl1 := Nat.le_of_ble_eq_true hok0
      have hv_diff : ((Nat.sub pl1 ph : Nat) : ℝ) / (D24 : ℝ) ≤ w u := by
        have hsp := sum_ico_succ w 0 u (Nat.zero_le _)
        rw [nat_sub_eq, Nat.cast_sub hphle, sub_div]; linarith
      set v := match (generalizing := false) st with
        | none => Nat.sub pl1 ph
        | some (z0, zPrev) =>
          let v1 := nMaxSub (Nat.sub pl1 ph) zPrev LN_LOVASZ_NAT
          let v2 := nMaxSubDiv v1 pl1 (hkzTailTbl (Nat.add u 1)) (Nat.add u 1)
          nMaxSub v2 z0 (hkzDropTbl (Nat.add u 1))
      have hv_bound : (v : ℝ) / (D24 : ℝ) ≤ w u := by
        cases st with
        | none => exact hv_diff
        | some p =>
          rcases p with ⟨z0, zPrev⟩
          obtain ⟨hu1, hz0, hzPrev⟩ := hst
          have hv_step : ((zPrev : ℝ) - (LN_LOVASZ_NAT : ℝ)) / (D24 : ℝ) ≤ w u := by
            have hlov_p := hlov (u - 1) (by simp at hu; omega)
            rw [show u - 1 + 1 = u by omega] at hlov_p
            unfold LN_LOVASZ_Q24 at hlov_p
            rw [sub_div]; push_cast at hlov_p; linarith
          have hv_tail : ((pl1 : ℝ) - (hkzTailTbl (Nat.add u 1) : ℝ)) / (D24 : ℝ) ≤ ((Nat.add u 1 : Nat) : ℝ) * w u := by
            have htail := hkzTailTbl_sound (a0 := 0) (b0 := m) (u := u) hs160 (by omega) (Nat.zero_le _) (by simp at hu; omega)
              (fun i _ hi2 => hlov i hi2) (fun i _ hi2 k hk1 hk2 => hce i hi2 k hk1 hk2)
            rw [Nat.sub_zero] at htail
            rw [nat_add_eq, sub_div]; linarith
          have hv_drop : ((z0 : ℝ) - (hkzDropTbl (Nat.add u 1) : ℝ)) / (D24 : ℝ) ≤ w u := by
            have hdrop := hkzDropTbl_sound (a0 := 0) (b0 := m) (u := u) hs160 (by omega) (Nat.zero_le _) (by simp at hu; omega)
              (fun i _ hi2 => hlov i hi2) (fun i _ hi2 k hk1 hk2 => hce i hi2 k hk1 hk2)
            rw [Nat.sub_zero] at hdrop
            rw [nat_add_eq, sub_div]; linarith
          exact nMaxSub_le_real (nMaxSubDiv_le_real (by rw [nat_add_eq]; omega) (nMaxSub_le_real hv_diff hv_step) hv_tail) hv_drop
      cases pl1r with
      | nil =>
        have hum : u = m - 1 := by simp at hu; omega
        unfold buildZLoLoN; dsimp only
        refine ⟨rfl, listLowerN_cons hv_bound (fun k hk => by simp at hk), by rwa [← hum]⟩
      | cons pl1' pl1r' =>
        set stNext := match (generalizing := false) st with | none => some (v, v) | some (z0, _) => some (z0, v)
        have hstNext : match (generalizing := false) stNext with
            | none => u + 1 = 0
            | some (z0, zPrev) => 1 ≤ u + 1 ∧ (z0 : ℝ) / (D24 : ℝ) ≤ w 0 ∧ (zPrev : ℝ) / (D24 : ℝ) ≤ w (u + 1 - 1) := by
          cases st with
          | none =>
            have hu0 : u = 0 := hst; subst hu0
            exact ⟨by omega, hv_bound, hv_bound⟩
          | some p =>
            rcases p with ⟨z0, zPrev⟩
            exact ⟨by omega, hst.2.1, by simpa using hv_bound⟩
        have hokT : (buildZLoLoN (u + 1) stNext (pl1' :: pl1r') phr).1 = true := by
          unfold buildZLoLoN at hok; dsimp only at hok
          exact (Bool.and_eq_true _ _).mp hok |>.2
        have ⟨hlen, hlo_t, hLast⟩ := ih phr (u + 1) stNext (by simp)
          (by simp at hu ⊢; omega) (by simp at hphlen ⊢; omega) hstNext
          (listLowerN_tail hpl1) (listUpperN_tail hph) hokT
        unfold buildZLoLoN; dsimp only
        exact ⟨by rw [List.length_cons, hlen]; rfl, listLowerN_cons hv_bound hlo_t, hLast⟩

private theorem buildZLoHiN_sound {s m zLoM1 : Nat} {w : Nat → ℝ}
    (hs160 : s ≤ 160) (hm1 : 1 ≤ m) (hms : m < s)
    (hzLoM1 : (zLoM1 : ℝ) / (D24 : ℝ) ≤ w (m - 1))
    (hbdry : w (m - 1) - w m ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ))
    (hlov_lo : ∀ i, i < m - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_lo : ∀ i, i < m - 1 → ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hlov_hi : ∀ i, m ≤ i → i < s - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * w i - (∑ j ∈ Finset.Ico (i + 1) (i + k), w j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ (pl1s phs dl1s : List Nat) (u : Nat) (st : Option (Nat × Nat)),
      m ≤ u → u + pl1s.length = s → phs.length = pl1s.length + 1 → dl1s.length = pl1s.length →
      (match st with
        | none => u = m
        | some (zM, zPrev) => m < u ∧ (zM : ℝ) / (D24 : ℝ) ≤ w m ∧ (zPrev : ℝ) / (D24 : ℝ) ≤ w (u - 1)) →
      ListLowerN (u + 1) (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pl1s →
      ListUpperN u (fun r => ∑ j ∈ Finset.Ico 0 r, w j) phs →
      ListLowerN (u + 1) (fun r => (∑ j ∈ Finset.Ico 0 r, w j) - ∑ j ∈ Finset.Ico 0 m, w j) dl1s →
      (buildZLoHiN m zLoM1 u st pl1s phs dl1s).1 = true →
      (buildZLoHiN m zLoM1 u st pl1s phs dl1s).2.length = pl1s.length ∧
      ListLowerN u w (buildZLoHiN m zLoM1 u st pl1s phs dl1s).2 := by
  have hbdryN : w (m - 1) - w m ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ) := by
    unfold LN_LLL_Q24 at hbdry; simpa using hbdry
  have htail_m : ∑ j ∈ Finset.Ico 0 m, w j - (m : ℝ) * w (m - 1) ≤ (hkzTailTbl m : ℝ) / (D24 : ℝ) := by
    have h := hkzTailTbl_sound (a0 := 0) (b0 := m) (u := m - 1) hs160 (by omega) (Nat.zero_le _) (by omega)
      (fun i _ hi2 => hlov_lo i hi2) (fun i _ hi2 k hk1 hk2 => hce_lo i hi2 k hk1 hk2)
    rwa [show m - 1 + 1 = m by omega, Nat.sub_zero] at h
  intro pl1s
  induction pl1s with
  | nil =>
    intro phs dl1s u st _ _ _ _ _ _ _ _ _
    unfold buildZLoHiN
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons pl1 pl1r ih =>
    intro phs dl1s u st hmu hu hphlen hdllen hst hpl1 hph hdl1 hok
    cases phs with
    | nil => simp at hphlen
    | cons ph phr =>
      cases dl1s with
      | nil => simp at hdllen
      | cons dl1 dl1r =>
        set k := u + 1 - m
        have hk1 : 1 ≤ k := by omega
        have hus : u < s := by simp at hu; omega
        have hpl0 := listLowerN_head hpl1
        have hph0 := listUpperN_head hph
        have hdl0 := listLowerN_head hdl1
        have hok0 : Nat.ble ph pl1 = true := by
          unfold buildZLoHiN at hok; dsimp only at hok
          exact (Bool.and_eq_true _ _).mp hok |>.1
        have hphle : ph ≤ pl1 := Nat.le_of_ble_eq_true hok0
        have hv_diff : ((Nat.sub pl1 ph : Nat) : ℝ) / (D24 : ℝ) ≤ w u := by
          have hsp := sum_ico_succ w 0 u (Nat.zero_le _)
          rw [nat_sub_eq, Nat.cast_sub hphle, sub_div]; linarith
        set v1 := match (generalizing := false) st with
          | none => nMaxSub (Nat.sub pl1 ph) zLoM1 LN_LLL_NAT
          | some (_, zPrev) => nMaxSub (Nat.sub pl1 ph) zPrev LN_LOVASZ_NAT
        have hv1 : (v1 : ℝ) / (D24 : ℝ) ≤ w u := by
          cases st with
          | none =>
            have hum : u = m := hst; dsimp only [v1]
            apply nMaxSub_le_real hv_diff
            rw [hum, sub_div]; linarith
          | some p =>
            rcases p with ⟨_, zPrev⟩; dsimp only [v1]
            have hzPrev := hst.2.2
            have hlov_p := hlov_hi (u - 1) (by omega) (by omega)
            rw [show u - 1 + 1 = u by omega] at hlov_p
            unfold LN_LOVASZ_Q24 at hlov_p
            apply nMaxSub_le_real hv_diff
            rw [sub_div]; push_cast at hlov_p; linarith
        have htail_hi : (∑ j ∈ Finset.Ico m (u + 1), w j) - (k : ℝ) * w u ≤ (hkzTailTbl k : ℝ) / (D24 : ℝ) :=
          hkzTailTbl_sound (a0 := m) (b0 := s) (u := u) hs160 (le_refl _) hmu hus hlov_hi hce_hi
        have hdrop_hi : w m - w u ≤ (hkzDropTbl k : ℝ) / (D24 : ℝ) :=
          hkzDropTbl_sound (a0 := m) (b0 := s) (u := u) hs160 (le_refl _) hmu hus hlov_hi hce_hi
        have hsp_mu := sum_ico_split w 0 m (u + 1) (Nat.zero_le _) (by omega)
        set v2 := nMaxSubDiv v1 dl1 (hkzTailTbl k) k
        have hv2 : (v2 : ℝ) / (D24 : ℝ) ≤ w u := by
          apply nMaxSubDiv_le_real (by omega) hv1
          rw [sub_div]; linarith
        set crossSub := Nat.add (Nat.add (hkzTailTbl m) (Nat.mul m (Nat.add LN_LLL_NAT (hkzDropTbl k)))) (hkzTailTbl k)
        set v3 := nMaxSubDiv v2 pl1 crossSub (Nat.add u 1)
        have hv3 : (v3 : ℝ) / (D24 : ℝ) ≤ w u := by
          apply nMaxSubDiv_le_real (by rw [nat_add_eq]; omega) hv2
          have hu1_eq : ((Nat.add u 1 : Nat) : ℝ) = (m : ℝ) + (k : ℝ) := by
            have : Nat.add u 1 = m + k := by rw [nat_add_eq]; omega
            exact_mod_cast this
          have hmul_m : (m : ℝ) * (w (m - 1) - w u) ≤
              (m : ℝ) * (((LN_LLL_NAT : ℝ) + (hkzDropTbl k : ℝ)) / (D24 : ℝ)) := by
            have h1 : w (m - 1) - w u ≤ ((LN_LLL_NAT : ℝ) + (hkzDropTbl k : ℝ)) / (D24 : ℝ) := by
              rw [add_div]; linarith
            exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          dsimp only [crossSub]
          rw [nat_add_eq, nat_add_eq, nat_mul_eq, nat_add_eq, hu1_eq]
          push_cast
          have hdiv_rw : ((pl1 : ℝ) - ((hkzTailTbl m : ℝ) + (m : ℝ) * ((LN_LLL_NAT : ℝ) + (hkzDropTbl k : ℝ)) +
              (hkzTailTbl k : ℝ))) / (D24 : ℝ) =
              (pl1 : ℝ) / (D24 : ℝ) - (hkzTailTbl m : ℝ) / (D24 : ℝ) -
              (m : ℝ) * (((LN_LLL_NAT : ℝ) + (hkzDropTbl k : ℝ)) / (D24 : ℝ)) -
              (hkzTailTbl k : ℝ) / (D24 : ℝ) := by ring
          rw [hdiv_rw]; linarith
        set v := match (generalizing := false) st with | none => v3 | some (zM, _) => nMaxSub v3 zM (hkzDropTbl k)
        have hv_bound : (v : ℝ) / (D24 : ℝ) ≤ w u := by
          cases st with
          | none => exact hv3
          | some p =>
            rcases p with ⟨zM, _⟩
            have hzM := hst.2.1
            apply nMaxSub_le_real hv3
            rw [sub_div]; linarith
        set stNext := match (generalizing := false) st with | none => some (v, v) | some (zM, _) => some (zM, v)
        have hstNext : match (generalizing := false) stNext with
            | none => u + 1 = m
            | some (zM, zPrev) => m < u + 1 ∧ (zM : ℝ) / (D24 : ℝ) ≤ w m ∧ (zPrev : ℝ) / (D24 : ℝ) ≤ w (u + 1 - 1) := by
          cases st with
          | none =>
            have hum : u = m := hst; subst hum
            exact ⟨by omega, hv_bound, by simpa using hv_bound⟩
          | some p =>
            rcases p with ⟨zM, _⟩
            exact ⟨by omega, hst.2.1, by simpa using hv_bound⟩
        have hokT : (buildZLoHiN m zLoM1 (u + 1) stNext pl1r phr dl1r).1 = true := by
          unfold buildZLoHiN at hok; dsimp only at hok
          have hk_def : Nat.sub (Nat.add u 1) m = k := rfl
          rw [hk_def] at hok
          exact (Bool.and_eq_true _ _).mp hok |>.2
        have ⟨hlen, hlo_t⟩ := ih phr dl1r (u + 1) stNext (by omega)
          (by simp at hu ⊢; omega) (by simp at hphlen ⊢; omega) (by simp at hdllen ⊢; omega)
          hstNext (listLowerN_tail hpl1) (listUpperN_tail hph) (listLowerN_tail hdl1) hokT
        unfold buildZLoHiN; dsimp only
        have hk_def : Nat.sub (Nat.add u 1) m = k := rfl
        rw [hk_def]
        exact ⟨by rw [List.length_cons, hlen]; rfl, listLowerN_cons hv_bound hlo_t⟩

/-! ## Section 5: Master Soundness Theorems -/

/-- Master Pure-`Nat` Soundness: when `(computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24).1 = true`,
    the returned shifted `(zLoN, zHiN)` lists of length `s` satisfy exact Q24 coordinate bounds! -/
theorem computeAnBoxNat_sound {s b_prev uValQ24 : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hb : b_prev ≠ 2)
    (hu : (gsIterUQ24 s b_prev 25).getD (s - b_prev) 0 ≤ uValQ24)
    (hok : (computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24).1 = true) :
    let res := computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24
    res.2.1.length = s ∧ res.2.2.length = s ∧
    ∀ u < s, ((res.2.1.getD u 0 : Int) - (ZOFF : Int) : ℝ) / (D24 : ℝ) ≤ z u ∧
             z u ≤ ((res.2.2.getD u 0 : Int) - (ZOFF : Int) : ℝ) / (D24 : ℝ) := by
  have hs160 := hyp.hs_le
  set m := s - b_prev
  have ⟨hm1, hms⟩ := hyp.hm_bounds hb
  unfold computeAnBoxNat at hok ⊢
  simp only [nat_sub_eq] at hok ⊢
  set t0Off := Int.add t0Q24 (ZOFF : Int)
  set t1Ok := match t1Opt with | none => true | some t1 => intBle 0 (Int.add t1 (ZOFF : Int))
  have hguard : (Nat.ble 1 m && Nat.blt m s && intBle 0 t0Off && t1Ok) = true := by
    cases h : (Nat.ble 1 m && Nat.blt m s && intBle 0 t0Off && t1Ok)
    · rw [h] at hok; simp at hok
    · rfl
  rw [hguard] at hok ⊢; dsimp only at hok ⊢
  have ht0_nn : 0 ≤ t0Off := intBle_imp_le (by
    simp only [Bool.and_eq_true] at hguard; exact hguard.1.2)
  have ht1Ok_true : t1Ok = true := by
    simp only [Bool.and_eq_true] at hguard; exact hguard.2
  -- Shifted coordinate w u := z u + ZOFF / D24
  let w : Nat → ℝ := fun u => z u + (ZOFF : ℝ) / (D24 : ℝ)
  have hw_sum : ∀ a b, a ≤ b →
      ∑ j ∈ Finset.Ico a b, w j = (∑ j ∈ Finset.Ico a b, z j) + ((b - a : Nat) : ℝ) * ((ZOFF : ℝ) / (D24 : ℝ)) := by
    intro a b hab
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hw_diff : ∀ i j, w i - w j = z i - z j := fun i j => by simp only [w]; ring
  have hw_lov_lo : ∀ i < m - 1, w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
    intro i hi; rw [hw_diff]; exact hyp.hlovasz_lo hb i hi
  have hw_lov_hi : ∀ i, m ≤ i → i < s - 1 → w i - w (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
    intro i h1 h2; rw [hw_diff]; exact hyp.hlovasz_hi hb i h1 h2
  have hw_bdry : w (m - 1) - w m ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ) := by
    rw [hw_diff]; exact hyp.hbdry_lll hb
  have hw_ce_shift : ∀ i k, 2 ≤ k →
      ((k - 1 : Nat) : ℝ) * w i - ∑ j ∈ Finset.Ico (i + 1) (i + k), w j =
      ((k - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (i + k), z j := by
    intro i k hk
    rw [hw_sum (i + 1) (i + k) (by omega), show i + k - (i + 1) = k - 1 by omega]
    simp only [w]; ring
  have hw_ce_lo : ∀ i < m - 1, ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * w i - ∑ j ∈ Finset.Ico (i + 1) (i + k), w j ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    intro i hi k hk hik; rw [hw_ce_shift i k hk]; exact hyp.hce_lo hb i hi k hk hik
  have hw_ce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * w i - ∑ j ∈ Finset.Ico (i + 1) (i + k), w j ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    intro i h1 h2 k hk hik; rw [hw_ce_shift i k hk]; exact hyp.hce_hi hb i h1 h2 k hk hik
  -- Stage 1
  set t0S := t0Off.toNat
  have ht0S_real : (t0S : ℝ) = (t0Q24 : ℝ) + (ZOFF : ℝ) := by
    have h1 : (t0S : Int) = t0Off := Int.toNat_of_nonneg ht0_nn
    have h2 : (t0S : ℝ) = (t0Off : ℝ) := by exact_mod_cast h1
    rw [h2]; simp [t0Off, Int.add_def]
  set t1SOpt := match t1Opt with | none => none | some t1 => some (Int.add t1 (ZOFF : Int)).toNat
  set lgsHiS := Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)
  set lgsLoS := Nat.add ZOFF (Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT)
  have htail : w (s - 1) ≤ (lgsHiS : ℝ) / (D24 : ℝ) := by
    have h := hyp.hinner_tail rfl
    have heq : (lgsHiS : ℝ) = (ZOFF : ℝ) + (((lnGbCENat160 s : Int) + EPS_TOP_Q24 : Int) : ℝ) := by
      unfold lgsHiS EPS_TOP_Q24; rw [nat_add_eq, nat_add_eq, lnGbHiLit_eq hs160]; push_cast; ring
    simp only [w]; rw [heq, add_div]; linarith
  have ⟨hz0Hi_len, hz0Hi_up⟩ := buildZHi0HiN_sound hs160 hms htail hw_lov_hi hw_ce_hi (s - m - 1) m (le_refl m) (by omega)
  set zHi0Hi := buildZHi0HiN s lgsHiS m (s - m - 1)
  have hz0M : w m ≤ (zHi0Hi.headD 0 : ℝ) / (D24 : ℝ) := by
    cases htc : zHi0Hi with
    | nil => simp [htc] at hz0Hi_len
    | cons hd tl => rw [htc] at hz0Hi_up; simpa using listUpperN_head hz0Hi_up
  have hz0M1 : w (m - 1) ≤ ((Nat.add (zHi0Hi.headD 0) LN_LLL_NAT : Nat) : ℝ) / (D24 : ℝ) := by
    unfold LN_LLL_Q24 at hw_bdry
    rw [nat_add_eq, Nat.cast_add, add_div]; push_cast at hw_bdry; linarith
  have ⟨hz0Lo_len, hz0Lo_up⟩ := buildZHi0LoN_sound hs160 hm1 hms hz0M1 hw_lov_lo hw_ce_lo (m - 1) 0 (by omega)
  set zHi0Lo := buildZHi0LoN m (Nat.add (zHi0Hi.headD 0) LN_LLL_NAT) 0 (m - 1)
  -- Stage 2
  set pLoS := Nat.mul s t0S
  have hpLoS : (pLoS : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, w j := by
    have h := hyp.hinner_t0 rfl
    rw [hw_sum 0 s (Nat.zero_le _), Nat.sub_zero]
    have hp : (pLoS : ℝ) / (D24 : ℝ) = ((s : ℝ) * (t0Q24 : ℝ)) / (D24 : ℝ) + (s : ℝ) * ((ZOFF : ℝ) / (D24 : ℝ)) := by
      unfold pLoS; rw [nat_mul_eq, Nat.cast_mul, ht0S_real]; ring
    have hh : ((-(s : Int) * t0Q24 : Int) : ℝ) / (D24 : ℝ) = -(((s : ℝ) * (t0Q24 : ℝ)) / (D24 : ℝ)) := by
      push_cast; ring
    rw [hh] at h; rw [hp]; linarith
  have hpref : ∀ r, 1 ≤ r → r < s →
      ((Nat.mul r (Nat.sub lgsLoS (Nat.add (lnGbHiLit r) EPS_TOP_NAT)) : Nat) : ℝ) / (D24 : ℝ) ≤
        ∑ j ∈ Finset.Ico 0 r, w j := by
    intro r hr1 hrs
    have h := hyp.hprefix r hr1 hrs
    rw [hw_sum 0 r (Nat.zero_le _), Nat.sub_zero]
    have hle_z := lnGbHi_add_eps_le_ZOFF (show r ≤ 160 by omega)
    have hle_lgs : Nat.add (lnGbHiLit r) EPS_TOP_NAT ≤ lgsLoS := by
      unfold lgsLoS; rw [nat_add_eq, nat_add_eq, nat_add_eq]; omega
    rw [nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_sub hle_lgs]
    have hlhs : ((r : ℝ) * ((lgsLoS : ℝ) - ((Nat.add (lnGbHiLit r) EPS_TOP_NAT : Nat) : ℝ))) / (D24 : ℝ) =
        (r : ℝ) * ((ZOFF : ℝ) / (D24 : ℝ)) -
        ((r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ) := by
      unfold lgsLoS lnGbCENat160Lo EPS_TOP_Q24 EPS_TOP_LO_Q24
      rw [nat_add_eq, nat_add_eq, nat_add_eq, lnGbHiLit_eq (by omega)]
      push_cast; ring
    rw [hlhs]; linarith
  have ⟨hpLo0Hi_len, hpLo0Hi_lo⟩ := buildPLo0SegN_sound (pEnd := pLoS) hpref zHi0Hi m (by omega)
    (by rwa [show m + zHi0Hi.length = s by omega]) hz0Hi_up
  set pLo0Hi := buildPLo0SegN lgsLoS pLoS m zHi0Hi
  have hpLo0M : (pLo0Hi.headD 0 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, w j := by
    cases htc : pLo0Hi with
    | nil => simp [htc] at hpLo0Hi_len
    | cons hd tl => rw [htc] at hpLo0Hi_lo; simpa using listLowerN_head hpLo0Hi_lo
  have ⟨hpLo0Lo_len, hpLo0Lo_lo⟩ := buildPLo0SegN_sound (pEnd := pLo0Hi.headD 0) hpref zHi0Lo 0 (by omega)
    (by rwa [show 0 + zHi0Lo.length = m by omega]) hz0Lo_up
  set pLo0LoFull := buildPLo0SegN lgsLoS (pLo0Hi.headD 0) 0 zHi0Lo
  -- Stage 3
  have hsumLo : ∑ j ∈ Finset.Ico 0 m, w j ≤ (sumNat zHi0Lo : ℝ) / (D24 : ℝ) := by
    have h := sumNat_upper hz0Lo_up; rwa [show 0 + zHi0Lo.length = m by omega] at h
  have hsumHi : ∑ j ∈ Finset.Ico m s, w j ≤ (sumNat zHi0Hi : ℝ) / (D24 : ℝ) := by
    have h := sumNat_upper hz0Hi_up; rwa [show m + zHi0Hi.length = s by omega] at h
  have hsumAll : ∑ j ∈ Finset.Ico 0 s, w j ≤ ((Nat.add (sumNat zHi0Lo) (sumNat zHi0Hi) : Nat) : ℝ) / (D24 : ℝ) := by
    rw [sum_ico_split w 0 m s (Nat.zero_le _) (by omega), nat_add_eq, Nat.cast_add, add_div]; linarith
  set sumHiLo := sumNat zHi0Lo
  set sumHiAll := Nat.add sumHiLo (sumNat zHi0Hi)
  set pHiS := match t1SOpt with | some t1S => nMin (Nat.mul s t1S) sumHiAll | none => sumHiAll
  have hpHiS : ∑ j ∈ Finset.Ico 0 s, w j ≤ (pHiS : ℝ) / (D24 : ℝ) := by
    cases ht1 : t1Opt with
    | none => simpa [pHiS, t1SOpt, ht1] using hsumAll
    | some t1 =>
      simp only [pHiS, t1SOpt, ht1]
      have ht1_nn : 0 ≤ Int.add t1 (ZOFF : Int) := intBle_imp_le (by simpa [t1Ok, ht1] using ht1Ok_true)
      have ht1_r : (((Int.add t1 (ZOFF : Int)).toNat : Nat) : ℝ) = (t1 : ℝ) + (ZOFF : ℝ) := by
        have h1 : (((Int.add t1 (ZOFF : Int)).toNat : Nat) : Int) = Int.add t1 (ZOFF : Int) := Int.toNat_of_nonneg ht1_nn
        have h2 : (((Int.add t1 (ZOFF : Int)).toNat : Nat) : ℝ) = (Int.add t1 (ZOFF : Int) : ℝ) := by exact_mod_cast h1
        rw [h2]; simp [Int.add_def]
      have ht := hyp.hinner_t1 rfl t1 ht1
      apply real_le_nMin _ hsumAll
      rw [hw_sum 0 s (Nat.zero_le _), Nat.sub_zero, nat_mul_eq, Nat.cast_mul, ht1_r]
      have hr : ((s : ℝ) * ((t1 : ℝ) + (ZOFF : ℝ))) / (D24 : ℝ) =
          (((s : Int) * t1 : Int) : ℝ) / (D24 : ℝ) + (s : ℝ) * ((ZOFF : ℝ) / (D24 : ℝ)) := by
        push_cast; ring
      rw [hr]; linarith
  have hsplit := hyp.hsplit_U hb
  have hu_real : (((gsIterUQ24 s b_prev 25).getD m 0 : Int) : ℝ) ≤ (uValQ24 : ℝ) := by exact_mod_cast hu
  have hsplit_pm : (s : ℝ) * ∑ j ∈ Finset.Ico 0 m, w j ≤
      (m : ℝ) * ∑ j ∈ Finset.Ico 0 s, w j + ((s : ℝ) * (uValQ24 : ℝ)) / (D24 : ℝ) := by
    have hsp := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
    have hsm : ((s - m : Nat) : ℝ) + (m : ℝ) = (s : ℝ) := by
      have : (s - m) + m = s := by omega
      exact_mod_cast this
    have hrel_w : (s : ℝ) * ∑ j ∈ Finset.Ico 0 m, w j - (m : ℝ) * ∑ j ∈ Finset.Ico 0 s, w j =
        ((s - m : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 m, z j - (m : ℝ) * ∑ j ∈ Finset.Ico m s, z j := by
      rw [hw_sum 0 m (Nat.zero_le _), hw_sum 0 s (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero, hsp, ← hsm]; ring
    have hu_mul : (((s : Int) * ((gsIterUQ24 s b_prev 25).getD m 0 : Int) : Int) : ℝ) / (D24 : ℝ) ≤
        ((s : ℝ) * (uValQ24 : ℝ)) / (D24 : ℝ) := by
      apply div_le_div_of_nonneg_right _ d24_pos.le
      push_cast; exact mul_le_mul_of_nonneg_left hu_real (Nat.cast_nonneg _)
    push_cast at hu_mul hsplit; linarith
  have hpHiM_u : ∑ j ∈ Finset.Ico 0 m, w j ≤
      ((Nat.add (nCeilDiv (Nat.mul m pHiS) s) uValQ24 : Nat) : ℝ) / (D24 : ℝ) := by
    have halg : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, w j - (uValQ24 : ℝ) / (D24 : ℝ)) ≤
        ((Nat.mul m pHiS : Nat) : ℝ) / (D24 : ℝ) := by
      have hmp : (m : ℝ) * ∑ j ∈ Finset.Ico 0 s, w j ≤ (m : ℝ) * ((pHiS : ℝ) / (D24 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpHiS (Nat.cast_nonneg _)
      rw [nat_mul_eq, Nat.cast_mul]
      have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, w j - (uValQ24 : ℝ) / (D24 : ℝ)) =
          (s : ℝ) * ∑ j ∈ Finset.Ico 0 m, w j - ((s : ℝ) * (uValQ24 : ℝ)) / (D24 : ℝ) := by ring
      have h2 : (m : ℝ) * (pHiS : ℝ) / (D24 : ℝ) = (m : ℝ) * ((pHiS : ℝ) / (D24 : ℝ)) := by ring
      rw [h1, h2]; linarith
    have hc := real_le_nCeilDiv (by omega : 0 < s) halg
    rw [nat_add_eq, Nat.cast_add, add_div]; linarith
  set pHiM := nMin (Nat.add (nCeilDiv (Nat.mul m pHiS) s) uValQ24) sumHiLo
  have hpHiM : ∑ j ∈ Finset.Ico 0 m, w j ≤ (pHiM : ℝ) / (D24 : ℝ) := real_le_nMin hpHiM_u hsumLo
  have ⟨hpHi0Lo_len, hpHi0Lo_up⟩ := buildPHiSegN_sound (a0 := 0) (endIdx := m) hs160 (by omega) hpHiM
    (fun i _ hi2 k hk1 hk2 => hw_ce_lo i hi2 k hk1 hk2) zHi0Lo 0 0 (le_refl 0) (by omega) (by simp) hz0Lo_up
  have ⟨hpHi0Hi_len, hpHi0Hi_up⟩ := buildPHiSegN_sound (a0 := m) (endIdx := s) hs160 (le_refl s) hpHiS
    hw_ce_hi zHi0Hi m pHiM (le_refl m) (by omega) hpHiM hz0Hi_up
  set pHi0LoFull := buildPHiSegN m pHiM 0 0 zHi0Lo
  set pHi0HiFull := buildPHiSegN s pHiS m pHiM zHi0Hi
  have hpHi0LoT_len : pHi0LoFull.tail.length = m := by simp [List.length_tail, hpHi0Lo_len, hz0Lo_len]; omega
  have hpHi0HiT_len : pHi0HiFull.tail.length = s - m := by simp [List.length_tail, hpHi0Hi_len, hz0Hi_len]; omega
  have hpHi0LoT_up : ListUpperN 1 (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pHi0LoFull.tail := by
    cases htc : pHi0LoFull with
    | nil => simp [htc] at hpHi0Lo_len
    | cons hd tl => rw [htc] at hpHi0Lo_up; exact listUpperN_tail hpHi0Lo_up
  have hpHi0HiT_up : ListUpperN (m + 1) (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pHi0HiFull.tail := by
    cases htc : pHi0HiFull with
    | nil => simp [htc] at hpHi0Hi_len
    | cons hd tl => rw [htc] at hpHi0Hi_up; exact listUpperN_tail hpHi0Hi_up
  -- Stage 4
  have ⟨hzHiHi_len, hzHiHi_up, _⟩ := buildZHiHiN_sound hs160 hms hpHiS hw_lov_hi hw_ce_hi
    zHi0Hi pLo0Hi pHi0HiFull.tail m (le_refl m) (by omega) (by omega) (by omega) (by omega)
    hz0Hi_up hpLo0Hi_lo hpHi0HiT_up
  set zHiHi := (buildZHiHiN s pHiS m zHi0Hi pLo0Hi pHi0HiFull.tail).1
  have hzHiM : w m ≤ (zHiHi.headD 0 : ℝ) / (D24 : ℝ) := by
    cases htc : zHiHi with
    | nil => simp [htc] at hzHiHi_len; omega
    | cons hd tl => rw [htc] at hzHiHi_up; simpa using listUpperN_head hzHiHi_up
  have ⟨hzHiLo_len, hzHiLo_up, _⟩ := buildZHiLoN_sound hs160 hm1 hms hpHiM hpHiS hzHiM hw_bdry hw_lov_lo hw_ce_lo hw_ce_hi
    zHi0Lo pLo0LoFull pHi0LoFull.tail 0 (by omega) (by omega) (by omega) (by omega)
    hz0Lo_up hpLo0Lo_lo hpHi0LoT_up
  set zHiLo := (buildZHiLoN s m pHiM pHiS (zHiHi.headD 0) 0 zHi0Lo pLo0LoFull pHi0LoFull.tail).1
  -- Stage 5
  have ⟨hpLo1Hi_len, hpLo1Hi_lo⟩ := buildPLo1SegN_sound zHiHi pLo0Hi m pLoS (by omega)
    (by rwa [show m + zHiHi.length = s by omega]) hpLo0Hi_lo hzHiHi_up
  set pLo1Hi := buildPLo1SegN pLoS pLo0Hi zHiHi
  have hpLo1M : (pLo1Hi.headD 0 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, w j := by
    cases htc : pLo1Hi with
    | nil => simp [htc] at hpLo1Hi_len
    | cons hd tl => rw [htc] at hpLo1Hi_lo; simpa using listLowerN_head hpLo1Hi_lo
  have ⟨hpLo1Lo_len, hpLo1Lo_lo⟩ := buildPLo1SegN_sound zHiLo pLo0LoFull 0 (pLo1Hi.headD 0) (by omega)
    (by rwa [show 0 + zHiLo.length = m by omega]) hpLo0Lo_lo hzHiLo_up
  set pLo1LoFull := buildPLo1SegN (pLo1Hi.headD 0) pLo0LoFull zHiLo
  -- Unpack final Bool checks
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hokDiffS, hokDiff⟩, hokLo⟩, hokHi⟩ := hok
  have hsmT0_le : uValQ24 ≤ Nat.mul (s - m) t0S := Nat.le_of_ble_eq_true hokDiffS
  have hdiffS_1 : ((pLoS : ℝ) - (pHiM : ℝ)) / (D24 : ℝ) ≤
      (∑ j ∈ Finset.Ico 0 s, w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
    rw [sub_div]; linarith
  have hdiffS_2 : ((Nat.mul (s - m) t0S - uValQ24 : Nat) : ℝ) / (D24 : ℝ) ≤
      (∑ j ∈ Finset.Ico 0 s, w j) - ∑ j ∈ Finset.Ico 0 m, w j := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsm : ((s - m : Nat) : ℝ) + (m : ℝ) = (s : ℝ) := by
      have : (s - m) + m = s := by omega
      exact_mod_cast this
    have ht0_mul : ((s - m : Nat) : ℝ) * ((pLoS : ℝ) / (D24 : ℝ)) ≤
        ((s - m : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 s, w j :=
      mul_le_mul_of_nonneg_left hpLoS (Nat.cast_nonneg _)
    have h1 : (s : ℝ) * (((Nat.mul (s - m) t0S - uValQ24 : Nat) : ℝ) / (D24 : ℝ)) ≤
        (s : ℝ) * ((∑ j ∈ Finset.Ico 0 s, w j) - ∑ j ∈ Finset.Ico 0 m, w j) := by
      rw [Nat.cast_sub hsmT0_le, nat_mul_eq, Nat.cast_mul]
      have hpLoS_r : (pLoS : ℝ) = (s : ℝ) * (t0S : ℝ) := by unfold pLoS; rw [nat_mul_eq, Nat.cast_mul]
      rw [hpLoS_r] at ht0_mul
      have hdiv_rw : (s : ℝ) * ((((s - m : Nat) : ℝ) * (t0S : ℝ) - (uValQ24 : ℝ)) / (D24 : ℝ)) =
          ((s - m : Nat) : ℝ) * (((s : ℝ) * (t0S : ℝ)) / (D24 : ℝ)) - ((s : ℝ) * (uValQ24 : ℝ)) / (D24 : ℝ) := by ring
      rw [hdiv_rw]
      have hrel : (s : ℝ) * ((∑ j ∈ Finset.Ico 0 s, w j) - ∑ j ∈ Finset.Ico 0 m, w j) =
          ((s - m : Nat) : ℝ) * ∑ j ∈ Finset.Ico 0 s, w j +
          ((m : ℝ) * ∑ j ∈ Finset.Ico 0 s, w j - (s : ℝ) * ∑ j ∈ Finset.Ico 0 m, w j) := by
        rw [← hsm]; ring
      rw [hrel]; linarith
    exact le_of_mul_le_mul_left h1 hs_pos
  set diffS := nMaxSub (Nat.mul (s - m) t0S - uValQ24) pLoS pHiM
  have hdiffS : (diffS : ℝ) / (D24 : ℝ) ≤ (∑ j ∈ Finset.Ico 0 s, w j) - ∑ j ∈ Finset.Ico 0 m, w j :=
    nMaxSub_le_real hdiffS_2 hdiffS_1
  have hpLo1LoT_len : pLo1LoFull.tail.length = m := by simp [List.length_tail, hpLo1Lo_len, hzHiLo_len, hz0Lo_len]; omega
  have hpLo1HiT_len : pLo1Hi.tail.length = s - m := by simp [List.length_tail, hpLo1Hi_len, hzHiHi_len, hz0Hi_len]; omega
  have hzHiHiT_len : zHiHi.tail.length = s - m - 1 := by simp [List.length_tail, hzHiHi_len, hz0Hi_len]
  have hpLo1LoT_lo : ListLowerN 1 (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pLo1LoFull.tail := by
    cases htc : pLo1LoFull with
    | nil => simp [htc] at hpLo1Lo_len
    | cons hd tl => rw [htc] at hpLo1Lo_lo; exact listLowerN_tail hpLo1Lo_lo
  have hpLo1HiT_lo : ListLowerN (m + 1) (fun r => ∑ j ∈ Finset.Ico 0 r, w j) pLo1Hi.tail := by
    cases htc : pLo1Hi with
    | nil => simp [htc] at hpLo1Hi_len
    | cons hd tl => rw [htc] at hpLo1Hi_lo; exact listLowerN_tail hpLo1Hi_lo
  have hzHiHiT_up : ListUpperN (m + 1) w zHiHi.tail := by
    cases htc : zHiHi with
    | nil => simp [htc] at hzHiHi_len; omega
    | cons hd tl => rw [htc] at hzHiHi_up; exact listUpperN_tail hzHiHi_up
  have ⟨hdiffLo_len, hdiffLo_lo⟩ := buildDiffLoN_sound (diffS := diffS) hpHiM zHiHi.tail pLo1Hi.tail (m + 1) (by omega) (by omega)
    (by rwa [show m + 1 + zHiHi.tail.length = s by omega]) hpLo1HiT_lo hzHiHiT_up hokDiff
  set diffLo := (buildDiffLoN pHiM diffS pLo1Hi.tail zHiHi.tail).2
  -- Stage 6
  have ⟨hzLoLo_len, hzLoLo_lo, hzLoM1⟩ := buildZLoLoN_sound hs160 hm1 hms hw_lov_lo hw_ce_lo
    pLo1LoFull.tail pHi0LoFull 0 none (by omega) (by omega) (by omega) rfl hpLo1LoT_lo hpHi0Lo_up hokLo
  set zLoLo := (buildZLoLoN 0 none pLo1LoFull.tail pHi0LoFull).2.1
  set zLoM1 := (buildZLoLoN 0 none pLo1LoFull.tail pHi0LoFull).2.2
  have ⟨hzLoHi_len, hzLoHi_lo⟩ := buildZLoHiN_sound hs160 hm1 hms hzLoM1 hw_bdry hw_lov_lo hw_ce_lo hw_lov_hi hw_ce_hi
    pLo1Hi.tail pHi0HiFull diffLo m none (le_refl m) (by omega) (by omega) (by omega) rfl
    hpLo1HiT_lo hpHi0Hi_up hdiffLo_lo hokHi
  set zLoHi := (buildZLoHiN m zLoM1 m none pLo1Hi.tail pHi0HiFull diffLo).2
  -- Combine & unshift by -ZOFF / D24
  have hlenLo : (zLoLo ++ zLoHi).length = s := by simp [hzLoLo_len, hzLoHi_len]; omega
  have hlenHi : (zHiLo ++ zHiHi).length = s := by simp [hzHiLo_len, hzHiHi_len, hz0Lo_len, hz0Hi_len]; omega
  have hLo : ListLowerN 0 w (zLoLo ++ zLoHi) :=
    listLowerN_append hzLoLo_lo (by rwa [show 0 + zLoLo.length = m by omega])
  have hHi : ListUpperN 0 w (zHiLo ++ zHiHi) :=
    listUpperN_append hzHiLo_up (by rwa [show 0 + zHiLo.length = m by omega])
  refine ⟨hlenLo, hlenHi, fun u hu => ?_⟩
  have hlu := hLo u (by omega)
  have hhu := hHi u (by omega)
  simp only [Nat.zero_add, w] at hlu hhu
  constructor
  · push_cast; rw [sub_div]; linarith
  · push_cast; rw [sub_div]; linarith

/-- Master Signed Soundness: `(computeAnBox s b_prev t0Q24 t1Opt uValQ24)` returns exact Q24
    `(zLo, zHi : List Int)` of length `s` when `.1 = true`. -/
theorem computeAnBox_sound {s b_prev uValQ24 : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hb : b_prev ≠ 2)
    (hu : (gsIterUQ24 s b_prev 25).getD (s - b_prev) 0 ≤ uValQ24)
    (hok : (computeAnBox s b_prev t0Q24 t1Opt uValQ24).1 = true) :
    let res := computeAnBox s b_prev t0Q24 t1Opt uValQ24
    res.2.1.length = s ∧ res.2.2.length = s ∧
    ∀ u < s, (res.2.1.getD u 0 : ℝ) / (D24 : ℝ) ≤ z u ∧ z u ≤ (res.2.2.getD u 0 : ℝ) / (D24 : ℝ) := by
  unfold computeAnBox at hok ⊢
  have ⟨hlenLo, hlenHi, hbounds⟩ := computeAnBoxNat_sound hyp hb hu hok
  refine ⟨by simp [hlenLo], by simp [hlenHi], fun u hu => ?_⟩
  have ⟨h1, h2⟩ := hbounds u hu
  have hget : ∀ (xs : List Nat), u < xs.length →
      ((xs.map (fun (n : Nat) => (n : Int) - (ZOFF : Int))).getD u 0 : ℝ) =
      ((xs.getD u 0 : Int) - (ZOFF : Int) : ℝ) := by
    intro xs hux
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hux, Option.map_some, Option.getD_some]
    push_cast; rfl
  rw [hget _ (by rw [hlenLo]; exact hu), hget _ (by rw [hlenHi]; exact hu)]
  exact ⟨h1, h2⟩


/-! ## Section 5: Lockstep `List Nat` Fast Implementation (`ZERO` `Nat.blt` Tree Lookups!) -/

def hkzDropFwd160 : List Nat := [0, 0, 4830000, 9140604, 12986096, 16499554, 19741198, 22760219, 25589582, 28256787, 30782984, 33178053, 35467533, 37658429, 39760880, 41782624, 43730832, 45611999, 47431356, 49178839, 50884867, 52541548, 54152796, 55720483, 57248384, 58738085, 60192047, 61612446, 63001011, 64334241, 65663431, 66960307, 68233455, 69482100, 70707108, 71913216, 73093844, 74250196, 75390636, 76510251, 77601072, 78713093, 79750716, 80823762, 81836646, 82875387, 83877012, 84852163, 85867861, 86818175, 87739337, 88682240, 89612953, 90531809, 91416650, 92312801, 93198071, 94072799, 94937245, 95770778, 96615421, 97450566, 98276433, 99093294, 99881898, 100623643, 101414580, 102178578, 102953284, 103720199, 104461433, 105213222, 105957694, 106695044, 107408230, 108131714, 108848520, 109558769, 110262580, 110960115, 111651469, 112241630, 112920907, 113594390, 114246785, 114908966, 115565647, 116202048, 116848061, 117312735, 117845787, 118461745, 119072921, 119679397, 120281253, 120878571, 121478362, 122066838, 122650998, 123230914, 123806654, 124378286, 124945862, 125509473, 126075644, 126631492, 127183532, 127731846, 128276478, 128823682, 129361124, 129895046, 130425501, 130952538, 131476207, 132002463, 132519544, 133033398, 133544070, 134051604, 134556043, 135057429, 135555802, 136134461, 136538820, 137033874, 137526047, 138026161, 138507291, 138975041, 139450714, 139923701, 140399278, 140872201, 141337373, 141799998, 142265180, 142727844, 143188033, 143645755, 144101049, 144544140, 144994661, 145447676, 145893549, 146303648, 146735438, 147169769, 147597211, 148041202, 148478336, 148894861, 149318514, 149749211, 150173280, 150590805, 151006331, 151419876, 151831462, 152245501, 152653234]
def hkzDropRev160 : List Nat := [152653234, 152245501, 151831462, 151419876, 151006331, 150590805, 150173280, 149749211, 149318514, 148894861, 148478336, 148041202, 147597211, 147169769, 146735438, 146303648, 145893549, 145447676, 144994661, 144544140, 144101049, 143645755, 143188033, 142727844, 142265180, 141799998, 141337373, 140872201, 140399278, 139923701, 139450714, 138975041, 138507291, 138026161, 137526047, 137033874, 136538820, 136134461, 135555802, 135057429, 134556043, 134051604, 133544070, 133033398, 132519544, 132002463, 131476207, 130952538, 130425501, 129895046, 129361124, 128823682, 128276478, 127731846, 127183532, 126631492, 126075644, 125509473, 124945862, 124378286, 123806654, 123230914, 122650998, 122066838, 121478362, 120878571, 120281253, 119679397, 119072921, 118461745, 117845787, 117312735, 116848061, 116202048, 115565647, 114908966, 114246785, 113594390, 112920907, 112241630, 111651469, 110960115, 110262580, 109558769, 108848520, 108131714, 107408230, 106695044, 105957694, 105213222, 104461433, 103720199, 102953284, 102178578, 101414580, 100623643, 99881898, 99093294, 98276433, 97450566, 96615421, 95770778, 94937245, 94072799, 93198071, 92312801, 91416650, 90531809, 89612953, 88682240, 87739337, 86818175, 85867861, 84852163, 83877012, 82875387, 81836646, 80823762, 79750716, 78713093, 77601072, 76510251, 75390636, 74250196, 73093844, 71913216, 70707108, 69482100, 68233455, 66960307, 65663431, 64334241, 63001011, 61612446, 60192047, 58738085, 57248384, 55720483, 54152796, 52541548, 50884867, 49178839, 47431356, 45611999, 43730832, 41782624, 39760880, 37658429, 35467533, 33178053, 30782984, 28256787, 25589582, 22760219, 19741198, 16499554, 12986096, 9140604, 4830000, 0, 0]
def hkzTailFwd160 : List Nat := [0, 0, 4830000, 13970604, 26956700, 43456254, 63197452, 85957671, 111547251, 139804037, 170587017, 203765069, 239232597, 276891023, 316651901, 358434519, 402165345, 447777343, 495208691, 544387524, 595272383, 647813924, 701966713, 757687192, 814935564, 873673642, 933865676, 995478116, 1058479112, 1122813343, 1188476759, 1255437057, 1323670497, 1393152584, 1463859676, 1535772882, 1608866712, 1683116895, 1758507514, 1835017752, 1912618807, 1991331885, 2071082581, 2151906334, 2233742958, 2316618326, 2400495322, 2485347469, 2571215303, 2658033466, 2745772780, 2834455002, 2924067930, 3014599720, 3106016346, 3198329124, 3291527166, 3385599946, 3480537167, 3576307920, 3672923308, 3770373847, 3868650259, 3967743525, 4067625394, 4168249005, 4269663555, 4371842106, 4474795353, 4578515527, 4682976924, 4788190117, 4894147772, 5000842792, 5108250984, 5216382662, 5325231145, 5434789876, 5545052423, 5656012506, 5767663933, 5879905520, 5992826387, 6106420744, 6220667484, 6335576405, 6451142020, 6567344024, 6684192037, 6801504732, 6919350471, 7037812179, 7156885053, 7276564404, 7396845617, 7517724135, 7639202448, 7761269249, 7883920196, 8007151065, 8130957666, 8255335908, 8380281718, 8505791142, 8631866735, 8758498176, 8885681659, 9013413456, 9141689876, 9270513509, 9399874574, 9529769576, 9660195011, 9791147506, 9922623650, 10054626061, 10187145551, 10320178892, 10453722906, 10587774458, 10722330431, 10857387814, 10992943551, 11129077956, 11265616720, 11402650525, 11540176514, 11678202622, 11816709847, 11955684832, 12095135482, 12235059123, 12375458331, 12516330465, 12657667789, 12799467712, 12941732821, 13084460602, 13227648574, 13371294259, 13515395233, 13659939315, 13804933907, 13950381513, 14096274984, 14242578567, 14389313930, 14536483625, 14684080770, 14832121900, 14980600160, 15129494948, 15278813381, 15428562519, 15578735724, 15729326451, 15880332710, 16031752516, 16183583902, 16335829320, 16488482472]
def cNatRev160 : List Nat := [49600141, 49504359, 49403639, 49306726, 49209250, 49111204, 49012583, 48908858, 48799930, 48699456, 48607595, 48496687, 48380377, 48282054, 48178422, 48078897, 48002680, 47892491, 47776748, 47665070, 47562444, 47449326, 47335440, 47220766, 47105314, 46989061, 46877101, 46764389, 46645742, 46526240, 46411148, 46295252, 46189184, 46071749, 45937284, 45812610, 45687013, 45654094, 45449649, 45326893, 45203232, 45078653, 44953142, 44826685, 44699268, 44570877, 44435594, 44305161, 44173706, 44041213, 43907666, 43773047, 43631149, 43494285, 43356295, 43217173, 43076875, 42928927, 42786188, 42642238, 42497029, 42350552, 42202785, 42053706, 41903290, 41744587, 41591361, 41436724, 41280648, 41123106, 40964072, 40891291, 40891291, 40715293, 40552326, 40372732, 40191179, 40023016, 39837619, 39650165, 39555632, 39364983, 39172128, 38977046, 38779653, 38579910, 38377777, 38190314, 37983386, 37773892, 37561731, 37364870, 37147439, 36927173, 36722678, 36496706, 36325223, 36113210, 35878821, 35641132, 35400006, 35155364, 34927958, 34676284, 34420776, 34161339, 33897806, 33652547, 33380856, 33104670, 32823861, 32572574, 32300856, 31972411, 31692313, 31394962, 31069743, 30779412, 30439210, 30144007, 29785587, 29458499, 29114108, 28760536, 28403088, 28033977, 27652398, 27265342, 26868739, 26462325, 26047527, 25616528, 25198174, 24742875, 24274126, 23791130, 23292727, 22777554, 22245211, 21693259, 21121241, 20526858, 19919756, 19272150, 18595493, 17886985, 17142883, 16359116, 15531480, 14653953, 13724280, 12723003, 11646174, 10480551, 9208289, 7808303, 6246921, 4483736, 2459134, 4096, 4096]
def lnGbHiEpsTopFwd160 : List Nat := [8400, 8400, 2463438, 4488040, 6251225, 7812607, 9212593, 10484855, 11650478, 12727307, 13728584, 14658257, 15535784, 16363420, 17147187, 17891289, 18599797, 19276454, 19924060, 20531162, 21125545, 21697563, 22249515, 22781858, 23297031, 23795434, 24278430, 24747179, 25202478, 25620832, 26051831, 26466629, 26873043, 27269646, 27656702, 28038281, 28407392, 28764840, 29118412, 29462803, 29789891, 30148311, 30443514, 30783716, 31074047, 31399266, 31696617, 31976715, 32305160, 32576878, 32828165, 33108974, 33385160, 33656851, 33902110, 34165643, 34425080, 34680588, 34932262, 35159668, 35404310, 35645436, 35883125, 36117514, 36329527, 36501010, 36726982, 36931477, 37151743, 37369174, 37566035, 37778196, 37987690, 38194618, 38382081, 38584214, 38783957, 38981350, 39176432, 39369287, 39559936, 39654469, 39841923, 40027320, 40195483, 40377036, 40556630, 40719597, 40895595, 40895595, 40968376, 41127410, 41284952, 41441028, 41595665, 41748891, 41907594, 42058010, 42207089, 42354856, 42501333, 42646542, 42790492, 42933231, 43081179, 43221477, 43360599, 43498589, 43635453, 43777351, 43911970, 44045517, 44178010, 44309465, 44439898, 44575181, 44703572, 44830989, 44957446, 45082957, 45207536, 45331197, 45453953, 45658398, 45691317, 45816914, 45941588, 46076053, 46193488, 46299556, 46415452, 46530544, 46650046, 46768693, 46881405, 46993365, 47109618, 47225070, 47339744, 47453630, 47566748, 47669374, 47781052, 47896795, 48006984, 48083201, 48182726, 48286358, 48384681, 48500991, 48611899, 48703760, 48804234, 48913162, 49016887, 49115508, 49213554, 49311030, 49407943, 49508663, 49604445]

private def checkLockstep (f : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => Nat.beq x (f i) && checkLockstep f (Nat.add i 1) xs

private theorem checkLockstep_getD (f : Nat → Nat) :
    ∀ (xs : List Nat) (i k : Nat),
      checkLockstep f i xs = true → k < xs.length → xs.getD k 0 = f (i + k)
  | [], _, _, _, hk => by simp at hk
  | x :: xs, i, 0, h, _ => by
    unfold checkLockstep at h; simp only [Bool.and_eq_true] at h
    simpa using Nat.eq_of_beq_eq_true h.1
  | x :: xs, i, k + 1, h, hk => by
    unfold checkLockstep at h; simp only [Bool.and_eq_true] at h
    have hlt : k < xs.length := by simpa using hk
    have ih := checkLockstep_getD f xs (i + 1) k h.2 hlt
    simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

private theorem checkHkzDropFwd160 :
    checkLockstep hkzDropTbl 0 hkzDropFwd160 = true := by decide
private theorem checkHkzDropRev160 :
    checkLockstep (fun i => hkzDropTbl (Nat.sub 160 i)) 0 hkzDropRev160 = true := by decide
private theorem checkHkzTailFwd160 :
    checkLockstep hkzTailTbl 0 hkzTailFwd160 = true := by decide
private theorem checkCNatRev160 :
    checkLockstep (fun i => cNat (Nat.sub 160 i)) 0 cNatRev160 = true := by decide
private theorem checkLnGbHiEpsTopFwd160 :
    checkLockstep (fun i => Nat.add (lnGbHiLit i) EPS_TOP_NAT) 0 lnGbHiEpsTopFwd160 = true := by decide

private theorem hkzDropFwd160_len : hkzDropFwd160.length = 161 := rfl
private theorem hkzDropRev160_len : hkzDropRev160.length = 161 := rfl
private theorem hkzTailFwd160_len : hkzTailFwd160.length = 161 := rfl
private theorem cNatRev160_len : cNatRev160.length = 161 := rfl
private theorem lnGbHiEpsTopFwd160_len : lnGbHiEpsTopFwd160.length = 161 := rfl

private theorem hkzDropFwd160_getD {i : Nat} (hi : i ≤ 160) :
    hkzDropFwd160.getD i 0 = hkzDropTbl i := by
  simpa using checkLockstep_getD hkzDropTbl hkzDropFwd160 0 i checkHkzDropFwd160 (by rw [hkzDropFwd160_len]; omega)

private theorem hkzDropRev160_getD {i : Nat} (hi : i ≤ 160) :
    hkzDropRev160.getD i 0 = hkzDropTbl (160 - i) := by
  simpa [nat_sub_eq] using checkLockstep_getD (fun j => hkzDropTbl (Nat.sub 160 j)) hkzDropRev160 0 i checkHkzDropRev160 (by rw [hkzDropRev160_len]; omega)

private theorem hkzTailFwd160_getD {i : Nat} (hi : i ≤ 160) :
    hkzTailFwd160.getD i 0 = hkzTailTbl i := by
  simpa using checkLockstep_getD hkzTailTbl hkzTailFwd160 0 i checkHkzTailFwd160 (by rw [hkzTailFwd160_len]; omega)

private theorem cNatRev160_getD {i : Nat} (hi : i ≤ 160) :
    cNatRev160.getD i 0 = cNat (160 - i) := by
  simpa [nat_sub_eq] using checkLockstep_getD (fun j => cNat (Nat.sub 160 j)) cNatRev160 0 i checkCNatRev160 (by rw [cNatRev160_len]; omega)

private theorem lnGbHiEpsTopFwd160_getD {i : Nat} (hi : i ≤ 160) :
    lnGbHiEpsTopFwd160.getD i 0 = Nat.add (lnGbHiLit i) EPS_TOP_NAT := by
  simpa using checkLockstep_getD (fun j => Nat.add (lnGbHiLit j) EPS_TOP_NAT) lnGbHiEpsTopFwd160 0 i checkLnGbHiEpsTopFwd160 (by rw [lnGbHiEpsTopFwd160_len]; omega)

private theorem list_headD_eq_getD0 (l : List Nat) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

private theorem list_getD_drop_nat (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

def buildZHi0HiNFast (lgsHiS : Nat) : Nat → List Nat → List Nat
  | 0, _ => [lgsHiS]
  | rem + 1, d :: dr =>
    let tail := buildZHi0HiNFast lgsHiS rem dr
    let v := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT) (Nat.add lgsHiS d)
    v :: tail
  | _ + 1, [] => [lgsHiS]

def buildPLo0SegNFast (lgsLoS pEnd : Nat) : Nat → List Nat → List Nat → List Nat
  | _, _, [] => [pEnd]
  | r, ct :: ctr, zh :: rest =>
    let tail := buildPLo0SegNFast lgsLoS pEnd (Nat.add r 1) ctr rest
    let raw := match Nat.beq r 0 with
      | true => 0
      | false => Nat.mul r (Nat.sub lgsLoS ct)
    nMaxSub raw (tail.headD 0) zh :: tail
  | _, [], _ :: _ => [pEnd]

def buildPHiSegNFast (pEnd : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | _, _, _, [] => [pEnd]
  | _, prev, _, [_] => [prev, pEnd]
  | L, prev, c :: cr, zh :: rest =>
    let ceCand := Nat.add (nCeilDiv (Nat.add (Nat.mul (Nat.sub L 1) prev) pEnd) L) c
    let nxt := nMin ceCand (Nat.add prev zh)
    prev :: buildPHiSegNFast pEnd (Nat.sub L 1) nxt cr rest
  | _, prev, [], _ :: _ => [prev, pEnd]

def buildZHiHiNFast (pHiS : Nat) : Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × Nat
  | _, [zh0], pl :: _, [ph1], _, _ =>
    let v := nMin zh0 (Nat.sub ph1 pl)
    ([v], v)
  | L, zh0 :: zh0r, pl :: plr, ph1 :: ph1r, d :: dr, c :: cr =>
    let (tail, zEnd) := buildZHiHiNFast pHiS (Nat.sub L 1) zh0r plr ph1r dr cr
    let v0 := nMin zh0 (Nat.sub ph1 pl)
    let v1 := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT) (Nat.add zEnd d)
    let v2 := Nat.add (nCeilDiv (Nat.sub pHiS pl) L) c
    let v := nMin v0 (nMin v1 v2)
    (v :: tail, zEnd)
  | _, _, _, _, _, _ => ([], 0)

def buildZHiLoNFast (L2 pHiM pHiS zHiM cL2 : Nat) (hasL2 : Bool) :
    Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × Nat
  | L1, [zh0], pl :: _, [ph1], _, _ =>
    let v0 := nMin (nMin zh0 (Nat.sub ph1 pl)) (Nat.add zHiM LN_LLL_NAT)
    let v := match hasL2 with
      | true =>
        let num := Nat.add (Nat.sub pHiS pl) (Nat.mul L2 (Nat.add cL2 LN_LLL_NAT))
        nMin v0 (nCeilDiv num (Nat.add L1 L2))
      | false => v0
    ([v], v)
  | L1, zh0 :: zh0r, pl :: plr, ph1 :: ph1r, d :: dr, c :: cr =>
    let (tail, zEnd) := buildZHiLoNFast L2 pHiM pHiS zHiM cL2 hasL2 (Nat.sub L1 1) zh0r plr ph1r dr cr
    let v0 := nMin zh0 (Nat.sub ph1 pl)
    let v1 := nMin (Nat.add (tail.headD 0) LN_LOVASZ_NAT) (Nat.add zEnd d)
    let v2 := Nat.add (nCeilDiv (Nat.sub pHiM pl) L1) c
    let vBase := nMin v0 (nMin v1 v2)
    let v := match hasL2 with
      | true =>
        let num := Nat.add (Nat.add (Nat.sub pHiS pl) (Nat.mul L1 c))
                           (Nat.mul L2 (Nat.add (Nat.add cL2 LN_LLL_NAT) d))
        nMin vBase (nCeilDiv num (Nat.add L1 L2))
      | false => vBase
    (v :: tail, zEnd)
  | _, _, _, _, _, _ => ([], 0)

def buildZLoLoNFast : Nat → Option (Nat × Nat) → List Nat → List Nat → List Nat → List Nat → Bool × List Nat × Nat
  | _, _, [], _, _, _ => (false, [], 0)
  | _, _, _, [], _, _ => (false, [], 0)
  | u1, st, pl1 :: pl1r, ph :: phr, ht :: htr, hd :: hdr =>
    let ok0 := Nat.ble ph pl1
    let vDiff := Nat.sub pl1 ph
    let v := match st with
      | none => vDiff
      | some (z0, zPrev) =>
        let v1 := nMaxSub vDiff zPrev LN_LOVASZ_NAT
        let v2 := nMaxSubDiv v1 pl1 ht u1
        nMaxSub v2 z0 hd
    let stNext := match st with
      | none => some (v, v)
      | some (z0, _) => some (z0, v)
    match pl1r with
    | [] => (ok0, [v], v)
    | _ :: _ =>
      let (okT, tail, zLast) := buildZLoLoNFast (Nat.add u1 1) stNext pl1r phr htr hdr
      (ok0 && okT, v :: tail, zLast)
  | _, _, _ :: _, _ :: _, _, _ => (false, [], 0)

def buildZLoHiNFast (m htM zLoM1 : Nat) :
    Nat → Nat → Option (Nat × Nat) → List Nat → List Nat → List Nat → List Nat → List Nat → Bool × List Nat
  | _, _, _, [], _, _, _, _ => (true, [])
  | _, _, _, _, [], _, _, _ => (false, [])
  | _, _, _, _, _, [], _, _ => (false, [])
  | u1, k, st, pl1 :: pl1r, ph :: phr, dl1 :: dl1r, htk :: htr, hdk :: hdr =>
    let ok0 := Nat.ble ph pl1
    let vDiff := Nat.sub pl1 ph
    let v1 := match st with
      | none => nMaxSub vDiff zLoM1 LN_LLL_NAT
      | some (_, zPrev) => nMaxSub vDiff zPrev LN_LOVASZ_NAT
    let v2 := nMaxSubDiv v1 dl1 htk k
    let crossSub := Nat.add (Nat.add htM (Nat.mul m (Nat.add LN_LLL_NAT hdk))) htk
    let v3 := nMaxSubDiv v2 pl1 crossSub u1
    let v := match st with
      | none => v3
      | some (zM, _) => nMaxSub v3 zM hdk
    let stNext := match st with
      | none => some (v, v)
      | some (zM, _) => some (zM, v)
    let (okT, tail) := buildZLoHiNFast m htM zLoM1 (Nat.add u1 1) (Nat.add k 1) stNext pl1r phr dl1r htr hdr
    (ok0 && okT, v :: tail)
  | _, _, _, _ :: _, _ :: _, _ :: _, _, _ => (false, [])

def computeAnBoxNatFast (s b_prev : Nat) (t0Q24 : Int) (t1Opt : Option Int) (uValQ24 : Nat) :
    Bool × List Nat × List Nat :=
  let m := Nat.sub s b_prev
  let t0Off := Int.add t0Q24 (ZOFF : Int)
  let t1Ok := match t1Opt with
    | none => true
    | some t1 => intBle 0 (Int.add t1 (ZOFF : Int))
  match Nat.ble s 160 && Nat.ble 1 m && Nat.blt m s && intBle 0 t0Off && t1Ok with
  | false => (false, [], [])
  | true =>
    let L2 := Nat.sub s m
    let t0S := t0Off.toNat
    let t1SOpt := match t1Opt with
      | none => none
      | some t1 => some (Int.add t1 (ZOFF : Int)).toNat
    let lgsHiS := Nat.add ZOFF (lnGbHiEpsTopFwd160.getD s 0)
    let lgsLoS := Nat.add ZOFF (Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT)
    let dRevL2 := hkzDropRev160.drop (Nat.sub 160 L2)
    let dRevM  := hkzDropRev160.drop (Nat.sub 160 m)
    let cRevL2 := cNatRev160.drop (Nat.sub 160 L2)
    let cRevM  := cNatRev160.drop (Nat.sub 160 m)
    -- Stage 1: zHi0
    let zHi0Hi := buildZHi0HiNFast lgsHiS (Nat.sub L2 1) dRevL2
    let zHi0Lo := buildZHi0HiNFast (Nat.add (zHi0Hi.headD 0) LN_LLL_NAT) (Nat.sub m 1) dRevM
    -- Stage 2: pLo0
    let pLoS := Nat.mul s t0S
    let pLo0Hi := buildPLo0SegNFast lgsLoS pLoS m (lnGbHiEpsTopFwd160.drop m) zHi0Hi
    let pLo0LoFull := buildPLo0SegNFast lgsLoS (pLo0Hi.headD 0) 0 lnGbHiEpsTopFwd160 zHi0Lo
    -- Stage 3: pHi0
    let sumHiLo := sumNat zHi0Lo
    let sumHiAll := Nat.add sumHiLo (sumNat zHi0Hi)
    let pHiS := match t1SOpt with
      | some t1S => nMin (Nat.mul s t1S) sumHiAll
      | none => sumHiAll
    let pHiM := nMin (Nat.add (nCeilDiv (Nat.mul m pHiS) s) uValQ24) sumHiLo
    let pHi0LoFull := buildPHiSegNFast pHiM m 0 cRevM zHi0Lo
    let pHi0HiFull := buildPHiSegNFast pHiS L2 pHiM cRevL2 zHi0Hi
    -- Stage 4: zHi
    let (zHiHi, _) := buildZHiHiNFast pHiS L2 zHi0Hi pLo0Hi pHi0HiFull.tail dRevL2 cRevL2
    let cL2 := cRevL2.headD 0
    let (zHiLo, _) := buildZHiLoNFast L2 pHiM pHiS (zHiHi.headD 0) cL2 (Nat.ble 2 L2) m zHi0Lo pLo0LoFull pHi0LoFull.tail dRevM cRevM
    -- Stage 5: pLo1 & diffLo
    let pLo1Hi := buildPLo1SegN pLoS pLo0Hi zHiHi
    let pLo1LoFull := buildPLo1SegN (pLo1Hi.headD 0) pLo0LoFull zHiLo
    let smT0 := Nat.mul L2 t0S
    let okDiffS := Nat.ble uValQ24 smT0
    let diffS := nMaxSub (Nat.sub smT0 uValQ24) pLoS pHiM
    let (okDiff, diffLo) := buildDiffLoN pHiM diffS pLo1Hi.tail zHiHi.tail
    -- Stage 6: zLo
    let tFwd1 := hkzTailFwd160.drop 1
    let dFwd1 := hkzDropFwd160.drop 1
    let (okLo, zLoLo, zLoM1) := buildZLoLoNFast 1 none pLo1LoFull.tail pHi0LoFull tFwd1 dFwd1
    let htM := hkzTailFwd160.getD m 0
    let (okHi, zLoHi) := buildZLoHiNFast m htM zLoM1 (Nat.add m 1) 1 none pLo1Hi.tail pHi0HiFull diffLo tFwd1 dFwd1
    (okDiffS && okDiff && okLo && okHi, zLoLo ++ zLoHi, zHiLo ++ zHiHi)

private theorem buildZHi0HiNFast_eq_hi (s lgsHiS : Nat) :
    ∀ rem u dList,
      rem ≤ dList.length →
      (∀ k < rem, dList.getD k 0 = hkzDropTbl (s - (u + k))) →
      buildZHi0HiNFast lgsHiS rem dList = buildZHi0HiN s lgsHiS u rem
  | 0, _, _, _, _ => rfl
  | rem + 1, u, [], hlen, _ => by simp at hlen
  | rem + 1, u, d :: dr, hlen, hd => by
    unfold buildZHi0HiNFast buildZHi0HiN
    have hd0 : d = hkzDropTbl (s - u) := by simpa using hd 0 (Nat.zero_lt_succ rem)
    have hrec := buildZHi0HiNFast_eq_hi s lgsHiS rem (u + 1) dr (by simpa using hlen) (fun k hk => by
      have h := hd (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
    simp only [nat_add_eq, nat_sub_eq] at hrec ⊢
    rw [hd0, hrec]

private theorem buildZHi0HiNFast_eq_lo (m zEnd : Nat) :
    ∀ rem u dList,
      rem ≤ dList.length →
      (∀ k < rem, dList.getD k 0 = hkzDropTbl (m - (u + k))) →
      buildZHi0HiNFast zEnd rem dList = buildZHi0LoN m zEnd u rem
  | 0, _, _, _, _ => rfl
  | rem + 1, u, [], hlen, _ => by simp at hlen
  | rem + 1, u, d :: dr, hlen, hd => by
    unfold buildZHi0HiNFast buildZHi0LoN
    have hd0 : d = hkzDropTbl (m - u) := by simpa using hd 0 (Nat.zero_lt_succ rem)
    have hrec := buildZHi0HiNFast_eq_lo m zEnd rem (u + 1) dr (by simpa using hlen) (fun k hk => by
      have h := hd (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
    simp only [nat_add_eq, nat_sub_eq] at hrec ⊢
    rw [hd0, hrec]

private theorem buildPLo0SegNFast_eq (lgsLoS pEnd : Nat) :
    ∀ xs r cList,
      xs.length ≤ cList.length →
      (∀ k < xs.length, cList.getD k 0 = Nat.add (lnGbHiLit (r + k)) EPS_TOP_NAT) →
      buildPLo0SegNFast lgsLoS pEnd r cList xs = buildPLo0SegN lgsLoS pEnd r xs
  | [], _, cList, _, _ => by cases cList <;> rfl
  | _ :: _, _, [], hlen, _ => by simp at hlen
  | zh :: rest, r, ct :: ctr, hlen, hc => by
    unfold buildPLo0SegNFast buildPLo0SegN
    have hc0 : ct = Nat.add (lnGbHiLit r) EPS_TOP_NAT := by simpa using hc 0 (Nat.zero_lt_succ _)
    have hrec := buildPLo0SegNFast_eq lgsLoS pEnd rest (r + 1) ctr (by simpa using hlen) (fun k hk => by
      have h := hc (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
    rw [hc0, nat_add_eq, hrec]

private theorem buildPHiSegNFast_eq (endIdx pEnd : Nat) :
    ∀ xs i prev cList,
      i + xs.length ≤ endIdx →
      xs.length ≤ cList.length →
      (∀ k < xs.length, cList.getD k 0 = cNat (endIdx - (i + k))) →
      buildPHiSegNFast pEnd (endIdx - i) prev cList xs = buildPHiSegN endIdx pEnd i prev xs
  | [], _, _, cList, _, _, _ => by cases cList <;> rfl
  | [_], _, _, cList, _, _, _ => by cases cList <;> rfl
  | _ :: _ :: _, _, _, [], _, hlen, _ => by simp at hlen
  | zh :: z2 :: rest, i, prev, c :: cr, hle, hlen, hc => by
    unfold buildPHiSegNFast buildPHiSegN
    have hc0 : c = cNat (endIdx - i) := by simpa using hc 0 (Nat.zero_lt_succ _)
    have hL1 : Nat.sub (endIdx - i) 1 = endIdx - (i + 1) := by rw [nat_sub_eq]; omega
    have hrec := buildPHiSegNFast_eq endIdx pEnd (z2 :: rest) (i + 1)
      (nMin (Nat.add (nCeilDiv (Nat.add (Nat.mul (Nat.sub (endIdx - i) 1) prev) pEnd) (endIdx - i)) c) (Nat.add prev zh))
      cr (by simp at hle ⊢; omega) (by simpa using hlen) (fun k hk => by
        have h := hc (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
    simp only [nat_sub_eq, nat_add_eq] at hc0 hL1 hrec ⊢
    rw [hc0, hL1] at hrec ⊢
    rw [hrec]

private theorem buildZHiHiNFast_eq (s pHiS : Nat) :
    ∀ zh0s pls ph1s u dList cList,
      u + zh0s.length ≤ s →
      zh0s.length ≤ dList.length →
      zh0s.length ≤ cList.length →
      (∀ k < zh0s.length, dList.getD k 0 = hkzDropTbl (s - (u + k))) →
      (∀ k < zh0s.length, cList.getD k 0 = cNat (s - (u + k))) →
      buildZHiHiNFast pHiS (s - u) zh0s pls ph1s dList cList = buildZHiHiN s pHiS u zh0s pls ph1s := by
  intro zh0s
  induction zh0s with
  | nil => intro _ _ _ _ _ _ _ _ _ _; rfl
  | cons zh0 zh0r ih =>
    intro pls ph1s u dList cList hle hlenD hlenC hd hc
    cases pls with
    | nil => cases zh0r <;> rfl
    | cons pl plr =>
      cases ph1s with
      | nil => cases zh0r <;> rfl
      | cons ph1 ph1r =>
        cases dList with
        | nil => simp at hlenD
        | cons d dr =>
          cases cList with
          | nil => simp at hlenC
          | cons c cr =>
            cases zh0r with
            | nil =>
              cases ph1r with
              | nil => rfl
              | cons ph2 ph2r =>
                unfold buildZHiHiNFast buildZHiHiN
                have hd0 : d = hkzDropTbl (s - u) := by simpa using hd 0 (Nat.zero_lt_succ _)
                have hc0 : c = cNat (s - u) := by simpa using hc 0 (Nat.zero_lt_succ _)
                have hL1 : Nat.sub (s - u) 1 = s - (u + 1) := by rw [nat_sub_eq]; simp at hle; omega
                have hrec := ih plr (ph2 :: ph2r) (u + 1) dr cr (by simp at hle ⊢; omega) (by simp) (by simp)
                  (fun k hk => by simp at hk) (fun k hk => by simp at hk)
                simp only [nat_sub_eq, nat_add_eq] at hd0 hc0 hL1 hrec ⊢
                rw [hd0, hc0, hL1, hrec]
            | cons zh1 zh1r =>
              unfold buildZHiHiNFast buildZHiHiN
              have hd0 : d = hkzDropTbl (s - u) := by simpa using hd 0 (Nat.zero_lt_succ _)
              have hc0 : c = cNat (s - u) := by simpa using hc 0 (Nat.zero_lt_succ _)
              have hL1 : Nat.sub (s - u) 1 = s - (u + 1) := by rw [nat_sub_eq]; simp at hle; omega
              have hrec := ih plr ph1r (u + 1) dr cr
                (by simp at hle ⊢; omega) (by simpa using hlenD) (by simpa using hlenC)
                (fun k hk => by have h := hd (k + 1) (Nat.succ_lt_succ hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
                (fun k hk => by have h := hc (k + 1) (Nat.succ_lt_succ hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
              simp only [nat_sub_eq, nat_add_eq] at hd0 hc0 hL1 hrec ⊢
              rw [hd0, hc0, hL1, hrec]

private theorem buildZHiLoNFast_eq (s m pHiM pHiS zHiM : Nat) (hms : m ≤ s) :
    ∀ zh0s pls ph1s u dList cList,
      u + zh0s.length ≤ m →
      zh0s.length ≤ dList.length →
      zh0s.length ≤ cList.length →
      (∀ k < zh0s.length, dList.getD k 0 = hkzDropTbl (m - (u + k))) →
      (∀ k < zh0s.length, cList.getD k 0 = cNat (m - (u + k))) →
      buildZHiLoNFast (s - m) pHiM pHiS zHiM (cNat (s - m)) (Nat.ble 2 (s - m)) (m - u) zh0s pls ph1s dList cList =
        buildZHiLoN s m pHiM pHiS zHiM u zh0s pls ph1s := by
  intro zh0s
  induction zh0s with
  | nil => intro _ _ _ _ _ _ _ _ _ _; rfl
  | cons zh0 zh0r ih =>
    intro pls ph1s u dList cList hle hlenD hlenC hd hc
    cases pls with
    | nil => cases zh0r <;> rfl
    | cons pl plr =>
      cases ph1s with
      | nil => cases zh0r <;> rfl
      | cons ph1 ph1r =>
        cases dList with
        | nil => simp at hlenD
        | cons d dr =>
          cases cList with
          | nil => simp at hlenC
          | cons c cr =>
            cases zh0r with
            | nil =>
              cases ph1r with
              | nil =>
                unfold buildZHiLoNFast buildZHiLoN
                have hsu : Nat.add (m - u) (s - m) = Nat.sub s u := by rw [nat_add_eq, nat_sub_eq]; simp at hle; omega
                simp only [nat_sub_eq] at hsu ⊢
                rw [hsu]
              | cons ph2 ph2r =>
                unfold buildZHiLoNFast buildZHiLoN
                have hd0 : d = hkzDropTbl (m - u) := by simpa using hd 0 (Nat.zero_lt_succ _)
                have hc0 : c = cNat (m - u) := by simpa using hc 0 (Nat.zero_lt_succ _)
                have hL1 : Nat.sub (m - u) 1 = m - (u + 1) := by rw [nat_sub_eq]; simp at hle; omega
                have hsu : Nat.add (m - u) (s - m) = Nat.sub s u := by rw [nat_add_eq, nat_sub_eq]; simp at hle; omega
                have hrec := ih plr (ph2 :: ph2r) (u + 1) dr cr (by simp at hle ⊢; omega) (by simp) (by simp)
                  (fun k hk => by simp at hk) (fun k hk => by simp at hk)
                simp only [nat_sub_eq, nat_add_eq] at hd0 hc0 hL1 hsu hrec ⊢
                rw [hd0, hc0, hL1, hsu, hrec]
            | cons zh1 zh1r =>
              unfold buildZHiLoNFast buildZHiLoN
              have hd0 : d = hkzDropTbl (m - u) := by simpa using hd 0 (Nat.zero_lt_succ _)
              have hc0 : c = cNat (m - u) := by simpa using hc 0 (Nat.zero_lt_succ _)
              have hL1 : Nat.sub (m - u) 1 = m - (u + 1) := by rw [nat_sub_eq]; simp at hle; omega
              have hsu : Nat.add (m - u) (s - m) = Nat.sub s u := by rw [nat_add_eq, nat_sub_eq]; simp at hle; omega
              have hrec := ih plr ph1r (u + 1) dr cr
                (by simp at hle ⊢; omega) (by simpa using hlenD) (by simpa using hlenC)
                (fun k hk => by have h := hd (k + 1) (Nat.succ_lt_succ hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
                (fun k hk => by have h := hc (k + 1) (Nat.succ_lt_succ hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
              simp only [nat_sub_eq, nat_add_eq] at hd0 hc0 hL1 hsu hrec ⊢
              rw [hd0, hc0, hL1, hsu, hrec]

private theorem buildZLoLoNFast_eq :
    ∀ pl1s phs u st tList dList,
      pl1s.length ≤ tList.length →
      pl1s.length ≤ dList.length →
      (∀ k < pl1s.length, tList.getD k 0 = hkzTailTbl (u + 1 + k)) →
      (∀ k < pl1s.length, dList.getD k 0 = hkzDropTbl (u + 1 + k)) →
      buildZLoLoNFast (u + 1) st pl1s phs tList dList = buildZLoLoN u st pl1s phs
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _, _, _, _ => rfl
  | _ :: _, _ :: _, _, _, [], _, hlenT, _, _, _ => by simp at hlenT
  | _ :: _, _ :: _, _, _, _ :: _, [], _, hlenD, _, _ => by simp at hlenD
  | pl1 :: pl1r, ph :: phr, u, st, ht :: htr, hd :: hdr, hlenT, hlenD, htf, hdf => by
    unfold buildZLoLoNFast buildZLoLoN
    have ht0 : ht = hkzTailTbl (u + 1) := by simpa using htf 0 (Nat.zero_lt_succ _)
    have hd0 : hd = hkzDropTbl (u + 1) := by simpa using hdf 0 (Nat.zero_lt_succ _)
    simp only [nat_add_eq] at ht0 hd0 ⊢
    rw [ht0, hd0]
    cases pl1r with
    | nil => rfl
    | cons p2 pr =>
      have hrec := buildZLoLoNFast_eq (p2 :: pr) phr (u + 1)
        (match st with
          | none => some (Nat.sub pl1 ph, Nat.sub pl1 ph)
          | some (z0, zPrev) =>
            some (z0, nMaxSub (nMaxSubDiv (nMaxSub (Nat.sub pl1 ph) zPrev LN_LOVASZ_NAT) pl1 (hkzTailTbl (u + 1)) (u + 1)) z0 (hkzDropTbl (u + 1))))
        htr hdr (by simpa using hlenT) (by simpa using hlenD)
        (fun k hk => by have h := htf (k + 1) (Nat.succ_lt_succ hk); rw [show u + 1 + 1 + k = u + 1 + (k + 1) by omega]; simpa using h)
        (fun k hk => by have h := hdf (k + 1) (Nat.succ_lt_succ hk); rw [show u + 1 + 1 + k = u + 1 + (k + 1) by omega]; simpa using h)
      cases st with
      | none => dsimp only at hrec ⊢; rw [hrec]
      | some p => rcases p with ⟨z0, zPrev⟩; dsimp only at hrec ⊢; rw [hrec]

private theorem buildZLoHiNFast_eq (m zLoM1 : Nat) :
    ∀ pl1s phs dl1s u st tList dList,
      m ≤ u →
      pl1s.length ≤ tList.length →
      pl1s.length ≤ dList.length →
      (∀ k < pl1s.length, tList.getD k 0 = hkzTailTbl (u + 1 - m + k)) →
      (∀ k < pl1s.length, dList.getD k 0 = hkzDropTbl (u + 1 - m + k)) →
      buildZLoHiNFast m (hkzTailTbl m) zLoM1 (u + 1) (u + 1 - m) st pl1s phs dl1s tList dList =
        buildZLoHiN m zLoM1 u st pl1s phs dl1s
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _, _, [], _, _, hlenT, _, _, _ => by simp at hlenT
  | _ :: _, _ :: _, _ :: _, _, _, _ :: _, [], _, _, hlenD, _, _ => by simp at hlenD
  | pl1 :: pl1r, ph :: phr, dl1 :: dl1r, u, st, htk :: htr, hdk :: hdr, hmu, hlenT, hlenD, htf, hdf => by
    unfold buildZLoHiNFast buildZLoHiN
    have ht0 : htk = hkzTailTbl (u + 1 - m) := by simpa using htf 0 (Nat.zero_lt_succ _)
    have hd0 : hdk = hkzDropTbl (u + 1 - m) := by simpa using hdf 0 (Nat.zero_lt_succ _)
    have hk1 : u + 1 - m + 1 = u + 1 + 1 - m := by omega
    simp only [nat_add_eq, nat_sub_eq] at ht0 hd0 ⊢
    rw [ht0, hd0, hk1]
    have hrec := buildZLoHiNFast_eq m zLoM1 pl1r phr dl1r (u + 1)
      (match st with
        | none =>
          let v3 := nMaxSubDiv (nMaxSubDiv (nMaxSub (pl1 - ph) zLoM1 LN_LLL_NAT) dl1 (hkzTailTbl (u + 1 - m)) (u + 1 - m))
            pl1 (hkzTailTbl m + m * (LN_LLL_NAT + hkzDropTbl (u + 1 - m)) + hkzTailTbl (u + 1 - m)) (u + 1)
          some (v3, v3)
        | some (zM, zPrev) =>
          let v3 := nMaxSubDiv (nMaxSubDiv (nMaxSub (pl1 - ph) zPrev LN_LOVASZ_NAT) dl1 (hkzTailTbl (u + 1 - m)) (u + 1 - m))
            pl1 (hkzTailTbl m + m * (LN_LLL_NAT + hkzDropTbl (u + 1 - m)) + hkzTailTbl (u + 1 - m)) (u + 1)
          some (zM, nMaxSub v3 zM (hkzDropTbl (u + 1 - m))))
      htr hdr (by omega) (by simpa using hlenT) (by simpa using hlenD)
      (fun k hk => by have h := htf (k + 1) (Nat.succ_lt_succ hk); rw [show u + 1 + 1 - m + k = u + 1 - m + (k + 1) by omega]; simpa using h)
      (fun k hk => by have h := hdf (k + 1) (Nat.succ_lt_succ hk); rw [show u + 1 + 1 - m + k = u + 1 - m + (k + 1) by omega]; simpa using h)
    cases st with
    | none => dsimp only at hrec ⊢; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hrec ⊢; rw [hrec]
    | some p => rcases p with ⟨zM, zPrev⟩; dsimp only at hrec ⊢; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hrec ⊢; rw [hrec]

private theorem computeAnBoxNatFast_eq_of_true {s b_prev uValQ24 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    (hok : (computeAnBoxNatFast s b_prev t0Q24 t1Opt uValQ24).1 = true) :
    computeAnBoxNatFast s b_prev t0Q24 t1Opt uValQ24 = computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24 := by
  unfold computeAnBoxNatFast at hok ⊢
  unfold computeAnBoxNat
  dsimp only at hok ⊢
  have int_add_eq : ∀ a b : Int, Int.add a b = a + b := fun _ _ => rfl
  simp only [nat_sub_eq, int_add_eq] at hok ⊢
  cases hs160b : Nat.ble s 160 with
  | false => simp [hs160b] at hok
  | true =>
  have hs160 : s ≤ 160 := Nat.le_of_ble_eq_true hs160b
  cases hm1b : Nat.ble 1 (s - b_prev) with
  | false => simp [hs160b, hm1b] at hok
  | true =>
  cases hmsb : Nat.blt (s - b_prev) s with
  | false => simp [hs160b, hm1b, hmsb] at hok
  | true =>
  cases ht0b : intBle 0 (t0Q24 + (ZOFF : Int)) with
  | false => simp [hs160b, hm1b, hmsb, ht0b] at hok
  | true =>
  cases ht1b : (match t1Opt with | none => true | some t1 => intBle 0 (t1 + (ZOFF : Int))) with
  | false => simp [hs160b, hm1b, hmsb, ht0b, ht1b] at hok
  | true =>
      simp only [Bool.true_and]
      have hm1 : 1 ≤ s - b_prev := Nat.le_of_ble_eq_true hm1b
      have hms : s - b_prev < s := Nat.blt_eq.mp hmsb
      set m := s - b_prev
      set L2 := s - m
      have hlgsHi : lnGbHiEpsTopFwd160.getD s 0 = Nat.add (lnGbHiLit s) EPS_TOP_NAT :=
        lnGbHiEpsTopFwd160_getD hs160
      have hlen_hi0 : (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).length = L2 := by
        have hgen : ∀ rem u, (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) u rem).length = rem + 1 := by
          intro rem; induction rem with | zero => intro _; rfl | succ r ih => intro u; unfold buildZHi0HiN; dsimp only; rw [List.length_cons, ih]
        rw [hgen]; omega
      have hlen_lo0 : (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)).length = m := by
        have hgen : ∀ rem u, (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) u rem).length = rem + 1 := by
          intro rem; induction rem with | zero => intro _; rfl | succ r ih => intro u; unfold buildZHi0LoN; dsimp only; rw [List.length_cons, ih]
        rw [hgen]; omega
      have hcL2 : (cNatRev160.drop (160 - L2)).headD 0 = cNat L2 := by
        rw [list_headD_eq_getD0, list_getD_drop_nat, cNatRev160_getD (by omega)]
        congr 1; omega
      have hhtM : hkzTailFwd160.getD m 0 = hkzTailTbl m := hkzTailFwd160_getD (by omega)
      -- Rewrite Stage 1..6 step by step
      have h_zHi0Hi : buildZHi0HiNFast (Nat.add ZOFF (lnGbHiEpsTopFwd160.getD s 0)) (L2 - 1) (hkzDropRev160.drop (160 - L2)) =
          buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1) := by
        rw [hlgsHi]
        exact buildZHi0HiNFast_eq_hi s _ (L2 - 1) m _ (by rw [List.length_drop, hkzDropRev160_len]; omega)
          (fun k hk => by rw [list_getD_drop_nat, hkzDropRev160_getD (by omega)]; congr 1; omega)
      have h_zHi0Lo : buildZHi0HiNFast (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT)
            (m - 1) (hkzDropRev160.drop (160 - m)) =
          buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1) := by
        exact buildZHi0HiNFast_eq_lo m _ (m - 1) 0 _ (by rw [List.length_drop, hkzDropRev160_len]; omega)
          (fun k hk => by rw [list_getD_drop_nat, hkzDropRev160_getD (by omega)]; congr 1; omega)
      have h_pLo0Hi : ∀ lgsLoS pLoS,
          buildPLo0SegNFast lgsLoS pLoS m (lnGbHiEpsTopFwd160.drop m) (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) =
          buildPLo0SegN lgsLoS pLoS m (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) := fun lgsLoS pLoS =>
        buildPLo0SegNFast_eq lgsLoS pLoS _ m _ (by rw [hlen_hi0, List.length_drop, lnGbHiEpsTopFwd160_len]; omega)
          (fun k hk => by rw [hlen_hi0] at hk; rw [list_getD_drop_nat, lnGbHiEpsTopFwd160_getD (by omega)])
      have h_pLo0Lo : ∀ lgsLoS pEnd,
          buildPLo0SegNFast lgsLoS pEnd 0 lnGbHiEpsTopFwd160 (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) =
          buildPLo0SegN lgsLoS pEnd 0 (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) := fun lgsLoS pEnd =>
        buildPLo0SegNFast_eq lgsLoS pEnd _ 0 _ (by rw [hlen_lo0, lnGbHiEpsTopFwd160_len]; omega)
          (fun k hk => by rw [hlen_lo0] at hk; simpa using lnGbHiEpsTopFwd160_getD (i := k) (by omega))
      have h_pHiLo : ∀ pHiM,
          buildPHiSegNFast pHiM m 0 (cNatRev160.drop (160 - m)) (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) =
          buildPHiSegN m pHiM 0 0 (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) := fun pHiM =>
        buildPHiSegNFast_eq m pHiM _ 0 0 _ (by rw [hlen_lo0]; omega) (by rw [hlen_lo0, List.length_drop, cNatRev160_len]; omega)
          (fun k hk => by rw [hlen_lo0] at hk; rw [list_getD_drop_nat, cNatRev160_getD (by omega)]; congr 1; omega)
      have h_pHiHi : ∀ pHiS pHiM,
          buildPHiSegNFast pHiS L2 pHiM (cNatRev160.drop (160 - L2)) (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) =
          buildPHiSegN s pHiS m pHiM (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) := fun pHiS pHiM =>
        buildPHiSegNFast_eq s pHiS _ m pHiM _ (by rw [hlen_hi0]; omega) (by rw [hlen_hi0, List.length_drop, cNatRev160_len]; omega)
          (fun k hk => by rw [hlen_hi0] at hk; rw [list_getD_drop_nat, cNatRev160_getD (by omega)]; congr 1; omega)
      have h_zHiHi : ∀ pHiS pls ph1s,
          buildZHiHiNFast pHiS L2 (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) pls ph1s (hkzDropRev160.drop (160 - L2)) (cNatRev160.drop (160 - L2)) =
          buildZHiHiN s pHiS m (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) pls ph1s := fun pHiS pls ph1s =>
        buildZHiHiNFast_eq s pHiS _ pls ph1s m _ _ (by rw [hlen_hi0]; omega)
          (by rw [hlen_hi0, List.length_drop, hkzDropRev160_len]; omega)
          (by rw [hlen_hi0, List.length_drop, cNatRev160_len]; omega)
          (fun k hk => by rw [hlen_hi0] at hk; rw [list_getD_drop_nat, hkzDropRev160_getD (by omega)]; congr 1; omega)
          (fun k hk => by rw [hlen_hi0] at hk; rw [list_getD_drop_nat, cNatRev160_getD (by omega)]; congr 1; omega)
      have h_zHiLo : ∀ pHiM pHiS zHiM pls ph1s,
          buildZHiLoNFast L2 pHiM pHiS zHiM (cNat L2) (Nat.ble 2 L2) m (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) pls ph1s (hkzDropRev160.drop (160 - m)) (cNatRev160.drop (160 - m)) =
          buildZHiLoN s m pHiM pHiS zHiM 0 (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) pls ph1s := fun pHiM pHiS zHiM pls ph1s =>
        buildZHiLoNFast_eq s m pHiM pHiS zHiM (by omega) _ pls ph1s 0 _ _ (by rw [hlen_lo0]; omega)
          (by rw [hlen_lo0, List.length_drop, hkzDropRev160_len]; omega)
          (by rw [hlen_lo0, List.length_drop, cNatRev160_len]; omega)
          (fun k hk => by rw [hlen_lo0] at hk; rw [list_getD_drop_nat, hkzDropRev160_getD (by omega)]; congr 1; omega)
          (fun k hk => by rw [hlen_lo0] at hk; rw [list_getD_drop_nat, cNatRev160_getD (by omega)]; congr 1; omega)
      simp only [h_zHi0Hi, h_zHi0Lo, h_pLo0Hi, h_pLo0Lo, h_pHiLo, h_pHiHi, h_zHiHi, hcL2, h_zHiLo, hhtM]
      -- Now only Stage 6 (zLoLo & zLoHi) remains!
      have h_zLoLo : ∀ pl1s phs, pl1s.length ≤ m →
          buildZLoLoNFast 1 none pl1s phs (hkzTailFwd160.drop 1) (hkzDropFwd160.drop 1) =
          buildZLoLoN 0 none pl1s phs := fun pl1s phs hl =>
        buildZLoLoNFast_eq pl1s phs 0 none _ _
          (by rw [List.length_drop, hkzTailFwd160_len]; omega)
          (by rw [List.length_drop, hkzDropFwd160_len]; omega)
          (fun k hk => by rw [list_getD_drop_nat, hkzTailFwd160_getD (by omega)])
          (fun k hk => by rw [list_getD_drop_nat, hkzDropFwd160_getD (by omega)])
      have h_zLoHi : ∀ zLoM1 pl1s phs dl1s, pl1s.length ≤ L2 →
          buildZLoHiNFast m (hkzTailTbl m) zLoM1 (Nat.add m 1) 1 none pl1s phs dl1s (hkzTailFwd160.drop 1) (hkzDropFwd160.drop 1) =
          buildZLoHiN m zLoM1 m none pl1s phs dl1s := fun zLoM1 pl1s phs dl1s hl => by
        have h1 : m + 1 - m = 1 := by omega
        have h := buildZLoHiNFast_eq m zLoM1 pl1s phs dl1s m none (hkzTailFwd160.drop 1) (hkzDropFwd160.drop 1) (le_refl m)
          (by rw [List.length_drop, hkzTailFwd160_len]; omega)
          (by rw [List.length_drop, hkzDropFwd160_len]; omega)
          (fun k hk => by rw [list_getD_drop_nat, hkzTailFwd160_getD (by omega), show m + 1 - m = 1 by omega])
          (fun k hk => by rw [list_getD_drop_nat, hkzDropFwd160_getD (by omega), show m + 1 - m = 1 by omega])
        rwa [h1] at h
      have hlen_zHiHi_le : ∀ pHiS pls ph1s,
          (buildZHiHiN s pHiS m (buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)) pls ph1s).1.length ≤ L2 := by
        intro pHiS pls ph1s
        have hgen : ∀ a b c u, (buildZHiHiN s pHiS u a b c).1.length ≤ a.length := by
          intro a; induction a with
          | nil => intro _ _ _; simp [buildZHiHiN]
          | cons x xr ih =>
            intro b c u; cases xr with
            | nil => cases b <;> cases c <;> simp [buildZHiHiN]; rename_i c1 cr; cases cr <;> simp [buildZHiHiN]
            | cons x2 xr2 =>
              cases b with | nil => simp [buildZHiHiN] | cons b1 br =>
              cases c with | nil => simp [buildZHiHiN] | cons c1 cr =>
              unfold buildZHiHiN; dsimp only; have := ih br cr (u + 1); simp; omega
        exact (hgen _ _ _ _).trans (by rw [hlen_hi0])
      have hlen_zHiLo_le : ∀ pHiM pHiS zHiM pls ph1s,
          (buildZHiLoN s m pHiM pHiS zHiM 0 (buildZHi0LoN m (Nat.add ((buildZHi0HiN s (Nat.add ZOFF (Nat.add (lnGbHiLit s) EPS_TOP_NAT)) m (L2 - 1)).headD 0) LN_LLL_NAT) 0 (m - 1)) pls ph1s).1.length ≤ m := by
        intro pHiM pHiS zHiM pls ph1s
        have hgen : ∀ a b c u, (buildZHiLoN s m pHiM pHiS zHiM u a b c).1.length ≤ a.length := by
          intro a; induction a with
          | nil => intro _ _ _; simp [buildZHiLoN]
          | cons x xr ih =>
            intro b c u; cases xr with
            | nil => cases b <;> cases c <;> simp [buildZHiLoN]; rename_i c1 cr; cases cr <;> simp [buildZHiLoN]
            | cons x2 xr2 =>
              cases b with | nil => simp [buildZHiLoN] | cons b1 br =>
              cases c with | nil => simp [buildZHiLoN] | cons c1 cr =>
              unfold buildZHiLoN; dsimp only; have := ih br cr (u + 1); simp; omega
        exact (hgen _ _ _ _).trans (by rw [hlen_lo0])
      have hlen_pLo1_le : ∀ pEnd pls zhs, (buildPLo1SegN pEnd pls zhs).tail.length ≤ zhs.length := by
        intro pEnd pls zhs
        have hlen_all : ∀ a b, (buildPLo1SegN pEnd a b).length ≤ b.length + 1 := by
          intro a b; induction b generalizing a with
          | nil => simp [buildPLo1SegN]
          | cons z zr ih =>
            cases a with
            | nil => simp [buildPLo1SegN]
            | cons p pr => simp [buildPLo1SegN]; have := ih pr; omega
        rw [List.length_tail]; have := hlen_all pls zhs; omega
      rw [h_zLoLo _ _ ((hlen_pLo1_le _ _ _).trans (hlen_zHiLo_le _ _ _ _ _))]
      rw [h_zLoHi _ _ _ _ ((hlen_pLo1_le _ _ _).trans (hlen_zHiHi_le _ _ _))]

/-- Offset constants converting `+ZOFF` (`2^34`) to `+BIAS32` (`2^31`) in pure `Nat`. -/
def ZOFF_SUB_BIAS32 : Nat := 15032385536
def ZOFF_ADD_BIAS32 : Nat := 19327352832

def shiftListBias32 : List Nat → Bool × List Nat
  | [] => (true, [])
  | n :: rest =>
    let (okT, tail) := shiftListBias32 rest
    let ok0 := Nat.ble ZOFF_SUB_BIAS32 n && Nat.blt n ZOFF_ADD_BIAS32
    (ok0 && okT, Nat.sub n ZOFF_SUB_BIAS32 :: tail)

/-- Pure-`Nat` `BIAS32`-shifted (`< CHUNK32`) analytic box builder (`W6AnalyticBox → W6SparseObj` zero-`Int` interface!). -/
def computeAnBoxBias32 (s b_prev : Nat) (t0Q24 : Int) (t1Opt : Option Int) (uValQ24 : Nat) :
    Bool × List Nat × List Nat :=
  let (ok, loN, hiN) := computeAnBoxNatFast s b_prev t0Q24 t1Opt uValQ24
  match ok with
  | false => (false, [], [])
  | true =>
    let (okLo, loB) := shiftListBias32 loN
    let (okHi, hiB) := shiftListBias32 hiN
    (okLo && okHi, loB, hiB)

private theorem shiftListBias32_sound :
    ∀ (xs : List Nat),
      (shiftListBias32 xs).1 = true →
      (shiftListBias32 xs).2.length = xs.length ∧
      ∀ u < xs.length,
        (shiftListBias32 xs).2.getD u 0 < CHUNK32 ∧
        (((shiftListBias32 xs).2.getD u 0 : Int) - (BIAS32 : Int)) =
          ((xs.getD u 0 : Int) - (ZOFF : Int)) := by
  have h1 : ZOFF_SUB_BIAS32 + BIAS32 = ZOFF := by decide
  have h2 : ZOFF_ADD_BIAS32 - ZOFF_SUB_BIAS32 = CHUNK32 := by decide
  intro xs
  induction xs with
  | nil => intro _; exact ⟨rfl, fun u hu => by simp at hu⟩
  | cons n rest ih =>
    intro hok
    unfold shiftListBias32 at hok ⊢
    cases hres : shiftListBias32 rest with
    | mk okT tail =>
      rw [hres] at hok; dsimp only at hok ⊢
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hge_b, hlt_b⟩, hokT⟩ := hok
      have hge : ZOFF_SUB_BIAS32 ≤ n := Nat.le_of_ble_eq_true hge_b
      have hlt : n < ZOFF_ADD_BIAS32 := Nat.le_of_ble_eq_true hlt_b
      have hokT' : (shiftListBias32 rest).1 = true := by rw [hres]; exact hokT
      have ⟨hlen, hall⟩ := ih hokT'
      rw [hres] at hlen hall; dsimp only at hlen hall
      refine ⟨by simp [hlen], fun u hu => ?_⟩
      cases u with
      | zero =>
        simp only [List.getD_cons_zero, nat_sub_eq]
        constructor
        · omega
        · omega
      | succ u' =>
        simp only [List.getD_cons_succ]
        exact hall u' (by simpa using hu)

/-- Master `BIAS32`-Shifted Pure-`Nat` Soundness (`< CHUNK32` guaranteed for `W6SparseObj`!). -/
theorem computeAnBoxBias32_sound {s b_prev uValQ24 : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hb : b_prev ≠ 2)
    (hu : (gsIterUQ24 s b_prev 25).getD (s - b_prev) 0 ≤ uValQ24)
    (hok : (computeAnBoxBias32 s b_prev t0Q24 t1Opt uValQ24).1 = true) :
    let res := computeAnBoxBias32 s b_prev t0Q24 t1Opt uValQ24
    res.2.1.length = s ∧ res.2.2.length = s ∧
    ∀ u < s,
      ((res.2.1.getD u 0 : Int) - (BIAS32 : Int) : ℝ) / (D24 : ℝ) ≤ z u ∧
      z u ≤ ((res.2.2.getD u 0 : Int) - (BIAS32 : Int) : ℝ) / (D24 : ℝ) ∧
      res.2.1.getD u 0 < CHUNK32 ∧ res.2.2.getD u 0 < CHUNK32 := by
  unfold computeAnBoxBias32 at hok ⊢
  cases hbase : computeAnBoxNatFast s b_prev t0Q24 t1Opt uValQ24 with
  | mk ok pair =>
    rcases pair with ⟨loN, hiN⟩
    rw [hbase] at hok; dsimp only at hok ⊢
    cases ok with
    | false => simp at hok
    | true =>
      dsimp only at hok ⊢
      have hfast_eq : computeAnBoxNatFast s b_prev t0Q24 t1Opt uValQ24 =
          computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24 :=
        computeAnBoxNatFast_eq_of_true (by rw [hbase])
      have hbase' : computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24 = (true, loN, hiN) :=
        hfast_eq.symm.trans hbase
      have hokN : (computeAnBoxNat s b_prev t0Q24 t1Opt uValQ24).1 = true := by rw [hbase']
      have ⟨hlenLoN, hlenHiN, hbounds⟩ := computeAnBoxNat_sound hyp hb hu hokN
      rw [hbase'] at hlenLoN hlenHiN hbounds; dsimp only at hlenLoN hlenHiN hbounds
      cases hlo : shiftListBias32 loN with
      | mk okLo loB =>
        cases hhi : shiftListBias32 hiN with
        | mk okHi hiB =>
          rw [hlo, hhi] at hok; dsimp only at hok ⊢
          simp only [Bool.and_eq_true] at hok
          obtain ⟨hokLo, hokHi⟩ := hok
          have ⟨hlenLoB, hallLo⟩ := shiftListBias32_sound loN (by rw [hlo]; exact hokLo)
          have ⟨hlenHiB, hallHi⟩ := shiftListBias32_sound hiN (by rw [hhi]; exact hokHi)
          rw [hlo] at hlenLoB hallLo; rw [hhi] at hlenHiB hallHi
          dsimp only at hlenLoB hallLo hlenHiB hallHi
          refine ⟨by omega, by omega, fun u hu => ?_⟩
          have ⟨hlo_lt, hlo_eq⟩ := hallLo u (by omega)
          have ⟨hhi_lt, hhi_eq⟩ := hallHi u (by omega)
          have ⟨hb1, hb2⟩ := hbounds u hu
          have hlo_r : ((loB.getD u 0 : Int) - (BIAS32 : Int) : ℝ) = ((loN.getD u 0 : Int) - (ZOFF : Int) : ℝ) := by
            exact_mod_cast hlo_eq
          have hhi_r : ((hiB.getD u 0 : Int) - (BIAS32 : Int) : ℝ) = ((hiN.getD u 0 : Int) - (ZOFF : Int) : ℝ) := by
            exact_mod_cast hhi_eq
          rw [hlo_r, hhi_r]
          exact ⟨hb1, hb2, hlo_lt, hhi_lt⟩

end HermiteSVP.W6.AnalyticBox
