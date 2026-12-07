import RiscvArtifact
import RiscvCandidate.Execution
import Submission.ReduceWords

namespace HermiteSVP.PlanarReduction

open Riscv RiscvCandidate RiscvZkvm.Rv64

private abbrev image := RiscvArtifact.image

/-- The four persistent coordinates and output address bound to the register ABI. -/
structure Holding (p q : Point) (s : State) : Prop where
  dst : s.getReg .x11 = 131072#64
  px : s.getReg .x13 = w p.x
  py : s.getReg .x14 = w p.y
  qx : s.getReg .x15 = w q.x
  qy : s.getReg .x16 = w q.y

structure AtLoop (p q : Point) (s : State) : Prop extends Holding p q s where
  pc : s.pc = 0x1010

private theorem preserve {p q : Point} {s : State} (h : Holding p q s) (pc : Word) :
    Holding p q (s.setPC pc) := ⟨h.dst, h.px, h.py, h.qx, h.qy⟩

private theorem dominant_abs {B : Basis 2} {p q : Point} (v : Valid B p q)
    (s4 : State) (pc4 : s4.pc = 0x1010) (h : Holding p q s4) :
    ∃ s10, Runs image s4 s10 6 6 ∧ s10.pc = 0x1028 ∧ Holding p q s10 ∧
      s10.getReg .x17 = w |q.x| ∧ s10.getReg .x18 = w |q.y| := by
  let s5 := execInstrBr s4 (.SRAI .x28 .x15 63)
  have pc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have i4 : Runs image s4 s5 1 1 := Runs.ordinary
    (fetch_of_code image s4 4 (.base (.SRAI .x28 .x15 63)) (by decide) pc4 rfl) rfl
  let s6 := execInstrBr s5 (.XOR .x17 .x15 .x28)
  have pc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have i5 : Runs image s5 s6 1 1 := Runs.ordinary
    (fetch_of_code image s5 5 (.base (.XOR .x17 .x15 .x28)) (by decide) pc5 rfl) rfl
  let s7 := execInstrBr s6 (.SUB .x17 .x17 .x28)
  have pc7 : s7.pc = 0x101c := by change s6.pc + 4 = _; rw [pc6]; rfl
  have i6 : Runs image s6 s7 1 1 := Runs.ordinary
    (fetch_of_code image s6 6 (.base (.SUB .x17 .x17 .x28)) (by decide) pc6 rfl) rfl
  let s8 := execInstrBr s7 (.SRAI .x28 .x16 63)
  have pc8 : s8.pc = 0x1020 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have i7 : Runs image s7 s8 1 1 := Runs.ordinary
    (fetch_of_code image s7 7 (.base (.SRAI .x28 .x16 63)) (by decide) pc7 rfl) rfl
  let s9 := execInstrBr s8 (.XOR .x18 .x16 .x28)
  have pc9 : s9.pc = 0x1024 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have i8 : Runs image s8 s9 1 1 := Runs.ordinary
    (fetch_of_code image s8 8 (.base (.XOR .x18 .x16 .x28)) (by decide) pc8 rfl) rfl
  let s10 := execInstrBr s9 (.SUB .x18 .x18 .x28)
  have pc10 : s10.pc = 0x1028 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have i9 : Runs image s9 s10 1 1 := Runs.ordinary
    (fetch_of_code image s9 9 (.base (.SUB .x18 .x18 .x28)) (by decide) pc9 rfl) rfl
  have hx := le_max_left |q.x| |q.y|
  have hy := le_max_right |q.x| |q.y|
  have bound := v.q_bound; unfold magnitude at bound
  refine ⟨s10, i4.thenDo i5 |>.thenDo i6 |>.thenDo i7 |>.thenDo i8 |>.thenDo i9, pc10, ⟨h.dst, h.px, h.py, h.qx, h.qy⟩, ?_, ?_⟩
  · change absWord (s4.getReg .x15) = _; rw [h.qx]; exact absWord_spec q.x (by omega)
  · change absWord (s4.getReg .x16) = _; rw [h.qy]; exact absWord_spec q.y (by omega)

private def ux (p q : Point) := if |q.y| ≤ |q.x| then p.x else p.y
private def sx (q : Point) := if |q.y| ≤ |q.x| then q.x else q.y

private theorem select_coordinate {B : Basis 2} {p q : Point} (v : Valid B p q)
    (s10 : State) (pc10 : s10.pc = 0x1028) (h : Holding p q s10)
    (x : s10.getReg .x17 = w |q.x|) (y : s10.getReg .x18 = w |q.y|) :
    ∃ s18 k, Runs image s10 s18 k k ∧ k ≤ 5 ∧ s18.pc = 0x1048 ∧ Holding p q s18 ∧
      s18.getReg .x19 = w (magnitude q) ∧ s18.getReg .x20 = w (ux p q) ∧ s18.getReg .x21 = w (sx q) := by
  let branched := execInstrBr s10 (.BLTU .x17 .x18 20)
  have branch : Runs image s10 branched 1 1 := Runs.ordinary
    (fetch_of_code image s10 10 (.base (.BLTU .x17 .x18 20)) (by decide) pc10 rfl) rfl
  have same (r : Reg) : branched.getReg r = s10.getReg r := by dsimp [branched, execInstrBr]; split <;> rfl
  have hu : (s10.getReg .x17).ult (s10.getReg .x18) = true ↔ |q.x| < |q.y| := by
    rw [x,y]; have hq := v.q_bound; unfold magnitude at hq
    apply ult_word_iff <;> first | exact abs_nonneg _ | omega
  have keeping : Holding p q branched := by
    dsimp only [branched, execInstrBr]; split <;> exact preserve h _
  by_cases dom : |q.y| ≤ |q.x|
  · let s11 := branched
    have pc11 : s11.pc = 0x102c := by
      have no := Bool.eq_false_iff.mpr (fun e => (not_lt_of_ge dom) (hu.mp e))
      simp [s11, branched, execInstrBr, no, MachineState.setPC, pc10]
    let s12 := execInstrBr s11 (.ADDI .x19 .x17 0)
    have pc12 : s12.pc = 0x1030 := by change s11.pc + 4 = _; rw [pc11]; rfl
    have i11 : Runs image s11 s12 1 1 := Runs.ordinary
      (fetch_of_code image s11 11 (.base (.ADDI .x19 .x17 0)) (by decide) pc11 rfl) rfl
    let s13 := execInstrBr s12 (.ADDI .x20 .x13 0)
    have pc13 : s13.pc = 0x1034 := by change s12.pc + 4 = _; rw [pc12]; rfl
    have i12 : Runs image s12 s13 1 1 := Runs.ordinary
      (fetch_of_code image s12 12 (.base (.ADDI .x20 .x13 0)) (by decide) pc12 rfl) rfl
    let s14 := execInstrBr s13 (.ADDI .x21 .x15 0)
    have pc14 : s14.pc = 0x1038 := by change s13.pc + 4 = _; rw [pc13]; rfl
    have i13 : Runs image s13 s14 1 1 := Runs.ordinary
      (fetch_of_code image s13 13 (.base (.ADDI .x21 .x15 0)) (by decide) pc13 rfl) rfl
    let s18 := execInstrBr s14 (.JAL .x0 16)
    have jump : Runs image s14 s18 1 1 := Runs.ordinary
      (fetch_of_code image s14 14 (.base (.JAL .x0 16)) (by decide) pc14 rfl) rfl
    have pc18 : s18.pc = 0x1048 := by change s14.pc + signExtend21 16 = _; rw [pc14]; rfl
    refine ⟨s18, 5, branch.thenDo i11 |>.thenDo i12 |>.thenDo i13 |>.thenDo jump, by decide,
      pc18, ⟨keeping.dst, keeping.px, keeping.py, keeping.qx, keeping.qy⟩, ?_, ?_, ?_⟩
    · change branched.getReg .x17 + 0#64 = _; rw [BitVec.add_zero, same, x, magnitude, max_eq_left dom]
    · change branched.getReg .x13 + 0#64 = _; rw [BitVec.add_zero, same, h.px, ux, if_pos dom]
    · change branched.getReg .x15 + 0#64 = _; rw [BitVec.add_zero, same, h.qx, sx, if_pos dom]
  · let s15 := branched
    have pc15 : s15.pc = 0x103c := by
      have yes := hu.mpr (lt_of_not_ge dom)
      simp [s15, branched, execInstrBr, yes, MachineState.setPC, pc10, signExtend13]
    let s16 := execInstrBr s15 (.ADDI .x19 .x18 0)
    have pc16 : s16.pc = 0x1040 := by change s15.pc + 4 = _; rw [pc15]; rfl
    have i15 : Runs image s15 s16 1 1 := Runs.ordinary
      (fetch_of_code image s15 15 (.base (.ADDI .x19 .x18 0)) (by decide) pc15 rfl) rfl
    let s17 := execInstrBr s16 (.ADDI .x20 .x14 0)
    have pc17 : s17.pc = 0x1044 := by change s16.pc + 4 = _; rw [pc16]; rfl
    have i16 : Runs image s16 s17 1 1 := Runs.ordinary
      (fetch_of_code image s16 16 (.base (.ADDI .x20 .x14 0)) (by decide) pc16 rfl) rfl
    let s18 := execInstrBr s17 (.ADDI .x21 .x16 0)
    have pc18 : s18.pc = 0x1048 := by change s17.pc + 4 = _; rw [pc17]; rfl
    have i17 : Runs image s17 s18 1 1 := Runs.ordinary
      (fetch_of_code image s17 17 (.base (.ADDI .x21 .x16 0)) (by decide) pc17 rfl) rfl
    refine ⟨s18, 4, branch.thenDo i15 |>.thenDo i16 |>.thenDo i17, by decide,
      pc18, ⟨keeping.dst, keeping.px, keeping.py, keeping.qx, keeping.qy⟩, ?_, ?_, ?_⟩
    · change branched.getReg .x18 + 0#64 = _; rw [BitVec.add_zero, same, y, magnitude, max_eq_right (le_of_not_ge dom)]
    · change branched.getReg .x14 + 0#64 = _; rw [BitVec.add_zero, same, h.py, ux, if_neg dom]
    · change branched.getReg .x16 + 0#64 = _; rw [BitVec.add_zero, same, h.qy, sx, if_neg dom]

private theorem numerator {p q : Point} (s18 : State) (pc18 : s18.pc = 0x1048) (h : Holding p q s18)
    (m : s18.getReg .x19 = w (magnitude q)) (u : s18.getReg .x20 = w (ux p q)) (t : s18.getReg .x21 = w (sx q)) :
    ∃ s23, Runs image s18 s23 5 5 ∧ s23.pc = 0x105c ∧ Holding p q s23 ∧ s23.getReg .x19 = w (magnitude q) ∧
      s23.getReg .x22 = ((w (ux p q)) ^^^ w (sx q)).sshiftRight 63 ∧ s23.getReg .x23 = absWord (w (ux p q)) := by
  let s19 := execInstrBr s18 (.XOR .x22 .x20 .x21)
  have pc19 : s19.pc = 0x104c := by change s18.pc + 4 = _; rw [pc18]; rfl
  have i18 : Runs image s18 s19 1 1 := Runs.ordinary
    (fetch_of_code image s18 18 (.base (.XOR .x22 .x20 .x21)) (by decide) pc18 rfl) rfl
  let s20 := execInstrBr s19 (.SRAI .x22 .x22 63)
  have pc20 : s20.pc = 0x1050 := by change s19.pc + 4 = _; rw [pc19]; rfl
  have i19 : Runs image s19 s20 1 1 := Runs.ordinary
    (fetch_of_code image s19 19 (.base (.SRAI .x22 .x22 63)) (by decide) pc19 rfl) rfl
  let s21 := execInstrBr s20 (.SRAI .x28 .x20 63)
  have pc21 : s21.pc = 0x1054 := by change s20.pc + 4 = _; rw [pc20]; rfl
  have i20 : Runs image s20 s21 1 1 := Runs.ordinary
    (fetch_of_code image s20 20 (.base (.SRAI .x28 .x20 63)) (by decide) pc20 rfl) rfl
  let s22 := execInstrBr s21 (.XOR .x23 .x20 .x28)
  have pc22 : s22.pc = 0x1058 := by change s21.pc + 4 = _; rw [pc21]; rfl
  have i21 : Runs image s21 s22 1 1 := Runs.ordinary
    (fetch_of_code image s21 21 (.base (.XOR .x23 .x20 .x28)) (by decide) pc21 rfl) rfl
  let s23 := execInstrBr s22 (.SUB .x23 .x23 .x28)
  have pc23 : s23.pc = 0x105c := by change s22.pc + 4 = _; rw [pc22]; rfl
  have i22 : Runs image s22 s23 1 1 := Runs.ordinary
    (fetch_of_code image s22 22 (.base (.SUB .x23 .x23 .x28)) (by decide) pc22 rfl) rfl
  refine ⟨s23, i18.thenDo i19 |>.thenDo i20 |>.thenDo i21 |>.thenDo i22, pc23, ⟨h.dst, h.px, h.py, h.qx, h.qy⟩, m, ?_, ?_⟩
  · change (s18.getReg .x20 ^^^ s18.getReg .x21).sshiftRight 63 = _; rw [u, t]
  · change absWord (s18.getReg .x20) = _; rw [u]

private theorem rounded {B : Basis 2} {p q : Point} (v : Valid B p q)
    (s23 : State) (pc23 : s23.pc = 0x105c) (h : Holding p q s23) (m : s23.getReg .x19 = w (magnitude q))
    (mask : s23.getReg .x22 = ((w (ux p q)) ^^^ w (sx q)).sshiftRight 63)
    (au : s23.getReg .x23 = absWord (w (ux p q))) :
    ∃ s28, Runs image s23 s28 5 8 ∧ s28.pc = 0x1070 ∧ Holding p q s28 ∧
      s28.getReg .x19 = w (magnitude q) ∧ s28.getReg .x24 = w (quotient p q) := by
  let s24 := execInstrBr s23 (.SRLI .x28 .x19 1)
  have pc24 : s24.pc = 0x1060 := by change s23.pc + 4 = _; rw [pc23]; rfl
  have i23 : Runs image s23 s24 1 1 := Runs.ordinary
    (fetch_of_code image s23 23 (.base (.SRLI .x28 .x19 1)) (by decide) pc23 rfl) rfl
  let s25 := execInstrBr s24 (.ADD .x23 .x23 .x28)
  have pc25 : s25.pc = 0x1064 := by change s24.pc + 4 = _; rw [pc24]; rfl
  have i24 : Runs image s24 s25 1 1 := Runs.ordinary
    (fetch_of_code image s24 24 (.base (.ADD .x23 .x23 .x28)) (by decide) pc24 rfl) rfl
  let s26 := execInstrBr s25 (.DIVU .x23 .x23 .x19)
  have pc26 : s26.pc = 0x1068 := by change s25.pc + 4 = _; rw [pc25]; rfl
  have i25 : Runs image s25 s26 1 4 := Runs.ordinary
    (fetch_of_code image s25 25 (.base (.DIVU .x23 .x23 .x19)) (by decide) pc25 rfl) rfl
  let s27 := execInstrBr s26 (.XOR .x24 .x23 .x22)
  have pc27 : s27.pc = 0x106c := by change s26.pc + 4 = _; rw [pc26]; rfl
  have i26 : Runs image s26 s27 1 1 := Runs.ordinary
    (fetch_of_code image s26 26 (.base (.XOR .x24 .x23 .x22)) (by decide) pc26 rfl) rfl
  let s28 := execInstrBr s27 (.SUB .x24 .x24 .x22)
  have pc28 : s28.pc = 0x1070 := by change s27.pc + 4 = _; rw [pc27]; rfl
  have i27 : Runs image s27 s28 1 1 := Runs.ordinary
    (fetch_of_code image s27 27 (.base (.SUB .x24 .x24 .x22)) (by decide) pc27 rfl) rfl
  have ms : magnitude q = |sx q| := by
    unfold sx magnitude; split <;> rename_i dom
    · exact max_eq_left dom
    · exact max_eq_right (le_of_not_ge dom)
  have qdef : quotient p q = nearest (ux p q) (sx q) := by unfold quotient ux sx; split <;> simp_all
  have hb : |sx q| < 2^32 := ms ▸ v.q_bound
  have ub : |ux p q| < 2^32 := by have bound := v.p_bound; unfold magnitude at bound; unfold ux; split <;> omega
  have nz : sx q ≠ 0 := abs_pos.mp (ms ▸ magnitude_pos v)
  have md : s23.getReg .x19 = absWord (w (sx q)) := by rw [m, absWord_spec (sx q) (by omega), ms]
  refine ⟨s28, i23.thenDo i24 |>.thenDo i25 |>.thenDo i26 |>.thenDo i27, pc28, ⟨h.dst, h.px, h.py, h.qx, h.qy⟩, m, ?_⟩
  change (rv64_divu (s23.getReg .x23 + (s23.getReg .x19 >>> 1)) (s23.getReg .x19) ^^^ s23.getReg .x22) - s23.getReg .x22 = _
  rw [au, md, mask, qdef]; exact nearestWord_spec (ux p q) (sx q) ub hb nz

private theorem computed_remainder {p q : Point} (s28 : State) (pc28 : s28.pc = 0x1070) (h : Holding p q s28)
    (m : s28.getReg .x19 = w (magnitude q)) (k : s28.getReg .x24 = w (quotient p q)) :
    ∃ s32, Runs image s28 s32 4 10 ∧ s32.pc = 0x1080 ∧ Holding p q s32 ∧ s32.getReg .x19 = w (magnitude q) ∧
      s32.getReg .x25 = w (remainder p q).x ∧ s32.getReg .x26 = w (remainder p q).y := by
  let s29 := execInstrBr s28 (.MUL .x25 .x24 .x15)
  have pc29 : s29.pc = 0x1074 := by change s28.pc + 4 = _; rw [pc28]; rfl
  have i28 : Runs image s28 s29 1 4 := Runs.ordinary
    (fetch_of_code image s28 28 (.base (.MUL .x25 .x24 .x15)) (by decide) pc28 rfl) rfl
  let s30 := execInstrBr s29 (.SUB .x25 .x13 .x25)
  have pc30 : s30.pc = 0x1078 := by change s29.pc + 4 = _; rw [pc29]; rfl
  have i29 : Runs image s29 s30 1 1 := Runs.ordinary
    (fetch_of_code image s29 29 (.base (.SUB .x25 .x13 .x25)) (by decide) pc29 rfl) rfl
  let s31 := execInstrBr s30 (.MUL .x26 .x24 .x16)
  have pc31 : s31.pc = 0x107c := by change s30.pc + 4 = _; rw [pc30]; rfl
  have i30 : Runs image s30 s31 1 4 := Runs.ordinary
    (fetch_of_code image s30 30 (.base (.MUL .x26 .x24 .x16)) (by decide) pc30 rfl) rfl
  let s32 := execInstrBr s31 (.SUB .x26 .x14 .x26)
  have pc32 : s32.pc = 0x1080 := by change s31.pc + 4 = _; rw [pc31]; rfl
  have i31 : Runs image s31 s32 1 1 := Runs.ordinary
    (fetch_of_code image s31 31 (.base (.SUB .x26 .x14 .x26)) (by decide) pc31 rfl) rfl
  refine ⟨s32, i28.thenDo i29 |>.thenDo i30 |>.thenDo i31, pc32, ⟨h.dst, h.px, h.py, h.qx, h.qy⟩, m, ?_, ?_⟩
  · change s28.getReg .x13 - s28.getReg .x24 * s28.getReg .x15 = _
    rw [h.px, k, h.qx, ← BitVec.ofInt_mul, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; simp [remainder, sub_eq_add_neg, w]
  · change s28.getReg .x14 - s28.getReg .x24 * s28.getReg .x16 = _
    rw [h.py, k, h.qy, ← BitVec.ofInt_mul, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; simp [remainder, sub_eq_add_neg, w]

private structure After (p q : Point) (s : State) : Prop extends Holding p q s where
  mag : s.getReg .x19 = w (magnitude q)
  rx : s.getReg .x25 = w (remainder p q).x
  ry : s.getReg .x26 = w (remainder p q).y

private theorem residue_abs {B : Basis 2} {p q : Point} (v : Valid B p q)
    (s32 : State) (pc32 : s32.pc = 0x1080) (h : After p q s32) :
    ∃ s38, Runs image s32 s38 6 6 ∧ s38.pc = 0x1098 ∧ After p q s38 ∧
      s38.getReg .x27 = w |(remainder p q).x| ∧ s38.getReg .x29 = w |(remainder p q).y| := by
  let s33 := execInstrBr s32 (.SRAI .x28 .x25 63)
  have pc33 : s33.pc = 0x1084 := by change s32.pc + 4 = _; rw [pc32]; rfl
  have i32 : Runs image s32 s33 1 1 := Runs.ordinary
    (fetch_of_code image s32 32 (.base (.SRAI .x28 .x25 63)) (by decide) pc32 rfl) rfl
  let s34 := execInstrBr s33 (.XOR .x27 .x25 .x28)
  have pc34 : s34.pc = 0x1088 := by change s33.pc + 4 = _; rw [pc33]; rfl
  have i33 : Runs image s33 s34 1 1 := Runs.ordinary
    (fetch_of_code image s33 33 (.base (.XOR .x27 .x25 .x28)) (by decide) pc33 rfl) rfl
  let s35 := execInstrBr s34 (.SUB .x27 .x27 .x28)
  have pc35 : s35.pc = 0x108c := by change s34.pc + 4 = _; rw [pc34]; rfl
  have i34 : Runs image s34 s35 1 1 := Runs.ordinary
    (fetch_of_code image s34 34 (.base (.SUB .x27 .x27 .x28)) (by decide) pc34 rfl) rfl
  let s36 := execInstrBr s35 (.SRAI .x28 .x26 63)
  have pc36 : s36.pc = 0x1090 := by change s35.pc + 4 = _; rw [pc35]; rfl
  have i35 : Runs image s35 s36 1 1 := Runs.ordinary
    (fetch_of_code image s35 35 (.base (.SRAI .x28 .x26 63)) (by decide) pc35 rfl) rfl
  let s37 := execInstrBr s36 (.XOR .x29 .x26 .x28)
  have pc37 : s37.pc = 0x1094 := by change s36.pc + 4 = _; rw [pc36]; rfl
  have i36 : Runs image s36 s37 1 1 := Runs.ordinary
    (fetch_of_code image s36 36 (.base (.XOR .x29 .x26 .x28)) (by decide) pc36 rfl) rfl
  let s38 := execInstrBr s37 (.SUB .x29 .x29 .x28)
  have pc38 : s38.pc = 0x1098 := by change s37.pc + 4 = _; rw [pc37]; rfl
  have i37 : Runs image s37 s38 1 1 := Runs.ordinary
    (fetch_of_code image s37 37 (.base (.SUB .x29 .x29 .x28)) (by decide) pc37 rfl) rfl
  have bound := remainder_bound v; unfold magnitude at bound
  refine ⟨s38, i32.thenDo i33 |>.thenDo i34 |>.thenDo i35 |>.thenDo i36 |>.thenDo i37, pc38,
    ⟨⟨h.dst, h.px, h.py, h.qx, h.qy⟩, h.mag, h.rx, h.ry⟩, ?_, ?_⟩
  · change absWord (s32.getReg .x25) = _; rw [h.rx]; apply absWord_spec; omega
  · change absWord (s32.getReg .x26) = _; rw [h.ry]; apply absWord_spec; omega

private theorem residue_max {B : Basis 2} {p q : Point} (v : Valid B p q) (s38 : State)
    (pc38 : s38.pc = 0x1098) (h : After p q s38) (x : s38.getReg .x27 = w |(remainder p q).x|)
    (y : s38.getReg .x29 = w |(remainder p q).y|) :
    ∃ s40 k, Runs image s38 s40 k k ∧ k ≤ 2 ∧ s40.pc = 0x10a0 ∧ After p q s40 ∧
      s40.getReg .x27 = w (magnitude (remainder p q)) := by
  let br := execInstrBr s38 (.BGEU .x27 .x29 8)
  have branch : Runs image s38 br 1 1 := Runs.ordinary
    (fetch_of_code image s38 38 (.base (.BGEU .x27 .x29 8)) (by decide) pc38 rfl) rfl
  have same (r : Reg) : br.getReg r = s38.getReg r := by dsimp [br, execInstrBr]; split <;> rfl
  have keep : After p q br := ⟨⟨(same _).trans h.dst, (same _).trans h.px, (same _).trans h.py,
    (same _).trans h.qx, (same _).trans h.qy⟩, (same _).trans h.mag, (same _).trans h.rx, (same _).trans h.ry⟩
  have ult : (s38.getReg .x27).ult (s38.getReg .x29) = true ↔ |(remainder p q).x| < |(remainder p q).y| := by
    have bound := remainder_bound v; unfold magnitude at bound
    rw [x,y]; apply ult_word_iff <;> first | exact abs_nonneg _ | omega
  by_cases dx : |(remainder p q).y| ≤ |(remainder p q).x|
  · have no := Bool.eq_false_iff.mpr (fun e => (not_lt_of_ge dx) (ult.mp e))
    refine ⟨br, 1, branch, by decide, ?_, keep, ?_⟩
    · simp [br, execInstrBr, no, MachineState.setPC, pc38, signExtend13]
    · rw [same, x, magnitude, max_eq_left dx]
  · let s39 := br
    have pc39 : s39.pc = 0x109c := by
      have yes := ult.mpr (lt_of_not_ge dx)
      simp [s39, br, execInstrBr, yes, MachineState.setPC, pc38]
    let s40 := execInstrBr s39 (.ADDI .x27 .x29 0)
    have pc40 : s40.pc = 0x10a0 := by change s39.pc + 4 = _; rw [pc39]; rfl
    have i39 : Runs image s39 s40 1 1 := Runs.ordinary
      (fetch_of_code image s39 39 (.base (.ADDI .x27 .x29 0)) (by decide) pc39 rfl) rfl
    refine ⟨s40, 2, branch.thenDo i39, by decide, pc40, ⟨⟨keep.dst, keep.px, keep.py, keep.qx, keep.qy⟩,
      keep.mag, keep.rx, keep.ry⟩, ?_⟩
    change br.getReg .x29 + 0#64 = _; rw [BitVec.add_zero, same, y, magnitude, max_eq_right (le_of_not_ge dx)]

private theorem compare_lengths {p q : Point} (s45 : State)
    (pc45 : s45.pc = 0x10b4) (keep : After p q s45)
    (test : (s45.getReg .x28).ult (s45.getReg .x27) = true ↔ ¬ Shrinks p q) :
    ∃ s46, Runs image s45 s46 1 1 ∧ After p q s46 ∧ s46.pc = if Shrinks p q then 0x10b8 else 0x10cc := by
  let s46 := execInstrBr s45 (.BLTU .x28 .x27 24)
  have i45 : Runs image s45 s46 1 1 := Runs.ordinary
    (fetch_of_code image s45 45 (.base (.BLTU .x28 .x27 24)) (by decide) pc45 rfl) rfl
  have same (r : Reg) : s46.getReg r = s45.getReg r := by dsimp [s46, execInstrBr]; split <;> rfl
  refine ⟨s46, i45,
    ⟨⟨(same _).trans keep.dst, (same _).trans keep.px, (same _).trans keep.py,
      (same _).trans keep.qx, (same _).trans keep.qy⟩,
      (same _).trans keep.mag, (same _).trans keep.rx, (same _).trans keep.ry⟩, ?_⟩
  by_cases sh : Shrinks p q
  · have no := Bool.eq_false_iff.mpr (fun e => test.mp e sh)
    simp [s46, execInstrBr, no, sh, MachineState.setPC, pc45]
  · have yes := test.mpr sh
    simp [s46, execInstrBr, yes, sh, MachineState.setPC, pc45, signExtend13]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem shrink_test {B : Basis 2} {p q : Point} (v : Valid B p q) (s40 : State)
    (pc40 : s40.pc = 0x10a0) (h : After p q s40) (rm : s40.getReg .x27 = w (magnitude (remainder p q))) :
    ∃ s46, Runs image s40 s46 6 6 ∧ After p q s46 ∧
      s46.pc = if Shrinks p q then 0x10b8 else 0x10cc := by
  let s41 := execInstrBr s40 (.SLLI .x27 .x27 1)
  have pc41 : s41.pc = 0x10a4 := by change s40.pc + 4 = _; rw [pc40]; rfl
  have i40 : Runs image s40 s41 1 1 := Runs.ordinary
    (fetch_of_code image s40 40 (.base (.SLLI .x27 .x27 1)) (by decide) pc40 rfl) rfl
  let s42 := execInstrBr s41 (.ADD .x27 .x27 .x27)
  have pc42 : s42.pc = 0x10a8 := by change s41.pc + 4 = _; rw [pc41]; rfl
  have i41 : Runs image s41 s42 1 1 := Runs.ordinary
    (fetch_of_code image s41 41 (.base (.ADD .x27 .x27 .x27)) (by decide) pc41 rfl) rfl
  let s43 := execInstrBr s42 (.SLLI .x27 .x27 1)
  have pc43 : s43.pc = 0x10ac := by change s42.pc + 4 = _; rw [pc42]; rfl
  have i42 : Runs image s42 s43 1 1 := Runs.ordinary
    (fetch_of_code image s42 42 (.base (.SLLI .x27 .x27 1)) (by decide) pc42 rfl) rfl
  let s44 := execInstrBr s43 (.SLLI .x28 .x19 3)
  have pc44 : s44.pc = 0x10b0 := by change s43.pc + 4 = _; rw [pc43]; rfl
  have i43 : Runs image s43 s44 1 1 := Runs.ordinary
    (fetch_of_code image s43 43 (.base (.SLLI .x28 .x19 3)) (by decide) pc43 rfl) rfl
  let s45 := execInstrBr s44 (.SUB .x28 .x28 .x19)
  have pc45 : s45.pc = 0x10b4 := by change s44.pc + 4 = _; rw [pc44]; rfl
  have i44 : Runs image s44 s45 1 1 := Runs.ordinary
    (fetch_of_code image s44 44 (.base (.SUB .x28 .x28 .x19)) (by decide) pc44 rfl) rfl
  have test : (s45.getReg .x28).ult (s45.getReg .x27) = true ↔ ¬ Shrinks p q := by
    change ((s40.getReg .x19 <<< 3) - s40.getReg .x19).ult (((s40.getReg .x27 <<< 1) + (s40.getReg .x27 <<< 1)) <<< 1) = true ↔ _
    rw [h.mag, rm]; exact shrinkWord_spec v
  have keep : After p q s45 := ⟨⟨h.dst, h.px, h.py, h.qx, h.qy⟩, h.mag, h.rx, h.ry⟩
  obtain ⟨next, branch, after, pc⟩ := compare_lengths s45 pc45 keep test
  exact ⟨next, i40.thenDo i41 |>.thenDo i42 |>.thenDo i43 |>.thenDo i44 |>.thenDo branch, after, pc⟩

private theorem swap {p q : Point} (s46 : State) (pc46 : s46.pc = 0x10b8) (h : After p q s46) :
    ∃ next, Runs image s46 next 5 5 ∧ AtLoop q (remainder p q) next := by
  let s47 := execInstrBr s46 (.ADDI .x13 .x15 0)
  have pc47 : s47.pc = 0x10bc := by change s46.pc + 4 = _; rw [pc46]; rfl
  have i46 : Runs image s46 s47 1 1 := Runs.ordinary
    (fetch_of_code image s46 46 (.base (.ADDI .x13 .x15 0)) (by decide) pc46 rfl) rfl
  let s48 := execInstrBr s47 (.ADDI .x14 .x16 0)
  have pc48 : s48.pc = 0x10c0 := by change s47.pc + 4 = _; rw [pc47]; rfl
  have i47 : Runs image s47 s48 1 1 := Runs.ordinary
    (fetch_of_code image s47 47 (.base (.ADDI .x14 .x16 0)) (by decide) pc47 rfl) rfl
  let s49 := execInstrBr s48 (.ADDI .x15 .x25 0)
  have pc49 : s49.pc = 0x10c4 := by change s48.pc + 4 = _; rw [pc48]; rfl
  have i48 : Runs image s48 s49 1 1 := Runs.ordinary
    (fetch_of_code image s48 48 (.base (.ADDI .x15 .x25 0)) (by decide) pc48 rfl) rfl
  let s50 := execInstrBr s49 (.ADDI .x16 .x26 0)
  have pc50 : s50.pc = 0x10c8 := by change s49.pc + 4 = _; rw [pc49]; rfl
  have i49 : Runs image s49 s50 1 1 := Runs.ordinary
    (fetch_of_code image s49 49 (.base (.ADDI .x16 .x26 0)) (by decide) pc49 rfl) rfl
  let next := execInstrBr s50 (.JAL .x0 (-184))
  have jump : Runs image s50 next 1 1 := Runs.ordinary
    (fetch_of_code image s50 50 (.base (.JAL .x0 (-184))) (by decide) pc50 rfl) rfl
  refine ⟨next, i46.thenDo i47 |>.thenDo i48 |>.thenDo i49 |>.thenDo jump, ⟨⟨h.dst, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · change s46.getReg .x15 + 0#64 = _; rw [BitVec.add_zero, h.qx]
  · change s46.getReg .x16 + 0#64 = _; rw [BitVec.add_zero, h.qy]
  · change s46.getReg .x25 + 0#64 = _; rw [BitVec.add_zero, h.rx]
  · change s46.getReg .x26 + 0#64 = _; rw [BitVec.add_zero, h.ry]
  · change s50.pc + signExtend21 (-184) = _; rw [pc50]; rfl

/-- One complete iteration, including all input-dependent branches, runs in at
most 53 cycles. Successful shrinkage re-enters the loop with the next pair. -/
theorem round_step {B : Basis 2} {p q : Point} {s : State} (v : Valid B p q) (entry : AtLoop p q s) :
    ∃ next steps cycles, Runs RiscvArtifact.image s next steps cycles ∧ steps ≤ cycles ∧ cycles ≤ (if Shrinks p q then 53 else 48) ∧
      (if Shrinks p q then AtLoop q (remainder p q) next else next.pc = 0x10cc ∧
        next.getReg .x11 = 131072#64 ∧ next.getReg .x15 = w q.x ∧ next.getReg .x16 = w q.y ∧
        next.getReg .x25 = w (remainder p q).x ∧ next.getReg .x26 = w (remainder p q).y) := by
  obtain ⟨s10, r1, pc10, h10, x, y⟩ := dominant_abs v s entry.pc entry.toHolding
  obtain ⟨s18, k, r2, hk, pc18, h18, m18, u, t⟩ := select_coordinate v s10 pc10 h10 x y
  obtain ⟨s23, r3, pc23, h23, m23, mask, au⟩ := numerator s18 pc18 h18 m18 u t
  obtain ⟨s28, r4, pc28, h28, m28, quotientReg⟩ := rounded v s23 pc23 h23 m23 mask au
  obtain ⟨s32, r5, pc32, h32, m32, rx, ry⟩ := computed_remainder s28 pc28 h28 m28 quotientReg
  obtain ⟨s38, r6, pc38, h38, rxAbs, ryAbs⟩ := residue_abs v s32 pc32 ⟨h32, m32, rx, ry⟩
  obtain ⟨s40, j, r7, hj, pc40, h40, mag⟩ := residue_max v s38 pc38 h38 rxAbs ryAbs
  obtain ⟨s46, r8, h44, pc46⟩ := shrink_test v s40 pc40 h40 mag
  have checked := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
  by_cases shrinks : Shrinks p q
  · rw [if_pos shrinks] at pc46
    obtain ⟨next, r9, hnext⟩ := swap s46 pc46 h44
    refine ⟨next, _, _, checked.thenDo r9, by omega, by rw [if_pos shrinks]; omega, ?_⟩
    rwa [if_pos shrinks]
  · rw [if_neg shrinks] at pc46
    refine ⟨s46, _, _, checked, by omega, by rw [if_neg shrinks]; omega, ?_⟩
    rw [if_neg shrinks]; exact ⟨pc46, h44.dst, h44.qx, h44.qy,h44.rx,h44.ry⟩

end HermiteSVP.PlanarReduction
