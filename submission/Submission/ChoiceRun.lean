import Submission.ScoreWords
import RiscvArtifact
import RiscvCandidate.Execution

namespace HermiteSVP.PlanarReduction

open Riscv RiscvCandidate RiscvZkvm.Rv64

private abbrev image := RiscvArtifact.image

private structure Fixed (q r : Point) (s : State) : Prop where
  dst : s.getReg .x11 = 131072#64
  qx : s.getReg .x15 = w q.x
  qy : s.getReg .x16 = w q.y
  rx : s.getReg .x25 = w r.x
  ry : s.getReg .x26 = w r.y

private structure Best (p : Point) (s : State) : Prop where
  x : s.getReg .x13 = w p.x
  y : s.getReg .x14 = w p.y
  lo : s.getReg .x17 = scoreLo p
  hi : s.getReg .x18 = scoreHi p

private structure Candidate (p : Point) (s : State) : Prop where
  x : s.getReg .x28 = w p.x
  y : s.getReg .x29 = w p.y
  lo : s.getReg .x5 = scoreLo p
  hi : s.getReg .x6 = scoreHi p

private theorem ltPart (a b : Word) : (a.ult b = true ∨ b.ult a = true ∨ a = b) := by
  by_cases hab : a.toNat < b.toNat
  · exact Or.inl (by simpa [BitVec.ult] using hab)
  by_cases hba : b.toNat < a.toNat
  · exact Or.inr (Or.inl (by simpa [BitVec.ult] using hba))
  exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by omega)))

private abbrev wordPC (i : Nat) := BitVec.ofNat 64 (4096 + 4*i)

private theorem pcAdd (i : Nat) : wordPC i + 4 = wordPC (i+1) := by
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]; congr 1

private theorem initialProducts {i : Nat} (whereAt : i = 53) (q r : Point) (s : State) (pc : s.pc = wordPC i) (fixed : Fixed q r s)
    (a : Point) (ax : s.getReg .x15 = w a.x) (ay : s.getReg .x16 = w a.y) :
    ∃ m, Runs image s m 4 16 ∧ m.pc = wordPC (i+4) ∧ Fixed q r m ∧
      (∀ reg, reg ≠ .x30 → reg ≠ .x31 → reg ≠ .x18 → reg ≠ .x24 → m.getReg reg = s.getReg reg) ∧
      m.getReg .x30 = w a.x*w a.x ∧ m.getReg .x31 = w a.y*w a.y ∧
      m.getReg .x18 = rv64_mulh (w a.x) (w a.x) ∧ m.getReg .x24 = rv64_mulh (w a.y) (w a.y) := by
  let u1 := execInstrBr s (.MUL .x30 .x15 .x15)
  have p1 : u1.pc = wordPC (i+1) := by change s.pc + 4 = _; rw [pc, pcAdd]
  have c0 : Runs image s u1 1 4 := Runs.ordinary
    (fetch_of_code image s (i+0) (.base (.MUL .x30 .x15 .x15)) (by rcases whereAt with rfl; decide) pc
      (by rcases whereAt with rfl; rfl)) rfl
  let u2 := execInstrBr u1 (.MUL .x31 .x16 .x16)
  have p2 : u2.pc = wordPC (i+2) := by change u1.pc + 4 = _; rw [p1, pcAdd]
  have c1 : Runs image u1 u2 1 4 := Runs.ordinary
    (fetch_of_code image u1 (i+1) (.base (.MUL .x31 .x16 .x16)) (by rcases whereAt with rfl; decide) p1
      (by rcases whereAt with rfl; rfl)) rfl
  let u3 := execInstrBr u2 (.MULH .x18 .x15 .x15)
  have p3 : u3.pc = wordPC (i+3) := by change u2.pc + 4 = _; rw [p2, pcAdd]
  have c2 : Runs image u2 u3 1 4 := Runs.ordinary
    (fetch_of_code image u2 (i+2) (.base (.MULH .x18 .x15 .x15)) (by rcases whereAt with rfl; decide) p2
      (by rcases whereAt with rfl; rfl)) rfl
  let u4 := execInstrBr u3 (.MULH .x24 .x16 .x16)
  have p4 : u4.pc = wordPC (i+4) := by change u3.pc + 4 = _; rw [p3, pcAdd]
  have c3 : Runs image u3 u4 1 4 := Runs.ordinary
    (fetch_of_code image u3 (i+3) (.base (.MULH .x24 .x16 .x16)) (by rcases whereAt with rfl; decide) p3
      (by rcases whereAt with rfl; rfl)) rfl
  refine ⟨u4, c0.thenDo c1 |>.thenDo c2 |>.thenDo c3, p4,
    ⟨fixed.dst, fixed.qx, fixed.qy, fixed.rx, fixed.ry⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro reg h1 h2 h3 h4
    cases reg <;> first | rfl | contradiction
  · change s.getReg .x15 * s.getReg .x15 = _; rw [ax]
  · change s.getReg .x16 * s.getReg .x16 = _; rw [ay]
  · change rv64_mulh (s.getReg .x15) (s.getReg .x15) = _; rw [ax]
  · change rv64_mulh (s.getReg .x16) (s.getReg .x16) = _; rw [ay]

private theorem initialSum {i : Nat} (whereAt : i = 57) (q r : Point) (s : State)
    (pc : s.pc = wordPC i) (fixed : Fixed q r s) (a : Point)
    (px : s.getReg .x30 = w a.x * w a.x) (py : s.getReg .x31 = w a.y * w a.y)
    (hx : s.getReg .x18 = rv64_mulh (w a.x) (w a.x)) (hy : s.getReg .x24 = rv64_mulh (w a.y) (w a.y)) :
    ∃ m, Runs image s m 4 4 ∧ m.pc = wordPC (i+4) ∧ Fixed q r m ∧
      (∀ reg, reg ≠ .x17 → reg ≠ .x23 → reg ≠ .x18 → m.getReg reg = s.getReg reg) ∧
      m.getReg .x17 = scoreLo a ∧ m.getReg .x18 = scoreHi a := by
  let u1 := execInstrBr s (.ADD .x17 .x30 .x31)
  have p1 : u1.pc = wordPC (i+1) := by change s.pc + 4 = _; rw [pc, pcAdd]
  have c0 : Runs image s u1 1 1 := Runs.ordinary
    (fetch_of_code image s (i+0) (.base (.ADD .x17 .x30 .x31)) (by rcases whereAt with rfl; decide) pc
      (by rcases whereAt with rfl; rfl)) rfl
  let u2 := execInstrBr u1 (.SLTU .x23 .x17 .x30)
  have p2 : u2.pc = wordPC (i+2) := by change u1.pc + 4 = _; rw [p1, pcAdd]
  have c1 : Runs image u1 u2 1 1 := Runs.ordinary
    (fetch_of_code image u1 (i+1) (.base (.SLTU .x23 .x17 .x30)) (by rcases whereAt with rfl; decide) p1
      (by rcases whereAt with rfl; rfl)) rfl
  let u3 := execInstrBr u2 (.ADD .x18 .x18 .x24)
  have p3 : u3.pc = wordPC (i+3) := by change u2.pc + 4 = _; rw [p2, pcAdd]
  have c2 : Runs image u2 u3 1 1 := Runs.ordinary
    (fetch_of_code image u2 (i+2) (.base (.ADD .x18 .x18 .x24)) (by rcases whereAt with rfl; decide) p2
      (by rcases whereAt with rfl; rfl)) rfl
  let u4 := execInstrBr u3 (.ADD .x18 .x18 .x23)
  have p4 : u4.pc = wordPC (i+4) := by change u3.pc + 4 = _; rw [p3, pcAdd]
  have c3 : Runs image u3 u4 1 1 := Runs.ordinary
    (fetch_of_code image u3 (i+3) (.base (.ADD .x18 .x18 .x23)) (by rcases whereAt with rfl; decide) p3
      (by rcases whereAt with rfl; rfl)) rfl
  refine ⟨u4, c0.thenDo c1 |>.thenDo c2 |>.thenDo c3, p4,
    ⟨fixed.dst, fixed.qx, fixed.qy, fixed.rx, fixed.ry⟩, ?_, ?_, ?_⟩
  · intro reg h1 h2 h3; cases reg <;> first | rfl | contradiction
  · change s.getReg .x30 + s.getReg .x31 = _; rw [px, py]; rfl
  · change s.getReg .x18 + s.getReg .x24 + (if (s.getReg .x30 + s.getReg .x31).ult (s.getReg .x30) then 1 else 0) = _
    rw [px, py, hx, hy]; rfl

private theorem candidateProducts {i : Nat} (whereAt : i = 63 ∨ i = 80 ∨ i = 97) (q r : Point) (s : State) (pc : s.pc = wordPC i) (fixed : Fixed q r s)
    (a : Point) (ax : s.getReg .x28 = w a.x) (ay : s.getReg .x29 = w a.y) :
    ∃ m, Runs image s m 4 16 ∧ m.pc = wordPC (i+4) ∧ Fixed q r m ∧
      (∀ reg, reg ≠ .x30 → reg ≠ .x31 → reg ≠ .x6 → reg ≠ .x24 → m.getReg reg = s.getReg reg) ∧
      m.getReg .x30 = w a.x*w a.x ∧ m.getReg .x31 = w a.y*w a.y ∧
      m.getReg .x6 = rv64_mulh (w a.x) (w a.x) ∧ m.getReg .x24 = rv64_mulh (w a.y) (w a.y) := by
  let u1 := execInstrBr s (.MUL .x30 .x28 .x28)
  have p1 : u1.pc = wordPC (i+1) := by change s.pc + 4 = _; rw [pc, pcAdd]
  have c0 : Runs image s u1 1 4 := Runs.ordinary
    (fetch_of_code image s (i+0) (.base (.MUL .x30 .x28 .x28)) (by rcases whereAt with rfl | rfl | rfl <;> decide) pc
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u2 := execInstrBr u1 (.MUL .x31 .x29 .x29)
  have p2 : u2.pc = wordPC (i+2) := by change u1.pc + 4 = _; rw [p1, pcAdd]
  have c1 : Runs image u1 u2 1 4 := Runs.ordinary
    (fetch_of_code image u1 (i+1) (.base (.MUL .x31 .x29 .x29)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p1
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u3 := execInstrBr u2 (.MULH .x6 .x28 .x28)
  have p3 : u3.pc = wordPC (i+3) := by change u2.pc + 4 = _; rw [p2, pcAdd]
  have c2 : Runs image u2 u3 1 4 := Runs.ordinary
    (fetch_of_code image u2 (i+2) (.base (.MULH .x6 .x28 .x28)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p2
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u4 := execInstrBr u3 (.MULH .x24 .x29 .x29)
  have p4 : u4.pc = wordPC (i+4) := by change u3.pc + 4 = _; rw [p3, pcAdd]
  have c3 : Runs image u3 u4 1 4 := Runs.ordinary
    (fetch_of_code image u3 (i+3) (.base (.MULH .x24 .x29 .x29)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p3
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  refine ⟨u4, c0.thenDo c1 |>.thenDo c2 |>.thenDo c3, p4,
    ⟨fixed.dst, fixed.qx, fixed.qy, fixed.rx, fixed.ry⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro reg h1 h2 h3 h4
    cases reg <;> first | rfl | contradiction
  · change s.getReg .x28 * s.getReg .x28 = _; rw [ax]
  · change s.getReg .x29 * s.getReg .x29 = _; rw [ay]
  · change rv64_mulh (s.getReg .x28) (s.getReg .x28) = _; rw [ax]
  · change rv64_mulh (s.getReg .x29) (s.getReg .x29) = _; rw [ay]

private theorem candidateSum {i : Nat} (whereAt : i = 67 ∨ i = 84 ∨ i = 101) (q r : Point) (s : State)
    (pc : s.pc = wordPC i) (fixed : Fixed q r s) (a : Point)
    (px : s.getReg .x30 = w a.x * w a.x) (py : s.getReg .x31 = w a.y * w a.y)
    (hx : s.getReg .x6 = rv64_mulh (w a.x) (w a.x)) (hy : s.getReg .x24 = rv64_mulh (w a.y) (w a.y)) :
    ∃ m, Runs image s m 4 4 ∧ m.pc = wordPC (i+4) ∧ Fixed q r m ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x23 → reg ≠ .x6 → m.getReg reg = s.getReg reg) ∧
      m.getReg .x5 = scoreLo a ∧ m.getReg .x6 = scoreHi a := by
  let u1 := execInstrBr s (.ADD .x5 .x30 .x31)
  have p1 : u1.pc = wordPC (i+1) := by change s.pc + 4 = _; rw [pc, pcAdd]
  have c0 : Runs image s u1 1 1 := Runs.ordinary
    (fetch_of_code image s (i+0) (.base (.ADD .x5 .x30 .x31)) (by rcases whereAt with rfl | rfl | rfl <;> decide) pc
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u2 := execInstrBr u1 (.SLTU .x23 .x5 .x30)
  have p2 : u2.pc = wordPC (i+2) := by change u1.pc + 4 = _; rw [p1, pcAdd]
  have c1 : Runs image u1 u2 1 1 := Runs.ordinary
    (fetch_of_code image u1 (i+1) (.base (.SLTU .x23 .x5 .x30)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p1
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u3 := execInstrBr u2 (.ADD .x6 .x6 .x24)
  have p3 : u3.pc = wordPC (i+3) := by change u2.pc + 4 = _; rw [p2, pcAdd]
  have c2 : Runs image u2 u3 1 1 := Runs.ordinary
    (fetch_of_code image u2 (i+2) (.base (.ADD .x6 .x6 .x24)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p2
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u4 := execInstrBr u3 (.ADD .x6 .x6 .x23)
  have p4 : u4.pc = wordPC (i+4) := by change u3.pc + 4 = _; rw [p3, pcAdd]
  have c3 : Runs image u3 u4 1 1 := Runs.ordinary
    (fetch_of_code image u3 (i+3) (.base (.ADD .x6 .x6 .x23)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p3
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  refine ⟨u4, c0.thenDo c1 |>.thenDo c2 |>.thenDo c3, p4,
    ⟨fixed.dst, fixed.qx, fixed.qy, fixed.rx, fixed.ry⟩, ?_, ?_, ?_⟩
  · intro reg h1 h2 h3; cases reg <;> first | rfl | contradiction
  · change s.getReg .x30 + s.getReg .x31 = _; rw [px, py]; rfl
  · change s.getReg .x6 + s.getReg .x24 + (if (s.getReg .x30 + s.getReg .x31).ult (s.getReg .x30) then 1 else 0) = _
    rw [px, py, hx, hy]; rfl

private theorem initialBest (q r : Point) (s51 : State) (pc51 : s51.pc = 0x10cc) (h : Fixed q r s51) :
    ∃ next, Runs image s51 next 10 22 ∧ next.pc = wordPC 61 ∧ Fixed q r next ∧ Best q next := by
  let s52 := execInstrBr s51 (.ADDI .x13 .x15 0)
  have pc52 : s52.pc = 0x10d0 := by change s51.pc + 4 = _; rw [pc51]; rfl
  have i51 : Runs image s51 s52 1 1 := Runs.ordinary
    (fetch_of_code image s51 51 (.base (.ADDI .x13 .x15 0)) (by decide) pc51 rfl) rfl
  let s53 := execInstrBr s52 (.ADDI .x14 .x16 0)
  have pc53 : s53.pc = 0x10d4 := by change s52.pc + 4 = _; rw [pc52]; rfl
  have i52 : Runs image s52 s53 1 1 := Runs.ordinary
    (fetch_of_code image s52 52 (.base (.ADDI .x14 .x16 0)) (by decide) pc52 rfl) rfl
  have fix53 : Fixed q r s53 := ⟨h.dst, h.qx, h.qy, h.rx, h.ry⟩
  obtain ⟨mid, prods, pm, fixMid, regs, x,y,hx,hy⟩ := initialProducts (i:=53) rfl q r s53 pc53 fix53 q fix53.qx fix53.qy
  obtain ⟨endState, sums, pe, fe, regs', low,high⟩ := initialSum (i:=57) rfl q r mid pm fixMid q x y hx hy
  have coordX : s53.getReg .x13 = w q.x := by change s51.getReg .x15 + 0#64 = _; rw [BitVec.add_zero,h.qx]
  have coordY : s53.getReg .x14 = w q.y := by change s51.getReg .x16 + 0#64 = _; rw [BitVec.add_zero,h.qy]
  refine ⟨endState, i51.thenDo i52 |>.thenDo prods |>.thenDo sums, pe, fe, ⟨?_, ?_, low, high⟩⟩
  · rw [regs' _ (by decide) (by decide) (by decide), regs _ (by decide) (by decide) (by decide) (by decide), coordX]
  · rw [regs' _ (by decide) (by decide) (by decide), regs _ (by decide) (by decide) (by decide) (by decide), coordY]

private theorem normCandidate {i : Nat} (whereAt : i = 63 ∨ i = 80 ∨ i = 97) (q r best cand : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (h : Best best s)
    (cx : s.getReg .x28 = w cand.x) (cy : s.getReg .x29 = w cand.y) :
    ∃ next, Runs image s next 8 20 ∧ next.pc = wordPC (i+8) ∧ Fixed q r next ∧ Best best next ∧ Candidate cand next := by
  obtain ⟨mid, muls, pm, fm, preserved, x,y,hx,hy⟩ := candidateProducts whereAt q r s pc f cand cx cy
  have atSum : i+4 = 67 ∨ i+4 = 84 ∨ i+4 = 101 := by omega
  obtain ⟨endState, sums, pe, fe, preserved', low, high⟩ := candidateSum atSum q r mid pm fm cand x y hx hy
  have same (reg : Reg) (a : reg ≠ .x6) (b : reg ≠ .x30) (c : reg ≠ .x31)
      (d : reg ≠ .x24) (e : reg ≠ .x5) (g : reg ≠ .x23) : endState.getReg reg = s.getReg reg :=
    (preserved' _ e g a).trans (preserved _ b c a d)
  refine ⟨endState, muls.thenDo sums, pe, fe, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, low, high⟩⟩
  all_goals rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exacts [h.x,h.y,h.lo,h.hi,cx,cy]

private theorem branchKeep {q r a b : Point} {s : State} (fixed : Fixed q r s) (h : Best a s)
    (cand : Candidate b s) (pc : Word) : Fixed q r (s.setPC pc) ∧ Best a (s.setPC pc) ∧ Candidate b (s.setPC pc) :=
  ⟨⟨fixed.dst,fixed.qx,fixed.qy,fixed.rx,fixed.ry⟩, ⟨h.x,h.y,h.lo,h.hi⟩, ⟨cand.x,cand.y,cand.lo,cand.hi⟩⟩

private theorem replace {i : Nat} (whereAt : i = 74 ∨ i = 91 ∨ i = 108) (q r a b : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (_h : Best a s) (cand : Candidate b s) :
    ∃ next, Runs image s next 4 4 ∧ next.pc = wordPC (i+4) ∧ Fixed q r next ∧ Best b next := by
  let u1 := execInstrBr s (.ADDI .x13 .x28 0)
  have p1 : u1.pc = wordPC (i+1) := by change s.pc + 4 = _; rw [pc, pcAdd]
  have c0 : Runs image s u1 1 1 := Runs.ordinary
    (fetch_of_code image s (i+0) (.base (.ADDI .x13 .x28 0)) (by rcases whereAt with rfl | rfl | rfl <;> decide) pc
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u2 := execInstrBr u1 (.ADDI .x14 .x29 0)
  have p2 : u2.pc = wordPC (i+2) := by change u1.pc + 4 = _; rw [p1, pcAdd]
  have c1 : Runs image u1 u2 1 1 := Runs.ordinary
    (fetch_of_code image u1 (i+1) (.base (.ADDI .x14 .x29 0)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p1
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u3 := execInstrBr u2 (.ADDI .x17 .x5 0)
  have p3 : u3.pc = wordPC (i+3) := by change u2.pc + 4 = _; rw [p2, pcAdd]
  have c2 : Runs image u2 u3 1 1 := Runs.ordinary
    (fetch_of_code image u2 (i+2) (.base (.ADDI .x17 .x5 0)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p2
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  let u4 := execInstrBr u3 (.ADDI .x18 .x6 0)
  have p4 : u4.pc = wordPC (i+4) := by change u3.pc + 4 = _; rw [p3, pcAdd]
  have c3 : Runs image u3 u4 1 1 := Runs.ordinary
    (fetch_of_code image u3 (i+3) (.base (.ADDI .x18 .x6 0)) (by rcases whereAt with rfl | rfl | rfl <;> decide) p3
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  refine ⟨u4, c0.thenDo c1 |>.thenDo c2 |>.thenDo c3, p4, ⟨f.dst,f.qx,f.qy,f.rx,f.ry⟩, ⟨?_,?_,?_,?_⟩⟩
  · change s.getReg .x28 + 0#64 = _; rw [BitVec.add_zero,cand.x]
  · change s.getReg .x29 + 0#64 = _; rw [BitVec.add_zero,cand.y]
  · change s.getReg .x5 + 0#64 = _; rw [BitVec.add_zero,cand.lo]
  · change s.getReg .x6 + 0#64 = _; rw [BitVec.add_zero,cand.hi]

private theorem branch0 {i : Nat} (whereAt : i = 71 ∨ i = 88 ∨ i = 105) (q r a b : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (h : Best a s) (cand : Candidate b s) :
    ∃ next, Runs image s next 1 1 ∧ Fixed q r next ∧ Best a next ∧ Candidate b next ∧
      next.pc = if (s.getReg .x6).ult (s.getReg .x18) = true then wordPC (i+3) else wordPC (i+1) := by
  let next := execInstrBr s (.BLTU .x6 .x18 12)
  have run : Runs image s next 1 1 := Runs.ordinary
    (fetch_of_code image s i (.base (.BLTU .x6 .x18 12)) (by rcases whereAt with rfl | rfl | rfl <;> decide) pc
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  have more := branchKeep f h cand
  have keep : Fixed q r next ∧ Best a next ∧ Candidate b next := by dsimp only [next, execInstrBr]; split <;> apply more
  refine ⟨next,run,keep.1,keep.2.1,keep.2.2,?_⟩
  rcases whereAt with rfl | rfl | rfl <;> by_cases c : (s.getReg .x6).ult (s.getReg .x18) = true <;>
    simp [next, execInstrBr, c, pc, wordPC, MachineState.setPC, signExtend13]

private theorem branch1 {i : Nat} (whereAt : i = 72 ∨ i = 89 ∨ i = 106) (q r a b : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (h : Best a s) (cand : Candidate b s) :
    ∃ next, Runs image s next 1 1 ∧ Fixed q r next ∧ Best a next ∧ Candidate b next ∧
      next.pc = if (s.getReg .x18).ult (s.getReg .x6) = true then wordPC (i+6) else wordPC (i+1) := by
  let next := execInstrBr s (.BLTU .x18 .x6 24)
  have run : Runs image s next 1 1 := Runs.ordinary
    (fetch_of_code image s i (.base (.BLTU .x18 .x6 24)) (by rcases whereAt with rfl | rfl | rfl <;> decide) pc
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  have more := branchKeep f h cand
  have keep : Fixed q r next ∧ Best a next ∧ Candidate b next := by dsimp only [next, execInstrBr]; split <;> apply more
  refine ⟨next,run,keep.1,keep.2.1,keep.2.2,?_⟩
  rcases whereAt with rfl | rfl | rfl <;> by_cases c : (s.getReg .x18).ult (s.getReg .x6) = true <;>
    simp [next, execInstrBr, c, pc, wordPC, MachineState.setPC, signExtend13]

private theorem branch2 {i : Nat} (whereAt : i = 73 ∨ i = 90 ∨ i = 107) (q r a b : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (h : Best a s) (cand : Candidate b s) :
    ∃ next, Runs image s next 1 1 ∧ Fixed q r next ∧ Best a next ∧ Candidate b next ∧
      next.pc = if ¬ (s.getReg .x5).ult (s.getReg .x17) = true then wordPC (i+5) else wordPC (i+1) := by
  let next := execInstrBr s (.BGEU .x5 .x17 20)
  have run : Runs image s next 1 1 := Runs.ordinary
    (fetch_of_code image s i (.base (.BGEU .x5 .x17 20)) (by rcases whereAt with rfl | rfl | rfl <;> decide) pc
      (by rcases whereAt with rfl | rfl | rfl <;> rfl)) rfl
  have more := branchKeep f h cand
  have keep : Fixed q r next ∧ Best a next ∧ Candidate b next := by dsimp only [next, execInstrBr]; split <;> apply more
  refine ⟨next,run,keep.1,keep.2.1,keep.2.2,?_⟩
  rcases whereAt with rfl | rfl | rfl <;> by_cases c : (s.getReg .x5).ult (s.getReg .x17) = true <;>
    simp [next, execInstrBr, c, pc, wordPC, MachineState.setPC, signExtend13]

private theorem select {i : Nat} (whereAt : i=71 ∨ i=88 ∨ i=105) (q r a b : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (h : Best a s) (c : Candidate b s)
    (ha : magnitude a < 2^35) (hb : magnitude b < 2^35) :
    ∃ next count, Runs image s next count count ∧ count ≤ 7 ∧ next.pc = wordPC (i+7) ∧
      Fixed q r next ∧ Best (shorter a b) next := by
  have finalPos : i+3=74 ∨ i+3=91 ∨ i+3=108 := by omega
  obtain ⟨b1, r1,f1,h1,c1,p1⟩ := branch0 whereAt q r a b s pc f h c
  rw [c.hi,h.hi] at p1
  have cmp := scoreLess_iff (a:=b) (b:=a) hb ha
  by_cases smallerHi : (scoreHi b).ult (scoreHi a) = true
  · rw [if_pos smallerHi] at p1
    obtain ⟨next,copy,pend,ff,bb⟩ := replace finalPos q r a b b1 p1 f1 h1 c1
    refine ⟨next,5,r1.thenDo copy,by decide,pend,ff,?_⟩
    rw [shorter,if_pos (cmp.mp (Or.inl smallerHi))]; exact bb
  · rw [if_neg smallerHi] at p1
    obtain ⟨b2, r2, f2,h2,c2,p2⟩ := branch1 (i:=i+1) (by omega) q r a b b1 p1 f1 h1 c1
    rw [h1.hi,c1.hi] at p2
    by_cases greaterHi : (scoreHi a).ult (scoreHi b) = true
    · rw [if_pos greaterHi] at p2
      have no : ¬ scoreLess b a := by
        intro choice; rcases choice with smaller | ⟨equal,_⟩
        · exact smallerHi smaller
        · rw [equal] at greaterHi; simp [BitVec.ult] at greaterHi
      refine ⟨b2,2,r1.thenDo r2,by decide,p2,f2,?_⟩
      rw [shorter,if_neg (fun h => no (cmp.mpr h))]; exact h2
    · rw [if_neg greaterHi] at p2
      have eqHi : scoreHi b = scoreHi a := by
        rcases ltPart (scoreHi b) (scoreHi a) with ab | ba | eq
        · exact False.elim (smallerHi ab)
        · exact False.elim (greaterHi ba)
        · exact eq
      obtain ⟨b3,r3,f3,h3,c3,p3⟩ := branch2 (i:=i+2) (by omega) q r a b b2 p2 f2 h2 c2
      rw [c2.lo,h2.lo] at p3
      by_cases lowLT : (scoreLo b).ult (scoreLo a) = true
      · rw [if_neg (not_not_intro lowLT)] at p3
        obtain ⟨next,copy,pend,ff,bb⟩ := replace finalPos q r a b b3 p3 f3 h3 c3
        refine ⟨next,7,(r1.thenDo r2 |>.thenDo r3).thenDo copy,by decide,pend,ff,?_⟩
        rw [shorter,if_pos (cmp.mp (Or.inr ⟨eqHi,lowLT⟩))]; exact bb
      · rw [if_pos lowLT] at p3
        have no : ¬ scoreLess b a := by
          intro choice; rcases choice with smaller | ⟨_,lo⟩
          · exact smallerHi smaller
          · exact lowLT lo
        refine ⟨b3,3,r1.thenDo r2 |>.thenDo r3,by decide,p3,f3,?_⟩
        rw [shorter,if_neg (fun h => no (cmp.mpr h))]; exact h3

private theorem prepare_current (q r a : Point) (s61 : State) (pc61 : s61.pc = wordPC 61)
    (f : Fixed q r s61) (h : Best a s61) :
    ∃ next, Runs image s61 next 2 2 ∧ next.pc = wordPC 63 ∧ Fixed q r next ∧ Best a next ∧
      next.getReg .x28 = w (r).x ∧ next.getReg .x29 = w (r).y := by
  let s62 := execInstrBr s61 (.ADDI .x28 .x25 0)
  have pc62 : s62.pc = 0x10f8 := by change s61.pc + 4 = _; rw [pc61]; rfl
  have i61 : Runs image s61 s62 1 1 := Runs.ordinary
    (fetch_of_code image s61 61 (.base (.ADDI .x28 .x25 0)) (by decide) pc61 rfl) rfl
  let s63 := execInstrBr s62 (.ADDI .x29 .x26 0)
  have pc63 : s63.pc = 0x10fc := by change s62.pc + 4 = _; rw [pc62]; rfl
  have i62 : Runs image s62 s63 1 1 := Runs.ordinary
    (fetch_of_code image s62 62 (.base (.ADDI .x29 .x26 0)) (by decide) pc62 rfl) rfl
  refine ⟨s63, i61.thenDo i62, pc63, ⟨f.dst,f.qx,f.qy,f.rx,f.ry⟩, ⟨h.x,h.y,h.lo,h.hi⟩, ?_, ?_⟩
  · change s61.getReg .x25 + 0#64 = _; rw [BitVec.add_zero,f.rx]
  · change s61.getReg .x26 + 0#64 = _; rw [BitVec.add_zero,f.ry]

private theorem prepare_added (q r a : Point) (s78 : State) (pc78 : s78.pc = wordPC 78)
    (f : Fixed q r s78) (h : Best a s78) :
    ∃ next, Runs image s78 next 2 2 ∧ next.pc = wordPC 80 ∧ Fixed q r next ∧ Best a next ∧
      next.getReg .x28 = w (plus r q).x ∧ next.getReg .x29 = w (plus r q).y := by
  let s79 := execInstrBr s78 (.ADD .x28 .x25 .x15)
  have pc79 : s79.pc = 0x113c := by change s78.pc + 4 = _; rw [pc78]; rfl
  have i78 : Runs image s78 s79 1 1 := Runs.ordinary
    (fetch_of_code image s78 78 (.base (.ADD .x28 .x25 .x15)) (by decide) pc78 rfl) rfl
  let s80 := execInstrBr s79 (.ADD .x29 .x26 .x16)
  have pc80 : s80.pc = 0x1140 := by change s79.pc + 4 = _; rw [pc79]; rfl
  have i79 : Runs image s79 s80 1 1 := Runs.ordinary
    (fetch_of_code image s79 79 (.base (.ADD .x29 .x26 .x16)) (by decide) pc79 rfl) rfl
  refine ⟨s80, i78.thenDo i79, pc80, ⟨f.dst,f.qx,f.qy,f.rx,f.ry⟩, ⟨h.x,h.y,h.lo,h.hi⟩, ?_, ?_⟩
  · change s78.getReg .x25 + s78.getReg .x15 = _; rw [f.rx,f.qx,← BitVec.ofInt_add]; rfl
  · change s78.getReg .x26 + s78.getReg .x16 = _; rw [f.ry,f.qy,← BitVec.ofInt_add]; rfl

private theorem prepare_subtracted (q r a : Point) (s95 : State) (pc95 : s95.pc = wordPC 95)
    (f : Fixed q r s95) (h : Best a s95) :
    ∃ next, Runs image s95 next 2 2 ∧ next.pc = wordPC 97 ∧ Fixed q r next ∧ Best a next ∧
      next.getReg .x28 = w (minus r q).x ∧ next.getReg .x29 = w (minus r q).y := by
  let s96 := execInstrBr s95 (.SUB .x28 .x25 .x15)
  have pc96 : s96.pc = 0x1180 := by change s95.pc + 4 = _; rw [pc95]; rfl
  have i95 : Runs image s95 s96 1 1 := Runs.ordinary
    (fetch_of_code image s95 95 (.base (.SUB .x28 .x25 .x15)) (by decide) pc95 rfl) rfl
  let s97 := execInstrBr s96 (.SUB .x29 .x26 .x16)
  have pc97 : s97.pc = 0x1184 := by change s96.pc + 4 = _; rw [pc96]; rfl
  have i96 : Runs image s96 s97 1 1 := Runs.ordinary
    (fetch_of_code image s96 96 (.base (.SUB .x29 .x26 .x16)) (by decide) pc96 rfl) rfl
  refine ⟨s97, i95.thenDo i96, pc97, ⟨f.dst,f.qx,f.qy,f.rx,f.ry⟩, ⟨h.x,h.y,h.lo,h.hi⟩, ?_, ?_⟩
  · change s95.getReg .x25 - s95.getReg .x15 = _; rw [f.rx,f.qx,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,← BitVec.ofInt_add]; simp [minus,sub_eq_add_neg,w]
  · change s95.getReg .x26 - s95.getReg .x16 = _; rw [f.ry,f.qy,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,← BitVec.ofInt_add]; simp [minus,sub_eq_add_neg,w]

private theorem shortBound {a b : Point} (ha : magnitude a < 2^35) (hb : magnitude b < 2^35) :
    magnitude (shorter a b) < 2^35 := by unfold shorter; split <;> assumption

private theorem stepChoice {i : Nat} (whereAt : i=63 ∨ i=80 ∨ i=97) (q r a b : Point) (s : State)
    (pc : s.pc = wordPC i) (f : Fixed q r s) (h : Best a s) (x : s.getReg .x28 = w b.x) (y : s.getReg .x29 = w b.y)
    (ha : magnitude a < 2^35) (hb : magnitude b < 2^35) :
    ∃ next count, Runs image s next (8+count) (20+count) ∧ count ≤ 7 ∧ next.pc = wordPC (i+15) ∧
      Fixed q r next ∧ Best (shorter a b) next := by
  obtain ⟨mid, prods,pm,fm,hm,cm⟩ := normCandidate whereAt q r a b s pc f h x y
  obtain ⟨next,k,comp,hk,pn,fn,hn⟩ := select (i:=i+8) (by omega) q r a b mid pm fm hm cm ha hb
  exact ⟨next,k,prods.thenDo comp,hk,pn,fn,hn⟩

/-- Score four lattice vectors with exact two-word arithmetic, retaining the
current best on ties. The final comparison hands the winner to the store sequence. -/
theorem evaluate_choices {B:Basis 2} {p q:Point} (v : Valid B p q) (s : State) (pc : s.pc=0x10cc)
    (dst : s.getReg .x11=131072#64) (qx : s.getReg .x15=w q.x) (qy : s.getReg .x16=w q.y)
    (rx : s.getReg .x25=w (remainder p q).x) (ry : s.getReg .x26=w (remainder p q).y) :
    ∃ next steps cycles, Runs image s next steps cycles ∧ steps ≤ cycles ∧ cycles ≤ 109 ∧
      next.pc = wordPC 112 ∧ next.getReg .x11=131072#64 ∧
      next.getReg .x13=w (chosen q (remainder p q)).x ∧ next.getReg .x14=w (chosen q (remainder p q)).y ∧
      magnitude (chosen q (remainder p q)) < 2^35 := by
  let r := remainder p q
  have f : Fixed q r s := ⟨dst,qx,qy,rx,ry⟩
  have qBound : magnitude q < 2^35 := by have := v.q_bound; omega
  have rBound : magnitude r < 2^35 := by have b := remainder_bound v; change magnitude r < _ at b; omega
  have both (op : Point → Point → Point) (hx : |(op r q).x| ≤ |r.x| + |q.x|)
      (hy : |(op r q).y| ≤ |r.y| + |q.y|) : magnitude (op r q) < 2^35 := by
    have a := v.q_bound; have b := remainder_bound v; change magnitude r < _ at b
    unfold magnitude at a b ⊢; apply max_lt <;> omega
  have plusB : magnitude (plus r q) < 2^35 := both plus (abs_add_le _ _) (abs_add_le _ _)
  have minusB : magnitude (minus r q) < 2^35 := both minus (abs_sub _ _) (abs_sub _ _)
  obtain ⟨s61,init,pc61,f61,b61⟩ := initialBest q r s pc f
  obtain ⟨s63,p1,pc63,f63,b63,x1,y1⟩ := prepare_current q r q s61 pc61 f61 b61
  obtain ⟨s78,k1,t1,h1,pc78,f78,b78⟩ := stepChoice (i:=63) (by decide) q r q r s63 pc63 f63 b63 x1 y1 qBound rBound
  obtain ⟨s80,p2,pc80,f80,b80,x2,y2⟩ := prepare_added q r _ s78 pc78 f78 b78
  have short1 := shortBound qBound rBound
  obtain ⟨s95,k2,t2,h2,pc95,f95,b95⟩ := stepChoice (i:=80) (by decide) q r _ (plus r q) s80 pc80 f80 b80 x2 y2 short1 plusB
  obtain ⟨s97,p3,pc97,f97,b97,x3,y3⟩ := prepare_subtracted q r _ s95 pc95 f95 b95
  have short2 := shortBound short1 plusB
  obtain ⟨next,k3,t3,h3,pe,fe,be⟩ := stepChoice (i:=97) (by decide) q r _ (minus r q) s97 pc97 f97 b97 x3 y3 short2 minusB
  have allSteps := init.thenDo p1 |>.thenDo t1 |>.thenDo p2 |>.thenDo t2 |>.thenDo p3 |>.thenDo t3
  exact ⟨next, _, _, allSteps, by omega, by omega, pe, fe.dst, be.x, be.y, shortBound short2 minusB⟩

end HermiteSVP.PlanarReduction
