import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn
import Submission.Bind
import Submission.Select
import Submission.LargeStart
import Submission.PairRun

set_option maxRecDepth 12000

namespace HermiteSVP.RiscvChallenge
open Riscv RiscvCandidate

def image : Riscv.Image := RiscvArtifact.image
def maxDimension : Nat := 511
def cycleBound : Nat := 1291
def deltaNumerator : Nat := 1125899906579967
def deltaDenominator : Nat := 262144

private theorem size : FirstColumnCopy.image.byteSize < Riscv.MAX_PROGRAM_BYTES := by
  have final := PairLayout.prefix_len (k:=512) (by decide)
  rw [List.take_of_length_le (by rw [PairLayout.blocks,List.length_ofFn])] at final
  have endPC : PairLayout.body 512=104482 := by decide
  have remaining : PairLayout.blocks.flatten.length=101394 := by omega
  have hh : FirstColumnCopy.header.length=10 := rfl
  have ht : FirstColumnCopy.table.length=3072 := List.length_ofFn
  have hd : RiscvArtifact.image.data.length=4096 := by rfl
  unfold Riscv.Image.byteSize FirstColumnCopy.image
  simp only [List.length_append,hh,ht,remaining,hd]
  decide

private theorem output_agrees {n : Nat} (base : Nat) {s t : State} (h : s.mem=t.mem) :
    riscvOutputAt (n:=n) base s = riscvOutputAt base t := by
  funext i
  simp only [riscvOutputAt,readBuffer,RiscvZkvm.Rv64.MachineState.getByte,RiscvZkvm.Rv64.MachineState.getMem,h]

private theorem copyPrefix (dispatch : ∀ {n : Nat} (b : Basis n), n ≤ 511 →
    let s := riscvDimensionInitial FirstColumnCopy.image b
    ∃ t, Runs FirstColumnCopy.image s t 5 5 ∧ t.pc=PairLayout.pcAt (PairLayout.entry n) ∧
      t.getReg .x10=s.getReg .x10 ∧ t.getReg .x11=s.getReg .x11 ∧ t.getReg .x12=s.getReg .x12 ∧ t.getReg .x6=PairLayout.N (8*n) ∧ t.mem=s.mem) :
    RiscvPrefixCertificate maxDimension FirstColumnCopy.image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have nmax : n≤511 := hmax
  have supported : SupportedDimension n := ⟨hn,by omega⟩
  have nonempty : 0 < FirstColumnCopy.image.code.length := by
    change 0 < (FirstColumnCopy.header ++ _).length
    rw [List.length_append,show FirstColumnCopy.header.length=10 by rfl];omega
  refine ⟨supported, nonempty, riscvDimensionBuffers_valid supported.2 size,
    by decide,by decide,by decide,by decide,?_⟩
  intro b input
  let s0 := riscvDimensionInitial FirstColumnCopy.image b
  obtain ⟨pc0,src0,dst0,dim0⟩ := Starter.initial_registers FirstColumnCopy.image b
  obtain ⟨s,chosen,pc,src,dst,dim,stride,mem⟩ := dispatch b nmax
  have lengthProof := firstColumn_short (n:=n) (by omega) (by omega) b input
  by_cases small : n<426
  · rw [PairLayout.entry,if_pos small] at pc
    have enough : 3*n+11 ≤ 1286 := by omega
    obtain ⟨halted,output,cycles⟩ := FirstColumnCopy.runSmall b s supported pc
      (src.trans src0) (dst.trans dst0) (dim.trans dim0) stride mem input enough
    have trace := chosen 1286
    change execute FirstColumnCopy.image cycleBound s0 = _ at trace
    rw [trace]
    refine ⟨halted, ?_, ?_⟩
    · change ScaledShortVector _ _ b (riscvOutputAt _ (execute _ 1286 s).state)
      rw [output];exact lengthProof
    · change 5+(execute _ 1286 s).cycles ≤ cycleBound
      rw [cycles];change 5+(3*n+11)≤1291;omega
  · rw [PairLayout.entry,if_neg small] at pc
    have large : 426≤n := by omega
    obtain ⟨start,setup,entry,step,source,center,preserve⟩ := PairLayout.setupLarge large nmax s pc stride
    have reads (i : Fin n) : start.getMem (PairLayout.N (65536+8*(1+n*i.val))) = BitVec.ofInt 64 (b i ⟨0,by omega⟩) := by
      change start.mem _ = _;rw [preserve,mem];exact Starter.initial_firstColumn FirstColumnCopy.image b supported.2 i
    obtain ⟨finish,rows,donePC,output⟩ := PairLayout.runRows b start large nmax entry step source center reads input
    have full : Runs FirstColumnCopy.image s0 finish (10+5*(n/2)+2*(n%2)) (10+5*(n/2)+2*(n%2)) := by
      convert (chosen.thenDo setup).thenDo rows using 1 <;> omega
    have enough : PairLayout.largeCycles n ≤ cycleBound := by change 13+5*(n/2)+2*(n%2) ≤ 1291;omega
    obtain ⟨halted,memFinal,cycles⟩ := PairLayout.stop large nmax s0 finish full donePC enough
    refine ⟨halted, ?_, cycles.le.trans enough⟩
    have decoded := output_agrees (n:=n) (riscvDimensionOutputBase n) memFinal
    rw [decoded,output];exact lengthProof

theorem certificate : RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator :=
  Eq.mp (congrArg (fun code : Riscv.Image => RiscvPrefixCertificate maxDimension code cycleBound deltaNumerator deltaDenominator)
    FirstColumnCopy.image_eq_artifact) (copyPrefix PairLayout.select)

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
