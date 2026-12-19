import RiscvMachine
open HermiteSVP.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter
example : signExtend13 12 = BitVec.ofNat 64 12 := by decide
example : signExtend13 8 = BitVec.ofNat 64 8 := by decide
