/-
# The first-column copy program at cutoff 159, layout B: W = 792, S = 1709248

The image is 2148 words (8592 bytes).  Two dimensions are peeled (k = 159 and k = 158); every
smaller dimension runs the generic five-cycles-a-row chain of 157 slots.  Dispatch is two words:
`beq a6, x0` (the scratch byte count is zero exactly at the tight dimension (p,k) = (159,159))
selects the `k = 159` body, and `beq a2, t5` with `t5 = 158` selects the `k = 158` body.

Three execution paths: the generic chain (792 cycles, the bound), `body159` (682) and
`body158` (681).

Differences in kind from the accepted dimension-64 proof this is modelled on:

* the row invariant carries the input pointer's BIAS as a parameter, because the peeled bodies'
  `addi a0, a0, 2040` pre-bias is not a whole number of rows at this dimension (it was, at 64);
* a row's store base register is a parameter, because `16 * 156 + 8` does not fit a 12-bit
  immediate: the generic chain's slots 128 … 156 store through `a7 = a1 + 2040` and the peeled
  bodies' rows 128 … k-1 store through `a5 = a1 + 16k` at negative immediates;
* the window chain is four rows wide rather than eight.

Through cutoff 159 the input precision is `b(p) = ceil(p/4) + 16 ≤ 56`, the same regime as the
accepted dimension-160 entry, so `inputLimbs p = 1` and `outputLimbs p a b = 2` at every
`1 ≤ p ≤ 159` and the generic slot is five words.
-/
import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- The image is 2148 words, so the `rfl` code lookups walk a list far longer than the
-- default unfolding limit.
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def image : Image := ⟨[
  0x7f858893,
  0x460800e3,
  0xfff70293,
  0x09e00f13,
  0x45e608e3,
  0x00361313,
  0x00853383,
  0x43f3de13,
  0x0075b023,
  0x01c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0075b823,
  0x01c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0275b023,
  0x03c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0275b823,
  0x03c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0475b023,
  0x05c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0475b823,
  0x05c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0675b023,
  0x07c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0675b823,
  0x07c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0875b023,
  0x09c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0875b823,
  0x09c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0a75b023,
  0x0bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0a75b823,
  0x0bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0c75b023,
  0x0dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0c75b823,
  0x0dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0e75b023,
  0x0fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0e75b823,
  0x0fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1075b023,
  0x11c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1075b823,
  0x11c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1275b023,
  0x13c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1275b823,
  0x13c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1475b023,
  0x15c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1475b823,
  0x15c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1675b023,
  0x17c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1675b823,
  0x17c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1875b023,
  0x19c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1875b823,
  0x19c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1a75b023,
  0x1bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1a75b823,
  0x1bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1c75b023,
  0x1dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1c75b823,
  0x1dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1e75b023,
  0x1fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1e75b823,
  0x1fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2075b023,
  0x21c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2075b823,
  0x21c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2275b023,
  0x23c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2275b823,
  0x23c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2475b023,
  0x25c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2475b823,
  0x25c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2675b023,
  0x27c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2675b823,
  0x27c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2875b023,
  0x29c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2875b823,
  0x29c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2a75b023,
  0x2bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2a75b823,
  0x2bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2c75b023,
  0x2dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2c75b823,
  0x2dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2e75b023,
  0x2fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x2e75b823,
  0x2fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3075b023,
  0x31c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3075b823,
  0x31c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3275b023,
  0x33c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3275b823,
  0x33c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3475b023,
  0x35c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3475b823,
  0x35c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3675b023,
  0x37c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3675b823,
  0x37c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3875b023,
  0x39c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3875b823,
  0x39c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3a75b023,
  0x3bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3a75b823,
  0x3bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3c75b023,
  0x3dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3c75b823,
  0x3dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3e75b023,
  0x3fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x3e75b823,
  0x3fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4075b023,
  0x41c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4075b823,
  0x41c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4275b023,
  0x43c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4275b823,
  0x43c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4475b023,
  0x45c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4475b823,
  0x45c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4675b023,
  0x47c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4675b823,
  0x47c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4875b023,
  0x49c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4875b823,
  0x49c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4a75b023,
  0x4bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4a75b823,
  0x4bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4c75b023,
  0x4dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4c75b823,
  0x4dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4e75b023,
  0x4fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x4e75b823,
  0x4fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5075b023,
  0x51c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5075b823,
  0x51c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5275b023,
  0x53c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5275b823,
  0x53c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5475b023,
  0x55c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5475b823,
  0x55c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5675b023,
  0x57c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5675b823,
  0x57c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5875b023,
  0x59c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5875b823,
  0x59c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5a75b023,
  0x5bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5a75b823,
  0x5bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5c75b023,
  0x5dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5c75b823,
  0x5dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5e75b023,
  0x5fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x5e75b823,
  0x5fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6075b023,
  0x61c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6075b823,
  0x61c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6275b023,
  0x63c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6275b823,
  0x63c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6475b023,
  0x65c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6475b823,
  0x65c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6675b023,
  0x67c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6675b823,
  0x67c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6875b023,
  0x69c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6875b823,
  0x69c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6a75b023,
  0x6bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6a75b823,
  0x6bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6c75b023,
  0x6dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6c75b823,
  0x6dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6e75b023,
  0x6fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x6e75b823,
  0x6fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7075b023,
  0x71c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7075b823,
  0x71c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7275b023,
  0x73c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7275b823,
  0x73c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7475b023,
  0x75c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7475b823,
  0x75c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7675b023,
  0x77c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7675b823,
  0x77c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7875b023,
  0x79c5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7875b823,
  0x79c5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7a75b023,
  0x7bc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7a75b823,
  0x7bc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7c75b023,
  0x7dc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7c75b823,
  0x7dc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7e75b023,
  0x7fc5b423,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x7e75b823,
  0x7fc5bc23,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0078b423,
  0x01c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0078bc23,
  0x03c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0278b423,
  0x03c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0278bc23,
  0x05c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0478b423,
  0x05c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0478bc23,
  0x07c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0678b423,
  0x07c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0678bc23,
  0x09c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0878b423,
  0x09c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0878bc23,
  0x0bc8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0a78b423,
  0x0bc8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0a78bc23,
  0x0dc8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0c78b423,
  0x0dc8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0c78bc23,
  0x0fc8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0e78b423,
  0x0fc8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x0e78bc23,
  0x11c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1078b423,
  0x11c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1078bc23,
  0x13c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1278b423,
  0x13c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1278bc23,
  0x15c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1478b423,
  0x15c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1478bc23,
  0x17c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1678b423,
  0x17c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1678bc23,
  0x19c8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1878b423,
  0x19c8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1878bc23,
  0x1bc8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1a78b423,
  0x1bc8b823,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1a78bc23,
  0x1dc8b023,
  0x00650533,
  0x00853383,
  0x43f3de13,
  0x1c78b423,
  0x1dc8b823,
  0x00000513,
  0x00000073,
  0x2a0002e3,
  0x00180293,
  0x00561313,
  0x7f850513,
  0x81053383,
  0x43f3de13,
  0x0075b023,
  0x01c5b423,
  0xd0853383,
  0x43f3de13,
  0x0075b823,
  0x01c5bc23,
  0x20053383,
  0x43f3de13,
  0x0275b023,
  0x03c5b423,
  0x6f853383,
  0x43f3de13,
  0x0275b823,
  0x03c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x0475b023,
  0x05c5b423,
  0xd0853383,
  0x43f3de13,
  0x0475b823,
  0x05c5bc23,
  0x20053383,
  0x43f3de13,
  0x0675b023,
  0x07c5b423,
  0x6f853383,
  0x43f3de13,
  0x0675b823,
  0x07c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x0875b023,
  0x09c5b423,
  0xd0853383,
  0x43f3de13,
  0x0875b823,
  0x09c5bc23,
  0x20053383,
  0x43f3de13,
  0x0a75b023,
  0x0bc5b423,
  0x6f853383,
  0x43f3de13,
  0x0a75b823,
  0x0bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x0c75b023,
  0x0dc5b423,
  0xd0853383,
  0x43f3de13,
  0x0c75b823,
  0x0dc5bc23,
  0x20053383,
  0x43f3de13,
  0x0e75b023,
  0x0fc5b423,
  0x6f853383,
  0x43f3de13,
  0x0e75b823,
  0x0fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1075b023,
  0x11c5b423,
  0xd0853383,
  0x43f3de13,
  0x1075b823,
  0x11c5bc23,
  0x20053383,
  0x43f3de13,
  0x1275b023,
  0x13c5b423,
  0x6f853383,
  0x43f3de13,
  0x1275b823,
  0x13c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1475b023,
  0x15c5b423,
  0xd0853383,
  0x43f3de13,
  0x1475b823,
  0x15c5bc23,
  0x20053383,
  0x43f3de13,
  0x1675b023,
  0x17c5b423,
  0x6f853383,
  0x43f3de13,
  0x1675b823,
  0x17c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1875b023,
  0x19c5b423,
  0xd0853383,
  0x43f3de13,
  0x1875b823,
  0x19c5bc23,
  0x20053383,
  0x43f3de13,
  0x1a75b023,
  0x1bc5b423,
  0x6f853383,
  0x43f3de13,
  0x1a75b823,
  0x1bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1c75b023,
  0x1dc5b423,
  0xd0853383,
  0x43f3de13,
  0x1c75b823,
  0x1dc5bc23,
  0x20053383,
  0x43f3de13,
  0x1e75b023,
  0x1fc5b423,
  0x6f853383,
  0x43f3de13,
  0x1e75b823,
  0x1fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2075b023,
  0x21c5b423,
  0xd0853383,
  0x43f3de13,
  0x2075b823,
  0x21c5bc23,
  0x20053383,
  0x43f3de13,
  0x2275b023,
  0x23c5b423,
  0x6f853383,
  0x43f3de13,
  0x2275b823,
  0x23c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2475b023,
  0x25c5b423,
  0xd0853383,
  0x43f3de13,
  0x2475b823,
  0x25c5bc23,
  0x20053383,
  0x43f3de13,
  0x2675b023,
  0x27c5b423,
  0x6f853383,
  0x43f3de13,
  0x2675b823,
  0x27c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2875b023,
  0x29c5b423,
  0xd0853383,
  0x43f3de13,
  0x2875b823,
  0x29c5bc23,
  0x20053383,
  0x43f3de13,
  0x2a75b023,
  0x2bc5b423,
  0x6f853383,
  0x43f3de13,
  0x2a75b823,
  0x2bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2c75b023,
  0x2dc5b423,
  0xd0853383,
  0x43f3de13,
  0x2c75b823,
  0x2dc5bc23,
  0x20053383,
  0x43f3de13,
  0x2e75b023,
  0x2fc5b423,
  0x6f853383,
  0x43f3de13,
  0x2e75b823,
  0x2fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3075b023,
  0x31c5b423,
  0xd0853383,
  0x43f3de13,
  0x3075b823,
  0x31c5bc23,
  0x20053383,
  0x43f3de13,
  0x3275b023,
  0x33c5b423,
  0x6f853383,
  0x43f3de13,
  0x3275b823,
  0x33c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3475b023,
  0x35c5b423,
  0xd0853383,
  0x43f3de13,
  0x3475b823,
  0x35c5bc23,
  0x20053383,
  0x43f3de13,
  0x3675b023,
  0x37c5b423,
  0x6f853383,
  0x43f3de13,
  0x3675b823,
  0x37c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3875b023,
  0x39c5b423,
  0xd0853383,
  0x43f3de13,
  0x3875b823,
  0x39c5bc23,
  0x20053383,
  0x43f3de13,
  0x3a75b023,
  0x3bc5b423,
  0x6f853383,
  0x43f3de13,
  0x3a75b823,
  0x3bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3c75b023,
  0x3dc5b423,
  0xd0853383,
  0x43f3de13,
  0x3c75b823,
  0x3dc5bc23,
  0x20053383,
  0x43f3de13,
  0x3e75b023,
  0x3fc5b423,
  0x6f853383,
  0x43f3de13,
  0x3e75b823,
  0x3fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4075b023,
  0x41c5b423,
  0xd0853383,
  0x43f3de13,
  0x4075b823,
  0x41c5bc23,
  0x20053383,
  0x43f3de13,
  0x4275b023,
  0x43c5b423,
  0x6f853383,
  0x43f3de13,
  0x4275b823,
  0x43c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4475b023,
  0x45c5b423,
  0xd0853383,
  0x43f3de13,
  0x4475b823,
  0x45c5bc23,
  0x20053383,
  0x43f3de13,
  0x4675b023,
  0x47c5b423,
  0x6f853383,
  0x43f3de13,
  0x4675b823,
  0x47c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4875b023,
  0x49c5b423,
  0xd0853383,
  0x43f3de13,
  0x4875b823,
  0x49c5bc23,
  0x20053383,
  0x43f3de13,
  0x4a75b023,
  0x4bc5b423,
  0x6f853383,
  0x43f3de13,
  0x4a75b823,
  0x4bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4c75b023,
  0x4dc5b423,
  0xd0853383,
  0x43f3de13,
  0x4c75b823,
  0x4dc5bc23,
  0x20053383,
  0x43f3de13,
  0x4e75b023,
  0x4fc5b423,
  0x6f853383,
  0x43f3de13,
  0x4e75b823,
  0x4fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5075b023,
  0x51c5b423,
  0xd0853383,
  0x43f3de13,
  0x5075b823,
  0x51c5bc23,
  0x20053383,
  0x43f3de13,
  0x5275b023,
  0x53c5b423,
  0x6f853383,
  0x43f3de13,
  0x5275b823,
  0x53c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5475b023,
  0x55c5b423,
  0xd0853383,
  0x43f3de13,
  0x5475b823,
  0x55c5bc23,
  0x20053383,
  0x43f3de13,
  0x5675b023,
  0x57c5b423,
  0x6f853383,
  0x43f3de13,
  0x5675b823,
  0x57c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5875b023,
  0x59c5b423,
  0xd0853383,
  0x43f3de13,
  0x5875b823,
  0x59c5bc23,
  0x20053383,
  0x43f3de13,
  0x5a75b023,
  0x5bc5b423,
  0x6f853383,
  0x43f3de13,
  0x5a75b823,
  0x5bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5c75b023,
  0x5dc5b423,
  0xd0853383,
  0x43f3de13,
  0x5c75b823,
  0x5dc5bc23,
  0x20053383,
  0x43f3de13,
  0x5e75b023,
  0x5fc5b423,
  0x6f853383,
  0x43f3de13,
  0x5e75b823,
  0x5fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6075b023,
  0x61c5b423,
  0xd0853383,
  0x43f3de13,
  0x6075b823,
  0x61c5bc23,
  0x20053383,
  0x43f3de13,
  0x6275b023,
  0x63c5b423,
  0x6f853383,
  0x43f3de13,
  0x6275b823,
  0x63c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6475b023,
  0x65c5b423,
  0xd0853383,
  0x43f3de13,
  0x6475b823,
  0x65c5bc23,
  0x20053383,
  0x43f3de13,
  0x6675b023,
  0x67c5b423,
  0x6f853383,
  0x43f3de13,
  0x6675b823,
  0x67c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6875b023,
  0x69c5b423,
  0xd0853383,
  0x43f3de13,
  0x6875b823,
  0x69c5bc23,
  0x20053383,
  0x43f3de13,
  0x6a75b023,
  0x6bc5b423,
  0x6f853383,
  0x43f3de13,
  0x6a75b823,
  0x6bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6c75b023,
  0x6dc5b423,
  0xd0853383,
  0x43f3de13,
  0x6c75b823,
  0x6dc5bc23,
  0x20053383,
  0x43f3de13,
  0x6e75b023,
  0x6fc5b423,
  0x6f853383,
  0x43f3de13,
  0x6e75b823,
  0x6fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7075b023,
  0x71c5b423,
  0xd0853383,
  0x43f3de13,
  0x7075b823,
  0x71c5bc23,
  0x20053383,
  0x43f3de13,
  0x7275b023,
  0x73c5b423,
  0x6f853383,
  0x43f3de13,
  0x7275b823,
  0x73c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7475b023,
  0x75c5b423,
  0xd0853383,
  0x43f3de13,
  0x7475b823,
  0x75c5bc23,
  0x20053383,
  0x43f3de13,
  0x7675b023,
  0x77c5b423,
  0x6f853383,
  0x43f3de13,
  0x7675b823,
  0x77c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7875b023,
  0x79c5b423,
  0xd0853383,
  0x43f3de13,
  0x7875b823,
  0x79c5bc23,
  0x20053383,
  0x43f3de13,
  0x7a75b023,
  0x7bc5b423,
  0x6f853383,
  0x43f3de13,
  0x7a75b823,
  0x7bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7c75b023,
  0x7dc5b423,
  0xd0853383,
  0x43f3de13,
  0x7c75b823,
  0x7dc5bc23,
  0x20053383,
  0x43f3de13,
  0x7e75b023,
  0x7fc5b423,
  0x6f853383,
  0x43f3de13,
  0x7e75b823,
  0x7fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xe077b823,
  0xe1c7bc23,
  0xd0853383,
  0x43f3de13,
  0xe277b023,
  0xe3c7b423,
  0x20053383,
  0x43f3de13,
  0xe277b823,
  0xe3c7bc23,
  0x6f853383,
  0x43f3de13,
  0xe477b023,
  0xe5c7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xe477b823,
  0xe5c7bc23,
  0xd0853383,
  0x43f3de13,
  0xe677b023,
  0xe7c7b423,
  0x20053383,
  0x43f3de13,
  0xe677b823,
  0xe7c7bc23,
  0x6f853383,
  0x43f3de13,
  0xe877b023,
  0xe9c7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xe877b823,
  0xe9c7bc23,
  0xd0853383,
  0x43f3de13,
  0xea77b023,
  0xebc7b423,
  0x20053383,
  0x43f3de13,
  0xea77b823,
  0xebc7bc23,
  0x6f853383,
  0x43f3de13,
  0xec77b023,
  0xedc7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xec77b823,
  0xedc7bc23,
  0xd0853383,
  0x43f3de13,
  0xee77b023,
  0xefc7b423,
  0x20053383,
  0x43f3de13,
  0xee77b823,
  0xefc7bc23,
  0x6f853383,
  0x43f3de13,
  0xf077b023,
  0xf1c7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xf077b823,
  0xf1c7bc23,
  0xd0853383,
  0x43f3de13,
  0xf277b023,
  0xf3c7b423,
  0x20053383,
  0x43f3de13,
  0xf277b823,
  0xf3c7bc23,
  0x6f853383,
  0x43f3de13,
  0xf477b023,
  0xf5c7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xf477b823,
  0xf5c7bc23,
  0xd0853383,
  0x43f3de13,
  0xf677b023,
  0xf7c7b423,
  0x20053383,
  0x43f3de13,
  0xf677b823,
  0xf7c7bc23,
  0x6f853383,
  0x43f3de13,
  0xf877b023,
  0xf9c7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xf877b823,
  0xf9c7bc23,
  0xd0853383,
  0x43f3de13,
  0xfa77b023,
  0xfbc7b423,
  0x20053383,
  0x43f3de13,
  0xfa77b823,
  0xfbc7bc23,
  0x6f853383,
  0x43f3de13,
  0xfc77b023,
  0xfdc7b423,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xfc77b823,
  0xfdc7bc23,
  0xd0853383,
  0x43f3de13,
  0xfe77b023,
  0xffc7b423,
  0x20053383,
  0x43f3de13,
  0xfe77b823,
  0xffc7bc23,
  0x00000513,
  0x00000073,
  0x00561313,
  0x7f850513,
  0x81053383,
  0x43f3de13,
  0x0075b023,
  0x01c5b423,
  0xd0053383,
  0x43f3de13,
  0x0075b823,
  0x01c5bc23,
  0x1f053383,
  0x43f3de13,
  0x0275b023,
  0x03c5b423,
  0x6e053383,
  0x43f3de13,
  0x0275b823,
  0x03c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x0475b023,
  0x05c5b423,
  0xd0053383,
  0x43f3de13,
  0x0475b823,
  0x05c5bc23,
  0x1f053383,
  0x43f3de13,
  0x0675b023,
  0x07c5b423,
  0x6e053383,
  0x43f3de13,
  0x0675b823,
  0x07c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x0875b023,
  0x09c5b423,
  0xd0053383,
  0x43f3de13,
  0x0875b823,
  0x09c5bc23,
  0x1f053383,
  0x43f3de13,
  0x0a75b023,
  0x0bc5b423,
  0x6e053383,
  0x43f3de13,
  0x0a75b823,
  0x0bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x0c75b023,
  0x0dc5b423,
  0xd0053383,
  0x43f3de13,
  0x0c75b823,
  0x0dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x0e75b023,
  0x0fc5b423,
  0x6e053383,
  0x43f3de13,
  0x0e75b823,
  0x0fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1075b023,
  0x11c5b423,
  0xd0053383,
  0x43f3de13,
  0x1075b823,
  0x11c5bc23,
  0x1f053383,
  0x43f3de13,
  0x1275b023,
  0x13c5b423,
  0x6e053383,
  0x43f3de13,
  0x1275b823,
  0x13c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1475b023,
  0x15c5b423,
  0xd0053383,
  0x43f3de13,
  0x1475b823,
  0x15c5bc23,
  0x1f053383,
  0x43f3de13,
  0x1675b023,
  0x17c5b423,
  0x6e053383,
  0x43f3de13,
  0x1675b823,
  0x17c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1875b023,
  0x19c5b423,
  0xd0053383,
  0x43f3de13,
  0x1875b823,
  0x19c5bc23,
  0x1f053383,
  0x43f3de13,
  0x1a75b023,
  0x1bc5b423,
  0x6e053383,
  0x43f3de13,
  0x1a75b823,
  0x1bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x1c75b023,
  0x1dc5b423,
  0xd0053383,
  0x43f3de13,
  0x1c75b823,
  0x1dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x1e75b023,
  0x1fc5b423,
  0x6e053383,
  0x43f3de13,
  0x1e75b823,
  0x1fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2075b023,
  0x21c5b423,
  0xd0053383,
  0x43f3de13,
  0x2075b823,
  0x21c5bc23,
  0x1f053383,
  0x43f3de13,
  0x2275b023,
  0x23c5b423,
  0x6e053383,
  0x43f3de13,
  0x2275b823,
  0x23c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2475b023,
  0x25c5b423,
  0xd0053383,
  0x43f3de13,
  0x2475b823,
  0x25c5bc23,
  0x1f053383,
  0x43f3de13,
  0x2675b023,
  0x27c5b423,
  0x6e053383,
  0x43f3de13,
  0x2675b823,
  0x27c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2875b023,
  0x29c5b423,
  0xd0053383,
  0x43f3de13,
  0x2875b823,
  0x29c5bc23,
  0x1f053383,
  0x43f3de13,
  0x2a75b023,
  0x2bc5b423,
  0x6e053383,
  0x43f3de13,
  0x2a75b823,
  0x2bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x2c75b023,
  0x2dc5b423,
  0xd0053383,
  0x43f3de13,
  0x2c75b823,
  0x2dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x2e75b023,
  0x2fc5b423,
  0x6e053383,
  0x43f3de13,
  0x2e75b823,
  0x2fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3075b023,
  0x31c5b423,
  0xd0053383,
  0x43f3de13,
  0x3075b823,
  0x31c5bc23,
  0x1f053383,
  0x43f3de13,
  0x3275b023,
  0x33c5b423,
  0x6e053383,
  0x43f3de13,
  0x3275b823,
  0x33c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3475b023,
  0x35c5b423,
  0xd0053383,
  0x43f3de13,
  0x3475b823,
  0x35c5bc23,
  0x1f053383,
  0x43f3de13,
  0x3675b023,
  0x37c5b423,
  0x6e053383,
  0x43f3de13,
  0x3675b823,
  0x37c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3875b023,
  0x39c5b423,
  0xd0053383,
  0x43f3de13,
  0x3875b823,
  0x39c5bc23,
  0x1f053383,
  0x43f3de13,
  0x3a75b023,
  0x3bc5b423,
  0x6e053383,
  0x43f3de13,
  0x3a75b823,
  0x3bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x3c75b023,
  0x3dc5b423,
  0xd0053383,
  0x43f3de13,
  0x3c75b823,
  0x3dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x3e75b023,
  0x3fc5b423,
  0x6e053383,
  0x43f3de13,
  0x3e75b823,
  0x3fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4075b023,
  0x41c5b423,
  0xd0053383,
  0x43f3de13,
  0x4075b823,
  0x41c5bc23,
  0x1f053383,
  0x43f3de13,
  0x4275b023,
  0x43c5b423,
  0x6e053383,
  0x43f3de13,
  0x4275b823,
  0x43c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4475b023,
  0x45c5b423,
  0xd0053383,
  0x43f3de13,
  0x4475b823,
  0x45c5bc23,
  0x1f053383,
  0x43f3de13,
  0x4675b023,
  0x47c5b423,
  0x6e053383,
  0x43f3de13,
  0x4675b823,
  0x47c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4875b023,
  0x49c5b423,
  0xd0053383,
  0x43f3de13,
  0x4875b823,
  0x49c5bc23,
  0x1f053383,
  0x43f3de13,
  0x4a75b023,
  0x4bc5b423,
  0x6e053383,
  0x43f3de13,
  0x4a75b823,
  0x4bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x4c75b023,
  0x4dc5b423,
  0xd0053383,
  0x43f3de13,
  0x4c75b823,
  0x4dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x4e75b023,
  0x4fc5b423,
  0x6e053383,
  0x43f3de13,
  0x4e75b823,
  0x4fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5075b023,
  0x51c5b423,
  0xd0053383,
  0x43f3de13,
  0x5075b823,
  0x51c5bc23,
  0x1f053383,
  0x43f3de13,
  0x5275b023,
  0x53c5b423,
  0x6e053383,
  0x43f3de13,
  0x5275b823,
  0x53c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5475b023,
  0x55c5b423,
  0xd0053383,
  0x43f3de13,
  0x5475b823,
  0x55c5bc23,
  0x1f053383,
  0x43f3de13,
  0x5675b023,
  0x57c5b423,
  0x6e053383,
  0x43f3de13,
  0x5675b823,
  0x57c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5875b023,
  0x59c5b423,
  0xd0053383,
  0x43f3de13,
  0x5875b823,
  0x59c5bc23,
  0x1f053383,
  0x43f3de13,
  0x5a75b023,
  0x5bc5b423,
  0x6e053383,
  0x43f3de13,
  0x5a75b823,
  0x5bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x5c75b023,
  0x5dc5b423,
  0xd0053383,
  0x43f3de13,
  0x5c75b823,
  0x5dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x5e75b023,
  0x5fc5b423,
  0x6e053383,
  0x43f3de13,
  0x5e75b823,
  0x5fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6075b023,
  0x61c5b423,
  0xd0053383,
  0x43f3de13,
  0x6075b823,
  0x61c5bc23,
  0x1f053383,
  0x43f3de13,
  0x6275b023,
  0x63c5b423,
  0x6e053383,
  0x43f3de13,
  0x6275b823,
  0x63c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6475b023,
  0x65c5b423,
  0xd0053383,
  0x43f3de13,
  0x6475b823,
  0x65c5bc23,
  0x1f053383,
  0x43f3de13,
  0x6675b023,
  0x67c5b423,
  0x6e053383,
  0x43f3de13,
  0x6675b823,
  0x67c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6875b023,
  0x69c5b423,
  0xd0053383,
  0x43f3de13,
  0x6875b823,
  0x69c5bc23,
  0x1f053383,
  0x43f3de13,
  0x6a75b023,
  0x6bc5b423,
  0x6e053383,
  0x43f3de13,
  0x6a75b823,
  0x6bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x6c75b023,
  0x6dc5b423,
  0xd0053383,
  0x43f3de13,
  0x6c75b823,
  0x6dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x6e75b023,
  0x6fc5b423,
  0x6e053383,
  0x43f3de13,
  0x6e75b823,
  0x6fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7075b023,
  0x71c5b423,
  0xd0053383,
  0x43f3de13,
  0x7075b823,
  0x71c5bc23,
  0x1f053383,
  0x43f3de13,
  0x7275b023,
  0x73c5b423,
  0x6e053383,
  0x43f3de13,
  0x7275b823,
  0x73c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7475b023,
  0x75c5b423,
  0xd0053383,
  0x43f3de13,
  0x7475b823,
  0x75c5bc23,
  0x1f053383,
  0x43f3de13,
  0x7675b023,
  0x77c5b423,
  0x6e053383,
  0x43f3de13,
  0x7675b823,
  0x77c5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7875b023,
  0x79c5b423,
  0xd0053383,
  0x43f3de13,
  0x7875b823,
  0x79c5bc23,
  0x1f053383,
  0x43f3de13,
  0x7a75b023,
  0x7bc5b423,
  0x6e053383,
  0x43f3de13,
  0x7a75b823,
  0x7bc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0x7c75b023,
  0x7dc5b423,
  0xd0053383,
  0x43f3de13,
  0x7c75b823,
  0x7dc5bc23,
  0x1f053383,
  0x43f3de13,
  0x7e75b023,
  0x7fc5b423,
  0x6e053383,
  0x43f3de13,
  0x7e75b823,
  0x7fc5bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xe277b023,
  0xe3c7b423,
  0xd0053383,
  0x43f3de13,
  0xe277b823,
  0xe3c7bc23,
  0x1f053383,
  0x43f3de13,
  0xe477b023,
  0xe5c7b423,
  0x6e053383,
  0x43f3de13,
  0xe477b823,
  0xe5c7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xe677b023,
  0xe7c7b423,
  0xd0053383,
  0x43f3de13,
  0xe677b823,
  0xe7c7bc23,
  0x1f053383,
  0x43f3de13,
  0xe877b023,
  0xe9c7b423,
  0x6e053383,
  0x43f3de13,
  0xe877b823,
  0xe9c7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xea77b023,
  0xebc7b423,
  0xd0053383,
  0x43f3de13,
  0xea77b823,
  0xebc7bc23,
  0x1f053383,
  0x43f3de13,
  0xec77b023,
  0xedc7b423,
  0x6e053383,
  0x43f3de13,
  0xec77b823,
  0xedc7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xee77b023,
  0xefc7b423,
  0xd0053383,
  0x43f3de13,
  0xee77b823,
  0xefc7bc23,
  0x1f053383,
  0x43f3de13,
  0xf077b023,
  0xf1c7b423,
  0x6e053383,
  0x43f3de13,
  0xf077b823,
  0xf1c7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xf277b023,
  0xf3c7b423,
  0xd0053383,
  0x43f3de13,
  0xf277b823,
  0xf3c7bc23,
  0x1f053383,
  0x43f3de13,
  0xf477b023,
  0xf5c7b423,
  0x6e053383,
  0x43f3de13,
  0xf477b823,
  0xf5c7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xf677b023,
  0xf7c7b423,
  0xd0053383,
  0x43f3de13,
  0xf677b823,
  0xf7c7bc23,
  0x1f053383,
  0x43f3de13,
  0xf877b023,
  0xf9c7b423,
  0x6e053383,
  0x43f3de13,
  0xf877b823,
  0xf9c7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xfa77b023,
  0xfbc7b423,
  0xd0053383,
  0x43f3de13,
  0xfa77b823,
  0xfbc7bc23,
  0x1f053383,
  0x43f3de13,
  0xfc77b023,
  0xfdc7b423,
  0x6e053383,
  0x43f3de13,
  0xfc77b823,
  0xfdc7bc23,
  0x00650533,
  0x81053383,
  0x43f3de13,
  0xfe77b023,
  0xffc7b423,
  0xd0053383,
  0x43f3de13,
  0xfe77b823,
  0xffc7bc23,
  0x00000513,
  0x00000073
], []⟩

/-! ## Code lookups.  Every statement below was cross-checked against the emitted word. -/

private theorem p_aux :
    (image.code[0]?).bind decodeInstruction =
      some (.base (.ADDI .x17 .x11 2040)) := by
  rfl

private theorem p_fast :
    (image.code[1]?).bind decodeInstruction =
      some (.base (.BEQ .x16 .x0 3168)) := by
  rfl

private theorem p_sel :
    (image.code[2]?).bind decodeInstruction =
      some (.base (.ADDI .x5 .x14 (-1))) := by
  rfl

private theorem p_cmp :
    (image.code[3]?).bind decodeInstruction =
      some (.base (.ADDI .x30 .x0 158)) := by
  rfl

private theorem p_158 :
    (image.code[4]?).bind decodeInstruction =
      some (.base (.BEQ .x12 .x30 3152)) := by
  rfl

private theorem p_stride :
    (image.code[5]?).bind decodeInstruction =
      some (.base (.SLLI .x6 .x12 3)) := by
  rfl

private theorem t158 :
    (image.code[792]?).bind decodeInstruction =
      some (.base (.BEQ .x0 .x0 2724)) := by
  rfl

private theorem g_ld (i : Nat) (hi : i < 157) :
    (image.code[6 + 5 * i]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem g_srai (i : Nat) (hi : i < 157) :
    (image.code[6 + 5 * i + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem g_low1 (i : Nat) (hi : i < 128) :
    (image.code[6 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + i))))) := by
  interval_cases i <;> rfl

private theorem g_high1 (i : Nat) (hi : i < 128) :
    (image.code[6 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + i) + 8)))) := by
  interval_cases i <;> rfl

private theorem g_add (i : Nat) (hi : i < 156) :
    (image.code[6 + 5 * i + 4]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem g2_ld (i : Nat) (hi : i < 28) :
    (image.code[646 + 5 * i]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 8)) := by
  interval_cases i <;> rfl

private theorem g2_srai (i : Nat) (hi : i < 28) :
    (image.code[646 + 5 * i + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> rfl

private theorem g2_low (i : Nat) (hi : i < 28) :
    (image.code[646 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x17 .x7 (BitVec.ofNat 12 (16 * (128 + i) - 2040)))) := by
  interval_cases i <;> rfl

private theorem g2_high (i : Nat) (hi : i < 28) :
    (image.code[646 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x17 .x28 (BitVec.ofNat 12 (16 * (128 + i) - 2040 + 8)))) := by
  interval_cases i <;> rfl

private theorem g2_add (i : Nat) (hi : i < 28) :
    (image.code[646 + 5 * i + 4]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem g3_ld :
    (image.code[786]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 8)) := by
  rfl

private theorem g3_srai :
    (image.code[787]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  rfl

private theorem g3_low :
    (image.code[788]?).bind decodeInstruction =
      some (.base (.SD .x17 .x7 (BitVec.ofNat 12 (16 * 156 - 2040)))) := by
  rfl

private theorem g3_high :
    (image.code[789]?).bind decodeInstruction =
      some (.base (.SD .x17 .x28 (BitVec.ofNat 12 (16 * 156 - 2040 + 8)))) := by
  rfl

private theorem g_exit :
    (image.code[790]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x0 0)) := by
  rfl

private theorem g_ecall :
    (image.code[791]?).bind decodeInstruction =
      some (.base (.ECALL)) := by
  rfl

private theorem b159_t0 :
    (image.code[793]?).bind decodeInstruction =
      some (.base (.ADDI .x5 .x16 1)) := by
  rfl

private theorem b159_stride :
    (image.code[794]?).bind decodeInstruction =
      some (.base (.SLLI .x6 .x12 5)) := by
  rfl

private theorem b159_bias :
    (image.code[795]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 2040)) := by
  rfl

private theorem b159_hld (j : Nat) (hj : j < 4) :
    (image.code[796 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (159 * j)) - 2040)))) := by
  interval_cases j <;> rfl

private theorem b159_hsrai (j : Nat) (hj : j < 4) :
    (image.code[796 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem b159_hlow (j : Nat) (hj : j < 4) :
    (image.code[796 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + j))))) := by
  interval_cases j <;> rfl

private theorem b159_hhigh (j : Nat) (hj : j < 4) :
    (image.code[796 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem b159_bump (i : Nat) (hi : i < 31) :
    (image.code[812 + 17 * i]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem b159_ld (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[813 + 17 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (159 * j)) - 2040)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_srai (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[813 + 17 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_low (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[813 + 17 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + 4 + 4 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_high (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[813 + 17 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + 4 + 4 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_bump2 (i : Nat) (hi : i < 7) :
    (image.code[1339 + 17 * i]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem b159_ld2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[1340 + 17 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (159 * j)) - 2040)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_srai2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[1340 + 17 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_low2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[1340 + 17 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x15 .x7 (BitVec.ofNat 12 (4096 - 16 * (159 - (124 + 4 + 4 * i + j)))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_high2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[1340 + 17 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x15 .x28 (BitVec.ofNat 12 (4096 - (16 * (159 - (124 + 4 + 4 * i + j)) - 8))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b159_pbump :
    (image.code[1458]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  rfl

private theorem b159_pld (j : Nat) (hj : j < 3) :
    (image.code[1459 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (159 * j)) - 2040)))) := by
  interval_cases j <;> rfl

private theorem b159_psrai (j : Nat) (hj : j < 3) :
    (image.code[1459 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem b159_plow (j : Nat) (hj : j < 3) :
    (image.code[1459 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x15 .x7 (BitVec.ofNat 12 (4096 - 16 * (159 - (156 + j)))))) := by
  interval_cases j <;> rfl

private theorem b159_phigh (j : Nat) (hj : j < 3) :
    (image.code[1459 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x15 .x28 (BitVec.ofNat 12 (4096 - (16 * (159 - (156 + j)) - 8))))) := by
  interval_cases j <;> rfl

private theorem b159_exit :
    (image.code[1471]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x0 0)) := by
  rfl

private theorem b159_ecall :
    (image.code[1472]?).bind decodeInstruction =
      some (.base (.ECALL)) := by
  rfl

private theorem b158_stride :
    (image.code[1473]?).bind decodeInstruction =
      some (.base (.SLLI .x6 .x12 5)) := by
  rfl

private theorem b158_bias :
    (image.code[1474]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x10 2040)) := by
  rfl

private theorem b158_hld (j : Nat) (hj : j < 4) :
    (image.code[1475 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (158 * j)) - 2040)))) := by
  interval_cases j <;> rfl

private theorem b158_hsrai (j : Nat) (hj : j < 4) :
    (image.code[1475 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem b158_hlow (j : Nat) (hj : j < 4) :
    (image.code[1475 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + j))))) := by
  interval_cases j <;> rfl

private theorem b158_hhigh (j : Nat) (hj : j < 4) :
    (image.code[1475 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + j) + 8)))) := by
  interval_cases j <;> rfl

private theorem b158_bump (i : Nat) (hi : i < 31) :
    (image.code[1491 + 17 * i]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem b158_ld (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[1492 + 17 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (158 * j)) - 2040)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_srai (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[1492 + 17 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_low (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[1492 + 17 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (16 * (0 + 4 + 4 * i + j))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_high (i j : Nat) (hi : i < 31) (hj : j < 4) :
    (image.code[1492 + 17 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (BitVec.ofNat 12 (16 * (0 + 4 + 4 * i + j) + 8)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_bump2 (i : Nat) (hi : i < 7) :
    (image.code[2018 + 17 * i]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases i <;> rfl

private theorem b158_ld2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[2019 + 17 * i + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (158 * j)) - 2040)))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_srai2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[2019 + 17 * i + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_low2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[2019 + 17 * i + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x15 .x7 (BitVec.ofNat 12 (4096 - 16 * (158 - (124 + 4 + 4 * i + j)))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_high2 (i j : Nat) (hi : i < 7) (hj : j < 4) :
    (image.code[2019 + 17 * i + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x15 .x28 (BitVec.ofNat 12 (4096 - (16 * (158 - (124 + 4 + 4 * i + j)) - 8))))) := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem b158_pbump :
    (image.code[2137]?).bind decodeInstruction =
      some (.base (.ADD .x10 .x10 .x6)) := by
  rfl

private theorem b158_pld (j : Nat) (hj : j < 2) :
    (image.code[2138 + 4 * j]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (158 * j)) - 2040)))) := by
  interval_cases j <;> rfl

private theorem b158_psrai (j : Nat) (hj : j < 2) :
    (image.code[2138 + 4 * j + 1]?).bind decodeInstruction =
      some (.base (.SRAI .x28 .x7 63)) := by
  interval_cases j <;> rfl

private theorem b158_plow (j : Nat) (hj : j < 2) :
    (image.code[2138 + 4 * j + 2]?).bind decodeInstruction =
      some (.base (.SD .x15 .x7 (BitVec.ofNat 12 (4096 - 16 * (158 - (156 + j)))))) := by
  interval_cases j <;> rfl

private theorem b158_phigh (j : Nat) (hj : j < 2) :
    (image.code[2138 + 4 * j + 3]?).bind decodeInstruction =
      some (.base (.SD .x15 .x28 (BitVec.ofNat 12 (4096 - (16 * (158 - (156 + j)) - 8))))) := by
  interval_cases j <;> rfl

private theorem b158_exit :
    (image.code[2146]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x0 0)) := by
  rfl

private theorem b158_ecall :
    (image.code[2147]?).bind decodeInstruction =
      some (.base (.ECALL)) := by
  rfl

/-! ## Addresses -/

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n L row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n L i j : Nat} (dims : n ≤ 159) (hL : L ≤ 2) (hi : i < n)
    (hj : j ≤ 158) :
    source n i + 8 ≤ destination n L j ∧ destination n L j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hLj : L * j ≤ 2 * 158 := Nat.mul_le_mul hL (by omega)
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem source_bound {n i : Nat} (dims : n ≤ 159) (hi : i ≤ 158) :
    source n i + 8 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims (show i ≤ 159 by omega)
  unfold source MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE; omega

private theorem destination_bound {n L i : Nat} (dims : n ≤ 159) (hL : L ≤ 2) (hi : i ≤ 159) :
    destination n L i + 16 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have hLi : L * i ≤ 2 * 159 := Nat.mul_le_mul hL (by omega)
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem destination_aligned (n L row : Nat) : destination n L row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_val (n i : Nat) :
    destination n 2 i = DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * i := by
  unfold destination; omega

private theorem destination_end {n L i : Nat} (dims : n ≤ 159) (hL : L ≤ 2) (hi : i ≤ 159) :
    destination n L i < 2 ^ 64 := by
  have := destination_bound (n := n) (L := L) (i := i) dims hL hi
  unfold MEMORY_BYTES at this; omega

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 159) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem inputBytes_eq {p n : Nat} (iw : inputLimbs p = 1) :
    inputBytes p n = 8 * (1 + n * n) := by
  unfold inputBytes; rw [iw, Nat.mul_one]

private theorem outputBytes_eq {p n L : Nat} (hl : outputLimbs p 59546775618553595873668 65536 = L) :
    outputBytes p n 59546775618553595873668 65536 = 8 * (L * n) := by
  unfold outputBytes; rw [hl, Nat.mul_assoc, Nat.mul_comm n L]

private theorem outputBase_eq {p n : Nat} (iw : inputLimbs p = 1) :
    riscvDimensionOutputBase p n = DIMENSION_INPUT_BASE + 8 * (1 + n * n) := by
  unfold riscvDimensionOutputBase; rw [inputBytes_eq iw]

/-! ## Twelve-bit immediate plumbing -/

private theorem word_mod_eq {a b : Nat} (h : a % 2 ^ 64 = b % 2 ^ 64) : word a = word b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h]

private theorem imm12_wrap (d : Nat) : BitVec.ofNat 12 (4096 + d) = BitVec.ofNat 12 d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem signExtend12_small {m : Nat} (h : m < 2048) :
    signExtend12 (BitVec.ofNat 12 m) = word m := by
  have hm : (BitVec.ofNat 12 m).toNat = m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 m).msb = false := by
    rw [BitVec.msb_eq_decide, hm]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12, BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hm,
    BitVec.toNat_ofNat]

private theorem signExtend12_neg {c : Nat} (hc : 0 < c) (hc' : c ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - c)) = word (2 ^ 64 - c) := by
  have hm : (BitVec.ofNat 12 (4096 - c)).toNat = 4096 - c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 (4096 - c)).msb = true := by
    rw [BitVec.msb_eq_decide, hm]
    simp only [decide_eq_true_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12, BitVec.toNat_signExtend, hmsb, ite_eq_left rfl, BitVec.toNat_setWidth, hm,
    BitVec.toNat_ofNat]
  omega

private theorem back_offset {b c : Nat} (hc : 0 < c) (hc' : c ≤ 2048) (hcb : c ≤ b) :
    word b + signExtend12 (BitVec.ofNat 12 (4096 - c)) = word (b - c) := by
  rw [signExtend12_neg hc hc', ← BitVec.ofNat_add]
  apply word_mod_eq
  omega

private theorem fwd_offset {b d : Nat} (hd : d < 2048) :
    word b + signExtend12 (BitVec.ofNat 12 (4096 + d)) = word (b + d) := by
  rw [imm12_wrap, signExtend12_small hd, ← BitVec.ofNat_add]

/-! ## Permitted accesses -/

private structure Access (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < 159, regions.permits image (word (source n i)).toNat 8 false = true
  low : ∀ i < 159, regions.permits image (word (destination n 2 i)).toNat 8 true = true
  high : ∀ i < 159, regions.permits image (word (destination n 2 i + 8)).toNat 8 true = true

/-! ## Machine-state plumbing -/

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem dest_ne {n i j : Nat} (dims : n ≤ 159) (hi : i ≤ 158) (hj : j ≤ 158) (h : i ≠ j) :
    word (destination n 2 i) ≠ word (destination n 2 j) ∧
      word (destination n 2 i) ≠ word (destination n 2 j + 8) ∧
      word (destination n 2 i + 8) ≠ word (destination n 2 j) ∧
      word (destination n 2 i + 8) ≠ word (destination n 2 j + 8) := by
  have hbi := destination_bound (n := n) (L := 2) (i := i) dims (by omega) (by omega)
  have hbj := destination_bound (n := n) (L := 2) (i := j) dims (by omega) (by omega)
  have ei := destination_val n i
  have ej := destination_val n j
  unfold MEMORY_BYTES at hbi hbj
  exact ⟨encoded_ne (by omega) (by omega) (by omega),
    encoded_ne (by omega) (by omega) (by omega),
    encoded_ne (by omega) (by omega) (by omega),
    encoded_ne (by omega) (by omega) (by omega)⟩

private theorem read_write_separate {n L i j : Nat} (dims : n ≤ 159) (hL : L ≤ 2) (hi : i < n)
    (hj : j ≤ 158) :
    word (source n i) ≠ word (destination n L j) ∧
      word (source n i) ≠ word (destination n L j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hL hi hj
  unfold MEMORY_BYTES at h64
  exact ⟨encoded_ne (by omega) (by omega) (by omega), encoded_ne (by omega) (by omega) (by omega)⟩

private theorem setPC_getReg (s : State) (v : Word) (r : Reg) :
    (s.setPC v).getReg r = s.getReg r := by
  cases r <;> rfl

private theorem branch_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem beq_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem beq_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem branch_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem shift_word5 (n : Nat) : word n <<< 5 = word (32 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 32 = word (32 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem pc_step (m : Nat) : word m + 4 = word (m + 4) := by
  rw [show (4 : BitVec 64) = word 4 from rfl, ← BitVec.ofNat_add]

private theorem word_eq_zero {m : Nat} (h : m < 2 ^ 64) : word m = 0 ↔ m = 0 := by
  constructor
  · intro hm
    have h0 := congrArg BitVec.toNat hm
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at h0
    simpa using h0
  · rintro rfl; rfl

private theorem word_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    ¬ (word a = word b) := encoded_ne ha hb h

/-! ## Register preservation, via `MachineState.getReg_setReg_ne` only (PLAYBOOK P79). -/

private theorem addi_other (st : State) (rd rs1 r : Reg) (imm : BitVec 12) (h : rd ≠ r) :
    (execInstrBr st (.ADDI rd rs1 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem addi_set (st : State) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr st (.ADDI rd rs1 imm)).getReg rd = st.getReg rs1 + signExtend12 imm := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem addi_mem (st : State) (rd rs1 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr st (.ADDI rd rs1 imm)).getMem a = st.getMem a := by
  dsimp only [execInstrBr]
  cases rd <;> rfl

private theorem addi_pc (st : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr st (.ADDI rd rs1 imm)).pc = st.pc + 4 := by
  dsimp only [execInstrBr]
  cases rd <;> rfl

private theorem slli_other (st : State) (rd rs1 r : Reg) (sh : BitVec 6) (h : rd ≠ r) :
    (execInstrBr st (.SLLI rd rs1 sh)).getReg r = st.getReg r := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem slli_set (st : State) (rd rs1 : Reg) (sh : BitVec 6) (h : rd ≠ .x0) :
    (execInstrBr st (.SLLI rd rs1 sh)).getReg rd = st.getReg rs1 <<< sh.toNat := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem slli_mem (st : State) (rd rs1 : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr st (.SLLI rd rs1 sh)).getMem a = st.getMem a := by
  dsimp only [execInstrBr]
  cases rd <;> rfl

private theorem slli_pc (st : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr st (.SLLI rd rs1 sh)).pc = st.pc + 4 := by
  dsimp only [execInstrBr]
  cases rd <;> rfl

private theorem add_other (st : State) (rd rs1 rs2 r : Reg) (h : rd ≠ r) :
    (execInstrBr st (.ADD rd rs1 rs2)).getReg r = st.getReg r := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem ld_other (st : State) (rd rs1 r : Reg) (imm : BitVec 12) (h : rd ≠ r) :
    (execInstrBr st (.LD rd rs1 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem srai_other (st : State) (rd rs1 r : Reg) (sh : BitVec 6) (h : rd ≠ r) :
    (execInstrBr st (.SRAI rd rs1 sh)).getReg r = st.getReg r := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]

private theorem sd_regs (st : State) (rs1 rs2 r : Reg) (imm : BitVec 12) :
    (execInstrBr st (.SD rs1 rs2 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr]
  rw [MachineState.getReg_setPC]
  rfl
/-! ## The row invariant

`walked` counts the rows the input pointer has advanced past; `bias` is the constant byte
displacement the peeled bodies' `addi a0, a0, 2040` adds to it (zero on the generic path, and
NOT a whole number of rows at this dimension, which is why it is a separate parameter).
`x11`, `x15` and `x17` are the three store bases: the output pointer, the scratch pointer
`a1 + 16k`, and `a1 + 2040`.  None of the three is ever written after the prologue. -/

private structure Rows (n walked bias : Nat) (stride : Word) (done : Nat → Prop)
    (input : Fin n → Word) (s : State) : Prop where
  halt : s.getReg .x5 = 1
  stride : s.getReg .x6 = stride
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + bias + 8 * (n * walked))
  dst : s.getReg .x11 = word (destination n 2 0)
  cnt : s.getReg .x12 = word n
  sc : s.getReg .x15 = word (destination n 2 n)
  aux : s.getReg .x17 = word (destination n 2 0 + 2040)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, done i.val → s.getMem (word (destination n 2 i.val)) = input i
  highs : ∀ i : Fin n, done i.val →
    s.getMem (word (destination n 2 i.val + 8)) = BitVec.sshiftRight (input i) 63

private theorem Rows.weaken {n walked bias : Nat} {st : Word} {P Q : Nat → Prop}
    {input : Fin n → Word} {s : State} (row : Rows n walked bias st P input s)
    (h : ∀ m, Q m → P m) : Rows n walked bias st Q input s :=
  ⟨row.halt, row.stride, row.src, row.dst, row.cnt, row.sc, row.aux, row.inputs,
    fun i hq => row.lows i (h _ hq), fun i hq => row.highs i (h _ hq)⟩

/-! ## The three store-offset lemmas, one per base register -/

/-- Rows 0 … 127 store off the output pointer at `16 * index`, which fits a 12-bit immediate
(`16 * 127 + 8 = 2040`). -/
private theorem store_offsets {n index : Nat} {s : State}
    (h : s.getReg .x11 = word (destination n 2 0)) (hi : index ≤ 127) :
    s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * index)) =
        word (destination n 2 index) ∧
      s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * index + 8)) =
        word (destination n 2 index + 8) := by
  constructor
  · rw [h, signExtend12_small (show 16 * index < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega
  · rw [h, signExtend12_small (show 16 * index + 8 < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega

/-- The generic chain's slots 128 … 156 store off `a7 = a1 + 2040` at `16 * index - 2040`. -/
private theorem aux_offsets {n index : Nat} {s : State}
    (h : s.getReg .x17 = word (destination n 2 0 + 2040)) (hlo : 128 ≤ index) (hhi : index ≤ 156) :
    s.getReg .x17 + signExtend12 (BitVec.ofNat 12 (16 * index - 2040)) =
        word (destination n 2 index) ∧
      s.getReg .x17 + signExtend12 (BitVec.ofNat 12 (16 * index - 2040 + 8)) =
        word (destination n 2 index + 8) := by
  constructor
  · rw [h, signExtend12_small (show 16 * index - 2040 < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega
  · rw [h, signExtend12_small (show 16 * index - 2040 + 8 < 2048 by omega), ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega

/-- The peeled bodies' rows `k - q` for `0 < q ≤ 128` store off `a5 = a1 + 16k` at the NEGATIVE
immediate `-16q`. -/
private theorem scratch_offsets {n index q : Nat} {s : State}
    (h : s.getReg .x15 = word (destination n 2 n)) (hq : 0 < q) (hq' : q ≤ 128)
    (hidx : index + q = n) (dims : n ≤ 159) :
    s.getReg .x15 + signExtend12 (BitVec.ofNat 12 (4096 - 16 * q)) =
        word (destination n 2 index) ∧
      s.getReg .x15 + signExtend12 (BitVec.ofNat 12 (4096 - (16 * q - 8))) =
        word (destination n 2 index + 8) := by
  have hbase : destination n 2 n = DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * n := by
    unfold destination; omega
  have hval : destination n 2 index = DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * index := by
    unfold destination; omega
  constructor
  · rw [h, hbase, back_offset (by omega) (by omega)
      (show 16 * q ≤ DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * n by
        unfold DIMENSION_INPUT_BASE; omega), hval]
    apply congrArg word
    omega
  · rw [h, hbase, back_offset (by omega) (by omega)
      (show 16 * q - 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * n by
        unfold DIMENSION_INPUT_BASE; omega), hval]
    apply congrArg word
    omega

/-! ## Load-offset lemmas -/

/-- The `8(a0)` load offset reaches exactly the row the unbiased input pointer sits on. -/
private theorem walked_load {n walked : Nat} {s : State}
    (h : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 0 + 8 * (n * walked))) :
    s.getReg .x10 + signExtend12 8 = word (source n walked) := by
  rw [h, show signExtend12 (8 : BitVec 12) = word 8 from rfl, ← BitVec.ofNat_add]
  apply congrArg word
  unfold source
  omega

/-- One row of a four-row window off the BIASED pointer: the pointer sits at
`IB + 2040 + 8*n*v` and row `v + j` is read at the signed offset `8 + 8*n*j - 2040`, written as
the single Nat expression `4096 + (8 + 8*(n*j)) - 2040`. -/
private theorem bias_load {n v j idx : Nat} {s : State} (dims : n ≤ 159)
    (hj : j < 4) (hidx : idx = v + j)
    (h : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 2040 + 8 * (n * v))) :
    s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (4096 + (8 + 8 * (n * j)) - 2040))
      = word (source n idx) := by
  have hmono : n * j ≤ n * 3 := Nat.mul_le_mul_left n (by omega)
  have hn3 : n * 3 ≤ 477 := by omega
  have hsrc : source n idx = DIMENSION_INPUT_BASE + 8 + 8 * (n * idx) := by
    unfold source; ring
  have hsplit : n * idx = n * v + n * j := by rw [hidx, Nat.mul_add]
  rcases Nat.lt_or_ge (8 + 8 * (n * j)) 2040 with hlo | hhi
  · have hwrap : 4096 + (8 + 8 * (n * j)) - 2040 = 4096 - (2040 - (8 + 8 * (n * j))) := by omega
    rw [h, hwrap, back_offset (by omega) (by omega)
      (by unfold DIMENSION_INPUT_BASE; omega), hsrc]
    apply congrArg word
    omega
  · have hwrap : 4096 + (8 + 8 * (n * j)) - 2040 = 4096 + ((8 + 8 * (n * j)) - 2040) := by omega
    rw [h, hwrap, fwd_offset (by omega), hsrc]
    apply congrArg word
    omega

/-! ## Single-instruction steps that move the invariant -/

/-- `add a0, a0, x6` advances the input pointer by `d` rows when `x6` holds `8 * (n * d)`. -/
private theorem row_bump {n walked bias d j : Nat} {st : Word} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions}
    (hstep : st = word (8 * (n * d)))
    (c4 : (image.code[j]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n walked bias st done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧
      Rows n (walked + d) bias st done input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.ADD .x10 .x10 .x6)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1
  have advance : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADD .x10 .x10 .x6)) hj pc c4) rfl rfl
  have memSame (a : Word) : next.getMem a = s.getMem a := rfl
  refine ⟨next, advance, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, hstep, ← BitVec.ofNat_add]; apply congrArg word; ring
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x12 = _; exact row.cnt
  · change s.getReg .x15 = _; exact row.sc
  · change s.getReg .x17 = _; exact row.aux
  · intro i; rw [memSame]; exact row.inputs i
  · intro i hd; rw [memSame]; exact row.lows i hd
  · intro i hd; rw [memSame]; exact row.highs i hd

/-- `slli x6, a2, 5` loads the four-row window bump `32k`. -/
private theorem set_stride {n walked bias j : Nat} {st : Word} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions}
    (c : (image.code[j]?).bind decodeInstruction = some (.base (.SLLI .x6 .x12 5)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n walked bias st done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧
      Rows n walked bias (word (32 * n)) done input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.SLLI .x6 .x12 5)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    rw [slli_pc, pc, pc_step]; congr 1
  have e : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.SLLI .x6 .x12 5)) hj pc c) rfl rfl
  refine ⟨next, e, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · rw [slli_other s .x6 .x12 .x5 5 (by decide)]; exact row.halt
  · rw [slli_set s .x6 .x12 5 (by decide), show (5 : BitVec 6).toNat = 5 from rfl, row.cnt,
      shift_word5]
  · rw [slli_other s .x6 .x12 .x10 5 (by decide)]; exact row.src
  · rw [slli_other s .x6 .x12 .x11 5 (by decide)]; exact row.dst
  · rw [slli_other s .x6 .x12 .x12 5 (by decide)]; exact row.cnt
  · rw [slli_other s .x6 .x12 .x15 5 (by decide)]; exact row.sc
  · rw [slli_other s .x6 .x12 .x17 5 (by decide)]; exact row.aux
  · intro i; rw [slli_mem s .x6 .x12 5]; exact row.inputs i
  · intro i hd; rw [slli_mem s .x6 .x12 5]; exact row.lows i hd
  · intro i hd; rw [slli_mem s .x6 .x12 5]; exact row.highs i hd

/-- `addi a0, a0, 2040` installs the peeled bodies' window-0 pointer bias. -/
private theorem set_bias {n walked j : Nat} {st : Word} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions}
    (c : (image.code[j]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 2040)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n walked 0 st done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧
      Rows n walked 2040 st done input next ∧
      next.pc = word (4096 + 4 * (j + 1)) := by
  let next := execInstrBr s (.ADDI .x10 .x10 2040)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    rw [addi_pc, pc, pc_step]; congr 1
  have e : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADDI .x10 .x10 2040)) hj pc c) rfl rfl
  refine ⟨next, e, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, at1⟩
  · rw [addi_other s .x10 .x10 .x5 2040 (by decide)]; exact row.halt
  · rw [addi_other s .x10 .x10 .x6 2040 (by decide)]; exact row.stride
  · rw [addi_set s .x10 .x10 2040 (by decide), row.src,
      show signExtend12 (2040 : BitVec 12) = word 2040 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; omega
  · rw [addi_other s .x10 .x10 .x11 2040 (by decide)]; exact row.dst
  · rw [addi_other s .x10 .x10 .x12 2040 (by decide)]; exact row.cnt
  · rw [addi_other s .x10 .x10 .x15 2040 (by decide)]; exact row.sc
  · rw [addi_other s .x10 .x10 .x17 2040 (by decide)]; exact row.aux
  · intro i; rw [addi_mem s .x10 .x10 2040]; exact row.inputs i
  · intro i hd; rw [addi_mem s .x10 .x10 2040]; exact row.lows i hd
  · intro i hd; rw [addi_mem s .x10 .x10 2040]; exact row.highs i hd

/-- `addi a0, x0, 0` writes the exit status; the HALT selector is already in `x5`. -/
private theorem set_status {n walked bias j : Nat} {st : Word} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions}
    (c : (image.code[j]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n walked bias st done input s) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧
      next.pc = word (4096 + 4 * (j + 1)) ∧ next.getReg .x5 = 1 ∧ next.getReg .x10 = 0 ∧
      (∀ a : Word, next.getMem a = s.getMem a) := by
  let next := execInstrBr s (.ADDI .x10 .x0 0)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    rw [addi_pc, pc, pc_step]; congr 1
  have e : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADDI .x10 .x0 0)) hj pc c) rfl rfl
  refine ⟨next, e, at1, ?_, ?_, fun a => addi_mem s .x10 .x0 0 a⟩
  · rw [addi_other s .x10 .x0 .x5 0 (by decide)]; exact row.halt
  · rw [addi_set s .x10 .x0 0 (by decide), show s.getReg .x0 = (0 : Word) from rfl]
    decide

/-- `addi t0, a6, 1` sets the HALT selector on the `k = 159` fast path, which skipped the
prologue's `addi t0, a4, -1`.  It is legitimate exactly because `a6 = 0` there. -/
private theorem set_halt {j : Nat} {s : State} {regions : MemoryRegions}
    (c : (image.code[j]?).bind decodeInstruction = some (.base (.ADDI .x5 .x16 1)))
    (hj : j < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j)) (hzero : s.getReg .x16 = 0) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ next.pc = word (4096 + 4 * (j + 1)) ∧
      next.getReg .x5 = 1 ∧ (∀ r : Reg, r ≠ .x5 → next.getReg r = s.getReg r) ∧
      (∀ a : Word, next.getMem a = s.getMem a) := by
  let next := execInstrBr s (.ADDI .x5 .x16 1)
  have at1 : next.pc = word (4096 + 4 * (j + 1)) := by
    rw [addi_pc, pc, pc_step]; congr 1
  have e : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s j (.base (.ADDI .x5 .x16 1)) hj pc c) rfl rfl
  refine ⟨next, e, at1, ?_, fun r hr => addi_other s .x5 .x16 r 1 (fun h => hr h.symm),
    fun a => addi_mem s .x5 .x16 1 a⟩
  rw [addi_set s .x5 .x16 1 (by decide), hzero]
  decide
set_option maxHeartbeats 2000000 in
/-- The four-instruction body of one row at code offset `j`, storing through `.x11`. -/
private theorem row_body_a1 {n walked bias idx j : Nat} {st : Word} {base : Reg}
    {loadImm low high : BitVec 12} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions} (acc : Access n regions)
    (dims : n ≤ 159) (hi : idx < 159)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 base loadImm)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x7 low)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x28 high)))
    (hj : j + 3 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (hload : s.getReg base + signExtend12 loadImm = word (source n idx))
    (hlow : s.getReg .x11 + signExtend12 low = word (destination n 2 idx))
    (hhigh : s.getReg .x11 + signExtend12 high = word (destination n 2 idx + 8))
    (row : Rows n walked bias st done input s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧
      Rows n walked bias st (fun m => done m ∨ m = idx) input next ∧
      next.pc = word (4096 + 4 * (j + 4)) := by
  have hle : idx ≤ 158 := by omega
  let s1 := execInstrBr s (.LD .x7 base loadImm)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 low)
  let next := execInstrBr s3 (.SD .x11 .x28 high)

  have at1 : s1.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : s2.pc = word (4096 + 4 * (j + 2)) := by
    change s1.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : s3.pc = word (4096 + 4 * (j + 3)) := by
    change s2.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have at4 : next.pc = word (4096 + 4 * (j + 4)) := by
    change s3.pc + 4 = _; rw [at3, pc_step]; congr 1 <;> omega

  have inMemory := destination_bound (n := n) (L := 2) (i := idx) dims (by omega) (by omega)
  have inMem64 : destination n 2 idx + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg base + signExtend12 loadImm) 8 = true := by
    rw [hload]; exact access_word (source_bound dims hle) (source_aligned n idx)
  have lowAddr : s2.getReg .x11 + signExtend12 low = word (destination n 2 idx) := hlow
  have highAddr : s3.getReg .x11 + signExtend12 high = word (destination n 2 idx + 8) := hhigh
  have storeLowOK : accessValid (s2.getReg .x11 + signExtend12 low) 8 = true := by
    rw [lowAddr]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have storeHighOK : accessValid (s3.getReg .x11 + signExtend12 high) 8 = true := by
    rw [highAddr]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n 2 idx
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n idx)) := by
    change s.getMem (s.getReg base + signExtend12 loadImm) = _
    rw [hload]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 base loadImm)) (by omega)
      pc c0)
    · change regions.permits image (s.getReg base + signExtend12 loadImm).toNat 8 false = true
      rw [hload]; exact acc.load idx hi
    change (if accessValid (s.getReg base + signExtend12 loadImm) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 (j + 2) (.base (.SD .x11 .x7 low)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x11 + signExtend12 low).toNat 8 true = true
      rw [lowAddr]; exact acc.low idx hi
    change (if accessValid (s2.getReg .x11 + signExtend12 low) 8 then some s3 else none) = _
    rw [storeLowOK]; rfl
  have storeHigh : GuardedRuns regions image s3 next 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 (j + 3) (.base (.SD .x11 .x28 high)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x11 + signExtend12 high).toNat 8 true = true
      rw [highAddr]; exact acc.high idx hi
    change (if accessValid (s3.getReg .x11 + signExtend12 high) 8 then some next else none) = _
    rw [storeHighOK]; rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh, ?_, at4⟩

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 2 idx + 8) then
        BitVec.sshiftRight (s.getMem (word (source n idx))) 63
      else if a = word (destination n 2 idx) then s.getMem (word (source n idx))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x11 + signExtend12 high) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, highAddr]
    have hsign : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n idx))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [hsign]
    change (if a = word (destination n 2 idx + 8) then _ else
      (s2.setMem (s2.getReg .x11 + signExtend12 low) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, lowAddr, show s2.getReg .x7 = s.getMem (word (source n idx)) from loaded]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 = _; exact row.src
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x12 = _; exact row.cnt
  · change s.getReg .x15 = _; exact row.sc
  · change s.getReg .x17 = _; exact row.aux
  · intro i
    have sep := read_write_separate (L := 2) dims (by omega) i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      have ne : word (destination n 2 i.val) ≠ word (destination n 2 i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨ne2, ne1, _, _⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i hd]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨_, _, ne2, ne1⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i hd]

set_option maxHeartbeats 2000000 in
/-- The four-instruction body of one row at code offset `j`, storing through `.x15`. -/
private theorem row_body_a5 {n walked bias idx j : Nat} {st : Word} {base : Reg}
    {loadImm low high : BitVec 12} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions} (acc : Access n regions)
    (dims : n ≤ 159) (hi : idx < 159)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 base loadImm)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x15 .x7 low)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x15 .x28 high)))
    (hj : j + 3 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (hload : s.getReg base + signExtend12 loadImm = word (source n idx))
    (hlow : s.getReg .x15 + signExtend12 low = word (destination n 2 idx))
    (hhigh : s.getReg .x15 + signExtend12 high = word (destination n 2 idx + 8))
    (row : Rows n walked bias st done input s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧
      Rows n walked bias st (fun m => done m ∨ m = idx) input next ∧
      next.pc = word (4096 + 4 * (j + 4)) := by
  have hle : idx ≤ 158 := by omega
  let s1 := execInstrBr s (.LD .x7 base loadImm)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x15 .x7 low)
  let next := execInstrBr s3 (.SD .x15 .x28 high)

  have at1 : s1.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : s2.pc = word (4096 + 4 * (j + 2)) := by
    change s1.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : s3.pc = word (4096 + 4 * (j + 3)) := by
    change s2.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have at4 : next.pc = word (4096 + 4 * (j + 4)) := by
    change s3.pc + 4 = _; rw [at3, pc_step]; congr 1 <;> omega

  have inMemory := destination_bound (n := n) (L := 2) (i := idx) dims (by omega) (by omega)
  have inMem64 : destination n 2 idx + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg base + signExtend12 loadImm) 8 = true := by
    rw [hload]; exact access_word (source_bound dims hle) (source_aligned n idx)
  have lowAddr : s2.getReg .x15 + signExtend12 low = word (destination n 2 idx) := hlow
  have highAddr : s3.getReg .x15 + signExtend12 high = word (destination n 2 idx + 8) := hhigh
  have storeLowOK : accessValid (s2.getReg .x15 + signExtend12 low) 8 = true := by
    rw [lowAddr]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have storeHighOK : accessValid (s3.getReg .x15 + signExtend12 high) 8 = true := by
    rw [highAddr]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n 2 idx
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n idx)) := by
    change s.getMem (s.getReg base + signExtend12 loadImm) = _
    rw [hload]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 base loadImm)) (by omega)
      pc c0)
    · change regions.permits image (s.getReg base + signExtend12 loadImm).toNat 8 false = true
      rw [hload]; exact acc.load idx hi
    change (if accessValid (s.getReg base + signExtend12 loadImm) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 (j + 2) (.base (.SD .x15 .x7 low)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x15 + signExtend12 low).toNat 8 true = true
      rw [lowAddr]; exact acc.low idx hi
    change (if accessValid (s2.getReg .x15 + signExtend12 low) 8 then some s3 else none) = _
    rw [storeLowOK]; rfl
  have storeHigh : GuardedRuns regions image s3 next 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 (j + 3) (.base (.SD .x15 .x28 high)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x15 + signExtend12 high).toNat 8 true = true
      rw [highAddr]; exact acc.high idx hi
    change (if accessValid (s3.getReg .x15 + signExtend12 high) 8 then some next else none) = _
    rw [storeHighOK]; rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh, ?_, at4⟩

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 2 idx + 8) then
        BitVec.sshiftRight (s.getMem (word (source n idx))) 63
      else if a = word (destination n 2 idx) then s.getMem (word (source n idx))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x15 + signExtend12 high) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, highAddr]
    have hsign : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n idx))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [hsign]
    change (if a = word (destination n 2 idx + 8) then _ else
      (s2.setMem (s2.getReg .x15 + signExtend12 low) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, lowAddr, show s2.getReg .x7 = s.getMem (word (source n idx)) from loaded]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 = _; exact row.src
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x12 = _; exact row.cnt
  · change s.getReg .x15 = _; exact row.sc
  · change s.getReg .x17 = _; exact row.aux
  · intro i
    have sep := read_write_separate (L := 2) dims (by omega) i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      have ne : word (destination n 2 i.val) ≠ word (destination n 2 i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨ne2, ne1, _, _⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i hd]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨_, _, ne2, ne1⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i hd]

set_option maxHeartbeats 2000000 in
/-- The four-instruction body of one row at code offset `j`, storing through `.x17`. -/
private theorem row_body_a7 {n walked bias idx j : Nat} {st : Word} {base : Reg}
    {loadImm low high : BitVec 12} {done : Nat → Prop}
    {input : Fin n → Word} {s : State} {regions : MemoryRegions} (acc : Access n regions)
    (dims : n ≤ 159) (hi : idx < 159)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 base loadImm)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x17 .x7 low)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x17 .x28 high)))
    (hj : j + 3 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (hload : s.getReg base + signExtend12 loadImm = word (source n idx))
    (hlow : s.getReg .x17 + signExtend12 low = word (destination n 2 idx))
    (hhigh : s.getReg .x17 + signExtend12 high = word (destination n 2 idx + 8))
    (row : Rows n walked bias st done input s) :
    ∃ next, GuardedRuns regions image s next 4 4 ∧
      Rows n walked bias st (fun m => done m ∨ m = idx) input next ∧
      next.pc = word (4096 + 4 * (j + 4)) := by
  have hle : idx ≤ 158 := by omega
  let s1 := execInstrBr s (.LD .x7 base loadImm)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x17 .x7 low)
  let next := execInstrBr s3 (.SD .x17 .x28 high)

  have at1 : s1.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : s2.pc = word (4096 + 4 * (j + 2)) := by
    change s1.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : s3.pc = word (4096 + 4 * (j + 3)) := by
    change s2.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have at4 : next.pc = word (4096 + 4 * (j + 4)) := by
    change s3.pc + 4 = _; rw [at3, pc_step]; congr 1 <;> omega

  have inMemory := destination_bound (n := n) (L := 2) (i := idx) dims (by omega) (by omega)
  have inMem64 : destination n 2 idx + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg base + signExtend12 loadImm) 8 = true := by
    rw [hload]; exact access_word (source_bound dims hle) (source_aligned n idx)
  have lowAddr : s2.getReg .x17 + signExtend12 low = word (destination n 2 idx) := hlow
  have highAddr : s3.getReg .x17 + signExtend12 high = word (destination n 2 idx + 8) := hhigh
  have storeLowOK : accessValid (s2.getReg .x17 + signExtend12 low) 8 = true := by
    rw [lowAddr]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have storeHighOK : accessValid (s3.getReg .x17 + signExtend12 high) 8 = true := by
    rw [highAddr]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n 2 idx
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n idx)) := by
    change s.getMem (s.getReg base + signExtend12 loadImm) = _
    rw [hload]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 base loadImm)) (by omega)
      pc c0)
    · change regions.permits image (s.getReg base + signExtend12 loadImm).toNat 8 false = true
      rw [hload]; exact acc.load idx hi
    change (if accessValid (s.getReg base + signExtend12 loadImm) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 (j + 2) (.base (.SD .x17 .x7 low)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x17 + signExtend12 low).toNat 8 true = true
      rw [lowAddr]; exact acc.low idx hi
    change (if accessValid (s2.getReg .x17 + signExtend12 low) 8 then some s3 else none) = _
    rw [storeLowOK]; rfl
  have storeHigh : GuardedRuns regions image s3 next 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 (j + 3) (.base (.SD .x17 .x28 high)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x17 + signExtend12 high).toNat 8 true = true
      rw [highAddr]; exact acc.high idx hi
    change (if accessValid (s3.getReg .x17 + signExtend12 high) 8 then some next else none) = _
    rw [storeHighOK]; rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh, ?_, at4⟩

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 2 idx + 8) then
        BitVec.sshiftRight (s.getMem (word (source n idx))) 63
      else if a = word (destination n 2 idx) then s.getMem (word (source n idx))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x17 + signExtend12 high) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, highAddr]
    have hsign : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n idx))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [hsign]
    change (if a = word (destination n 2 idx + 8) then _ else
      (s2.setMem (s2.getReg .x17 + signExtend12 low) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, lowAddr, show s2.getReg .x7 = s.getMem (word (source n idx)) from loaded]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x5 = _; exact row.halt
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 = _; exact row.src
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x12 = _; exact row.cnt
  · change s.getReg .x15 = _; exact row.sc
  · change s.getReg .x17 = _; exact row.aux
  · intro i
    have sep := read_write_separate (L := 2) dims (by omega) i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      have ne : word (destination n 2 i.val) ≠ word (destination n 2 i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨ne2, ne1, _, _⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i hd]
  · intro i hdone
    by_cases same : i.val = idx
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have hd : done i.val := hdone.resolve_right same
      obtain ⟨_, _, ne2, ne1⟩ := dest_ne (n := n) dims (by omega) hle same
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i hd]
/-- The generic chain: one five-instruction slot — load at `8(a0)`, sign word, two stores through
`.x11`, then `add a0, a0, x6` with the RUNTIME stride `x6 = 8k` — iterated by induction. -/
private theorem chain_a1 {n r0 c0 len : Nat} {lowImm highImm : Nat → BitVec 12}
    {st : Word} {done : Nat → Prop} {input : Fin n → Word}
    {start : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 159)
    (hst : st = word (8 * (n * 1)))
    (hrow : r0 + len ≤ 157) (hcode : c0 + 5 * len < 2 ^ 40)
    (fld : ∀ i, i < len →
      (image.code[c0 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (fsr : ∀ i, i < len →
      (image.code[c0 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i, i < len → (image.code[c0 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (lowImm i))))
    (fhi : ∀ i, i < len → (image.code[c0 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x11 .x28 (highImm i))))
    (fad : ∀ i, i < len →
      (image.code[c0 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (haddr : ∀ (i : Nat), i < len → ∀ (s : State) (w : Nat) (sx : Word) (dn : Nat → Prop),
      Rows n w 0 sx dn input s →
      s.getReg .x11 + signExtend12 (lowImm i) = word (destination n 2 (r0 + i)) ∧
        s.getReg .x11 + signExtend12 (highImm i) = word (destination n 2 (r0 + i) + 8))
    (pc : start.pc = word (4096 + 4 * c0)) (initial : Rows n r0 0 st done input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      Rows n (r0 + t) 0 st (fun m => done m ∨ (r0 ≤ m ∧ m < r0 + t)) input finish ∧
      finish.pc = word (4096 + 4 * (c0 + 5 * t)) := by
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, initial.weaken ?_, ?_⟩
    · intro m hm
      rcases hm with h | h
      · exact h
      · exact absurd h.2 (by omega)
    · rw [pc]; try (apply congrArg word; omega)
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨hlow, hhigh⟩ := haddr t (by omega) _ _ _ _ row
    obtain ⟨body, bodyRun, bodyRow, bodyPc⟩ :=
      row_body_a1 acc dims (show r0 + t < 159 by omega) (fld t (by omega)) (fsr t (by omega))
        (flo t (by omega)) (fhi t (by omega)) (by omega) pcMid (walked_load row.src) hlow hhigh row
    obtain ⟨finish, bumpRun, bumpRow, bumpPc⟩ :=
      row_bump (d := 1) hst (fad t (by omega)) (by omega) bodyPc bodyRow
    refine ⟨finish, ?_, ?_, ?_⟩
    · rw [show 5 * (t + 1) = 5 * t + (4 + 1) from by omega]
      exact previous.thenDo (bodyRun.thenDo bumpRun)
    · refine bumpRow.weaken ?_
      intro m hm
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · by_cases he : m = r0 + t
        · exact Or.inr he
        · exact Or.inl (Or.inr ⟨h.1, by omega⟩)
    · rw [bumpPc]; try (apply congrArg word; omega)

/-- The generic chain: one five-instruction slot — load at `8(a0)`, sign word, two stores through
`.x17`, then `add a0, a0, x6` with the RUNTIME stride `x6 = 8k` — iterated by induction. -/
private theorem chain_a7 {n r0 c0 len : Nat} {lowImm highImm : Nat → BitVec 12}
    {st : Word} {done : Nat → Prop} {input : Fin n → Word}
    {start : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 159)
    (hst : st = word (8 * (n * 1)))
    (hrow : r0 + len ≤ 157) (hcode : c0 + 5 * len < 2 ^ 40)
    (fld : ∀ i, i < len →
      (image.code[c0 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (fsr : ∀ i, i < len →
      (image.code[c0 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i, i < len → (image.code[c0 + 5 * i + 2]?).bind decodeInstruction =
      some (.base (.SD .x17 .x7 (lowImm i))))
    (fhi : ∀ i, i < len → (image.code[c0 + 5 * i + 3]?).bind decodeInstruction =
      some (.base (.SD .x17 .x28 (highImm i))))
    (fad : ∀ i, i < len →
      (image.code[c0 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (haddr : ∀ (i : Nat), i < len → ∀ (s : State) (w : Nat) (sx : Word) (dn : Nat → Prop),
      Rows n w 0 sx dn input s →
      s.getReg .x17 + signExtend12 (lowImm i) = word (destination n 2 (r0 + i)) ∧
        s.getReg .x17 + signExtend12 (highImm i) = word (destination n 2 (r0 + i) + 8))
    (pc : start.pc = word (4096 + 4 * c0)) (initial : Rows n r0 0 st done input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      Rows n (r0 + t) 0 st (fun m => done m ∨ (r0 ≤ m ∧ m < r0 + t)) input finish ∧
      finish.pc = word (4096 + 4 * (c0 + 5 * t)) := by
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, initial.weaken ?_, ?_⟩
    · intro m hm
      rcases hm with h | h
      · exact h
      · exact absurd h.2 (by omega)
    · rw [pc]; try (apply congrArg word; omega)
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨hlow, hhigh⟩ := haddr t (by omega) _ _ _ _ row
    obtain ⟨body, bodyRun, bodyRow, bodyPc⟩ :=
      row_body_a7 acc dims (show r0 + t < 159 by omega) (fld t (by omega)) (fsr t (by omega))
        (flo t (by omega)) (fhi t (by omega)) (by omega) pcMid (walked_load row.src) hlow hhigh row
    obtain ⟨finish, bumpRun, bumpRow, bumpPc⟩ :=
      row_bump (d := 1) hst (fad t (by omega)) (by omega) bodyPc bodyRow
    refine ⟨finish, ?_, ?_, ?_⟩
    · rw [show 5 * (t + 1) = 5 * t + (4 + 1) from by omega]
      exact previous.thenDo (bodyRun.thenDo bumpRun)
    · refine bumpRow.weaken ?_
      intro m hm
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · by_cases he : m = r0 + t
        · exact Or.inr he
        · exact Or.inl (Or.inr ⟨h.1, by omega⟩)
    · rw [bumpPc]; try (apply congrArg word; omega)
/-- The peeled bodies' four-row window chain, storing through `.x11`.  One seventeen-word block:
`add a0, a0, x6` with `x6 = 32k`, then four four-word rows at the immediates
`8 + 8k*j - 2040`, `j = 0 … 3`.  Inside block `i` the pointer sits on row `w0 + 4i + 4` and the
rows written are `w0 + 4 + 4i + j`. -/
private theorem wchain_a1 {n cb w0 len : Nat} {lowImm highImm : Nat → Nat → BitVec 12}
    {input : Fin n → Word} {start : State} {regions : MemoryRegions}
    (acc : Access n regions) (dims : n ≤ 159)
    (hrow : w0 + 4 + 4 * len ≤ 159) (hcode : cb + 17 * len < 2 ^ 40)
    (fbp : ∀ i, i < len →
      (image.code[cb + 17 * i]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (fld : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (n * j)) - 2040)))))
    (fsr : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j + 2]?).bind decodeInstruction =
        some (.base (.SD .x11 .x7 (lowImm i j))))
    (fhi : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j + 3]?).bind decodeInstruction =
        some (.base (.SD .x11 .x28 (highImm i j))))
    (haddr : ∀ (i j : Nat), i < len → j < 4 → ∀ (s : State) (w : Nat) (sx : Word) (dn : Nat → Prop),
      Rows n w 2040 sx dn input s →
      s.getReg .x11 + signExtend12 (lowImm i j) = word (destination n 2 (w0 + 4 + 4 * i + j)) ∧
        s.getReg .x11 + signExtend12 (highImm i j) =
          word (destination n 2 (w0 + 4 + 4 * i + j) + 8))
    (pc : start.pc = word (4096 + 4 * cb))
    (initial : Rows n w0 2040 (word (32 * n)) (fun m => m < w0 + 4) input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (17 * t) (17 * t) ∧
      Rows n (w0 + 4 * t) 2040 (word (32 * n)) (fun m => m < w0 + 4 + 4 * t) input finish ∧
      finish.pc = word (4096 + 4 * (cb + 17 * t)) := by
  have hbump : (word (32 * n) : Word) = word (8 * (n * 4)) := by apply congrArg word; ring
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, ?_, ?_⟩
    · exact initial.weaken (by intro m hm; omega)
    · rw [pc]; try (apply congrArg word; omega)
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨b, bRun, bRow, bPc⟩ :=
      row_bump (d := 4) hbump (fbp t (by omega)) (by omega) pcMid row
    obtain ⟨hlo0, hhi0⟩ := haddr t 0 (by omega) (by omega) _ _ _ _ bRow
    obtain ⟨w0s, w0Run, w0Row, w0Pc⟩ :=
      row_body_a1 acc dims (show w0 + 4 + 4 * t + 0 < 159 by omega)
        (fld t 0 (by omega) (by omega)) (fsr t 0 (by omega) (by omega))
        (flo t 0 (by omega) (by omega)) (fhi t 0 (by omega) (by omega)) (by omega)
        (show b.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 0)) from by
          rw [bPc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 0) dims (by omega) (by omega)
          bRow.src) hlo0 hhi0 bRow
    obtain ⟨hlo1, hhi1⟩ := haddr t 1 (by omega) (by omega) _ _ _ _ w0Row
    obtain ⟨w1s, w1Run, w1Row, w1Pc⟩ :=
      row_body_a1 acc dims (show w0 + 4 + 4 * t + 1 < 159 by omega)
        (fld t 1 (by omega) (by omega)) (fsr t 1 (by omega) (by omega))
        (flo t 1 (by omega) (by omega)) (fhi t 1 (by omega) (by omega)) (by omega)
        (show w0s.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 1)) from by
          rw [w0Pc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 1) dims (by omega) (by omega)
          w0Row.src) hlo1 hhi1 w0Row
    obtain ⟨hlo2, hhi2⟩ := haddr t 2 (by omega) (by omega) _ _ _ _ w1Row
    obtain ⟨w2s, w2Run, w2Row, w2Pc⟩ :=
      row_body_a1 acc dims (show w0 + 4 + 4 * t + 2 < 159 by omega)
        (fld t 2 (by omega) (by omega)) (fsr t 2 (by omega) (by omega))
        (flo t 2 (by omega) (by omega)) (fhi t 2 (by omega) (by omega)) (by omega)
        (show w1s.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 2)) from by
          rw [w1Pc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 2) dims (by omega) (by omega)
          w1Row.src) hlo2 hhi2 w1Row
    obtain ⟨hlo3, hhi3⟩ := haddr t 3 (by omega) (by omega) _ _ _ _ w2Row
    obtain ⟨w3s, w3Run, w3Row, w3Pc⟩ :=
      row_body_a1 acc dims (show w0 + 4 + 4 * t + 3 < 159 by omega)
        (fld t 3 (by omega) (by omega)) (fsr t 3 (by omega) (by omega))
        (flo t 3 (by omega) (by omega)) (fhi t 3 (by omega) (by omega)) (by omega)
        (show w2s.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 3)) from by
          rw [w2Pc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 3) dims (by omega) (by omega)
          w2Row.src) hlo3 hhi3 w2Row
    refine ⟨w3s, ?_, ?_, ?_⟩
    · rw [show 17 * (t + 1) = 17 * t + (1 + (4 + (4 + (4 + 4)))) from by omega]
      exact previous.thenDo (bRun.thenDo (w0Run.thenDo (w1Run.thenDo (w2Run.thenDo w3Run))))
    · have hw : w0 + 4 * (t + 1) = w0 + 4 * t + 4 := by omega
      rw [hw]
      refine w3Row.weaken ?_
      intro m hm
      omega
    · rw [w3Pc]; try (apply congrArg word; omega)

/-- The peeled bodies' four-row window chain, storing through `.x15`.  One seventeen-word block:
`add a0, a0, x6` with `x6 = 32k`, then four four-word rows at the immediates
`8 + 8k*j - 2040`, `j = 0 … 3`.  Inside block `i` the pointer sits on row `w0 + 4i + 4` and the
rows written are `w0 + 4 + 4i + j`. -/
private theorem wchain_a5 {n cb w0 len : Nat} {lowImm highImm : Nat → Nat → BitVec 12}
    {input : Fin n → Word} {start : State} {regions : MemoryRegions}
    (acc : Access n regions) (dims : n ≤ 159)
    (hrow : w0 + 4 + 4 * len ≤ 159) (hcode : cb + 17 * len < 2 ^ 40)
    (fbp : ∀ i, i < len →
      (image.code[cb + 17 * i]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (fld : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j]?).bind decodeInstruction =
        some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (4096 + (8 + 8 * (n * j)) - 2040)))))
    (fsr : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j + 1]?).bind decodeInstruction =
        some (.base (.SRAI .x28 .x7 63)))
    (flo : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j + 2]?).bind decodeInstruction =
        some (.base (.SD .x15 .x7 (lowImm i j))))
    (fhi : ∀ i j, i < len → j < 4 →
      (image.code[cb + 1 + 17 * i + 4 * j + 3]?).bind decodeInstruction =
        some (.base (.SD .x15 .x28 (highImm i j))))
    (haddr : ∀ (i j : Nat), i < len → j < 4 → ∀ (s : State) (w : Nat) (sx : Word) (dn : Nat → Prop),
      Rows n w 2040 sx dn input s →
      s.getReg .x15 + signExtend12 (lowImm i j) = word (destination n 2 (w0 + 4 + 4 * i + j)) ∧
        s.getReg .x15 + signExtend12 (highImm i j) =
          word (destination n 2 (w0 + 4 + 4 * i + j) + 8))
    (pc : start.pc = word (4096 + 4 * cb))
    (initial : Rows n w0 2040 (word (32 * n)) (fun m => m < w0 + 4) input start)
    (t : Nat) (ht : t ≤ len) :
    ∃ finish, GuardedRuns regions image start finish (17 * t) (17 * t) ∧
      Rows n (w0 + 4 * t) 2040 (word (32 * n)) (fun m => m < w0 + 4 + 4 * t) input finish ∧
      finish.pc = word (4096 + 4 * (cb + 17 * t)) := by
  have hbump : (word (32 * n) : Word) = word (8 * (n * 4)) := by apply congrArg word; ring
  induction t with
  | zero =>
    refine ⟨start, GuardedRuns.zero _ _ _, ?_, ?_⟩
    · exact initial.weaken (by intro m hm; omega)
    · rw [pc]; try (apply congrArg word; omega)
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    obtain ⟨b, bRun, bRow, bPc⟩ :=
      row_bump (d := 4) hbump (fbp t (by omega)) (by omega) pcMid row
    obtain ⟨hlo0, hhi0⟩ := haddr t 0 (by omega) (by omega) _ _ _ _ bRow
    obtain ⟨w0s, w0Run, w0Row, w0Pc⟩ :=
      row_body_a5 acc dims (show w0 + 4 + 4 * t + 0 < 159 by omega)
        (fld t 0 (by omega) (by omega)) (fsr t 0 (by omega) (by omega))
        (flo t 0 (by omega) (by omega)) (fhi t 0 (by omega) (by omega)) (by omega)
        (show b.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 0)) from by
          rw [bPc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 0) dims (by omega) (by omega)
          bRow.src) hlo0 hhi0 bRow
    obtain ⟨hlo1, hhi1⟩ := haddr t 1 (by omega) (by omega) _ _ _ _ w0Row
    obtain ⟨w1s, w1Run, w1Row, w1Pc⟩ :=
      row_body_a5 acc dims (show w0 + 4 + 4 * t + 1 < 159 by omega)
        (fld t 1 (by omega) (by omega)) (fsr t 1 (by omega) (by omega))
        (flo t 1 (by omega) (by omega)) (fhi t 1 (by omega) (by omega)) (by omega)
        (show w0s.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 1)) from by
          rw [w0Pc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 1) dims (by omega) (by omega)
          w0Row.src) hlo1 hhi1 w0Row
    obtain ⟨hlo2, hhi2⟩ := haddr t 2 (by omega) (by omega) _ _ _ _ w1Row
    obtain ⟨w2s, w2Run, w2Row, w2Pc⟩ :=
      row_body_a5 acc dims (show w0 + 4 + 4 * t + 2 < 159 by omega)
        (fld t 2 (by omega) (by omega)) (fsr t 2 (by omega) (by omega))
        (flo t 2 (by omega) (by omega)) (fhi t 2 (by omega) (by omega)) (by omega)
        (show w1s.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 2)) from by
          rw [w1Pc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 2) dims (by omega) (by omega)
          w1Row.src) hlo2 hhi2 w1Row
    obtain ⟨hlo3, hhi3⟩ := haddr t 3 (by omega) (by omega) _ _ _ _ w2Row
    obtain ⟨w3s, w3Run, w3Row, w3Pc⟩ :=
      row_body_a5 acc dims (show w0 + 4 + 4 * t + 3 < 159 by omega)
        (fld t 3 (by omega) (by omega)) (fsr t 3 (by omega) (by omega))
        (flo t 3 (by omega) (by omega)) (fhi t 3 (by omega) (by omega)) (by omega)
        (show w2s.pc = word (4096 + 4 * (cb + 1 + 17 * t + 4 * 3)) from by
          rw [w2Pc]; try (apply congrArg word; omega))
        (bias_load (v := w0 + 4 * t + 4) (idx := w0 + 4 + 4 * t + 3) dims (by omega) (by omega)
          w2Row.src) hlo3 hhi3 w2Row
    refine ⟨w3s, ?_, ?_, ?_⟩
    · rw [show 17 * (t + 1) = 17 * t + (1 + (4 + (4 + (4 + 4)))) from by omega]
      exact previous.thenDo (bRun.thenDo (w0Run.thenDo (w1Run.thenDo (w2Run.thenDo w3Run))))
    · have hw : w0 + 4 * (t + 1) = w0 + 4 * t + 4 := by omega
      rw [hw]
      refine w3Row.weaken ?_
      intro m hm
      omega
    · rw [w3Pc]; try (apply congrArg word; omega)
/-! ## The permitted-access certificate

Every access this image makes is one of `source n i`, `destination n 2 i` or
`destination n 2 i + 8` for `i < 159`.  The generic chain's phantom slots (`i ≥ k`) load from and
store into the output and scratch regions; `hs` is the one reach fact they need, and under the
tight claim `S = 1709248` it is an EQUALITY at every covered `(p,k)`:
`8*k*k + 16*k + scratchBytes = 204792`. -/

private theorem access {p n : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 159) (S : Nat)
    (hl : outputLimbs p 59546775618553595873668 65536 = 2)
    (hs : 204792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 59546775618553595873668 65536) / 8) :
    Access n (dimensionRegions p n image S 59546775618553595873668 65536) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have dims : n ≤ 159 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hle : i ≤ 158 := by omega
    have haddr : source n i < 2 ^ 64 := by
      have := source_bound (n := n) (i := i) dims hle
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have hrow := Nat.mul_lt_mul_of_pos_left hin (show 0 < n by omega)
      have allowed :
          regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [inputBytes_eq iw]
        unfold source
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have hn158 : n ≤ 158 := by omega
      rcases Nat.lt_or_ge i (n + 2) with near | far
      · have hrow : n * i ≤ n * n + n := by
          have : n * i ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
          omega
        have allowed : regionContains (riscvDimensionOutputBase p n,
            outputBytes p n 59546775618553595873668 65536) (source n i) 8 = true := by
          simp only [regionContains, decide_eq_true_eq]
          rw [outputBase_eq iw, outputBytes_eq hl]
          have hrow' : n * n ≤ n * i := Nat.mul_le_mul_left n hin
          unfold source
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
      · have reach : n * i ≤ 24964 := Nat.mul_le_mul hn158 hle
        have hrow : n * (n + 2) ≤ n * i := Nat.mul_le_mul_left n far
        have allowed : regionContains (riscvDimensionOutputBase p n +
            outputBytes p n 59546775618553595873668 65536,
            (S - fixedSpaceBits p n image 59546775618553595873668 65536) / 8) (source n i) 8
              = true := by
          simp only [regionContains, decide_eq_true_eq]
          rw [outputBase_eq iw, outputBytes_eq hl]
          have expand : n * (n + 2) = n * n + 2 * n := by ring
          unfold source
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ 158 := by omega
    have haddr : destination n 2 i < 2 ^ 64 := destination_end dims (by omega) (by omega)
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 59546775618553595873668 65536) (destination n 2 i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have hn158 : n ≤ 158 := by omega
      have square : n * n ≤ 24964 := Nat.mul_le_mul hn158 hn158
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 59546775618553595873668 65536,
          (S - fixedSpaceBits p n image 59546775618553595873668 65536) / 8)
          (destination n 2 i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have hge : 2 * n ≤ 2 * i := Nat.mul_le_mul_left 2 hin
        have hlt : 2 * i ≤ 2 * 158 := Nat.mul_le_mul_left 2 hle
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ 158 := by omega
    have haddr : destination n 2 i + 8 < 2 ^ 64 := by
      have := destination_bound (n := n) (L := 2) (i := i) dims (by omega) (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 59546775618553595873668 65536) (destination n 2 i + 8) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have hn158 : n ≤ 158 := by omega
      have square : n * n ≤ 24964 := Nat.mul_le_mul hn158 hn158
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 59546775618553595873668 65536,
          (S - fixedSpaceBits p n image 59546775618553595873668 65536) / 8)
          (destination n 2 i + 8) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have hge : 2 * n ≤ 2 * i := Nat.mul_le_mul_left 2 hin
        have hlt : 2 * i ≤ 2 * 158 := Nat.mul_le_mul_left 2 hle
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]

/-! ## The dispatch-space identity `a6 = 0 ↔ (p,k) = (159,159)` -/

private theorem outputLimbs_le_two {p : Nat} (hp' : p ≤ 159) :
    outputLimbs p 59546775618553595873668 65536 ≤ 2 := by
  interval_cases p <;> decide

private theorem outputLimbs_159 : outputLimbs 159 59546775618553595873668 65536 = 2 := by decide

private theorem a6_value {p n : Nat} (img : Image) (basis : Basis n) (S : Nat) :
    (riscvDimensionInitial p img basis S 59546775618553595873668 65536).getReg .x16
      = word ((S - fixedSpaceBits p n img 59546775618553595873668 65536) / 8) := rfl

private theorem fixed_eq {p n : Nat} (img : Image) (iw : inputLimbs p = 1) :
    fixedSpaceBits p n img 59546775618553595873668 65536
      = 2112 + 8 * img.byteSize + 64 + 64 * (n * n)
          + 64 * (n * outputLimbs p 59546775618553595873668 65536) := by
  unfold fixedSpaceBits inputBytes outputBytes WORD_BITS
  rw [iw]
  -- the 23-digit gamma numerator must leave the goal before `ring` runs, or the kernel
  -- recursion limit is hit normalising it (measured, cycle 55).
  generalize outputLimbs p 59546775618553595873668 65536 = L
  ring

private theorem tight_S_eq (img : Image) :
    fixedSpaceBits 159 159 img 59546775618553595873668 65536
      = 2112 + 8 * img.byteSize + 1638400 := by
  -- `rw` must not be used to fold `outputLimbs 159 .. = 2` into a goal or hypothesis that
  -- still mentions `fixedSpaceBits 159 159 ..`: the rewrite motive makes the kernel unfold the
  -- 23-digit gamma numerator and the check dies with `deep recursion` (measured, cycle 55).
  -- Feeding both facts to `omega` as linear hypotheses avoids building that motive.
  have h := fixed_eq (p := 159) (n := 159) img (inputLimbs_one (by omega) (by omega))
  have h2 := outputLimbs_159
  omega

/-- The image's own size. -/
private theorem image_size : image.byteSize = 8592 := by rfl

private theorem a6_zero_iff_tight {p n : Nat} (img : Image) (basis : Basis n) {S : Nat}
    (hS : S = fixedSpaceBits 159 159 img 59546775618553595873668 65536)
    (hbs : img.byteSize < Riscv.MAX_PROGRAM_BYTES)
    (hpos : 0 < n) (hn : n ≤ p) (hp : p ≤ 159) :
    ((riscvDimensionInitial p img basis S 59546775618553595873668 65536).getReg .x16 = 0)
      ↔ (p = 159 ∧ n = 159) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have hL2 : outputLimbs p 59546775618553595873668 65536 ≤ 2 := outputLimbs_le_two hp
  rw [hS, tight_S_eq img] at *
  rw [a6_value, fixed_eq img iw,
    word_eq_zero (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.div_le_self _ 8) (Nat.sub_le _ _))
      (by unfold Riscv.MAX_PROGRAM_BYTES at hbs; omega))]
  constructor
  · intro hz
    rcases Nat.lt_or_ge n 159 with small | big
    · exfalso
      have hA : n * n ≤ 24964 :=
        Nat.mul_le_mul (show n ≤ 158 by omega) (show n ≤ 158 by omega)
      have hB : n * outputLimbs p 59546775618553595873668 65536 ≤ 316 :=
        Nat.mul_le_mul (show n ≤ 158 by omega) hL2
      omega
    · exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rw [outputLimbs_159]
    omega

/-! ## Decoding the two-limb output -/

private theorem sign_extension_decode (y : BitVec 64) :
    (y.toNat : Int) + 2 ^ 64 * ((BitVec.sshiftRight y 63).toInt) = y.toInt := by
  have h1 := BitVec.toInt_eq_msb_cond y
  have h2 : (BitVec.sshiftRight y 63).toInt = y.toInt >>> (63 : Nat) := by
    rw [BitVec.toInt_sshiftRight]
  have lo := BitVec.le_toInt y
  have hi := BitVec.toInt_lt (x := y)
  rw [h2, Int.shiftRight_eq_div_pow]
  push_cast
  cases hm : y.msb
  · simp [hm] at h1
    omega
  · simp [hm] at h1
    omega

private theorem output_two {p n : Nat} (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 159)
    {basis : Basis n} (input : RiscvDimensionInput p basis) (iw : inputLimbs p = 1)
    (hl : outputLimbs p 59546775618553595873668 65536 = 2) (st : State)
    (lows : ∀ i : Fin n,
      st.getMem (word (destination n 2 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (highs : ∀ i : Fin n, st.getMem (word (destination n 2 i.val + 8)) =
      BitVec.sshiftRight (BitVec.ofInt 64 (basis i ⟨0, pos⟩)) 63) :
    riscvDimensionOutput p n 59546775618553595873668 65536 st
      = (fun i : Fin n => basis i ⟨0, pos⟩) := by
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  funext i
  have entries : (basis i ⟨0, pos⟩).natAbs < 2 ^ 56 := by
    have width : riscvDimensionEntryBits p ≤ 56 := by
      have : 0 < p := by omega
      interval_cases p <;> decide
    exact (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by omega) width)
  have range : -(2 : Int) ^ 63 ≤ basis i ⟨0, pos⟩ ∧ basis i ⟨0, pos⟩ < 2 ^ 63 := by
    omega
  have exact := BitVec.toInt_ofInt_eq_self (w := 64) (by decide) range.1 range.2
  have lowAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n 2 i.val := by
    rw [base]; unfold destination; omega
  have highAddr :
      riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n 2 i.val + 8 := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr, highAddr, Nat.add_zero]
  rw [lows i, highs i]
  have wide := sign_extension_decode (BitVec.ofInt 64 (basis i ⟨0, pos⟩))
  rw [wide, exact]
/-! ## The six-word prologue

```
0  addi a7, a1, 2040    -- the generic chain's high-slot store base, on EVERY path
1  beq  a6, x0, +3168   -- scratch byte count == 0 iff (p,k) = (159,159): the k=159 body
2  addi t0, a4, -1      -- t0 = outputLimbs - 1 = 1, the HALT selector
3  addi t5, x0, 158
4  beq  a2, t5, +3152   -- k == 158: the one trampoline
5  slli x6, a2, 3       -- x6 = 8k, the generic path's runtime row stride
```

Three exits, three lemmas, each lifted over an abstract start state with register preservation
going through `MachineState.getReg_setReg_ne` (PLAYBOOK P79). -/

/-- Exit 1: `a6 = 0` takes the second word's branch straight to the `k = 159` body. -/
private theorem pro_fast {n : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word (4096 + 4 * 0)) (hfast : s.getReg .x16 = 0)
    (dst : s.getReg .x11 = word (destination n 2 0)) :
    ∃ next, GuardedRuns regions image s next 2 2 ∧ next.pc = word (4096 + 4 * 793) ∧
      next.getReg .x17 = word (destination n 2 0 + 2040) ∧
      (∀ r : Reg, r ≠ .x17 → next.getReg r = s.getReg r) ∧
      (∀ a : Word, next.getMem a = s.getMem a) := by
  let t0 := execInstrBr s (.ADDI .x17 .x11 2040)
  have t0Pc : t0.pc = word (4096 + 4 * 1) := by rw [addi_pc, pc, pc_step]
  have e0 : GuardedRuns regions image s t0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x17 .x11 2040)) (by omega) pc p_aux) rfl rfl
  have t0X17 : t0.getReg .x17 = word (destination n 2 0 + 2040) := by
    rw [addi_set s .x17 .x11 2040 (by decide), dst,
      show signExtend12 (2040 : BitVec 12) = word 2040 from rfl, ← BitVec.ofNat_add]
  let t1 := execInstrBr t0 (.BEQ .x16 .x0 3168)
  have cond : (t0.getReg .x16 == t0.getReg .x0) = true := by
    rw [addi_other s .x17 .x11 .x16 2040 (by decide), hfast,
      addi_other s .x17 .x11 .x0 2040 (by decide), show s.getReg .x0 = (0 : Word) from rfl]
    simp
  have t1Pc : t1.pc = word (4096 + 4 * 793) := by
    dsimp only [t1, execInstrBr]
    rw [ite_eq_left cond]
    change t0.pc + signExtend13 3168 = _
    rw [t0Pc]; decide
  have e1 : GuardedRuns regions image t0 t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t0 1 (.base (.BEQ .x16 .x0 3168)) (by omega) t0Pc p_fast) rfl rfl
  refine ⟨t1, by simpa using e0.thenDo e1, t1Pc, ?_, ?_, ?_⟩
  · rw [beq_regs]; exact t0X17
  · intro r hr
    rw [beq_regs, addi_other s .x17 .x11 r 2040 (fun h => hr h.symm)]
  · intro a
    rw [beq_mem, addi_mem s .x17 .x11 2040]

/-- Exit 2: `a6 ≠ 0` and `k = 158` — five words, then the single trampoline. -/
private theorem pro_158 {n : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word (4096 + 4 * 0)) (hslow : s.getReg .x16 ≠ 0)
    (dst : s.getReg .x11 = word (destination n 2 0))
    (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word 2)
    (h158 : n = 158) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ next.pc = word (4096 + 4 * 793 + 4 * 680) ∧
      next.getReg .x5 = 1 ∧ next.getReg .x17 = word (destination n 2 0 + 2040) ∧
      (∀ r : Reg, r ≠ .x17 → r ≠ .x5 → r ≠ .x30 → next.getReg r = s.getReg r) ∧
      (∀ a : Word, next.getMem a = s.getMem a) := by
  let t0 := execInstrBr s (.ADDI .x17 .x11 2040)
  have t0Pc : t0.pc = word (4096 + 4 * 1) := by rw [addi_pc, pc, pc_step]
  have e0 : GuardedRuns regions image s t0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x17 .x11 2040)) (by omega) pc p_aux) rfl rfl
  have t0X17 : t0.getReg .x17 = word (destination n 2 0 + 2040) := by
    rw [addi_set s .x17 .x11 2040 (by decide), dst,
      show signExtend12 (2040 : BitVec 12) = word 2040 from rfl, ← BitVec.ofNat_add]
  let t1 := execInstrBr t0 (.BEQ .x16 .x0 3168)
  have cond0 : ¬((t0.getReg .x16 == t0.getReg .x0) = true) := by
    rw [addi_other s .x17 .x11 .x16 2040 (by decide),
      addi_other s .x17 .x11 .x0 2040 (by decide), show s.getReg .x0 = (0 : Word) from rfl]
    simpa using hslow
  have t1Pc : t1.pc = word (4096 + 4 * 2) := by
    dsimp only [t1, execInstrBr]
    rw [ite_eq_right cond0]
    change t0.pc + 4 = _
    rw [t0Pc, pc_step]
  have e1 : GuardedRuns regions image t0 t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t0 1 (.base (.BEQ .x16 .x0 3168)) (by omega) t0Pc p_fast) rfl rfl
  let t2 := execInstrBr t1 (.ADDI .x5 .x14 (-1))
  have t2Pc : t2.pc = word (4096 + 4 * 3) := by rw [addi_pc, t1Pc, pc_step]
  have e2 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 2 (.base (.ADDI .x5 .x14 (-1))) (by omega) t1Pc p_sel) rfl rfl
  have t2X5 : t2.getReg .x5 = 1 := by
    rw [addi_set t1 .x5 .x14 (-1) (by decide), beq_regs,
      addi_other s .x17 .x11 .x14 2040 (by decide), slot]
    decide
  let t3 := execInstrBr t2 (.ADDI .x30 .x0 158)
  have t3Pc : t3.pc = word (4096 + 4 * 4) := by rw [addi_pc, t2Pc, pc_step]
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.ADDI .x30 .x0 158)) (by omega) t2Pc p_cmp) rfl rfl
  have t3X30 : t3.getReg .x30 = word 158 := by
    rw [addi_set t2 .x30 .x0 158 (by decide), show t2.getReg .x0 = (0 : Word) from rfl]
    decide
  have t3X12 : t3.getReg .x12 = word n := by
    rw [addi_other t2 .x30 .x0 .x12 158 (by decide),
      addi_other t1 .x5 .x14 .x12 (-1) (by decide), beq_regs,
      addi_other s .x17 .x11 .x12 2040 (by decide)]
    exact count
  let t4 := execInstrBr t3 (.BEQ .x12 .x30 3152)
  have cond4 : (t3.getReg .x12 == t3.getReg .x30) = true := by
    rw [t3X12, t3X30, h158]; simp
  have t4Pc : t4.pc = word (4096 + 4 * 792) := by
    dsimp only [t4, execInstrBr]
    rw [ite_eq_left cond4]
    change t3.pc + signExtend13 3152 = _
    rw [t3Pc]; decide
  have e4 : GuardedRuns regions image t3 t4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t3 4 (.base (.BEQ .x12 .x30 3152)) (by omega) t3Pc p_158) rfl rfl
  let t5 := execInstrBr t4 (.BEQ .x0 .x0 2724)
  have cond5 : (t4.getReg .x0 == t4.getReg .x0) = true := by simp
  have t5Pc : t5.pc = word (4096 + 4 * 793 + 4 * 680) := by
    dsimp only [t5, execInstrBr]
    rw [ite_eq_left cond5]
    change t4.pc + signExtend13 2724 = _
    rw [t4Pc]; decide
  have e5 : GuardedRuns regions image t4 t5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t4 792 (.base (.BEQ .x0 .x0 2724)) (by omega) t4Pc t158) rfl rfl
  have carry (r : Reg) (h17 : r ≠ .x17) (h5 : r ≠ .x5) (h30 : r ≠ .x30) :
      t5.getReg r = s.getReg r := by
    rw [beq_regs, beq_regs, addi_other t2 .x30 .x0 r 158 (fun h => h30 h.symm),
      addi_other t1 .x5 .x14 r (-1) (fun h => h5 h.symm), beq_regs,
      addi_other s .x17 .x11 r 2040 (fun h => h17 h.symm)]
  refine ⟨t5, by simpa using ((e0.thenDo e1).thenDo (e2.thenDo e3)).thenDo (e4.thenDo e5),
    t5Pc, ?_, ?_, carry, ?_⟩
  · rw [beq_regs, beq_regs, addi_other t2 .x30 .x0 .x5 158 (by decide)]; exact t2X5
  · rw [beq_regs, beq_regs, addi_other t2 .x30 .x0 .x17 158 (by decide),
      addi_other t1 .x5 .x14 .x17 (-1) (by decide), beq_regs]
    exact t0X17
  · intro a
    rw [beq_mem, beq_mem, addi_mem t2 .x30 .x0 158, addi_mem t1 .x5 .x14 (-1), beq_mem,
      addi_mem s .x17 .x11 2040]

/-- Exit 3: `a6 ≠ 0` and `k ≤ 157` — all six words run and fall into the generic chain. -/
private theorem pro_gen {n : Nat} {s : State} {regions : MemoryRegions}
    (pc : s.pc = word (4096 + 4 * 0)) (hslow : s.getReg .x16 ≠ 0)
    (dst : s.getReg .x11 = word (destination n 2 0))
    (count : s.getReg .x12 = word n) (slot : s.getReg .x14 = word 2)
    (hgen : n ≤ 157) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ next.pc = word (4096 + 4 * 6) ∧
      next.getReg .x5 = 1 ∧ next.getReg .x6 = word (8 * n) ∧
      next.getReg .x17 = word (destination n 2 0 + 2040) ∧
      (∀ r : Reg, r ≠ .x17 → r ≠ .x5 → r ≠ .x30 → r ≠ .x6 → next.getReg r = s.getReg r) ∧
      (∀ a : Word, next.getMem a = s.getMem a) := by
  let t0 := execInstrBr s (.ADDI .x17 .x11 2040)
  have t0Pc : t0.pc = word (4096 + 4 * 1) := by rw [addi_pc, pc, pc_step]
  have e0 : GuardedRuns regions image s t0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x17 .x11 2040)) (by omega) pc p_aux) rfl rfl
  have t0X17 : t0.getReg .x17 = word (destination n 2 0 + 2040) := by
    rw [addi_set s .x17 .x11 2040 (by decide), dst,
      show signExtend12 (2040 : BitVec 12) = word 2040 from rfl, ← BitVec.ofNat_add]
  let t1 := execInstrBr t0 (.BEQ .x16 .x0 3168)
  have cond0 : ¬((t0.getReg .x16 == t0.getReg .x0) = true) := by
    rw [addi_other s .x17 .x11 .x16 2040 (by decide),
      addi_other s .x17 .x11 .x0 2040 (by decide), show s.getReg .x0 = (0 : Word) from rfl]
    simpa using hslow
  have t1Pc : t1.pc = word (4096 + 4 * 2) := by
    dsimp only [t1, execInstrBr]
    rw [ite_eq_right cond0]
    change t0.pc + 4 = _
    rw [t0Pc, pc_step]
  have e1 : GuardedRuns regions image t0 t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t0 1 (.base (.BEQ .x16 .x0 3168)) (by omega) t0Pc p_fast) rfl rfl
  let t2 := execInstrBr t1 (.ADDI .x5 .x14 (-1))
  have t2Pc : t2.pc = word (4096 + 4 * 3) := by rw [addi_pc, t1Pc, pc_step]
  have e2 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 2 (.base (.ADDI .x5 .x14 (-1))) (by omega) t1Pc p_sel) rfl rfl
  have t2X5 : t2.getReg .x5 = 1 := by
    rw [addi_set t1 .x5 .x14 (-1) (by decide), beq_regs,
      addi_other s .x17 .x11 .x14 2040 (by decide), slot]
    decide
  let t3 := execInstrBr t2 (.ADDI .x30 .x0 158)
  have t3Pc : t3.pc = word (4096 + 4 * 4) := by rw [addi_pc, t2Pc, pc_step]
  have e3 : GuardedRuns regions image t2 t3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t2 3 (.base (.ADDI .x30 .x0 158)) (by omega) t2Pc p_cmp) rfl rfl
  have t3X30 : t3.getReg .x30 = word 158 := by
    rw [addi_set t2 .x30 .x0 158 (by decide), show t2.getReg .x0 = (0 : Word) from rfl]
    decide
  have t3X12 : t3.getReg .x12 = word n := by
    rw [addi_other t2 .x30 .x0 .x12 158 (by decide),
      addi_other t1 .x5 .x14 .x12 (-1) (by decide), beq_regs,
      addi_other s .x17 .x11 .x12 2040 (by decide)]
    exact count
  let t4 := execInstrBr t3 (.BEQ .x12 .x30 3152)
  have cond4 : ¬((t3.getReg .x12 == t3.getReg .x30) = true) := by
    rw [t3X12, t3X30]
    simpa using word_ne (a := n) (b := 158) (by omega) (by omega) (by omega)
  have t4Pc : t4.pc = word (4096 + 4 * 5) := by
    dsimp only [t4, execInstrBr]
    rw [ite_eq_right cond4]
    change t3.pc + 4 = _
    rw [t3Pc, pc_step]
  have e4 : GuardedRuns regions image t3 t4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t3 4 (.base (.BEQ .x12 .x30 3152)) (by omega) t3Pc p_158) rfl rfl
  let t5 := execInstrBr t4 (.SLLI .x6 .x12 3)
  have t5Pc : t5.pc = word (4096 + 4 * 6) := by rw [slli_pc, t4Pc, pc_step]
  have e5 : GuardedRuns regions image t4 t5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t4 5 (.base (.SLLI .x6 .x12 3)) (by omega) t4Pc p_stride) rfl rfl
  have t5X6 : t5.getReg .x6 = word (8 * n) := by
    rw [slli_set t4 .x6 .x12 3 (by decide), show (3 : BitVec 6).toNat = 3 from rfl,
      beq_regs, t3X12, stride_shift]
  have carry (r : Reg) (h17 : r ≠ .x17) (h5 : r ≠ .x5) (h30 : r ≠ .x30) (h6 : r ≠ .x6) :
      t5.getReg r = s.getReg r := by
    rw [slli_other t4 .x6 .x12 r 3 (fun h => h6 h.symm), beq_regs,
      addi_other t2 .x30 .x0 r 158 (fun h => h30 h.symm),
      addi_other t1 .x5 .x14 r (-1) (fun h => h5 h.symm), beq_regs,
      addi_other s .x17 .x11 r 2040 (fun h => h17 h.symm)]
  refine ⟨t5, by simpa using ((e0.thenDo e1).thenDo (e2.thenDo e3)).thenDo (e4.thenDo e5),
    t5Pc, ?_, t5X6, ?_, carry, ?_⟩
  · rw [slli_other t4 .x6 .x12 .x5 3 (by decide), beq_regs,
      addi_other t2 .x30 .x0 .x5 158 (by decide)]
    exact t2X5
  · rw [slli_other t4 .x6 .x12 .x17 3 (by decide), beq_regs,
      addi_other t2 .x30 .x0 .x17 158 (by decide),
      addi_other t1 .x5 .x14 .x17 (-1) (by decide), beq_regs]
    exact t0X17
  · intro a
    rw [slli_mem t4 .x6 .x12 3, beq_mem, addi_mem t2 .x30 .x0 158, addi_mem t1 .x5 .x14 (-1),
      beq_mem, addi_mem s .x17 .x11 2040]
/-! ### The generic path: 157 slots from code offset 6

The stride `x6 = 8k` is a RUNTIME value, so every row pays its own `add a0, a0, x6` — five cycles
a row.  Slots 0 … 127 store through `a1`; slots 128 … 156 store through `a7 = a1 + 2040`, because
`16 * 156 + 8 = 2504` does not fit a 12-bit immediate.  The last slot has no bump. -/
set_option maxHeartbeats 4000000 in
private theorem execute_gen {n : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n ≤ 157) (pos : 0 < n)
    (pc : s.pc = word (4096 + 4 * 6))
    (halt : s.getReg .x5 = 1)
    (stride : s.getReg .x6 = word (8 * n))
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0))
    (count : s.getReg .x12 = word n)
    (scr : s.getReg .x15 = word (destination n 2 n))
    (aux : s.getReg .x17 = word (destination n 2 0 + 2040))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    ∃ fin, GuardedRuns regions image s fin 785 785 ∧
      fin.pc = word (4096 + 4 * 791) ∧
      fin.getReg .x5 = 1 ∧ fin.getReg .x10 = 0 ∧
      (∀ i : Fin n, fin.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, fin.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) := by
  have atStart : Rows n 0 0 (word (8 * n)) (fun _ => False) input s := by
    refine ⟨halt, stride, ?_, dst, count, scr, aux, inputs,
      fun _ h => False.elim h, fun _ h => False.elim h⟩
    rw [src]; try (apply congrArg word; omega)
  obtain ⟨afterA, runA, rowA, pcA⟩ :=
    chain_a1 (r0 := 0) (len := 128) acc (by omega) (by apply congrArg word; ring) (by omega)
      (by omega) (fun i hi => g_ld i (by omega)) (fun i hi => g_srai i (by omega))
      (fun i hi => g_low1 i (by omega)) (fun i hi => g_high1 i (by omega))
      (fun i hi => g_add i (by omega))
      (fun i hi _ _ _ _ row => store_offsets (index := 0 + i) row.dst (by omega)) pc atStart 128 (le_refl _)
  obtain ⟨afterB, runB, rowB, pcB⟩ :=
    chain_a7 (r0 := 128) (len := 28) acc (by omega) (by apply congrArg word; ring) (by omega)
      (by omega) (fun i hi => g2_ld i (by omega)) (fun i hi => g2_srai i (by omega))
      (fun i hi => g2_low i (by omega)) (fun i hi => g2_high i (by omega))
      (fun i hi => g2_add i (by omega))
      (fun i hi _ _ _ _ row => aux_offsets (index := 128 + i) row.aux (by omega) (by omega))
      (show afterA.pc = word (4096 + 4 * 646) from by rw [pcA]; try (apply congrArg word; omega))
      rowA 28 (le_refl _)
  obtain ⟨zlo, zhi⟩ := aux_offsets (index := 156) rowB.aux (by omega) (by omega)
  obtain ⟨lastSt, lastRun, lastRow, lastPc⟩ :=
    row_body_a7 acc (by omega) (show (156 : Nat) < 159 by omega)
      (g3_ld) (g3_srai) (g3_low) (g3_high) (by omega)
      (show afterB.pc = word (4096 + 4 * 786) from by rw [pcB]; try (apply congrArg word; omega))
      (walked_load (show afterB.getReg .x10 = word (DIMENSION_INPUT_BASE + 0 + 8 * (n * 156)) from by
        rw [rowB.src]; try (apply congrArg word; omega))) zlo zhi
      rowB
  have allDone : Rows n 156 0 (word (8 * n)) (fun m => m < 157) input lastSt := by
    refine lastRow.weaken ?_
    intro m hm
    try simp only [false_or]
    omega
  obtain ⟨z, zRun, zPc, zHalt, zStatus, zMem⟩ :=
    set_status (g_exit) (by omega)
      (show lastSt.pc = word (4096 + 4 * 790) from by rw [lastPc]; try (apply congrArg word; omega))
      allDone
  refine ⟨z, ?_, ?_, zHalt, zStatus, ?_, ?_⟩
  · simpa using ((runA.thenDo runB).thenDo lastRun).thenDo zRun
  · rw [zPc]; try (apply congrArg word; omega)
  · intro i; rw [zMem]; exact allDone.lows i (by have := i.isLt; omega)
  · intro i; rw [zMem]; exact allDone.highs i (by have := i.isLt; omega)

/-! ### The peeled `k = 159` body, 680 words, as one straight line

Entry is at code offset 793 with the pointer UNBIASED and `a6 = 0` (which is what licenses
`addi t0, a6, 1` as the HALT selector here — the fast path skipped the prologue's
`addi t0, a4, -1`).  `slli x6, a2, 5` loads the four-row window bump `32k`, `addi a0, a0, 2040`
installs the window-0 bias, window 0's four rows run off that bias, then 31 windows store through
`a1` (rows 4 … 127) and 7 windows through `a5 = a1 + 16k` at negative immediates
(rows 128 … 155), then a final partial window of three rows (156 … 158). -/
set_option maxHeartbeats 4000000 in
private theorem execute_159 {n : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 159)
    (pc : s.pc = word (4096 + 4 * 793))
    (hzero : s.getReg .x16 = 0)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0))
    (count : s.getReg .x12 = word n)
    (scr : s.getReg .x15 = word (destination n 2 n))
    (aux : s.getReg .x17 = word (destination n 2 0 + 2040))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    ∃ fin, GuardedRuns regions image s fin 679 679 ∧
      fin.pc = word (4096 + 4 * 1472) ∧
      fin.getReg .x5 = 1 ∧ fin.getReg .x10 = 0 ∧
      (∀ i : Fin n, fin.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, fin.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) := by
  subst hn
  obtain ⟨q0, q0Run, q0Pc, q0Halt, q0Carry, q0Mem⟩ := set_halt (b159_t0) (by omega) pc hzero
  have atStart : Rows 159 0 0 (q0.getReg .x6) (fun _ => False) input q0 := by
    refine ⟨q0Halt, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [q0Carry .x10 (by decide), src]; try (apply congrArg word; omega)
    · rw [q0Carry .x11 (by decide)]; exact dst
    · rw [q0Carry .x12 (by decide)]; exact count
    · rw [q0Carry .x15 (by decide)]; exact scr
    · rw [q0Carry .x17 (by decide)]; exact aux
    · intro i; rw [q0Mem]; exact inputs i
  obtain ⟨q1, q1Run, q1Row, q1Pc⟩ := set_stride (b159_stride) (by omega)
    (show q0.pc = word (4096 + 4 * 794) from by rw [q0Pc]; try (apply congrArg word; omega))
    atStart
  obtain ⟨q2, q2Run, q2Row, q2Pc⟩ := set_bias (b159_bias) (by omega)
    (show q1.pc = word (4096 + 4 * 795) from by rw [q1Pc]; try (apply congrArg word; omega))
    q1Row
  obtain ⟨hlo0, hhi0⟩ := store_offsets (index := 0 + 0) q2Row.dst (by omega)
  obtain ⟨h0, h0Run, h0Row, h0Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 0 : Nat) < 159 by omega)
      (b159_hld 0 (by omega)) (b159_hsrai 0 (by omega))
      (b159_hlow 0 (by omega)) (b159_hhigh 0 (by omega)) (by omega)
      (show q2.pc = word (4096 + 4 * (796 + 4 * 0)) from by
        rw [q2Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 0) (by omega) (by omega) (by omega) q2Row.src)
      hlo0 hhi0 q2Row
  obtain ⟨hlo1, hhi1⟩ := store_offsets (index := 0 + 1) h0Row.dst (by omega)
  obtain ⟨h1, h1Run, h1Row, h1Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 1 : Nat) < 159 by omega)
      (b159_hld 1 (by omega)) (b159_hsrai 1 (by omega))
      (b159_hlow 1 (by omega)) (b159_hhigh 1 (by omega)) (by omega)
      (show h0.pc = word (4096 + 4 * (796 + 4 * 1)) from by
        rw [h0Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 1) (by omega) (by omega) (by omega) h0Row.src)
      hlo1 hhi1 h0Row
  obtain ⟨hlo2, hhi2⟩ := store_offsets (index := 0 + 2) h1Row.dst (by omega)
  obtain ⟨h2, h2Run, h2Row, h2Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 2 : Nat) < 159 by omega)
      (b159_hld 2 (by omega)) (b159_hsrai 2 (by omega))
      (b159_hlow 2 (by omega)) (b159_hhigh 2 (by omega)) (by omega)
      (show h1.pc = word (4096 + 4 * (796 + 4 * 2)) from by
        rw [h1Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 2) (by omega) (by omega) (by omega) h1Row.src)
      hlo2 hhi2 h1Row
  obtain ⟨hlo3, hhi3⟩ := store_offsets (index := 0 + 3) h2Row.dst (by omega)
  obtain ⟨h3, h3Run, h3Row, h3Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 3 : Nat) < 159 by omega)
      (b159_hld 3 (by omega)) (b159_hsrai 3 (by omega))
      (b159_hlow 3 (by omega)) (b159_hhigh 3 (by omega)) (by omega)
      (show h2.pc = word (4096 + 4 * (796 + 4 * 3)) from by
        rw [h2Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 3) (by omega) (by omega) (by omega) h2Row.src)
      hlo3 hhi3 h2Row
  have headRow : Rows 159 0 2040 (word (32 * 159)) (fun m => m < 0 + 4) input h3 := by
    refine h3Row.weaken ?_
    intro m hm
    try simp only [false_or]
    omega
  obtain ⟨wA, wARun, wARow, wAPc⟩ :=
    wchain_a1 (cb := 812) (w0 := 0) (len := 31) acc (by omega) (by omega) (by omega)
      (b159_bump) (b159_ld) (b159_srai) (b159_low) (b159_high)
      (fun i j hi hj _ _ _ _ row => store_offsets (index := 0 + 4 + 4 * i + j) row.dst (by omega))
      (show h3.pc = word (4096 + 4 * 812) from by rw [h3Pc]; try (apply congrArg word; omega))
      headRow 31 (le_refl _)
  obtain ⟨wB, wBRun, wBRow, wBPc⟩ :=
    wchain_a5 (cb := 1339) (w0 := 124) (len := 7) acc (by omega) (by omega) (by omega)
      (b159_bump2) (b159_ld2) (b159_srai2) (b159_low2) (b159_high2)
      (fun i j hi hj _ _ _ _ row => scratch_offsets (index := 124 + 4 + 4 * i + j)
        (q := 159 - (124 + 4 + 4 * i + j)) row.sc (by omega) (by omega) (by omega) (by omega))
      (show wA.pc = word (4096 + 4 * 1339) from by rw [wAPc]; try (apply congrArg word; omega))
      (wARow.weaken (by intro m hm; omega)) 7 (le_refl _)
  obtain ⟨pb, pbRun, pbRow, pbPc⟩ :=
    row_bump (d := 4) (show (word (32 * 159) : Word) = word (8 * (159 * 4)) from by
      apply congrArg word; ring) (b159_pbump) (by omega)
      (show wB.pc = word (4096 + 4 * 1458) from by rw [wBPc]; try (apply congrArg word; omega))
      wBRow
  obtain ⟨plo0, phi0⟩ := scratch_offsets (index := 156 + 0) (q := 159 - (156 + 0)) pbRow.sc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p0, p0Run, p0Row, p0Pc⟩ :=
    row_body_a5 acc (by omega) (show (156 + 0 : Nat) < 159 by omega)
      (b159_pld 0 (by omega)) (b159_psrai 0 (by omega))
      (b159_plow 0 (by omega)) (b159_phigh 0 (by omega)) (by omega)
      (show pb.pc = word (4096 + 4 * (1459 + 4 * 0)) from by
        rw [pbPc]; try (apply congrArg word; omega))
      (bias_load (v := 124 + 4 * 7 + 4) (idx := 156 + 0) (by omega) (by omega) (by omega)
        pbRow.src) plo0 phi0 pbRow
  obtain ⟨plo1, phi1⟩ := scratch_offsets (index := 156 + 1) (q := 159 - (156 + 1)) p0Row.sc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p1, p1Run, p1Row, p1Pc⟩ :=
    row_body_a5 acc (by omega) (show (156 + 1 : Nat) < 159 by omega)
      (b159_pld 1 (by omega)) (b159_psrai 1 (by omega))
      (b159_plow 1 (by omega)) (b159_phigh 1 (by omega)) (by omega)
      (show p0.pc = word (4096 + 4 * (1459 + 4 * 1)) from by
        rw [p0Pc]; try (apply congrArg word; omega))
      (bias_load (v := 124 + 4 * 7 + 4) (idx := 156 + 1) (by omega) (by omega) (by omega)
        p0Row.src) plo1 phi1 p0Row
  obtain ⟨plo2, phi2⟩ := scratch_offsets (index := 156 + 2) (q := 159 - (156 + 2)) p1Row.sc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p2, p2Run, p2Row, p2Pc⟩ :=
    row_body_a5 acc (by omega) (show (156 + 2 : Nat) < 159 by omega)
      (b159_pld 2 (by omega)) (b159_psrai 2 (by omega))
      (b159_plow 2 (by omega)) (b159_phigh 2 (by omega)) (by omega)
      (show p1.pc = word (4096 + 4 * (1459 + 4 * 2)) from by
        rw [p1Pc]; try (apply congrArg word; omega))
      (bias_load (v := 124 + 4 * 7 + 4) (idx := 156 + 2) (by omega) (by omega) (by omega)
        p1Row.src) plo2 phi2 p1Row
  have allDone : Rows 159 (124 + 4 * 7 + 4) 2040 (word (32 * 159)) (fun m => m < 159) input p2 := by
    refine p2Row.weaken ?_
    intro m hm
    omega
  obtain ⟨z, zRun, zPc, zHalt, zStatus, zMem⟩ :=
    set_status (b159_exit) (by omega)
      (show p2.pc = word (4096 + 4 * 1471) from by rw [p2Pc]; try (apply congrArg word; omega))
      allDone
  refine ⟨z, ?_, ?_, zHalt, zStatus, ?_, ?_⟩
  · simpa using ((((((((((((q0Run.thenDo q1Run).thenDo q2Run).thenDo h0Run).thenDo h1Run).thenDo
      h2Run).thenDo h3Run).thenDo wARun).thenDo wBRun).thenDo pbRun).thenDo p0Run).thenDo
      p1Run).thenDo p2Run).thenDo zRun
  · rw [zPc]; try (apply congrArg word; omega)
  · intro i; rw [zMem]; exact allDone.lows i i.isLt
  · intro i; rw [zMem]; exact allDone.highs i i.isLt

/-! ### The peeled `k = 158` body, 674 words

Entry is at code offset 1473 through the single trampoline, with the HALT selector already set by
the prologue's `addi t0, a4, -1`.  Same shape as the `k = 159` body minus that word, with 31
windows through `a1`, 7 through `a5`, and a final partial window of two rows. -/
set_option maxHeartbeats 4000000 in
private theorem execute_158 {n : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 158)
    (pc : s.pc = word (4096 + 4 * 1473))
    (halt : s.getReg .x5 = 1)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0))
    (count : s.getReg .x12 = word n)
    (scr : s.getReg .x15 = word (destination n 2 n))
    (aux : s.getReg .x17 = word (destination n 2 0 + 2040))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    ∃ fin, GuardedRuns regions image s fin 674 674 ∧
      fin.pc = word (4096 + 4 * 2147) ∧
      fin.getReg .x5 = 1 ∧ fin.getReg .x10 = 0 ∧
      (∀ i : Fin n, fin.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, fin.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) := by
  subst hn
  have atStart : Rows 158 0 0 (s.getReg .x6) (fun _ => False) input s := by
    refine ⟨halt, rfl, ?_, dst, count, scr, aux, inputs,
      fun _ h => False.elim h, fun _ h => False.elim h⟩
    rw [src]; try (apply congrArg word; omega)
  obtain ⟨q1, q1Run, q1Row, q1Pc⟩ := set_stride (b158_stride) (by omega) pc atStart
  obtain ⟨q2, q2Run, q2Row, q2Pc⟩ := set_bias (b158_bias) (by omega)
    (show q1.pc = word (4096 + 4 * 1474) from by rw [q1Pc]; try (apply congrArg word; omega))
    q1Row
  obtain ⟨hlo0, hhi0⟩ := store_offsets (index := 0 + 0) q2Row.dst (by omega)
  obtain ⟨h0, h0Run, h0Row, h0Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 0 : Nat) < 159 by omega)
      (b158_hld 0 (by omega)) (b158_hsrai 0 (by omega))
      (b158_hlow 0 (by omega)) (b158_hhigh 0 (by omega)) (by omega)
      (show q2.pc = word (4096 + 4 * (1475 + 4 * 0)) from by
        rw [q2Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 0) (by omega) (by omega) (by omega) q2Row.src)
      hlo0 hhi0 q2Row
  obtain ⟨hlo1, hhi1⟩ := store_offsets (index := 0 + 1) h0Row.dst (by omega)
  obtain ⟨h1, h1Run, h1Row, h1Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 1 : Nat) < 159 by omega)
      (b158_hld 1 (by omega)) (b158_hsrai 1 (by omega))
      (b158_hlow 1 (by omega)) (b158_hhigh 1 (by omega)) (by omega)
      (show h0.pc = word (4096 + 4 * (1475 + 4 * 1)) from by
        rw [h0Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 1) (by omega) (by omega) (by omega) h0Row.src)
      hlo1 hhi1 h0Row
  obtain ⟨hlo2, hhi2⟩ := store_offsets (index := 0 + 2) h1Row.dst (by omega)
  obtain ⟨h2, h2Run, h2Row, h2Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 2 : Nat) < 159 by omega)
      (b158_hld 2 (by omega)) (b158_hsrai 2 (by omega))
      (b158_hlow 2 (by omega)) (b158_hhigh 2 (by omega)) (by omega)
      (show h1.pc = word (4096 + 4 * (1475 + 4 * 2)) from by
        rw [h1Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 2) (by omega) (by omega) (by omega) h1Row.src)
      hlo2 hhi2 h1Row
  obtain ⟨hlo3, hhi3⟩ := store_offsets (index := 0 + 3) h2Row.dst (by omega)
  obtain ⟨h3, h3Run, h3Row, h3Pc⟩ :=
    row_body_a1 acc (by omega) (show (0 + 3 : Nat) < 159 by omega)
      (b158_hld 3 (by omega)) (b158_hsrai 3 (by omega))
      (b158_hlow 3 (by omega)) (b158_hhigh 3 (by omega)) (by omega)
      (show h2.pc = word (4096 + 4 * (1475 + 4 * 3)) from by
        rw [h2Pc]; try (apply congrArg word; omega))
      (bias_load (v := 0) (idx := 0 + 3) (by omega) (by omega) (by omega) h2Row.src)
      hlo3 hhi3 h2Row
  have headRow : Rows 158 0 2040 (word (32 * 158)) (fun m => m < 0 + 4) input h3 := by
    refine h3Row.weaken ?_
    intro m hm
    try simp only [false_or]
    omega
  obtain ⟨wA, wARun, wARow, wAPc⟩ :=
    wchain_a1 (cb := 1491) (w0 := 0) (len := 31) acc (by omega) (by omega) (by omega)
      (b158_bump) (b158_ld) (b158_srai) (b158_low) (b158_high)
      (fun i j hi hj _ _ _ _ row => store_offsets (index := 0 + 4 + 4 * i + j) row.dst (by omega))
      (show h3.pc = word (4096 + 4 * 1491) from by rw [h3Pc]; try (apply congrArg word; omega))
      headRow 31 (le_refl _)
  obtain ⟨wB, wBRun, wBRow, wBPc⟩ :=
    wchain_a5 (cb := 2018) (w0 := 124) (len := 7) acc (by omega) (by omega) (by omega)
      (b158_bump2) (b158_ld2) (b158_srai2) (b158_low2) (b158_high2)
      (fun i j hi hj _ _ _ _ row => scratch_offsets (index := 124 + 4 + 4 * i + j)
        (q := 158 - (124 + 4 + 4 * i + j)) row.sc (by omega) (by omega) (by omega) (by omega))
      (show wA.pc = word (4096 + 4 * 2018) from by rw [wAPc]; try (apply congrArg word; omega))
      (wARow.weaken (by intro m hm; omega)) 7 (le_refl _)
  obtain ⟨pb, pbRun, pbRow, pbPc⟩ :=
    row_bump (d := 4) (show (word (32 * 158) : Word) = word (8 * (158 * 4)) from by
      apply congrArg word; ring) (b158_pbump) (by omega)
      (show wB.pc = word (4096 + 4 * 2137) from by rw [wBPc]; try (apply congrArg word; omega))
      wBRow
  obtain ⟨plo0, phi0⟩ := scratch_offsets (index := 156 + 0) (q := 158 - (156 + 0)) pbRow.sc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p0, p0Run, p0Row, p0Pc⟩ :=
    row_body_a5 acc (by omega) (show (156 + 0 : Nat) < 159 by omega)
      (b158_pld 0 (by omega)) (b158_psrai 0 (by omega))
      (b158_plow 0 (by omega)) (b158_phigh 0 (by omega)) (by omega)
      (show pb.pc = word (4096 + 4 * (2138 + 4 * 0)) from by
        rw [pbPc]; try (apply congrArg word; omega))
      (bias_load (v := 124 + 4 * 7 + 4) (idx := 156 + 0) (by omega) (by omega) (by omega)
        pbRow.src) plo0 phi0 pbRow
  obtain ⟨plo1, phi1⟩ := scratch_offsets (index := 156 + 1) (q := 158 - (156 + 1)) p0Row.sc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p1, p1Run, p1Row, p1Pc⟩ :=
    row_body_a5 acc (by omega) (show (156 + 1 : Nat) < 159 by omega)
      (b158_pld 1 (by omega)) (b158_psrai 1 (by omega))
      (b158_plow 1 (by omega)) (b158_phigh 1 (by omega)) (by omega)
      (show p0.pc = word (4096 + 4 * (2138 + 4 * 1)) from by
        rw [p0Pc]; try (apply congrArg word; omega))
      (bias_load (v := 124 + 4 * 7 + 4) (idx := 156 + 1) (by omega) (by omega) (by omega)
        p0Row.src) plo1 phi1 p0Row
  have allDone : Rows 158 (124 + 4 * 7 + 4) 2040 (word (32 * 158)) (fun m => m < 158) input p1 := by
    refine p1Row.weaken ?_
    intro m hm
    omega
  obtain ⟨z, zRun, zPc, zHalt, zStatus, zMem⟩ :=
    set_status (b158_exit) (by omega)
      (show p1.pc = word (4096 + 4 * 2146) from by rw [p1Pc]; try (apply congrArg word; omega))
      allDone
  refine ⟨z, ?_, ?_, zHalt, zStatus, ?_, ?_⟩
  · simpa using (((((((((q1Run.thenDo q2Run).thenDo h0Run).thenDo h1Run).thenDo h2Run).thenDo
      h3Run).thenDo wARun).thenDo wBRun).thenDo pbRun).thenDo p0Run).thenDo p1Run
      |>.thenDo zRun
  · rw [zPc]; try (apply congrArg word; omega)
  · intro i; rw [zMem]; exact allDone.lows i i.isLt
  · intro i; rw [zMem]; exact allDone.highs i i.isLt

/-! ### Whole runs: prologue + body + `ecall` -/

set_option maxHeartbeats 2000000 in
private theorem run_gen {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (hn : n ≤ 157)
    (enough : 792 ≤ fuel)
    (pc : s.pc = word 0x1000) (hslow : s.getReg .x16 ≠ 0)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2) (scr : s.getReg .x15 = word (destination n 2 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 792 := by
  have pc0 : s.pc = word (4096 + 4 * 0) := by rw [pc]; try (apply congrArg word; omega)
  obtain ⟨p0, p0Run, p0Pc, p0X5, p0X6, p0X17, p0Carry, p0Mem⟩ :=
    pro_gen (n := n) pc0 hslow dst count slot hn
  obtain ⟨fin, bodyRun, finPc, finHalt, finStatus, finLows, finHighs⟩ :=
    execute_gen (n := n) p0 input acc hn pos p0Pc p0X5 p0X6
      ((p0Carry .x10 (by decide) (by decide) (by decide) (by decide)).trans src)
      ((p0Carry .x11 (by decide) (by decide) (by decide) (by decide)).trans dst)
      ((p0Carry .x12 (by decide) (by decide) (by decide) (by decide)).trans count)
      ((p0Carry .x15 (by decide) (by decide) (by decide) (by decide)).trans scr)
      p0X17 (fun i => (p0Mem _).trans (inputs i))
  have steps : GuardedRuns regions image s fin 791 791 := by
    simpa using p0Run.thenDo bodyRun
  have halted := steps.halt_success
    (fetch_of_code image fin 791 (.base .ECALL) (by omega) finPc (g_ecall))
    finHalt finStatus (fuel - 792)
  dsimp only
  rw [show fuel = 791 + (fuel - 792 + 1) from by omega, halted]
  exact ⟨rfl, finLows, finHighs, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem run_159 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 159) (enough : 792 ≤ fuel)
    (pc : s.pc = word 0x1000) (hzero : s.getReg .x16 = 0)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (scr : s.getReg .x15 = word (destination n 2 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 682 := by
  have pc0 : s.pc = word (4096 + 4 * 0) := by rw [pc]; try (apply congrArg word; omega)
  obtain ⟨p0, p0Run, p0Pc, p0X17, p0Carry, p0Mem⟩ := pro_fast (n := n) pc0 hzero dst
  obtain ⟨fin, bodyRun, finPc, finHalt, finStatus, finLows, finHighs⟩ :=
    execute_159 (n := n) p0 input acc hn p0Pc ((p0Carry .x16 (by decide)).trans hzero)
      ((p0Carry .x10 (by decide)).trans src) ((p0Carry .x11 (by decide)).trans dst)
      ((p0Carry .x12 (by decide)).trans count) ((p0Carry .x15 (by decide)).trans scr)
      p0X17 (fun i => (p0Mem _).trans (inputs i))
  have steps : GuardedRuns regions image s fin 681 681 := by
    simpa using p0Run.thenDo bodyRun
  have halted := steps.halt_success
    (fetch_of_code image fin 1472 (.base .ECALL) (by omega) finPc (b159_ecall))
    finHalt finStatus (fuel - 682)
  dsimp only
  rw [show fuel = 681 + (fuel - 682 + 1) from by omega, halted]
  exact ⟨rfl, finLows, finHighs, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem run_158 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (hn : n = 158) (enough : 792 ≤ fuel)
    (pc : s.pc = word 0x1000) (hslow : s.getReg .x16 ≠ 0)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word 2) (scr : s.getReg .x15 = word (destination n 2 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 681 := by
  have pc0 : s.pc = word (4096 + 4 * 0) := by rw [pc]; try (apply congrArg word; omega)
  obtain ⟨p0, p0Run, p0Pc, p0X5, p0X17, p0Carry, p0Mem⟩ :=
    pro_158 (n := n) pc0 hslow dst count slot hn
  obtain ⟨fin, bodyRun, finPc, finHalt, finStatus, finLows, finHighs⟩ :=
    execute_158 (n := n) p0 input acc hn p0Pc p0X5
      ((p0Carry .x10 (by decide) (by decide) (by decide)).trans src)
      ((p0Carry .x11 (by decide) (by decide) (by decide)).trans dst)
      ((p0Carry .x12 (by decide) (by decide) (by decide)).trans count)
      ((p0Carry .x15 (by decide) (by decide) (by decide)).trans scr)
      p0X17 (fun i => (p0Mem _).trans (inputs i))
  have steps : GuardedRuns regions image s fin 680 680 := by
    simpa using p0Run.thenDo bodyRun
  have halted := steps.halt_success
    (fetch_of_code image fin 2147 (.base .ECALL) (by omega) finPc (b158_ecall))
    finHalt finStatus (fuel - 681)
  dsimp only
  rw [show fuel = 680 + (fuel - 681 + 1) from by omega, halted]
  exact ⟨rfl, finLows, finHighs, by norm_num⟩

/-! ## The scored statement

Two dispatch words: `beq a6, x0` is sound by `a6_zero_iff_tight` (which needs the tight-`S`
hypothesis `hS`), and `beq a2, t5` with `t5 = 158` is sound because `a2 = k`. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 159)
    (S : Nat) (hS : S = fixedSpaceBits 159 159 image 59546775618553595873668 65536)
    (enough : 792 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 59546775618553595873668 65536 = 2)
    (hs : 204792 ≤ 8 * (n * n) + 16 * n +
      (S - fixedSpaceBits p n image 59546775618553595873668 65536) / 8) :
    let result := execute image W
      (riscvDimensionInitial p image basis S 59546775618553595873668 65536)
      (some (dimensionRegions p n image S 59546775618553595873668 65536))
    result.exit = .success ∧
      riscvDimensionOutput p n 59546775618553595873668 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 792 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have scrEq : riscvDimensionOutputBase p n + outputBytes p n 59546775618553595873668 65536
      = destination n 2 n := by
    rw [outputBase_eq iw, outputBytes_eq hl]
    unfold destination
    omega
  have hbs : image.byteSize < Riscv.MAX_PROGRAM_BYTES := by
    rw [image_size]; unfold Riscv.MAX_PROGRAM_BYTES; omega
  have hdisp := a6_zero_iff_tight image basis hS hbs pos hn hp
  rcases Nat.lt_or_ge n 158 with small | big
  · have hslow :
        (riscvDimensionInitial p image basis S 59546775618553595873668 65536).getReg .x16 ≠ 0 := by
      intro h
      have := (hdisp.mp h).2
      omega
    obtain ⟨succeeded, lows, highs, cycles⟩ :=
      run_gen (n := n) (fuel := W)
        (riscvDimensionInitial p image basis S 59546775618553595873668 65536)
        (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos
        (by omega) (by omega) rfl hslow rfl (congrArg word base) rfl (congrArg word hl)
        (congrArg word scrEq) (Starter.initial_firstColumn image basis hn hp S)
    exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]⟩
  · rcases Nat.lt_or_ge n 159 with is158 | is159
    · have h158 : n = 158 := by omega
      have hslow :
          (riscvDimensionInitial p image basis S 59546775618553595873668 65536).getReg .x16
            ≠ 0 := by
        intro h
        have := (hdisp.mp h).2
        omega
      obtain ⟨succeeded, lows, highs, cycles⟩ :=
        run_158 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 59546775618553595873668 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h158
          (by omega) rfl hslow rfl (congrArg word base) rfl (congrArg word hl)
          (congrArg word scrEq) (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩
    · have h159 : n = 159 := by omega
      have hp159 : p = 159 := by omega
      have hzero := hdisp.mpr ⟨hp159, h159⟩
      obtain ⟨succeeded, lows, highs, cycles⟩ :=
        run_159 (n := n) (fuel := W)
          (riscvDimensionInitial p image basis S 59546775618553595873668 65536)
          (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) h159
          (by omega) rfl hzero rfl (congrArg word base) rfl (congrArg word scrEq)
          (Starter.initial_firstColumn image basis hn hp S)
      exact ⟨succeeded, output_two pos hn hp input iw hl _ lows highs, by rw [cycles]; omega⟩

end HermiteSVP.FirstColumnCopy
