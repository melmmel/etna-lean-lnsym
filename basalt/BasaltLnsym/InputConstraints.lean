import BasaltLnsym.InputTypes

namespace BenchDomains

/-- Bits `hi` down to `lo` (inclusive) of the word, as a natural number. Bit 31 is the MSB (S1). -/
def fld (i : BitVec 32) (hi lo : Nat) : Nat :=
  (i.toNat >>> lo) % (2 ^ (hi + 1 - lo))

/-! ## Data Processing -- Immediate (S2.3) -/

def isDPI (i : BitVec 32) : Bool :=
  -- C3: PC-rel. addressing, bits 28–24 = 10000
  fld i 28 24 == 0b10000 ||
  -- C4: Add/subtract (immediate), bits 28–23 = 100010
  fld i 28 23 == 0b100010 ||
  -- C5: Logical (immediate), bits 28–23 = 100100
  (fld i 28 23 == 0b100100 &&
    -- C6: sf=0 with N=1 is UNALLOCATED
    !(fld i 31 31 == 0 && fld i 22 22 == 1)) ||
  -- C7: Move wide (immediate), bits 28–23 = 100101
  (fld i 28 23 == 0b100101 &&
    -- C8: opc = 01 is UNALLOCATED
    fld i 30 29 != 0b01 &&
    -- C9: sf=0 with hw=1x is UNALLOCATED
    !(fld i 31 31 == 0 && fld i 22 22 == 1)) ||
  -- C10: Bitfield, bits 28–23 = 100110
  (fld i 28 23 == 0b100110 &&
    -- C11: opc = 11 is UNALLOCATED
    fld i 30 29 != 0b11 &&
    -- C12: N must equal sf
    fld i 22 22 == fld i 31 31)

/-! ## Branches, Exception Generating and System (S2.4) -/

def isBR (i : BitVec 32) : Bool :=
  -- C13: Conditional branch (immediate), bits 31–24 = 0x54
  fld i 31 24 == 0x54 ||
  -- C14: Hints, bits 31–12 = 0xD5032 and bits 4–0 = 11111
  (fld i 31 12 == 0xD5032 && fld i 4 0 == 0b11111) ||
  -- C15: Unconditional branch (register), bits 31–25 = 1101011
  fld i 31 25 == 0b1101011 ||
  -- C16: Unconditional branch (immediate), bits 30–26 = 00101
  fld i 30 26 == 0b00101 ||
  -- C17: Compare and branch (immediate), bits 30–25 = 011010
  fld i 30 25 == 0b011010

/-! ## Data Processing -- Register (S2.5) -/

def isDPR (i : BitVec 32) : Bool :=
  -- C18: Logical (shifted register), bits 28–24 = 01010
  fld i 28 24 == 0b01010 ||
  -- C19: Add/subtract (shifted register), bits 28–24 = 01011, bit 21 = 0
  (fld i 28 24 == 0b01011 && fld i 21 21 == 0) ||
  -- C20: Add/subtract (with carry), bits 28–21 = 11010000, bits 15–10 = 000000
  (fld i 28 21 == 0b11010000 && fld i 15 10 == 0) ||
  -- C21: Conditional select, bits 28–21 = 11010100
  (fld i 28 21 == 0b11010100 &&
    -- C22: S = 1 or op2 = 1x is UNALLOCATED
    fld i 29 29 == 0 && fld i 11 11 == 0) ||
  -- C23: Data-processing (2 source), bit 30 = 0, bits 28–21 = 11010110
  (fld i 30 30 == 0 && fld i 28 21 == 0b11010110) ||
  -- C24: Data-processing (1 source), bit 30 = 1, bits 28–21 = 11010110
  (fld i 30 30 == 1 && fld i 28 21 == 0b11010110) ||
  -- C25: Data-processing (3 source), bits 28–24 = 11011
  fld i 28 24 == 0b11011

/-! ## Data Processing -- Scalar FP and Advanced SIMD (S2.6) -/

def isDPSFP (i : BitVec 32) : Bool :=
  -- C26: Crypto_aes
  (fld i 31 24 == 0b01001110 && fld i 21 17 == 0b10100 && fld i 11 10 == 0b10) ||
  -- C27: Crypto_three_reg_sha512
  (fld i 31 21 == 0b11001110011 && fld i 15 15 == 1 && fld i 13 12 == 0) ||
  -- C28: Crypto_four_reg
  (fld i 31 23 == 0b110011100 && fld i 15 15 == 0) ||
  -- C29: Crypto_two_reg_sha512
  fld i 31 12 == 0b11001110110000001000 ||
  -- C30: Advanced_simd_two_reg_misc
  (fld i 31 31 == 0 && fld i 28 24 == 0b01110 && fld i 21 17 == 0b10000 &&
    fld i 11 10 == 0b10) ||
  -- C31: Advanced_simd_copy
  (fld i 31 31 == 0 && fld i 28 21 == 0b01110000 && fld i 15 15 == 0 &&
    fld i 10 10 == 1) ||
  -- C32: Advanced_simd_extract
  (fld i 31 31 == 0 && fld i 29 24 == 0b101110 && fld i 21 21 == 0 &&
    fld i 15 15 == 0 && fld i 10 10 == 0) ||
  -- C33: Advanced_simd_permute
  (fld i 31 31 == 0 && fld i 29 24 == 0b001110 && fld i 21 21 == 0 &&
    fld i 15 15 == 0 && fld i 11 10 == 0b10) ||
  -- C34: Advanced_simd_modified_immediate
  (fld i 31 31 == 0 && fld i 28 19 == 0b0111100000 && fld i 10 10 == 1) ||
  -- C35: Advanced_simd_shift_by_immediate
  (fld i 31 31 == 0 && fld i 28 23 == 0b011110 && fld i 10 10 == 1 &&
    -- C36: immh ≠ 0000
    fld i 22 19 != 0) ||
  -- C37: Advanced_simd_scalar_shift_by_immediate
  (fld i 31 30 == 0b01 && fld i 28 23 == 0b111110 && fld i 10 10 == 1) ||
  -- C38: Advanced_simd_scalar_copy
  (fld i 31 30 == 0b01 && fld i 28 21 == 0b11110000 && fld i 15 15 == 0 &&
    fld i 10 10 == 1) ||
  -- C39: Advanced_simd_table_lookup
  (fld i 31 31 == 0 && fld i 29 24 == 0b001110 && fld i 21 21 == 0 &&
    fld i 15 15 == 0 && fld i 11 10 == 0b00) ||
  -- C40: Advanced_simd_three_same
  (fld i 31 31 == 0 && fld i 28 24 == 0b01110 && fld i 21 21 == 1 &&
    fld i 10 10 == 1) ||
  -- C41: Advanced_simd_three_different
  (fld i 31 31 == 0 && fld i 28 24 == 0b01110 && fld i 21 21 == 1 &&
    fld i 11 10 == 0b00) ||
  -- C42: Conversion_between_FP_and_Int
  (fld i 30 30 == 0 && fld i 28 24 == 0b11110 && fld i 21 21 == 1 &&
    fld i 15 10 == 0)

/-! ## Loads and Stores (S2.7) -/

/-- C45: multiple-structure opcodes that are allocated (not x0x1, 0101, 11xx). -/
def multStructOpcodeOk (op : Nat) : Bool :=
  op == 0b0000 || op == 0b0010 || op == 0b0100 || op == 0b0110 ||
  op == 0b0111 || op == 0b1000 || op == 0b1010

def isLDST (i : BitVec 32) : Bool :=
  -- C43: Advanced SIMD load/store multiple structures
  (fld i 31 31 == 0 && fld i 29 23 == 0b0011000 && fld i 21 16 == 0 &&
    -- C45
    multStructOpcodeOk (fld i 15 12)) ||
  -- C44: Advanced SIMD load/store multiple structures (post-indexed)
  (fld i 31 31 == 0 && fld i 29 23 == 0b0011001 && fld i 21 21 == 0 &&
    -- C45
    multStructOpcodeOk (fld i 15 12)) ||
  -- C46 / C47 / C48: register pair post-indexed (001), offset (010), pre-indexed (011)
  (fld i 29 27 == 0b101 &&
    (fld i 25 23 == 0b001 || fld i 25 23 == 0b010 || fld i 25 23 == 0b011) &&
    -- C49: opc = 11 is UNALLOCATED
    fld i 31 30 != 0b11) ||
  -- C50 / C51: register unscaled immediate (bits 11–10 = 00), immediate post-indexed (01)
  (fld i 29 27 == 0b111 && fld i 25 24 == 0b00 && fld i 21 21 == 0 &&
    -- C53: bits 11–10 = 11 (pre-indexed) and 10 (unprivileged) are left out
    (fld i 11 10 == 0b00 || fld i 11 10 == 0b01)) ||
  -- C52: register unsigned immediate
  (fld i 29 27 == 0b111 && fld i 25 24 == 0b01)

/-! ## Domains -/

/-- Every 32-bit word. -/
def decodeRawInstAny : BenchInput.decode_raw_inst → Bool :=
  fun _ => true -- C1

/-- Words in a supported class (S2.3–S2.7), minus the rows stated UNALLOCATED (S2.8). -/
def decodeRawInstSupported (i : BenchInput.decode_raw_inst) : Bool :=
  -- C2: in some supported class
  isDPI i || isBR i || isDPR i || isDPSFP i || isLDST i

/-- Every 32-bit word. -/
def mayModifiedRegsAny : BenchInput.mayModifiedRegs → Bool :=
  fun _ => true -- C1

/-- Words whose `mayModifiedRegs` lower bound is (at least partly) specified (S3.1). -/
def mayModifiedRegsSupported (i : BenchInput.mayModifiedRegs) : Bool :=
  -- C54 (with C2): same words as decodeRawInstSupported
  isDPI i || isBR i || isDPR i || isDPSFP i || isLDST i

end BenchDomains
