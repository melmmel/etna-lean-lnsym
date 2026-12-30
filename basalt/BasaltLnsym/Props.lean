import BasaltLnsym.InputTypes
import BasaltLnsym.InputConstraints

namespace BenchProps

/-- Bits `lo + w - 1` down to `lo` of the word, as a `BitVec w` (S1 bit numbering). -/
def g {w : Nat} (i : BitVec 32) (lo : Nat) : BitVec w :=
  BitVec.ofNat w (i.toNat >>> lo)

def fl (i : BitVec 32) (hi lo : Nat) : Nat := BenchDomains.fld i hi lo

def hex (i : BitVec 32) : String :=
  let digits := Nat.toDigits 16 i.toNat
  "0x" ++ String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-- What S2.1–S2.7 say the decoder returns. -/
inductive Expect where
  | exact : ArmInst → Expect
  /-- Compare_branch: only sf, op, imm19, Rt are specified (S2.1). -/
  | cmpBranch : BitVec 1 → BitVec 1 → BitVec 19 → BitVec 5 → Expect
  | unknown : Expect

/-! S2.3 -/
def expectDPI (i : BitVec 32) : Option ArmInst :=
  let f := fl i
  if f 28 24 == 0b10000 then
    some (ArmInst.DPI (DataProcImmInst.PC_rel_addressing ⟨g i 31, g i 29, g i 24, g i 5, g i 0⟩))
  else if f 28 23 == 0b100010 then
    some (ArmInst.DPI (DataProcImmInst.Add_sub_imm
      ⟨g i 31, g i 30, g i 29, g i 23, g i 22, g i 10, g i 5, g i 0⟩))
  else if f 28 23 == 0b100100 && !(f 31 31 == 0 && f 22 22 == 1) then
    some (ArmInst.DPI (DataProcImmInst.Logical_imm
      ⟨g i 31, g i 29, g i 23, g i 22, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 28 23 == 0b100101 && f 30 29 != 0b01 && !(f 31 31 == 0 && f 22 22 == 1) then
    some (ArmInst.DPI (DataProcImmInst.Move_wide_imm
      ⟨g i 31, g i 29, g i 23, g i 21, g i 5, g i 0⟩))
  else if f 28 23 == 0b100110 && f 30 29 != 0b11 && f 22 22 == f 31 31 then
    some (ArmInst.DPI (DataProcImmInst.Bitfield
      ⟨g i 31, g i 29, g i 23, g i 22, g i 16, g i 10, g i 5, g i 0⟩))
  else none

/-! S2.4 -/
def expectBR (i : BitVec 32) : Expect :=
  let f := fl i
  if f 31 24 == 0x54 then
    .exact (ArmInst.BR (BranchInst.Cond_branch_imm ⟨g i 24, g i 5, g i 4, g i 0⟩))
  else if f 31 12 == 0xD5032 && f 4 0 == 0b11111 then
    .exact (ArmInst.BR (BranchInst.Hints ⟨g i 12, g i 8, g i 5, g i 0⟩))
  else if f 31 25 == 0b1101011 then
    .exact (ArmInst.BR (BranchInst.Uncond_branch_reg ⟨g i 25, g i 21, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 30 26 == 0b00101 then
    .exact (ArmInst.BR (BranchInst.Uncond_branch_imm ⟨g i 31, g i 26, g i 0⟩))
  else if f 30 25 == 0b011010 then
    .cmpBranch (g i 31) (g i 24) (g i 5) (g i 0)
  else .unknown

/-! S2.5 -/
def expectDPR (i : BitVec 32) : Option ArmInst :=
  let f := fl i
  if f 28 24 == 0b01010 then
    some (ArmInst.DPR (DataProcRegInst.Logical_shifted_reg
      ⟨g i 31, g i 29, g i 24, g i 22, g i 21, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 28 24 == 0b01011 && f 21 21 == 0 then
    some (ArmInst.DPR (DataProcRegInst.Add_sub_shifted_reg
      ⟨g i 31, g i 30, g i 29, g i 24, g i 22, g i 21, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 28 21 == 0b11010000 && f 15 10 == 0 then
    some (ArmInst.DPR (DataProcRegInst.Add_sub_carry
      ⟨g i 31, g i 30, g i 29, g i 21, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 28 21 == 0b11010100 && f 29 29 == 0 && f 11 11 == 0 then
    some (ArmInst.DPR (DataProcRegInst.Conditional_select
      ⟨g i 31, g i 30, g i 29, g i 21, g i 16, g i 12, g i 10, g i 5, g i 0⟩))
  else if f 30 30 == 0 && f 28 21 == 0b11010110 then
    some (ArmInst.DPR (DataProcRegInst.Data_processing_two_source
      ⟨g i 31, g i 30, g i 29, g i 21, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 30 30 == 1 && f 28 21 == 0b11010110 then
    some (ArmInst.DPR (DataProcRegInst.Data_processing_one_source
      ⟨g i 31, g i 30, g i 29, g i 21, g i 16, g i 10, g i 5, g i 0⟩))
  else if f 28 24 == 0b11011 then
    some (ArmInst.DPR (DataProcRegInst.Data_processing_three_source
      ⟨g i 31, g i 29, g i 24, g i 21, g i 16, g i 15, g i 10, g i 5, g i 0⟩))
  else none

/-! S2.6 -/
def expectDPSFP (i : BitVec 32) : Option ArmInst :=
  let f := fl i
  let d := fun x => some (ArmInst.DPSFP x)
  if f 31 24 == 0b01001110 && f 21 17 == 0b10100 && f 11 10 == 0b10 then
    d (DataProcSFPInst.Crypto_aes ⟨g i 24, g i 22, g i 17, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 21 == 0b11001110011 && f 15 15 == 1 && f 13 12 == 0 then
    d (DataProcSFPInst.Crypto_three_reg_sha512
      ⟨g i 21, g i 16, g i 15, g i 14, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 23 == 0b110011100 && f 15 15 == 0 then
    d (DataProcSFPInst.Crypto_four_reg ⟨g i 23, g i 21, g i 16, g i 15, g i 10, g i 5, g i 0⟩)
  else if f 31 12 == 0b11001110110000001000 then
    d (DataProcSFPInst.Crypto_two_reg_sha512 ⟨g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 28 24 == 0b01110 && f 21 17 == 0b10000 && f 11 10 == 0b10 then
    d (DataProcSFPInst.Advanced_simd_two_reg_misc
      ⟨g i 31, g i 30, g i 29, g i 24, g i 22, g i 17, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 28 21 == 0b01110000 && f 15 15 == 0 && f 10 10 == 1 then
    d (DataProcSFPInst.Advanced_simd_copy
      ⟨g i 31, g i 30, g i 29, g i 21, g i 16, g i 15, g i 11, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 29 24 == 0b101110 && f 21 21 == 0 && f 15 15 == 0 && f 10 10 == 0 then
    d (DataProcSFPInst.Advanced_simd_extract
      ⟨g i 31, g i 30, g i 24, g i 22, g i 21, g i 16, g i 15, g i 11, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 29 24 == 0b001110 && f 21 21 == 0 && f 15 15 == 0 && f 11 10 == 0b10 then
    d (DataProcSFPInst.Advanced_simd_permute
      ⟨g i 31, g i 30, g i 24, g i 22, g i 21, g i 16, g i 15, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 28 19 == 0b0111100000 && f 10 10 == 1 then
    d (DataProcSFPInst.Advanced_simd_modified_immediate
      ⟨g i 31, g i 30, g i 29, g i 19, g i 18, g i 17, g i 16, g i 12, g i 11, g i 10,
       g i 9, g i 8, g i 7, g i 6, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 28 23 == 0b011110 && f 10 10 == 1 && f 22 19 != 0 then
    d (DataProcSFPInst.Advanced_simd_shift_by_immediate
      ⟨g i 31, g i 30, g i 29, g i 23, g i 19, g i 16, g i 11, g i 10, g i 5, g i 0⟩)
  else if f 31 30 == 0b01 && f 28 23 == 0b111110 && f 10 10 == 1 then
    d (DataProcSFPInst.Advanced_simd_scalar_shift_by_immediate
      ⟨g i 30, g i 29, g i 23, g i 19, g i 16, g i 11, g i 10, g i 5, g i 0⟩)
  else if f 31 30 == 0b01 && f 28 21 == 0b11110000 && f 15 15 == 0 && f 10 10 == 1 then
    d (DataProcSFPInst.Advanced_simd_scalar_copy
      ⟨g i 30, g i 29, g i 21, g i 16, g i 15, g i 11, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 29 24 == 0b001110 && f 21 21 == 0 && f 15 15 == 0 && f 11 10 == 0 then
    d (DataProcSFPInst.Advanced_simd_table_lookup
      ⟨g i 31, g i 30, g i 24, g i 22, g i 21, g i 16, g i 15, g i 13, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 28 24 == 0b01110 && f 21 21 == 1 && f 10 10 == 1 then
    d (DataProcSFPInst.Advanced_simd_three_same
      ⟨g i 31, g i 30, g i 29, g i 24, g i 22, g i 21, g i 16, g i 11, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 28 24 == 0b01110 && f 21 21 == 1 && f 11 10 == 0 then
    d (DataProcSFPInst.Advanced_simd_three_different
      ⟨g i 31, g i 30, g i 29, g i 24, g i 22, g i 21, g i 16, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 30 30 == 0 && f 28 24 == 0b11110 && f 21 21 == 1 && f 15 10 == 0 then
    d (DataProcSFPInst.Conversion_between_FP_and_Int
      ⟨g i 31, g i 30, g i 29, g i 24, g i 22, g i 21, g i 19, g i 16, g i 10, g i 5, g i 0⟩)
  else none

/-! S2.7 -/
def expectLDST (i : BitVec 32) : Option ArmInst :=
  let f := fl i
  let d := fun x => some (ArmInst.LDST x)
  if f 31 31 == 0 && f 29 23 == 0b0011000 && f 21 16 == 0 &&
      BenchDomains.multStructOpcodeOk (f 15 12) then
    d (LDSTInst.Advanced_simd_multiple_struct
      ⟨g i 31, g i 30, g i 23, g i 22, g i 16, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 31 31 == 0 && f 29 23 == 0b0011001 && f 21 21 == 0 &&
      BenchDomains.multStructOpcodeOk (f 15 12) then
    d (LDSTInst.Advanced_simd_multiple_struct_post_indexed
      ⟨g i 31, g i 30, g i 23, g i 22, g i 21, g i 16, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 29 27 == 0b101 && f 31 30 != 0b11 && f 25 23 == 0b001 then
    d (LDSTInst.Reg_pair_post_indexed
      ⟨g i 30, g i 27, g i 26, g i 23, g i 22, g i 15, g i 10, g i 5, g i 0⟩)
  else if f 29 27 == 0b101 && f 31 30 != 0b11 && f 25 23 == 0b010 then
    d (LDSTInst.Reg_pair_signed_offset
      ⟨g i 30, g i 27, g i 26, g i 23, g i 22, g i 15, g i 10, g i 5, g i 0⟩)
  else if f 29 27 == 0b101 && f 31 30 != 0b11 && f 25 23 == 0b011 then
    d (LDSTInst.Reg_pair_pre_indexed
      ⟨g i 30, g i 27, g i 26, g i 23, g i 22, g i 15, g i 10, g i 5, g i 0⟩)
  else if f 29 27 == 0b111 && f 25 24 == 0 && f 21 21 == 0 && f 11 10 == 0b00 then
    d (LDSTInst.Reg_unscaled_imm
      ⟨g i 30, g i 27, g i 26, g i 24, g i 22, g i 21, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 29 27 == 0b111 && f 25 24 == 0 && f 21 21 == 0 && f 11 10 == 0b01 then
    d (LDSTInst.Reg_imm_post_indexed
      ⟨g i 30, g i 27, g i 26, g i 24, g i 22, g i 21, g i 12, g i 10, g i 5, g i 0⟩)
  else if f 29 27 == 0b111 && f 25 24 == 0b01 then
    d (LDSTInst.Reg_unsigned_imm ⟨g i 30, g i 27, g i 26, g i 24, g i 22, g i 10, g i 5, g i 0⟩)
  else none

def expectDecode (i : BitVec 32) : Expect :=
  match expectDPI i with
  | some a => .exact a
  | none =>
    match expectBR i with
    | .unknown =>
      match expectDPR i with
      | some a => .exact a
      | none =>
        match expectDPSFP i with
        | some a => .exact a
        | none =>
          match expectLDST i with
          | some a => .exact a
          | none => .unknown
    | e => e

def showRes (r : Option ArmInst) : String :=
  match r with
  | some a => s!"some ({a})"
  | none => "none"

/-- S2.1 (with S2.3–S2.7): a word of a supported class decodes to that class's constructor with
every field equal to the word's bits at the field's position. -/
def decodeFields (i : BenchInput.decode_raw_inst) : Except String Unit :=
  if !BenchDomains.decodeRawInstSupported i then
    -- S2.2 / S2.8: results for words outside the supported classes are unspecified.
    .ok ()
  else
    let r := decode_raw_inst i
    match expectDecode i with
    | .exact a =>
      if r == some a then .ok ()
      else .error s!"decode_raw_inst {hex i} = {showRes r}, expected some ({a})"
    | .cmpBranch sf op imm19 rt =>
      match r with
      | some (ArmInst.BR (BranchInst.Compare_branch c)) =>
        if c.sf == sf && c.op == op && c.imm19 == imm19 && c.Rt == rt then .ok ()
        else .error s!"decode_raw_inst {hex i} = {showRes r}, expected Compare_branch with sf={sf}, op={op}, imm19={imm19}, Rt={rt}"
      | _ => .error s!"decode_raw_inst {hex i} = {showRes r}, expected some (BR (Compare_branch ...))"
    | .unknown =>
      .error s!"internal: supported word {hex i} not classified"

/-- S2.2: the top-level constructor follows op1 = bits 28–25. -/
def groupName (a : ArmInst) : String :=
  match a with
  | .DPI _ => "DPI" | .BR _ => "BR" | .DPR _ => "DPR" | .DPSFP _ => "DPSFP" | .LDST _ => "LDST"

def expectedGroup (i : BitVec 32) : Option String :=
  let op1 := fl i 28 25
  if op1 / 2 == 0b100 then some "DPI"
  else if op1 / 2 == 0b101 then some "BR"
  else if op1 % 8 == 0b101 then some "DPR"
  else if op1 % 8 == 0b111 then some "DPSFP"
  else if op1 % 2 == 0 && (op1 / 4) % 2 == 1 then some "LDST"
  else none

def decodeGroup (i : BenchInput.decode_raw_inst) : Except String Unit :=
  if !BenchDomains.decodeRawInstSupported i then
    -- S2.2: results for words outside the supported classes are unspecified.
    .ok ()
  else
    match expectedGroup i, decode_raw_inst i with
    | some gname, some a =>
      if groupName a == gname then .ok ()
      else .error s!"decode_raw_inst {hex i}: group {groupName a}, expected {gname}"
    | some gname, none => .error s!"decode_raw_inst {hex i} = none, expected group {gname}"
    | none, _ => .error s!"internal: supported word {hex i} has no group"

/-- S2.6: a word with immh (bits 22–19) = 0000 does not decode as Advanced_simd_shift_by_immediate. -/
def decodeShiftImmhNonzero (i : BenchInput.decode_raw_inst) : Except String Unit :=
  if !BenchDomains.decodeRawInstSupported i then
    -- S2.2: results for words outside the supported classes are unspecified.
    .ok ()
  else
    match decode_raw_inst i with
    | some (ArmInst.DPSFP (DataProcSFPInst.Advanced_simd_shift_by_immediate _)) =>
      if fl i 22 19 != 0 then .ok ()
      else .error s!"decode_raw_inst {hex i} is Advanced_simd_shift_by_immediate with immh = 0000"
    | _ => .ok ()

/-! ## S3 mayModifiedRegs -/

def showRegs (l : List RegType) : String :=
  toString (repr l)

/-- Check that every register in `req` is in the `.ok` list (S3.1: lower bounds only). -/
def requireRegs (i : BitVec 32) (req : List RegType) : Except String Unit :=
  match mayModifiedRegs i with
  | .error _ => .ok () -- S3.1: which words give .error is unspecified; only .ok is checked
  | .ok l =>
    match req.find? (fun r => !(l.contains r)) with
    | none => .ok ()
    | some r => .error s!"mayModifiedRegs {hex i} = .ok {showRegs l}, missing {repr r} (required {showRegs req})"

def gpr (i : BitVec 32) (lo : Nat) : RegType := RegType.GPR (g i lo)
def sfp (i : BitVec 32) (lo : Nat) : RegType := RegType.SFP (g i lo)
def dataReg (v : Nat) (i : BitVec 32) (lo : Nat) : RegType := if v == 1 then sfp i lo else gpr i lo

def isPair (i : BitVec 32) : Bool := fl i 29 27 == 0b101 && fl i 31 30 != 0b11 &&
  (fl i 25 23 == 0b001 || fl i 25 23 == 0b010 || fl i 25 23 == 0b011)
def isUnscaled (i : BitVec 32) : Bool :=
  fl i 29 27 == 0b111 && fl i 25 24 == 0 && fl i 21 21 == 0 && fl i 11 10 == 0b00
def isPostIdx (i : BitVec 32) : Bool :=
  fl i 29 27 == 0b111 && fl i 25 24 == 0 && fl i 21 21 == 0 && fl i 11 10 == 0b01
def isUnsignedImm (i : BitVec 32) : Bool := fl i 29 27 == 0b111 && fl i 25 24 == 0b01
def isMulti (i : BitVec 32) : Bool :=
  fl i 31 31 == 0 && fl i 29 23 == 0b0011000 && fl i 21 16 == 0 &&
  BenchDomains.multStructOpcodeOk (fl i 15 12)
def isMultiPost (i : BitVec 32) : Bool :=
  fl i 31 31 == 0 && fl i 29 23 == 0b0011001 && fl i 21 21 == 0 &&
  BenchDomains.multStructOpcodeOk (fl i 15 12)

/-- S3.2: a pair load (L=1) reports its two data registers (GPR when V=0, SFP when V=1). -/
def mmrPairLoad (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  if isPair i && fl i 22 22 == 1 then
    let v := fl i 26 26
    requireRegs i [dataReg v i 0, dataReg v i 10]
  else .ok () -- S3.2: this rule concerns pair loads only

/-- S3.2: a single-register load (opc = 01: LDR/LDUR forms) reports `Rt` (GPR when VR=0, SFP when VR=1). -/
def mmrSingleLoad (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  if (isUnscaled i || isPostIdx i || isUnsignedImm i) && fl i 23 22 == 0b01 then
    requireRegs i [dataReg (fl i 26 26) i 0]
  else .ok () -- S3.2: this rule concerns single-register loads only

/-- S3.2: LD1 (multiple structures, both classes) reports SFP Rt, …, Rt+rpt−1 (mod 32). -/
def mmrLd1Load (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  let op := fl i 15 12
  let rpt := if op == 0b0111 then 1 else if op == 0b1010 then 2
    else if op == 0b0110 then 3 else if op == 0b0010 then 4 else 0
  if (isMulti i || isMultiPost i) && fl i 22 22 == 1 && rpt != 0 then
    let rt := fl i 4 0
    requireRegs i ((List.range rpt).map (fun r => RegType.SFP (BitVec.ofNat 5 ((rt + r) % 32))))
  else .ok () -- S3.2: this rule concerns LD1 only (LD2/LD3/LD4 data registers are unspecified)

/-- S3.2: writeback forms (pair post/pre-indexed, single post-indexed, multiple structures
post-indexed) report GPR Rn, loads and stores alike. -/
def mmrWriteback (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  if (isPair i && (fl i 25 23 == 0b001 || fl i 25 23 == 0b011)) || isPostIdx i || isMultiPost i then
    requireRegs i [gpr i 5]
  else .ok () -- S3.2: no writeback, no register required

/-- S3.3: DPI and DPR instructions report GPR Rd when Rd ≠ 31. -/
def mmrDataProcRd (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  if (BenchDomains.isDPI i || BenchDomains.isDPR i) && fl i 4 0 != 31 then
    requireRegs i [gpr i 0]
  else .ok () -- S3.3: Rd = 31 or another group: nothing required by this rule

def isCopy (i : BitVec 32) : Bool :=
  fl i 31 31 == 0 && fl i 28 21 == 0b01110000 && fl i 15 15 == 0 && fl i 10 10 == 1

/-- S3.3: UMOV and SMOV (Advanced_simd_copy, op=0, imm4 = 0111 / 0101) report GPR Rd. -/
def mmrUmovSmov (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  if isCopy i && fl i 29 29 == 0 && (fl i 14 11 == 0b0111 || fl i 14 11 == 0b0101) then
    requireRegs i [gpr i 0]
  else .ok () -- S3.3: only UMOV/SMOV are covered by this rule

/-- S3.3: FMOV (general): opcode 110 reports GPR Rd, opcode 111 reports SFP Rd. -/
def mmrFmovGeneral (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  let conv := fl i 30 30 == 0 && fl i 28 24 == 0b11110 && fl i 21 21 == 1 && fl i 15 10 == 0
  if conv && (fl i 20 19 == 0b00 || fl i 20 19 == 0b01) then
    if fl i 18 16 == 0b110 then requireRegs i [gpr i 0]
    else if fl i 18 16 == 0b111 then requireRegs i [sfp i 0]
    else .ok () -- S3.3: other conversion instructions have unspecified lists
  else .ok () -- S3.3: only FMOV (general) is covered by this rule

/-- S3.3: instructions writing V[d] (AESE, ADD (vector), DUP (element), INS, EXT, TBL, SSHR,
SHA512H) report SFP Rd. -/
def mmrSfpDest (i : BenchInput.mayModifiedRegs) : Except String Unit :=
  let f := fl i
  let aese := f 31 24 == 0b01001110 && f 21 17 == 0b10100 && f 11 10 == 0b10 &&
    f 23 22 == 0 && f 16 12 == 0b00100
  let addv := f 31 31 == 0 && f 28 24 == 0b01110 && f 21 21 == 1 && f 10 10 == 1 &&
    f 29 29 == 0 && f 15 11 == 0b10000
  let dup := isCopy i && f 29 29 == 0 && f 14 11 == 0b0000
  let insg := isCopy i && f 29 29 == 0 && f 14 11 == 0b0011
  let inse := isCopy i && f 29 29 == 1
  let ext := f 31 31 == 0 && f 29 24 == 0b101110 && f 21 21 == 0 && f 15 15 == 0 &&
    f 10 10 == 0 && f 23 22 == 0
  let tbl := f 31 31 == 0 && f 29 24 == 0b001110 && f 21 21 == 0 && f 15 15 == 0 &&
    f 11 10 == 0 && f 23 22 == 0 && f 12 12 == 0
  let sshr := f 31 31 == 0 && f 28 23 == 0b011110 && f 10 10 == 1 && f 22 19 != 0 &&
    f 29 29 == 0 && f 15 11 == 0b00000
  let sha512h := f 31 21 == 0b11001110011 && f 15 15 == 1 && f 13 12 == 0 &&
    f 14 14 == 0 && f 11 10 == 0
  if aese || addv || dup || insg || inse || ext || tbl || sshr || sha512h then
    requireRegs i [sfp i 0]
  else .ok () -- S3.3: other DPSFP instructions are not covered by this rule

end BenchProps
