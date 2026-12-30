import BasaltLnsym.InputTypes
import BasaltLnsym.InputConstraints
import Basalt.Combinators

namespace BenchGens

/-- Build a word from (field value, field low bit) pairs (S1). -/
def mkWord (fs : List (Nat × Nat)) : BitVec 32 :=
  BitVec.ofNat 32 (fs.foldl (fun acc p => acc + p.1 * 2 ^ p.2) 0)

/-- A uniform value of an `n`-bit field. -/
def bits [Gen G] (n : Nat) : G Nat := chooseNat 0 (2 ^ n - 1)

/-! DPI -/
def genC3 [Gen G] : G (BitVec 32) := do
  let op ← bits 1; let immlo ← bits 2; let immhi ← bits 19; let rd ← bits 5
  return mkWord [(op, 31), (immlo, 29), (0b10000, 24), (immhi, 5), (rd, 0)]

def genC4 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let op ← bits 1; let s ← bits 1; let sh ← bits 1
  let imm12 ← bits 12; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (op, 30), (s, 29), (0b100010, 23), (sh, 22), (imm12, 10), (rn, 5), (rd, 0)]

def genC5 [Gen G] : G (BitVec 32) := do
  -- (sf, N) ∈ {(0,0), (1,0), (1,1)} (C6)
  let sfN ← elements [((0 : Nat), (0 : Nat)), (1, 0), (1, 1)]
  let opc ← bits 2; let immr ← bits 6; let imms ← bits 6; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sfN.1, 31), (opc, 29), (0b100100, 23), (sfN.2, 22), (immr, 16), (imms, 10), (rn, 5), (rd, 0)]

def genC7 [Gen G] : G (BitVec 32) := do
  let opc ← elements [(0 : Nat), 2, 3]  -- C8
  -- (sf, hw): sf=1 any hw, sf=0 hw ∈ {00, 01} (C9)
  let sfHw ← elements [((0 : Nat), (0 : Nat)), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]
  let imm16 ← bits 16; let rd ← bits 5
  return mkWord [(sfHw.1, 31), (opc, 29), (0b100101, 23), (sfHw.2, 21), (imm16, 5), (rd, 0)]

def genC10 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let opc ← chooseNat 0 2  -- C11; N = sf (C12)
  let immr ← bits 6; let imms ← bits 6; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (opc, 29), (0b100110, 23), (sf, 22), (immr, 16), (imms, 10), (rn, 5), (rd, 0)]

/-! BR -/
def genC13 [Gen G] : G (BitVec 32) := do
  let imm19 ← bits 19; let o0 ← bits 1; let cond ← bits 4
  return mkWord [(0x54, 24), (imm19, 5), (o0, 4), (cond, 0)]

def genC14 [Gen G] : G (BitVec 32) := do
  let crm ← bits 4; let op2 ← bits 3
  return mkWord [(0xD5032, 12), (crm, 8), (op2, 5), (0b11111, 0)]

def genC15 [Gen G] : G (BitVec 32) := do
  let opc ← bits 4; let op2 ← bits 5; let op3 ← bits 6; let rn ← bits 5; let op4 ← bits 5
  return mkWord [(0b1101011, 25), (opc, 21), (op2, 16), (op3, 10), (rn, 5), (op4, 0)]

def genC16 [Gen G] : G (BitVec 32) := do
  let op ← bits 1; let imm26 ← bits 26
  return mkWord [(op, 31), (0b00101, 26), (imm26, 0)]

def genC17 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let op ← bits 1; let imm19 ← bits 19; let rt ← bits 5
  return mkWord [(sf, 31), (0b011010, 25), (op, 24), (imm19, 5), (rt, 0)]

/-! DPR -/
def genC18 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let opc ← bits 2; let shift ← bits 2; let n ← bits 1
  let rm ← bits 5; let imm6 ← bits 6; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (opc, 29), (0b01010, 24), (shift, 22), (n, 21), (rm, 16), (imm6, 10), (rn, 5), (rd, 0)]

def genC19 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let op ← bits 1; let s ← bits 1; let shift ← bits 2
  let rm ← bits 5; let imm6 ← bits 6; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (op, 30), (s, 29), (0b01011, 24), (shift, 22), (rm, 16), (imm6, 10), (rn, 5), (rd, 0)]

def genC20 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let op ← bits 1; let s ← bits 1
  let rm ← bits 5; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (op, 30), (s, 29), (0b11010000, 21), (rm, 16), (rn, 5), (rd, 0)]

def genC21 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let op ← bits 1  -- S = 0 (C22)
  let rm ← bits 5; let cond ← bits 4; let op2 ← bits 1  -- op2 = 0x (C22)
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (op, 30), (0b11010100, 21), (rm, 16), (cond, 12), (op2, 10), (rn, 5), (rd, 0)]

def genC23 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let s ← bits 1; let rm ← bits 5; let opcode ← bits 6
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (s, 29), (0b11010110, 21), (rm, 16), (opcode, 10), (rn, 5), (rd, 0)]

def genC24 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let s ← bits 1; let opcode2 ← bits 5; let opcode ← bits 6
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (1, 30), (s, 29), (0b11010110, 21), (opcode2, 16), (opcode, 10), (rn, 5), (rd, 0)]

def genC25 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let op54 ← bits 2; let op31 ← bits 3; let rm ← bits 5
  let o0 ← bits 1; let ra ← bits 5; let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (op54, 29), (0b11011, 24), (op31, 21), (rm, 16), (o0, 15), (ra, 10), (rn, 5), (rd, 0)]

/-! DPSFP -/
def genC26 [Gen G] : G (BitVec 32) := do
  let size ← bits 2; let opcode ← bits 5; let rn ← bits 5; let rd ← bits 5
  return mkWord [(0b01001110, 24), (size, 22), (0b10100, 17), (opcode, 12), (0b10, 10), (rn, 5), (rd, 0)]

def genC27 [Gen G] : G (BitVec 32) := do
  let rm ← bits 5; let o ← bits 1; let opcode ← bits 2; let rn ← bits 5; let rd ← bits 5
  return mkWord [(0b11001110011, 21), (rm, 16), (1, 15), (o, 14), (opcode, 10), (rn, 5), (rd, 0)]

def genC28 [Gen G] : G (BitVec 32) := do
  let op0 ← bits 2; let rm ← bits 5; let ra ← bits 5; let rn ← bits 5; let rd ← bits 5
  return mkWord [(0b110011100, 23), (op0, 21), (rm, 16), (ra, 10), (rn, 5), (rd, 0)]

def genC29 [Gen G] : G (BitVec 32) := do
  let opcode ← bits 2; let rn ← bits 5; let rd ← bits 5
  return mkWord [(0b11001110110000001000, 12), (opcode, 10), (rn, 5), (rd, 0)]

def genC30 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let u ← bits 1; let size ← bits 2; let opcode ← bits 5
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (u, 29), (0b01110, 24), (size, 22), (0b10000, 17), (opcode, 12), (0b10, 10), (rn, 5), (rd, 0)]

def genC31 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let op ← bits 1; let imm5 ← bits 5; let imm4 ← bits 4
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (op, 29), (0b01110000, 21), (imm5, 16), (imm4, 11), (1, 10), (rn, 5), (rd, 0)]

def genC32 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let op2 ← bits 2; let rm ← bits 5; let imm4 ← bits 4
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (0b101110, 24), (op2, 22), (rm, 16), (imm4, 11), (rn, 5), (rd, 0)]

def genC33 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let size ← bits 2; let rm ← bits 5; let opcode ← bits 3
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (0b001110, 24), (size, 22), (rm, 16), (opcode, 12), (0b10, 10), (rn, 5), (rd, 0)]

def genC34 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let op ← bits 1; let abc ← bits 3; let cmode ← bits 4
  let o2 ← bits 1; let defgh ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (op, 29), (0b0111100000, 19), (abc, 16), (cmode, 12), (o2, 11), (1, 10), (defgh, 5), (rd, 0)]

def genC35 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let u ← bits 1; let immh ← chooseNat 1 15  -- C36
  let immb ← bits 3; let opcode ← bits 5; let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (u, 29), (0b011110, 23), (immh, 19), (immb, 16), (opcode, 11), (1, 10), (rn, 5), (rd, 0)]

def genC37 [Gen G] : G (BitVec 32) := do
  let u ← bits 1; let immh ← bits 4; let immb ← bits 3; let opcode ← bits 5
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(0b01, 30), (u, 29), (0b111110, 23), (immh, 19), (immb, 16), (opcode, 11), (1, 10), (rn, 5), (rd, 0)]

def genC38 [Gen G] : G (BitVec 32) := do
  let op ← bits 1; let imm5 ← bits 5; let imm4 ← bits 4; let rn ← bits 5; let rd ← bits 5
  return mkWord [(0b01, 30), (op, 29), (0b11110000, 21), (imm5, 16), (imm4, 11), (1, 10), (rn, 5), (rd, 0)]

def genC39 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let op2 ← bits 2; let rm ← bits 5; let len ← bits 2; let op ← bits 1
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (0b001110, 24), (op2, 22), (rm, 16), (len, 13), (op, 12), (rn, 5), (rd, 0)]

def genC40 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let u ← bits 1; let size ← bits 2; let rm ← bits 5; let opcode ← bits 5
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (u, 29), (0b01110, 24), (size, 22), (1, 21), (rm, 16), (opcode, 11), (1, 10), (rn, 5), (rd, 0)]

def genC41 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let u ← bits 1; let size ← bits 2; let rm ← bits 5; let opcode ← bits 4
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(q, 30), (u, 29), (0b01110, 24), (size, 22), (1, 21), (rm, 16), (opcode, 12), (rn, 5), (rd, 0)]

def genC42 [Gen G] : G (BitVec 32) := do
  let sf ← bits 1; let s ← bits 1; let ftype ← bits 2; let rmode ← bits 2; let opcode ← bits 3
  let rn ← bits 5; let rd ← bits 5
  return mkWord [(sf, 31), (s, 29), (0b11110, 24), (ftype, 22), (1, 21), (rmode, 19), (opcode, 16), (rn, 5), (rd, 0)]

/-! LDST -/

def genC43 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let l ← bits 1
  let opcode ← elements [(0b0000 : Nat), 0b0010, 0b0100, 0b0110, 0b0111, 0b1000, 0b1010]  -- C45
  let size ← bits 2; let rn ← bits 5; let rt ← bits 5
  return mkWord [(q, 30), (0b0011000, 23), (l, 22), (opcode, 12), (size, 10), (rn, 5), (rt, 0)]

def genC44 [Gen G] : G (BitVec 32) := do
  let q ← bits 1; let l ← bits 1; let rm ← bits 5
  let opcode ← elements [(0b0000 : Nat), 0b0010, 0b0100, 0b0110, 0b0111, 0b1000, 0b1010]  -- C45
  let size ← bits 2; let rn ← bits 5; let rt ← bits 5
  return mkWord [(q, 30), (0b0011001, 23), (l, 22), (rm, 16), (opcode, 12), (size, 10), (rn, 5), (rt, 0)]

/-- C46 / C47 / C48 by `b[25:23]`. -/
def genPair [Gen G] (kind : Nat) : G (BitVec 32) := do
  let opc ← chooseNat 0 2  -- C49
  let v ← bits 1; let l ← bits 1; let imm7 ← bits 7; let rt2 ← bits 5
  let rn ← bits 5; let rt ← bits 5
  return mkWord [(opc, 30), (0b101, 27), (v, 26), (kind, 23), (l, 22), (imm7, 15), (rt2, 10), (rn, 5), (rt, 0)]

/-- C50 / C51 by `b[11:10]`. -/
def genSingle [Gen G] (kind : Nat) : G (BitVec 32) := do
  let size ← bits 2; let vr ← bits 1; let opc ← bits 2; let imm9 ← bits 9
  let rn ← bits 5; let rt ← bits 5
  return mkWord [(size, 30), (0b111, 27), (vr, 26), (opc, 22), (imm9, 12), (kind, 10), (rn, 5), (rt, 0)]

def genC52 [Gen G] : G (BitVec 32) := do
  let size ← bits 2; let v ← bits 1; let opc ← bits 2; let imm12 ← bits 12
  let rn ← bits 5; let rt ← bits 5
  return mkWord [(size, 30), (0b111, 27), (v, 26), (0b01, 24), (opc, 22), (imm12, 10), (rn, 5), (rt, 0)]

/-- A supported word: each supported class (C3–C52) equally likely. -/
def supported [Gen G] : G (BitVec 32) :=
  oneOf [fun _ => genC3, fun _ => genC4, fun _ => genC5, fun _ => genC7, fun _ => genC10,
         fun _ => genC13, fun _ => genC14, fun _ => genC15, fun _ => genC16, fun _ => genC17,
         fun _ => genC18, fun _ => genC19, fun _ => genC20, fun _ => genC21, fun _ => genC23,
         fun _ => genC24, fun _ => genC25,
         fun _ => genC26, fun _ => genC27, fun _ => genC28, fun _ => genC29, fun _ => genC30,
         fun _ => genC31, fun _ => genC32, fun _ => genC33, fun _ => genC34, fun _ => genC35,
         fun _ => genC37, fun _ => genC38, fun _ => genC39, fun _ => genC40, fun _ => genC41,
         fun _ => genC42,
         fun _ => genC43, fun _ => genC44, fun _ => genPair 0b001, fun _ => genPair 0b010,
         fun _ => genPair 0b011, fun _ => genSingle 0b00, fun _ => genSingle 0b01, fun _ => genC52]

/-- A word outside the supported set: uniform 32-bit word, filtered. -/
def unsupported [Gen G] : G (BitVec 32) :=
  suchThat (do let w ← bits 32; return BitVec.ofNat 32 w)
    (fun w => !BenchDomains.decodeRawInstSupported w)

/-- Any word: half supported, half other words (the two cases of the domain). -/
def anyWord [Gen G] : G (BitVec 32) :=
  oneOf [fun _ => unsupported, fun _ => supported]

def decodeRawInstAny [Gen G] : G BenchInput.decode_raw_inst := anyWord
def decodeRawInstSupported [Gen G] : G BenchInput.decode_raw_inst := supported
def mayModifiedRegsAny [Gen G] : G BenchInput.mayModifiedRegs := anyWord
def mayModifiedRegsSupported [Gen G] : G BenchInput.mayModifiedRegs := supported

end BenchGens
