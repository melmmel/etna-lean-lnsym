import Arm


instance : Repr Std.Format := ⟨fun a _ => repr (toString a)⟩

namespace BenchInput

/-- The input of `decode_raw_inst`. -/
abbrev decode_raw_inst := BitVec 32

/-- The input of `mayModifiedRegs`. -/
abbrev mayModifiedRegs := BitVec 32

end BenchInput

-- Each entry point's input and result types have `Repr`.
example : Repr (BitVec 32) := inferInstance
example : Repr (Option ArmInst) := inferInstance
example : Repr (BitVec 32) := inferInstance
example : Repr (Except Std.Format (List RegType)) := inferInstance
