import Basalt.Combinators
import Basalt.Fuzz.Runner
import Basalt.IO.Backend
import BasaltLnsym.Gens
import BasaltLnsym.Props

/-!
# The `basalt_fuzz` executable

The workload's properties, run by Basalt's backends:
`basalt_fuzz [--backend=…] <property> [flags]` (Basalt's `fuzz-run/README.md`). Built by Basalt's
`fuzz-run/build.sh`, never by `lake build`, since it links libFuzzer.
-/

open Basalt.PBT

namespace BasaltLnsym

/-- A property on `mayModifiedRegs`'s supported inputs: draw an input, discard it outside the
domain, and fail with the property's message if the property does not hold. -/
def mmr (p : BenchInput.mayModifiedRegs → Except String Unit) : Property := fun G _ => do
  let x ← BenchGens.mayModifiedRegsSupported (G := G)
  assume (BenchDomains.mayModifiedRegsSupported x)
  match p x with
  | .ok () => pure ()
  | .error e => throw (.fail s!"{reprStr x}: {e}")

/-- S3.2: a single-register load (LDR/LDUR forms) reports its data register `Rt`. Detects
`ldst_may_modified_regs_c0d5bee_1`. (`property_<name>` is the name `etna workload check` looks
for.) -/
def property_mmr_single_load : Property := mmr BenchProps.mmrSingleLoad

/-- S3.3: UMOV and SMOV report their destination `Rd` as a GPR. Detects
`smov_umov_w_form_footprint_49f8a1d_1`. -/
def property_mmr_umov_smov : Property := mmr BenchProps.mmrUmovSmov

/-- The properties, by the names Etna uses. -/
def props : List (String × Property) :=
  [("MmrSingleLoad", property_mmr_single_load),
   ("MmrUmovSmov", property_mmr_umov_smov)]

end BasaltLnsym

def main (args : List String) : IO Unit :=
  Basalt.PBT.dispatch "basalt_fuzz" BasaltLnsym.props args
