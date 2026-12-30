/-
The Basalt side of the LNSym workload: the generator, the domain and the properties written
by BasaltBench's agents (github.com/melmmel/BasaltBench-pipeline, benchmark `lnsym`), and the
runner for the Basalt strategies. A package of its own so that the workload's root package
needs no Basalt or Mathlib.
-/
import Lake
open Lake DSL

package «etna-lean-lnsym-basalt» where

require «lnsym» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "08d314691a93f5c749e1bf578cc0b4d1736104d6"

@[default_target] lean_lib BasaltLnsym where
  roots := #[`BasaltLnsym.InputTypes, `BasaltLnsym.InputConstraints,
             `BasaltLnsym.Gens, `BasaltLnsym.Props]
