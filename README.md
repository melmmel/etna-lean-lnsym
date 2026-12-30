# lnsym-lean: an Etna workload for LNSym

An [Etna](https://github.com/alpaylan/etna-cli) workload built from
[LNSym](https://github.com/leanprover/LNSym), a Lean 4 model of the Arm v8 instruction set. Each
variant puts back one historical LNSym bug by applying a patch to a pinned base commit, and is
paired with a property that detects it. All strategies are Basalt's: random testing and three
kinds of coverage-guided fuzzing.

LNSym's own README is kept as [README-lnsym.md](./README-lnsym.md). LNSym is licensed under
Apache 2.0 ([LICENSE](./LICENSE)).

## What is tested

The function under test is `mayModifiedRegs : BitVec 32 → Except Format (List RegType)`
(`Arm/Decode.lean`): the registers an instruction word may write.

| Variant | Fix commit | Bug | Property |
|---|---|---|---|
| `ldst_may_modified_regs_c0d5bee_1` | [`c0d5bee`](https://github.com/leanprover/LNSym/commit/c0d5bee5cf94184e659b9e5d87ec67a2b4e5fc08) | loads and stores swapped in `LDST.mayModifiedRegs` | `MmrSingleLoad` |
| `smov_umov_w_form_footprint_49f8a1d_1` | [`49f8a1d`](https://github.com/leanprover/LNSym/commit/49f8a1d9e46f8dcfc345f4bc15d35b0ba845ff5c) | SMOV/UMOV W forms reported as SFP writes | `MmrUmovSmov` |

[BUGS.md](./BUGS.md) and [TASKS.md](./TASKS.md), generated from [etna.toml](./etna.toml), give the
details and the witnesses.

Strategies (Basalt's
[`fuzz-run/README.md`](https://github.com/hgoldstein95/basalt/blob/main/fuzz-run/README.md)):

| Strategy | Basalt backend and flags |
|---|---|
| `basaltRandom` | `--backend=io-cov`: random testing, with coverage counted as the fuzzing backend counts it |
| `basaltFuzz` | `--backend=fuzz`: coverage-guided fuzzing with libFuzzer |
| `basaltFuzzCmp` | `--backend=fuzz --cmp`: fuzzing that plants values from the code's comparisons |
| `basaltHybridCmp` | `--backend=fuzz --hybrid --cmp`: random and fuzzing rounds in turn, with `--cmp` |

## Running with Etna

```sh
etna experiment new my-experiment
cd my-experiment
etna workload add https://github.com/melmmel/etna-lean-lnsym.git --ref etna
etna experiment run --tests lnsym-lean
etna experiment compare
```

`etna workload add` writes `tests/lnsym-lean.json`: the unmutated program and each variant, with
every property × strategy, at 10 trials each. Edit that file to change the trials or the tasks.

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain, v4.36.0, is
installed from `lean-toolchain`), git, and a C compiler. Tested on Linux (x86_64).

## Layout

| Path | What it holds |
|---|---|
| `Arm/`, `Specs/`, … | LNSym, at `base_commit` |
| `patches/` | one patch per variant; applied forward, it puts the bug back |
| `basalt/` | a Lake package of its own, which requires LNSym (`..`), Basalt and etna-lean-lib |
| `basalt/BasaltLnsym/{InputTypes,InputConstraints,Gens,Props}.lean` | the input type, domain, generator and properties |
| `basalt/BasaltLnsym/FuzzMain.lean` | `basalt_fuzz`: the properties, run by Basalt's backends |
| `basalt/BasaltLnsym/Main.lean` | `etna_basalt`: the runner Etna calls |
| `etna.toml`, `steps.json`, `marauder.toml` | the workload's description, build and run steps, and marauders' Lean settings |

Etna runs `etna_basalt LNSym active <property> <strategy> --seed N`. For each property, the runner
starts `basalt_fuzz` with the strategy's backend and flags, reads its exit code and output, and
prints one JSON line.

## Changes to LNSym itself

On top of `base_commit` `49f8a1d`:

- Lean v4.36.0 (`lean-toolchain`), for Basalt; `Arm` builds without source changes.
- The ELFSage and doc-gen4 requirements are dropped (`lakefile.lean`): ELFSage is used only by
  `Tests/ELFParser/*` and has no v4.36.0 port, and doc-gen4 builds the documentation. The
  workload builds only `Arm`, which needs neither.
- `lakefile.lean` instruments `Arm` and `Specs` for coverage in a fuzz build only; an ordinary
  build is unchanged.
- `.gitignore` ignores `.marauders/`, where marauders records the active patch.
