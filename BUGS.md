# lnsym-lean — Injected Bugs

ETNA workload for LNSym (leanprover/LNSym), a Lean 4 model of the Arm v8 instruction set. Each
variant puts back one historical bug by applying a patch to a pinned base commit. The properties,
generator and domain were written by BasaltBench's agents (github.com/melmmel/BasaltBench-pipeline,
benchmark `lnsym`) from a specification of `mayModifiedRegs`; all strategies are Basalt's.

Total mutations: 2

## Bug Index

| # | Variant | Name | Location | Injection | Fix Commit |
|---|---------|------|----------|-----------|------------|
| 1 | `ldst_may_modified_regs_c0d5bee_1` | `ldst_may_modified_regs` | `Arm/Decode.lean:260` | `patch` | `c0d5bee5cf94184e659b9e5d87ec67a2b4e5fc08` |
| 2 | `smov_umov_w_form_footprint_49f8a1d_1` | `smov_umov_w_form_footprint` | `Arm/Decode.lean:188` | `patch` | `49f8a1d9e46f8dcfc345f4bc15d35b0ba845ff5c` |

## Property Mapping

| Variant | Property | Witness(es) |
|---------|----------|-------------|
| `ldst_may_modified_regs_c0d5bee_1` | `MmrSingleLoad` | `0xf9400408#32` |
| `smov_umov_w_form_footprint_49f8a1d_1` | `MmrUmovSmov` | `0x0e0a3c20#32` |

## Framework Coverage

| Property | basaltRandom | basaltFuzz | basaltFuzzCmp | basaltHybridCmp |
|----------|-------------:|-----------:|--------------:|----------------:|
| `MmrSingleLoad` | ✓ | ✓ | ✓ | ✓ |
| `MmrUmovSmov` | ✓ | ✓ | ✓ | ✓ |

## Bug Details

### 1. unnamed

- **Property**: `MmrSingleLoad`, `MmrUmovSmov`

### 2. ldst_may_modified_regs

- **Variant**: `ldst_may_modified_regs_c0d5bee_1`
- **Location**: `Arm/Decode.lean:260` (inside `LDST.mayModifiedRegs`)
- **Property**: `MmrSingleLoad`
- **Witness(es)**:
  - `0xf9400408#32` — ldr x8, [x0, #8]: [] instead of [GPR 8]
- **Source**: [#257](https://github.com/leanprover/LNSym/pull/257) — LDST.mayModifiedRegs: report load destinations and base writeback (#252) (#257)
  > LDST.mayModifiedRegs had loads and stores swapped: loads reported no modified registers while
  > stores reported their data registers. Post-indexed loads left out the written-back base register,
  > unscaled GPR loads were reported as SFP writes, and multiple-structure transfers counted only rpt
  > registers instead of rpt*selem. For example, ldr x8, [x0, #8] gave [] instead of [GPR 8].
- **Fix commit**: `c0d5bee5cf94184e659b9e5d87ec67a2b4e5fc08` — LDST.mayModifiedRegs: report load destinations and base writeback (#252) (#257)
- **Invariant violated**: A single-register load (LDR/LDUR forms) reports its data register Rt among the registers it may modify: GPR Rt when V = 0, SFP Rt when V = 1 (specification S3.2).
- **How the mutation triggers**: With loads and stores swapped in LDST.mayModifiedRegs, a load reports no registers: mayModifiedRegs 0xf9400408 (ldr x8, [x0, #8]) returns [] instead of [GPR 8].

### 3. smov_umov_w_form_footprint

- **Variant**: `smov_umov_w_form_footprint_49f8a1d_1`
- **Location**: `Arm/Decode.lean:188` (inside `DPSFP.isGPRdest`)
- **Property**: `MmrUmovSmov`
- **Witness(es)**:
  - `0x0e0a3c20#32` — umov w0, v1.h[2]: [SFP 0] instead of [GPR 0]
- **Source**: [#259](https://github.com/leanprover/LNSym/pull/259) — SMOV/UMOV: Rd = 31 is XZR, and W forms have a GPR destination (#253) (#259)
  > DPSFP.isGPRdest required Q = 1 for SMOV/UMOV, so mayModifiedRegs reported an SFP write instead of
  > a GPR write for the 32-bit W forms (Q = 0). For example, umov w0, v1.h[2] gave [SFP 0] instead of
  > [GPR 0]. The patch also brings back exec_smov_umov writing Rd = 31 to SP instead of discarding
  > the write to XZR.
- **Fix commit**: `49f8a1d9e46f8dcfc345f4bc15d35b0ba845ff5c` — SMOV/UMOV: Rd = 31 is XZR, and W forms have a GPR destination (#253) (#259)
- **Invariant violated**: UMOV and SMOV (Advanced SIMD copy, op = 0, imm4 = 0111 / 0101) report their destination Rd as a GPR among the registers they may modify (specification S3.3).
- **How the mutation triggers**: With isGPRdest requiring Q = 1, the W forms (Q = 0) report an SFP destination: mayModifiedRegs 0x0e0a3c20 (umov w0, v1.h[2]) returns [SFP 0] instead of [GPR 0].
