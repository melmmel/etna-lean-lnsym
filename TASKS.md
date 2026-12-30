# lnsym-lean — ETNA Tasks

Total tasks: 8

## Task Index

| Task | Variant | Strategy | Property | Witness |
|------|---------|----------|----------|---------|
| 001 | `ldst_may_modified_regs_c0d5bee_1` | basaltRandom | `MmrSingleLoad` | `0xf9400408#32` |
| 002 | `ldst_may_modified_regs_c0d5bee_1` | basaltFuzz | `MmrSingleLoad` | `0xf9400408#32` |
| 003 | `ldst_may_modified_regs_c0d5bee_1` | basaltFuzzCmp | `MmrSingleLoad` | `0xf9400408#32` |
| 004 | `ldst_may_modified_regs_c0d5bee_1` | basaltHybridCmp | `MmrSingleLoad` | `0xf9400408#32` |
| 005 | `smov_umov_w_form_footprint_49f8a1d_1` | basaltRandom | `MmrUmovSmov` | `0x0e0a3c20#32` |
| 006 | `smov_umov_w_form_footprint_49f8a1d_1` | basaltFuzz | `MmrUmovSmov` | `0x0e0a3c20#32` |
| 007 | `smov_umov_w_form_footprint_49f8a1d_1` | basaltFuzzCmp | `MmrUmovSmov` | `0x0e0a3c20#32` |
| 008 | `smov_umov_w_form_footprint_49f8a1d_1` | basaltHybridCmp | `MmrUmovSmov` | `0x0e0a3c20#32` |

## Witness Catalog

- `0xf9400408#32` — ldr x8, [x0, #8]: [] instead of [GPR 8]
- `0x0e0a3c20#32` — umov w0, v1.h[2]: [SFP 0] instead of [GPR 0]
