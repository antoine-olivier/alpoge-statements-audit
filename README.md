# Independent Verification & Audit Artifacts for `statements_only.tar.gz`

Author: **Antoine Olivier** — `@_antoineolivier`, ORCID `0009-0009-9710-3682`.
Target archive: `https://alpo.ge/statements_only.tar.gz`, SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, 41 Lean 4 files, 7,424 lines.
Toolchain: `leanprover/lean4:v4.34.0-rc2`; 41-file audit under `unshare -rn` with Mathlib `bbcd1968ee6950abe88b85dba6995da346c4b2a8`; Euler rebuild under dead-proxy WSL with Euler's pinned Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`.

> This repository contains **only** standalone, independently reproducible mathematical artifacts, zero-`sorryAx` Lean 4 proofs, SHA-256 signature locks, and Python stdlib verifiers.

## Quick Verification

Run `python verify_all.py` to check all SHA-256 hashes, Lean axiom logs, Day-0 lock, and JSON summaries in under one second. Run `python skolem/verify_certificates.py` to independently re-verify all `11,001` Skolem certificates from scratch.

```bash
python verify_all.py
python skolem/verify_certificates.py
```

## Summary of Verified Results

| Component | Verified Outcome | Artifact |
|---|---|---|
| Offline compilation | `41 / 41` files `rc=0`, `0` errors, `0` axioms/opaque, `1` `sorry`/file | `audit/AUDIT_41_REPORT.md` |
| Day-0 SHA-256 lock | `1,162` declarations locked in v2; v1 report locked `1,101` | `locks/DAY0_LOCK_V2_ALPOGE41.json` |
| Clean-room twins | Sealed `2026-12-08T09:20:13Z` before `09:22:31Z` download; `5 / 5` files `0 sorry` | `cleanroom/` |
| Kernel-checked Lean 4 proofs | `15` standalone files, `50` proved theorems with `0 sorryAx` on standard axioms only | `lean/` and `logs/` |
| Certified Skolem benchmark | `11,001 / 11,001` certified, orders 3–5 + Berstel, `0` false certificates | `skolem/` |
| FLINT/Arb explicit-constant audit | 4 high-quality `abc` triples + 1 Masser `ε = 0` witness + `FueterPolyaExplicit` `n = 3` witness at 80 dps | `audit/alpoge41_arb_audit.json` |
| Independent `EulerBlowupPublic` audit | 3/3 WSL rebuild from source PASS: `lake build` 4,203 jobs clean, standard axioms on `TorusEuler.theorem11`, `leanchecker --fresh` exit `0`; dead-proxy WSL, paper PDF not compared | `euler/` |

## Kernel-Verified Lean 4 Files

All `50` proved theorems depend only on `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`. Eleven files contain zero `sorry` declarations; `Bridge_Abc`, `Bridge_Skolem`, `Mutant_Abc`, and `Shortcut_01_SkolemProblem` retain the archive's verbatim `theorem statement := sorry` declaration without using it.

| File | Verified Theorem / Result |
|---|---|
| `lean/Bridge_Abc.lean` | `AbcInequalityRationals.AbcInequality → CleanRoom.Abc.AbcConjecture` |
| `lean/Bridge_Skolem.lean` | `SkolemProblem.SkolemDecidable ↔ CleanRoom.Skolem.SkolemComputable` |
| `lean/Shortcut_01_SkolemProblem.lean` | Proves classical `∃ B` and `DecidablePred` shortcuts are free, and confirms `SkolemProblem.lean` blocks both |
| `lean/Mutant_Abc.lean` | Refutes dropping `a.Coprime b` and refutes setting `ε = 0` |
| `lean/Mutant_FueterPolya.lean` | Refutes dropping `Odd n` and refutes dropping the lower bound at odd `n = 3` |
| `lean/HeightNormalization.lean` | Proves `Height.logHeight₁ (n : K) = [K:ℚ] * log n` and confirms exact field-independence on `n : ℕ` after dividing by `finrank ℚ K` |
| `lean/Bridge_I1_UniformMordellCountSharp_UniformMordellCount.lean` | `UniformMordellCountSharp.Statement → UniformMordellCount.Statement` |
| `lean/Bridge_I2_EffectiveMordell_MordellPlaneCurves.lean` | `EffectiveMordell.Plane ↔ MordellPlaneCurves.Statement` and `EffectiveMordell.Statement → MordellPlaneCurves.Statement` |
| `lean/Bridge_I3_EffectiveFaltingsCosets_EffectiveFaltings.lean` | `EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement` and `CutOutInWeight → AckermannBounds` |
| `lean/Bridge_I4_SzpiroSharp_Szpiro.lean` | `SzpiroConjectureSharp.Statement → SzpiroConjecture.OverRationals` |
| `lean/Bridge_I5_AbcRelative_AbcFields.lean` | `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`, all 3 conjuncts |
| `lean/Bridge_I6_BombieriLangHypersurface_BombieriLang.lean` | `BombieriLangHypersurface.Statement → BombieriLangConjecture.BombieriLang` |
| `lean/Verify_EffectiveFaltingsCosets_l414.lean` | Proves `jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5)` for all `j, b`, `EffectiveFaltingsCosets.lean:414` |
| `lean/Verify_SharpMordell_DiscMordell_LowDeg.lean` | Proves `diffHeight α = 0` for `n ≤ 2` and `0 ≤ P.conductor`, covering `g = 0` under explicit `hdeg`; `g = 1, deg = 0` open |
| `lean/Verify_Dedekind_Compositum_CharPos.lean` | Proves fixed-subspace inequality via Grassmann's formula, giving effective virtual Artin character under unformalized Frobenius reciprocity |

## Independent Skolem p-adic Benchmark

- Exact integer arithmetic with zero floats certifies `11,001` non-degenerate linear recurrences. The corpus covers 4,000 order-3 sequences plus Berstel, 3,500 order-4, and 3,500 order-5.
- `skolem/verify_certificates.py` uses Python stdlib only and accepts `11,001 / 11,001` certificates with `0` false positives. All `37 / 37` adversarial self-tests pass, including Berstel's 6 zeros `[0, 1, 4, 6, 13, 52]`.
