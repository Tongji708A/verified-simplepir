# Verified SimplePIR & DoublePIR LWE Hint Preprocessing in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-simplepir/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-simplepir/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval* by Alexandra Henzinger, Matthew M. Hong, Henry Corrigan-Gibbs, Sarah Meiklejohn, and Vinod Vaikuntanathan (32nd USENIX Security Symposium — USENIX Security 2023, pp. 3889–3905), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **SimplePIR** (24 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact LWE Hint Cancellation (`LWEMatrixHintCancellation.lean`)**: Proves bilinearity `D · (A s + e + Δ u_j) - (D A) s = Δ (D u_j) + D e`, showing why the online server performs **only one plaintext matrix-vector multiplication `D · q`** with zero FHE/NTT operations!
- **Sharp Rounding Decryption Threshold (`ScaledRoundingNoiseBound.lean`)**: Proves over `ℤ` that centered division `(Δ * m + noise + Δ / 2) / Δ = m` holds whenever `- (Δ / 2) ≤ noise` and `noise + Δ / 2 < Δ`, coupled with Cauchy/L1 row-noise bound `|∑_j D_{i,j} e_j| ≤ m_cols · B_D · B_e`!
- **Square-Grid & DoublePIR Bandwidth Scaling (`SquareReshapeAndDoublePIR.lean`)**: Proves why `√N × √N` minimizes `rows + cols` (`2√N < N + 1` for `√N ≥ 2`) and how DoublePIR's two-stage hint cuts per-query answer size from `√N` elements to `κ` LWE dimensions!
- **Rounding-Threshold Breach & Stale-Hint Counterexamples (`SimplePIRSoundnessExtractor.lean`)**: Proves explicit counterexamples when accumulated row noise reaches `Δ / 2` (`m` rounds to `m + 1`!) or when `D` mutates to `D + δD` without updating `H = D · A`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| SimplePIR's core algebraic identity `(D · (A·s + e + Δ·u_col))[row] - (D · A)[row] · s = Δ · D[row, col] + (D · e)[row]` canceling `D · A · s` via the offline client-independent hint `H = D · A`! | `mul_sum_expand`, `sum_mul_expand`, `sum_comm_expand`, `sum_ite_eq'_collapse`, `lwe_hint_subtraction_cancels_secret_leaves_scaled_record_plus_noise`, `hint_independent_of_queried_column`, `online_server_performs_zero_lwe_dimension_multiplies`, `zero_error_recovers_exact_scaled_entry`, `batch_multi_row_simultaneous_recovery` | [`LWEMatrixHintCancellation.lean`](VerifiedSimplePIR/LWEMatrixHintCancellation.lean) |
| Exact integer rounding recovery `((Δ · m + err + Δ / 2) / Δ) = m` whenever `|D · e|_∞ ≤ √N · B_db · B_err < Δ / 2`! | `centered_rounding_exact_recovery`, `abs_sum_le_sum_abs`, `row_noise_l1_cauchy_bound`, `sufficient_delta_guarantees_zero_decryption_error`, `zero_noise_decodes_for_any_positive_delta`, `concrete_q_2_32_plaintext_modulus_p_512_margin` | [`ScaledRoundingNoiseBound.lean`](VerifiedSimplePIR/ScaledRoundingNoiseBound.lean) |
| Square database reshaping `√N × √N` balancing hint/query sizes and DoublePIR's second-level recursive PIR shrinking client download below `√N` | `square_grid_minimizes_sum_of_dimensions`, `simplepir_strictly_sublinear_from_sqrtN_3`, `concrete_1gb_database_sqrt_compression`, `doublepir_eliminates_sqrtN_answer_vector`, `amortized_hint_per_query_vanishes` | [`SquareReshapeAndDoublePIR.lean`](VerifiedSimplePIR/SquareReshapeAndDoublePIR.lean) |
| Noise-overflow rounding error counterexample (`|D · e| ≥ Δ / 2` flips recovered database record `m` to `m + 1`!) and database-update stale-hint desynchronization | `noise_reaching_half_delta_flips_decoded_record`, `stale_hint_after_database_mutation_corrupts_output`, `incremental_delta_hint_restores_exact_cancellation`, `negative_half_delta_asymmetric_boundary_still_decodes` | [`SimplePIRSoundnessExtractor.lean`](VerifiedSimplePIR/SimplePIRSoundnessExtractor.lean) |

Total machine-checked declarations audited: **24** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Exact Asymmetric Half-Interval Boundary in Integer Rounding (`-⌊Δ/2⌋ ≤ noise < ⌈Δ/2⌉`) ([`ScaledRoundingNoiseBound.lean`](VerifiedSimplePIR/ScaledRoundingNoiseBound.lean))**:
   - **Open Problem During Verification**: Informal LWE proofs write `|noise| < Δ / 2`, but for even scaling factor `Δ = 2k`, `noise = +k` gives `(2k·m + k + k) / (2k) = m + 1 ≠ m` whereas `noise = -k` gives `(2k·m - k + k) / (2k) = m`!
   - **Our Solution**: We prove BOTH the exact asymmetric tight inequality `- (Δ / 2) ≤ noise ∧ noise + (Δ / 2) < Δ → (Δ * m + noise + Δ / 2) / Δ = m` AND the concrete boundary failure at `noise = Δ / 2`!
2. **Database Mutation Invalidating Preprocessed Hints (`H = D · A`) ([`SimplePIRSoundnessExtractor.lean`](VerifiedSimplePIR/SimplePIRSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If record `D[r, c]` updates by `δ ≠ 0` while the client uses old hint `H = D_old · A`, subtraction leaves residual `(δ · A[c]) · s` of magnitude `O(q)`, completely destroying decryption!
   - **Our Solution**: We formalize residual hint drift and incremental delta-hint update `H_new = H_old + δD · A` restoring exact cancellation.

## Scope

This repository mechanizes SimplePIR's LWE matrix-hint cancellation, tight integer rounding thresholds, `√N` / DoublePIR bandwidth bounds, and noise-overflow / stale-hint counterexamples.

## Axiom Audit

[`VerifiedSimplePIR/Audit/Axioms.lean`](VerifiedSimplePIR/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSimplePIR/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_simplepir,
  author       = {Xu, Hao},
  title        = {{Verified SimplePIR}: A {Lean~4} Formalization of Regev LWE Matrix-Hint Offline Preprocessing, Correctness of Scaled Rounding Under Bounded Error, DoublePIR Recursive Hint Compression, and Decryption-Overflow Noise Failure Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-simplepir}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval* by Alexandra Henzinger, Matthew M. Hong, Henry Corrigan-Gibbs, Sarah Meiklejohn, and Vinod Vaikuntanathan (32nd USENIX Security Symposium — USENIX Security 2023, pp. 3889–3905). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
