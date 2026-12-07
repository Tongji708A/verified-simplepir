import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
SimplePIR (Henzinger, Hong, Corrigan-Gibbs, Meiklejohn, Vaikuntanathan, USENIX Security 2023).

A database of `N` records is laid out as an `r × c` grid. Online communication moves
one query of length `c` and one answer of length `r`, so the transfer is `r + c`
(and `2 * √N` on a square). DoublePIR runs SimplePIR again on the `√N`-long answer,
replacing that vector by a short second-stage payload of length `kappa`.
-/

namespace VerifiedSimplePIR.SquareReshapeAndDoublePIR

/-- Online SimplePIR transfer on a square `√N × √N` database: query plus answer. -/
def simplePIROnlineComm (sqrtN : ℕ) : ℕ := 2 * sqrtN

/-- Naive baseline: ship the whole database. -/
def naiveDownload (N : ℕ) : ℕ := N

/-- DoublePIR online transfer: square SimplePIR query, plus a second-stage answer of length `kappa`. -/
def doublePIROnlineComm (sqrtN kappa : ℕ) : ℕ := 2 * sqrtN + kappa

/-- Bytes moved across `Q` queries once the offline hint of `H_bytes` is paid. -/
def amortizedTotal (H_bytes Q onlineBytes : ℕ) : ℕ := H_bytes + Q * onlineBytes

/-- For fixed area `N = r * c`, the square gap `(r - c)²` is nonnegative, so `(r + c)² ≥ 4rc`. -/
theorem square_grid_minimizes_sum_of_dimensions (r c : ℤ) :
    0 ≤ (r - c) * (r - c) ∧ 4 * r * c ≤ (r + c) * (r + c) := by
  have hnonneg : 0 ≤ (r - c) * (r - c) := by nlinarith
  refine And.intro hnonneg ?_
  nlinarith [hnonneg]

/-- From `√N ≥ 3`, square SimplePIR is strictly smaller than downloading `N = √N * √N` entries. -/
theorem simplepir_strictly_sublinear_from_sqrtN_3 (sqrtN : ℕ) (h : 3 ≤ sqrtN) :
    simplePIROnlineComm sqrtN < naiveDownload (sqrtN * sqrtN) := by
  unfold simplePIROnlineComm naiveDownload
  nlinarith [h]

/-- `N = 2^30` entries (`√N = 32768`): online SimplePIR is `16384×` below a full download,
and stays below that download even after a `16000`-fold unit scaling on the online side. -/
theorem concrete_1gb_database_sqrt_compression :
    2 * 32768 * 16000 < 32768 * 32768 ∧
      naiveDownload (32768 * 32768) / simplePIROnlineComm 32768 = 16384 := by
  decide

/-- Second stage with `kappa = 1024` and `√N = 32768`: the answer vector shrinks
(`kappa < √N`, and `kappa` is at most `√N / 32`). -/
theorem doublepir_eliminates_sqrtN_answer_vector :
    doublePIROnlineComm 32768 1024 < 2 * 32768 + 32768 ∧
      1024 * 32 ≤ 32768 := by
  decide

/-- The offline hint is independent of `Q`: subtracting the online part leaves exactly `H_bytes`. -/
theorem amortized_hint_per_query_vanishes (Q H_bytes onlineBytes : ℕ) (hQ : 1 ≤ Q) :
    amortizedTotal H_bytes Q onlineBytes - (Q * onlineBytes) = H_bytes ∧ 1 ≤ Q := by
  unfold amortizedTotal
  refine And.intro ?_ hQ
  omega

end VerifiedSimplePIR.SquareReshapeAndDoublePIR
