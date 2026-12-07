import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
SimplePIR (Henzinger, Hong, Corrigan-Gibbs, Meiklejohn, Vaikuntanathan, USENIX Security 2023).

Soundness boundary for scaled rounding and for the offline hint after a database update.
Decoding is `⌊(Δ · m + noise + Δ / 2) / Δ⌋`. The safe noise interval is half-open:
noise `Δ / 2` rounds into the next record, while noise `-Δ / 2` still recovers `m`.
A stale hint `D · A · s` after the row becomes `D + δ` leaves an extra `δ · A · s` term.
Shipping the incremental hint `δ · A · s` restores exact cancellation down to `Δ · (D + δ)`.
-/

namespace VerifiedSimplePIR.SimplePIRSoundnessExtractor

/-- Positive boundary noise `noise = Δ / 2` violates `noise + Δ / 2 < Δ` and decodes `8` instead of `7`. -/
theorem noise_reaching_half_delta_flips_decoded_record :
    ((100 * 7 + 50) + 100 / 2) / 100 = (8 : ℤ) ∧ (8 : ℤ) ≠ 7 := by
  decide

/-- Updating the database entry from `D` to `D + δ` while subtracting the stale hint `D * A * s`
leaves an uncancelled `δ * A * s` term whenever both `δ` and `A * s` are nonzero. -/
theorem stale_hint_after_database_mutation_corrupts_output
    (D δ A s Δ : ℤ) (hδ : δ ≠ 0) (hAs : A * s ≠ 0) :
    (D + δ) * (A * s + Δ) - D * A * s = Δ * (D + δ) + δ * A * s ∧
      Δ * (D + δ) + δ * A * s ≠ Δ * (D + δ) := by
  constructor
  · ring
  · intro h
    have hzero : δ * (A * s) = 0 := by
      have hdiff : δ * (A * s) = Δ * (D + δ) + δ * A * s - Δ * (D + δ) := by
        ring
      rw [hdiff, h, sub_self]
    cases mul_eq_zero.mp hzero with
    | inl hδ0 => exact hδ hδ0
    | inr hAs0 => exact hAs hAs0

/-- An incremental hint `δ * A * s`, added to the stale hint, cancels the secret exactly. -/
theorem incremental_delta_hint_restores_exact_cancellation (D δ A s Δ : ℤ) :
    ((D + δ) * (A * s + Δ)) - (D * A * s + δ * A * s) = Δ * (D + δ) := by
  ring

/-- Negative boundary noise `-Δ / 2` still lies in the half-open decoding window `[-Δ / 2, Δ / 2)`. -/
theorem negative_half_delta_asymmetric_boundary_still_decodes :
    ((100 * 7 + (-50)) + 100 / 2) / 100 = (7 : ℤ) := by
  decide

end VerifiedSimplePIR.SimplePIRSoundnessExtractor
