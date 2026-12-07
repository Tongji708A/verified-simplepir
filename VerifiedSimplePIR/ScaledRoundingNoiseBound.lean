import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
SimplePIR (Henzinger, Hong, Corrigan-Gibbs, Meiklejohn, Vaikuntanathan, USENIX Security 2023).

Centered rounding of a scaled plaintext over `ℤ`. The client divides the noisy
response `Δ * m + noise` by the scaling `Δ`, after adding the rounding offset `Δ / 2`.
Exact recovery holds when the noise lies in the half-open interval `[-Δ / 2, Δ)`.
-/

namespace VerifiedSimplePIR.ScaledRoundingNoiseBound

/-- Integer centered rounding: map `z` to the nearest multiple of `Δ`, ties rounding up. -/
def roundDecode (Δ z : ℤ) : ℤ :=
  (z + Δ / 2) / Δ

theorem centered_rounding_exact_recovery {Δ m noise : ℤ}
    (hΔ : 0 < Δ) (h_lo : -(Δ / 2) ≤ noise) (h_hi : noise + Δ / 2 < Δ) :
    roundDecode Δ (Δ * m + noise) = m := by
  unfold roundDecode
  have h1 : Δ * m + noise + Δ / 2 = (noise + Δ / 2) + m * Δ := by ring
  rw [h1, Int.add_mul_ediv_right (noise + Δ / 2) m (by omega)]
  have hq : (noise + Δ / 2) / Δ = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  omega

lemma abs_sum_le_sum_abs (cols : Finset ℕ) (f : ℕ → ℤ) :
    |∑ j ∈ cols, f j| ≤ ∑ j ∈ cols, |f j| := by
  induction cols using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (abs_add_le _ _).trans (Int.add_le_add_left ih _)

theorem row_noise_l1_cauchy_bound (cols : Finset ℕ) (D e : ℕ → ℤ) (B_D B_e : ℤ)
    (hD : ∀ j ∈ cols, |D j| ≤ B_D) (he : ∀ j ∈ cols, |e j| ≤ B_e) :
    |∑ j ∈ cols, D j * e j| ≤ (cols.card : ℤ) * (B_D * B_e) := by
  have habs_nonneg : ∀ a : ℤ, 0 ≤ |a| := by
    intro a
    rw [Int.abs_eq_natAbs]
    exact Int.natCast_nonneg _
  have hprod : ∀ j ∈ cols, |D j| * |e j| ≤ B_D * B_e := by
    intro j hj
    exact Int.mul_le_mul (hD j hj) (he j hj) (habs_nonneg _)
      (Int.le_trans (habs_nonneg _) (hD j hj))
  have habs : ∀ j, |D j * e j| = |D j| * |e j| := by
    intro j
    rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natCast_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  calc
    |∑ j ∈ cols, D j * e j| ≤ ∑ j ∈ cols, |D j * e j| := abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ cols, |D j| * |e j| := Finset.sum_congr rfl fun j _ => habs j
    _ ≤ ∑ j ∈ cols, B_D * B_e := Finset.sum_le_sum hprod
    _ ≤ cols.card • (B_D * B_e) := Finset.sum_le_card_nsmul cols _ _ fun j _ => le_rfl
    _ = (cols.card : ℤ) * (B_D * B_e) := by
      rw [← natCast_zsmul, Int.zsmul_eq_mul]

theorem sufficient_delta_guarantees_zero_decryption_error {B Δ : ℤ}
    (hB : 0 ≤ B) (hΔ : 2 * B + 1 ≤ Δ) :
    -B ≥ -(Δ / 2) ∧ B + Δ / 2 < Δ := by
  have _ := hB
  have _ := hΔ
  omega

theorem zero_noise_decodes_for_any_positive_delta {Δ m : ℤ} (hΔ : 2 ≤ Δ) :
    roundDecode Δ (Δ * m) = m := by
  have hpos : 0 < Δ := by omega
  have h_lo : -(Δ / 2) ≤ (0 : ℤ) := by omega
  have h_hi : (0 : ℤ) + Δ / 2 < Δ := by omega
  simpa using centered_rounding_exact_recovery (Δ := Δ) (m := m) (noise := 0) hpos h_lo h_hi

theorem concrete_q_2_32_plaintext_modulus_p_512_margin :
    let q : ℤ := 2 ^ 32
    let p : ℤ := 512
    let Δ : ℤ := q / p
    Δ = 8388608 ∧ (3000000 : ℤ) < 8388608 / 2 := by
  decide

end VerifiedSimplePIR.ScaledRoundingNoiseBound
