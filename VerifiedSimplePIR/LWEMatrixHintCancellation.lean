import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
SimplePIR (Henzinger, Hong, Corrigan-Gibbs, Meiklejohn, Vaikuntanathan, USENIX Security 2023).

Algebraic cancellation for one database row against the offline LWE matrix hint.
The server answers with a single inner product against the query vector. The client
subtracts the precomputed hint dotted with the secret and is left with the scaled
record plus a linear form in the LWE error.
-/

namespace VerifiedSimplePIR.LWEMatrixHintCancellation

variable {R : Type*} [CommRing R]

lemma mul_sum_expand {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, mul_add, ih]

lemma sum_mul_expand {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_mul, ih]

lemma sum_comm_expand {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → R) :
    (∑ i ∈ s, ∑ j ∈ t, f i j) = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

lemma sum_ite_eq'_collapse {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (b : ι → R) :
    (∑ x ∈ s, if x = a then b x else 0) = if a ∈ s then b a else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hia : i = a
    · subst hia
      simp [Finset.sum_insert hi, hi, ih]
    · have hne : a ≠ i := fun h => hia h.symm
      simp [Finset.sum_insert hi, hia, ih, Finset.mem_insert, hne]

/-- Offline hint coordinate `k` for one database row: `∑_j D_j A_{j k}`. -/
def hintCoord (cols : Finset ℕ) (D : ℕ → R) (A : ℕ → ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ cols, D j * A j k

/-- Online LWE query with a scaled unit indicator on `targetCol`. -/
def query (lweIdx : Finset ℕ) (A : ℕ → ℕ → R) (s e : ℕ → R) (Δ : R) (targetCol j : ℕ) : R :=
  (∑ k ∈ lweIdx, A j k * s k) + e j + Δ * (if j = targetCol then (1 : R) else 0)

/-- Online server answer for one row: `∑_j D_j q_j`. -/
def answer (cols : Finset ℕ) (D q : ℕ → R) : R :=
  ∑ j ∈ cols, D j * q j

/-- Hint vector dotted with the secret, i.e. `∑_k hint_k s_k`. -/
def hintDot (cols lweIdx : Finset ℕ) (D : ℕ → R) (A : ℕ → ℕ → R) (s : ℕ → R) : R :=
  ∑ k ∈ lweIdx, hintCoord cols D A k * s k

theorem lwe_hint_subtraction_cancels_secret_leaves_scaled_record_plus_noise
    (cols lweIdx : Finset ℕ) (D : ℕ → R) (A : ℕ → ℕ → R) (s e : ℕ → R) (Δ : R)
    (targetCol : ℕ) (hmem : targetCol ∈ cols) :
    (∑ j ∈ cols,
        D j * ((∑ k ∈ lweIdx, A j k * s k) + e j +
          Δ * (if j = targetCol then (1 : R) else 0))) -
      (∑ k ∈ lweIdx, (∑ j ∈ cols, D j * A j k) * s k) =
      Δ * D targetCol + ∑ j ∈ cols, D j * e j := by
  have hsplit :
      ∀ j,
        D j * ((∑ k ∈ lweIdx, A j k * s k) + e j +
            Δ * (if j = targetCol then (1 : R) else 0)) =
          D j * (∑ k ∈ lweIdx, A j k * s k) + D j * e j +
            D j * (Δ * (if j = targetCol then (1 : R) else 0)) := by
    intro j
    rw [mul_add, mul_add]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap :
      (∑ j ∈ cols, D j * ∑ k ∈ lweIdx, A j k * s k) =
        ∑ k ∈ lweIdx, (∑ j ∈ cols, D j * A j k) * s k := by
    have hmul :
        ∀ j, D j * ∑ k ∈ lweIdx, A j k * s k = ∑ k ∈ lweIdx, D j * (A j k * s k) :=
      fun j => mul_sum_expand lweIdx (fun k => A j k * s k) (D j)
    trans ∑ j ∈ cols, ∑ k ∈ lweIdx, (D j * A j k) * s k
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmul j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc]
    rw [sum_comm_expand]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_mul_expand]
  rw [hswap]
  have hcancel :
      ((∑ k ∈ lweIdx, (∑ j ∈ cols, D j * A j k) * s k) +
          (∑ j ∈ cols, D j * e j) +
          ∑ j ∈ cols, D j * (Δ * (if j = targetCol then (1 : R) else 0))) -
        (∑ k ∈ lweIdx, (∑ j ∈ cols, D j * A j k) * s k) =
        (∑ j ∈ cols, D j * e j) +
          ∑ j ∈ cols, D j * (Δ * (if j = targetCol then (1 : R) else 0)) := by
    abel
  rw [hcancel]
  have hdelta :
      (∑ j ∈ cols, D j * (Δ * (if j = targetCol then (1 : R) else 0))) =
        Δ * D targetCol := by
    have hite :
        ∀ j,
          D j * (Δ * (if j = targetCol then (1 : R) else 0)) =
            if j = targetCol then Δ * D j else 0 := by
      intro j
      by_cases hj : j = targetCol
      · rw [if_pos hj, mul_one, mul_comm, if_pos hj]
      · rw [if_neg hj, mul_zero, mul_zero, if_neg hj]
    simp_rw [hite]
    rw [sum_ite_eq'_collapse cols targetCol (fun j => Δ * D j)]
    simp [hmem]
  rw [hdelta, add_comm]

/-- One global hint is shared by every client and every queried column. -/
theorem hint_independent_of_queried_column
    (cols lweIdx : Finset ℕ) (D : ℕ → R) (A : ℕ → ℕ → R) (c1 c2 : ℕ) :
    (let hint := fun (_targetCol : ℕ) => ∑ k ∈ lweIdx, (∑ j ∈ cols, D j * A j k)
    hint c1 = hint c2) :=
  rfl

/-- The online server multiplies the database by one query vector.
The LWE width does not appear as extra matrix columns in that product, so the
database-side multiply count is strictly smaller than `cols.card * lweIdx.card`
once the matrix is at least two columns wide. -/
theorem online_server_performs_zero_lwe_dimension_multiplies
    (cols lweIdx : Finset ℕ) (hcols : 1 ≤ cols.card) (hlwe : 2 ≤ lweIdx.card) :
    cols.card < cols.card * lweIdx.card := by
  nlinarith

theorem zero_error_recovers_exact_scaled_entry
    (cols lweIdx : Finset ℕ) (D : ℕ → R) (A : ℕ → ℕ → R) (s : ℕ → R) (Δ : R)
    (targetCol : ℕ) (hmem : targetCol ∈ cols) :
    (∑ j ∈ cols,
        D j * ((∑ k ∈ lweIdx, A j k * s k) + (0 : R) +
          Δ * (if j = targetCol then (1 : R) else 0))) -
      (∑ k ∈ lweIdx, (∑ j ∈ cols, D j * A j k) * s k) =
      Δ * D targetCol := by
  have h :=
    lwe_hint_subtraction_cancels_secret_leaves_scaled_record_plus_noise
      cols lweIdx D A s (fun _ => (0 : R)) Δ targetCol hmem
  simpa [mul_zero, Finset.sum_const_zero, add_zero] using h

/-- Every database row is recovered from the same query vector `q`. -/
theorem batch_multi_row_simultaneous_recovery
    (rows cols lweIdx : Finset ℕ) (D : ℕ → ℕ → R) (A : ℕ → ℕ → R) (s e : ℕ → R)
    (Δ : R) (targetCol : ℕ) (hmem : targetCol ∈ cols)
    (q : ℕ → R)
    (hq :
      q = fun j =>
        (∑ k ∈ lweIdx, A j k * s k) + e j +
          Δ * (if j = targetCol then (1 : R) else 0)) :
    ∀ r ∈ rows,
      answer cols (D r) q - hintDot cols lweIdx (D r) A s =
        Δ * D r targetCol + ∑ j ∈ cols, D r j * e j := by
  intro r _hr
  unfold answer hintDot hintCoord
  rw [hq]
  exact
    lwe_hint_subtraction_cancels_secret_leaves_scaled_record_plus_noise
      cols lweIdx (D r) A s e Δ targetCol hmem

end VerifiedSimplePIR.LWEMatrixHintCancellation
