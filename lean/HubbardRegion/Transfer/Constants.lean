-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.States

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block

/-- One constant for the energy loss and for every compressed observable. -/
def scaleC (a : ℝ) (Δ j : ℕ) := 12 * (Δ : ℝ) + 2 * (a * (1 + j))

lemma scale_bounds (Δ j : ℕ) {a N U : ℝ} (ha : 0 < a) (hn : 1 ≤ N) (hu : 0 < U) (h : N ≤ U^2) :
    let δ := a * (N / U^2 + j / U)
    2 * δ ≤ scaleC a Δ j * (N / U^2 + 1 / U) ∧
    2 * (6 * Δ * Real.sqrt N / U) + δ ≤ scaleC a Δ j * Real.sqrt N / U := by
  have hN : 0 < N := by linarith
  have hr : Real.sqrt N ≤ U := (Real.sqrt_le_iff.mpr ⟨hu.le,h⟩)
  have hr1 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hn
  have hc : N / U^2 ≤ Real.sqrt N / U := by
    rw [div_le_div_iff₀ (by positivity) hu]
    have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ Real.sqrt N * U)
    nlinarith only [hh, congrArg (· * U) (Real.sq_sqrt hN.le)]
  have hΔ : 0 ≤ (Δ : ℝ) := Nat.cast_nonneg _
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  dsimp only [scaleC]
  constructor
  · have hv : 0 ≤ (j : ℝ) * (N / U^2) + 1 / U := by positivity
    have h1 := mul_nonneg ha.le hv
    have h2 := mul_nonneg hΔ (show 0 ≤ N / U^2 + 1 / U by positivity)
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith only [h1, h2]
  · have hb := add_le_add hc (div_le_div_of_nonneg_right
      (show (j : ℝ) ≤ j * Real.sqrt N from le_mul_of_one_le_right hj hr1) hu.le)
    have ht := mul_le_mul_of_nonneg_left hb ha.le
    have hk : 0 ≤ a * (1 + j) * Real.sqrt N / U := by positivity
    simp only [div_eq_mul_inv] at ht hk ⊢
    linarith only [ht, hk]

end Block

end HubbardRegion
