-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Quadratic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

theorem radial_ineq {d : Dim} {j : ℕ} {X : Type} (F : Field d X j) (x : X)
    (v : Fin j → Spinor) (t : ℝ) (hx : x ∈ phase F)
    (hproj : ∀ i, project F x (F.value i x) = F.value i x)
    (ht : magnitude F x * t = ∑ i, ⟪F.value i x, v i⟫_ℝ) :
    t ^ 2 ≤ ∑ i, ‖project F x (v i)‖ ^ 2 := by
  have hdens : 0 < density F x := hx
  have hsum : ∑ i, ⟪F.value i x, v i⟫_ℝ = ∑ i, ⟪F.value i x, project F x (v i)⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Closure.adjoint F x, hproj i]
  have habs : |magnitude F x * t| ≤ ∑ i, ‖F.value i x‖ * ‖project F x (v i)‖ :=
    calc
      |magnitude F x * t| = |∑ i, ⟪F.value i x, project F x (v i)⟫_ℝ| := by rw [ht, hsum]
      _ ≤ ∑ i, |⟪F.value i x, project F x (v i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖F.value i x‖ * ‖project F x (v i)‖ :=
        Finset.sum_le_sum fun i _ =>
          abs_real_inner_le_norm (F.value i x) (project F x (v i))
  have hsq : density F x * t ^ 2 ≤ density F x * ∑ i, ‖project F x (v i)‖ ^ 2 :=
    calc
      density F x * t ^ 2 = magnitude F x ^ 2 * t ^ 2 := by
        rw [magnitude, Real.sq_sqrt hdens.le]
      _ = |magnitude F x * t| ^ 2 := by rw [sq_abs, mul_pow]
      _ ≤ (∑ i, ‖F.value i x‖ * ‖project F x (v i)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ i, ‖F.value i x‖ ^ 2) * ∑ i, ‖project F x (v i)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i => ‖F.value i x‖) (fun i => ‖project F x (v i)‖)
      _ = density F x * ∑ i, ‖project F x (v i)‖ ^ 2 := by rw [density]
  exact le_of_mul_le_mul_left hsq hdens

end Pieces
end HubbardRegion
