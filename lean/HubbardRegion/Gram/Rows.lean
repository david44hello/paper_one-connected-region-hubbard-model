-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Matrix

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate

variable {j : ℕ}

def mix (A : Matrix (Fin j) (Fin j) ℂ) (v : Fin j → Spinor) (k : Fin j) : Spinor :=
  ∑ i, A i k • v i

lemma row_bound (A : Matrix (Fin j) (Fin j) ℂ) (v : Fin j → ℂ) :
    ∑ k, ‖∑ i, A i k * v i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  let w : EuclideanSpace ℂ (Fin j) := WithLp.toLp 2 fun i => conj (v i)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec Aᴴ w) 2
  rw [mul_pow, Matrix.l2_opNorm_conjTranspose, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at h
  have h₁ (k : Fin j) : (Aᴴ *ᵥ w) k = conj (∑ i, A i k * v i) := by
    simp [Matrix.mulVec, dotProduct, w]
  change ∑ k, ‖(Aᴴ *ᵥ w) k‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖conj (v i)‖ ^ 2 at h
  simpa only [h₁, RCLike.norm_conj] using h

lemma mix_bound (A : Matrix (Fin j) (Fin j) ℂ) (v : Fin j → Spinor) :
    ∑ k, ‖mix A v k‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin j))
    (t := Finset.univ (α := Fin 2)), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa [mix] using row_bound A (fun i => v i a)

end Ortho

end HubbardRegion
