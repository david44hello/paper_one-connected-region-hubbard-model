-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix

variable {j : ℕ} {G : Matrix (Fin j) (Fin j) ℂ}

lemma gram_unit (he : ‖G - 1‖ ≤ 1 / 2) : IsUnit G := by
  have h : ‖1 - G‖ < 1 := by rw [norm_sub_rev]; linarith
  simpa using (isUnit_one_sub_of_norm_lt_one h)

lemma inverse_estimate [NeZero j] (he : ‖G - 1‖ ≤ 1 / 2) :
    ‖G⁻¹‖ ≤ 1 + 2 * ‖G - 1‖ := by
  have hinv := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp (gram_unit he))
  have heq : G⁻¹ = 1 + (1 - G) * G⁻¹ := by
    rw [sub_mul, one_mul, hinv]
    abel
  have hle : ‖G⁻¹‖ ≤ 1 + ‖G - 1‖ * ‖G⁻¹‖ := by
    calc
      ‖G⁻¹‖ = ‖1 + (1-G) * G⁻¹‖ := congrArg norm heq
      _ ≤ ‖(1 : Matrix (Fin j) (Fin j) ℂ)‖ + ‖(1-G) * G⁻¹‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_sub_rev G]
        exact add_le_add le_rfl (norm_mul_le _ _)
  have h₂ : ‖G⁻¹‖ ≤ 2 := by nlinarith [norm_nonneg (G⁻¹)]
  nlinarith [norm_nonneg (G-1)]

/-- A single coefficient matrix orthonormalizes the tuple and distorts
each derivative row by at most the same factor, independent of the row. -/
theorem correction [NeZero j] (hg : G.PosSemidef) (he : ‖G - 1‖ ≤ 1 / 2) :
    ∃ A : Matrix (Fin j) (Fin j) ℂ, Aᴴ * G * A = 1 ∧
      A.IsHermitian ∧ ‖A‖ ^ 2 ≤ 1 + 2 * ‖G - 1‖ := by
  let A := CFC.sqrt G⁻¹
  have hp : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G⁻¹)
  have ha : Aᴴ = A := hp.isHermitian
  have hsq : A * A = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hg.inv.nonneg
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (gram_unit he)
  have h₁ : G * A * A = 1 := by rw [mul_assoc, hsq, Matrix.mul_nonsing_inv _ hd]
  have h₂ : A * (A * G) = 1 := by rw [← mul_assoc, hsq, Matrix.nonsing_inv_mul _ hd]
  have hcomm : G * A = A * G := by
    calc
      G * A = G * A * (A * (A * G)) := by rw [h₂, mul_one]
      _ = A * G := by rw [← mul_assoc, h₁, one_mul]
  refine ⟨A, ?_, hp.isHermitian, ?_⟩
  · rw [ha, ← hcomm, h₁]
  · have hnorm : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [ha, hsq] at hnorm
    rw [sq, ← hnorm]
    exact inverse_estimate he

end Ortho

end HubbardRegion
