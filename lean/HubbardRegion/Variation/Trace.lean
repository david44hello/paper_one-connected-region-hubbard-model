-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Matrix

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix
variable {j : ℕ} {G : Matrix (Fin j) (Fin j) ℂ}

lemma norm_le_trace (hp : G.PosSemidef) : ‖G‖ ≤ G.trace.re := by
  have hd := hp.1
  have he : ‖G‖ = ‖Matrix.diagonal (RCLike.ofReal ∘ hd.eigenvalues : Fin j → ℂ)‖ :=
    calc
      _ = _ := congrArg norm hd.spectral_theorem
      _ = _ := by rw [StarAlgEquiv.norm_map]
  rw [he, Matrix.l2_opNorm_diagonal, hd.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  have hpos : ∀ i, 0 ≤ hd.eigenvalues i := hp.eigenvalues_nonneg
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hpos i)]
  intro i
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hpos i)]
  exact Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ _)

/-- Multiplying through by the Gram deficit avoids losing a factor
of two in an infinitesimal comparison. -/
lemma sharp_correction [NeZero j] (hp : G.PosSemidef) (he : ‖G - 1‖ ≤ 1 / 2) :
    ∃ A : Matrix (Fin j) (Fin j) ℂ, Aᴴ * G * A = 1 ∧
      (1 - ‖G - 1‖) * ‖A‖ ^ 2 ≤ 1 := by
  obtain ⟨A,ha,_,_⟩ := Ortho.correction hp he
  refine ⟨A,ha,?_⟩
  have hx : Aᴴ * A = 1 + Aᴴ * (1 - G) * A := by
    rw [mul_sub, mul_one, sub_mul, ha]
    abel
  have heq : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hh := norm_add_le (1 : Matrix (Fin j) (Fin j) ℂ) (Aᴴ * (1 - G) * A)
  rw [← hx, heq, norm_one] at hh
  have hb := (norm_mul_le (Aᴴ * (1 - G)) A).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev (1 : Matrix (Fin j) (Fin j) ℂ)] at hb
  linarith only [hh,hb]

end Variation

end HubbardRegion
