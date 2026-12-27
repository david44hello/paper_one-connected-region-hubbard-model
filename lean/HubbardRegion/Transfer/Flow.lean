-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Transfer.Generator

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block
open HubbardCoexistence.Phys HubbardCoexistence.Phys.Rot
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {U : ℝ}

open NormedSpace HubLocal

/-- Only the rows retained by the projection enter the comparison. -/
lemma exp_compression {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] (P S : A) (hS : star S = -S) :
    ‖P * exp ((1 : ℝ) • S) - P‖ ≤ ‖P * S‖ := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => P * exp (t • S)) (f' := fun t => P * (S * exp (t • S)))
    (C := ‖P * S‖) ?_ ?_
  · simpa using h
  · intro t _
    exact ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) S t).const_mul P).hasDerivWithinAt
  · intro t _
    have hu : exp (t • S) ∈ unitary A := exp_mem_unitary_of_mem_skewAdjoint
      (by rw [skewAdjoint.mem_iff, star_smul, hS, smul_neg, star_trivial])
    rw [← mul_assoc]
    exact le_of_eq (CStarRing.norm_mul_coe_unitary (P * S) ⟨_, hu⟩)

variable (s : SignRule (V × Fin 2))

lemma rotation_bound (hG : DegLe G Δ) (hU : 0 < U) :
    ‖cut V * rotM s G U - cut V‖ ≤ 6 * Δ * Real.sqrt (Fintype.card V) / U := by
  refine (exp_compression (cut V) (-(U⁻¹ • genM s G)) ?_).trans ?_
  · rw [star_neg, star_gen]
  rw [mul_neg, norm_neg, mul_smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hU),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (cut_gen s hG) (inv_nonneg.mpr hU.le)

lemma rotation_real (hG : DegLe G Δ) (hU : 0 < U) (Y : TagConf V → ℝ) :
    nsq (fun c => if NoDouble c.2 then rotE s G U Y c - Y c else 0) ≤
      (6 * Δ * Real.sqrt (Fintype.card V) / U) ^ 2 * nsq Y := by
  let A := cut V * rotM s G U - cut V
  have he : (fun c => if NoDouble c.2 then rotE s G U Y c - Y c else 0) = A *ᵥ Y := by
    funext c
    unfold A
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    simp only [cut, Matrix.mulVec_diagonal, Pi.sub_apply, rotE_apply]
    split_ifs <;> simp
  rw [he, nsq_eq_norm, nsq_eq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 Y)).trans
    (mul_le_mul_of_nonneg_right (rotation_bound s hG hU) (norm_nonneg _))) _

lemma rotation_complex (hG : DegLe G Δ) (hU : 0 < U) (X Y : TagConf V → ℂ)
    (hr : reV Y = rotE s G U (reV X)) (hi : imV Y = rotE s G U (imV X)) :
    nsq (fun c => if NoDouble c.2 then Y c - X c else 0) ≤
      (6 * Δ * Real.sqrt (Fintype.card V) / U) ^ 2 * nsq X := by
  have h1 := rotation_real s hG hU (reV X)
  have h2 := rotation_real s hG hU (imV X)
  rw [← hr] at h1
  rw [← hi] at h2
  rw [nsq_reim, nsq_reim X, mul_add]
  simpa only [nsq, reV, imV, apply_ite Complex.re, apply_ite Complex.im, Complex.sub_re, Complex.sub_im,
    Complex.zero_re, Complex.zero_im] using add_le_add h1 h2

end Block

end HubbardRegion
