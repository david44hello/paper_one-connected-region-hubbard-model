-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Events
public import HubbardRegion.SpinBounds

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

variable {d : Dim} {j : ℕ} {l : Period} {s : Sample}

lemma projection_sq (V : Type) [Fintype V] [DecidableEq V] :
    projectionOp V * projectionOp V = projectionOp V := by
  apply LinearMap.ext
  intro ψ
  ext S
  by_cases h : NoDouble S <;> simp [Module.End.mul_apply, projectionOp, h]

lemma projection_le (V : Type) [Fintype V] [DecidableEq V] (ψ : Fock (V × Fin 2)) :
    ‖projectionOp V ψ‖ ≤ ‖ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : NoDouble S <;> simp [projectionOp, h]

lemma projected_position (s : Sample) (G : C(Points d l j, ℝ)) :
    projectionOp (Sites d s) * positionOp s G * projectionOp (Sites d s) = positionOp s G := by
  unfold positionOp
  dsimp only
  rw [← mul_assoc, ← mul_assoc, projection_sq, mul_assoc _ (projectionOp _) _, projection_sq]

lemma projected_joint (s : Sample) (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ)) :
    projectionOp (Sites d s) * jointOp s G g * projectionOp (Sites d s) = jointOp s G g := by
  have h : projectionOp (Sites d s) * positionOp s G = positionOp s G := by
    unfold positionOp
    dsimp only
    rw [← mul_assoc, ← mul_assoc, projection_sq]
  unfold jointOp
  rw [← mul_assoc, ← mul_assoc, h, mul_assoc _ (projectionOp _) _, projection_sq]

lemma compressed_difference {ρ σ O : Operators d s} {C δ : ℝ}
    (h : CloseProjected d s ρ σ δ) (hc : 0 < C)
    (ho : projectionOp (Sites d s) * O * projectionOp (Sites d s) = O)
    (hb : ∀ ψ, ‖O ψ‖ ≤ C * ‖ψ‖) :
    |stateExpect O ρ - stateExpect O σ| ≤ C * δ := by
  let b : ℂ := (C : ℂ)⁻¹
  have he : projectionOp (Sites d s) * (b • O) * projectionOp (Sites d s) = b • O := by
    rw [mul_smul_comm, smul_mul_assoc, ho]
  have hm : ‖b‖ = C⁻¹ := by simp [b, abs_of_pos hc]
  have ht := h (b • O) (by
    intro ψ
    rw [he, LinearMap.smul_apply, norm_smul, hm, inv_mul_le_iff₀ hc]
    exact hb ψ)
  rw [he, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, ← smul_sub, norm_smul, hm,
    inv_mul_le_iff₀ hc] at ht
  exact (Complex.abs_re_le_norm _).trans ht

lemma position_norm (s : Sample) (G : C(Points d l j, ℝ)) (ψ : Fock (Sites d s × Fin 2)) :
    ‖positionOp s G ψ‖ ≤ ‖G‖ * ‖ψ‖ := by
  classical
  let P := projectionOp (Sites d s)
  let A := ∑ X : Finset (Sites d s), (testValue s G X : ℂ) • holeSetProj X
  have ht (X : Finset (Sites d s)) : ‖(testValue s G X : ℂ)‖ ≤ ‖G‖ := by
    rw [Complex.norm_real]
    unfold testValue
    split
    · exact G.norm_coe_le_norm _
    · simp
  have ha (v : Fock (Sites d s × Fin 2)) (S : Occupation d s) :
      (A v) S = (testValue s G (emptySites S) : ℂ) * v S := by
    unfold A
    rw [LinearMap.sum_apply]
    simp [LinearMap.smul_apply, holeSetProj, Finset.sum_ite_eq]
  have hb (v : Fock (Sites d s × Fin 2)) : ‖A v‖ ≤ ‖G‖ * ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [ha, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ht _) _) (sq_nonneg _)
  change ‖P (A (P ψ))‖ ≤ _
  exact (projection_le _ _).trans ((hb _).trans
    (mul_le_mul_of_nonneg_left (projection_le _ _) (norm_nonneg _)))

end HubbardRegion
